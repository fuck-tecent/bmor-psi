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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M08 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD ORBITSAMPLING
namespace OAI

noncomputable section

namespace Problem355.OrbitSampling

def orbitFinset (G : Type*) {X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => y ∈ MulAction.orbit G x)

 theorem mem_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x y : X) : y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  classical
  simp [orbitFinset]

 theorem orbitFinset_nonempty {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).Nonempty := by
  exact ⟨x, (mem_orbitFinset x x).mpr (MulAction.mem_orbit_self x)⟩

 theorem card_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).card = Nat.card (MulAction.orbit G x) := by
  classical
  simp only [orbitFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_pushforward {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] (x y : X) :
    LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y = LiftingProbability.mainMass (orbitFinset G x) y := by
  classical
  have hsum : LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y =
      ∑ g : G, if g • x = y then 1 / (Nat.card G : ℝ) else 0 := by
    unfold LiftingProbability.pushforwardMass
    apply Finset.sum_congr rfl
    intro g hg
    by_cases h : g • x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  by_cases hy : y ∈ MulAction.orbit G x
  · rw [OrbitUniform.uniform_mass_of_mem_orbit x y hy]
    have hym := (mem_orbitFinset x y).mpr hy
    simp [LiftingProbability.mainMass, hym, card_orbitFinset]
  · rw [OrbitUniform.uniform_mass_of_not_mem_orbit x y hy]
    have hym : y ∉ orbitFinset G x := mt (mem_orbitFinset x y).mp hy
    simp [LiftingProbability.mainMass, hym]

abbrev MainGroup (h : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)

theorem sl_averaged_columns_eq_liftedMass {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift) :
    (∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) C) w V s (L ^ 9) x := by
  classical
  exact LiftingProbability.averaged_columns_eq_liftedMass
    (IntegerSampling.residue h) (IntegerSampling.residue q)
    (fun G : MainGroup h => G • C) (fun _ => 1 / (Nat.card (MainGroup h) : ℝ))
    w V (orbitFinset (MainGroup h) C) s L (uniform_pushforward C) x

theorem sl_action_transpose (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.transpose (G • C) = G.val * Matrix.transpose C := by
  ext i j
  rfl

theorem sl_action_det (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.det (Matrix.transpose (G • C)) = Matrix.det (Matrix.transpose C) := by
  rw [sl_action_transpose, Matrix.det_mul, G.property, one_mul]

def integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (x : Fin 3 → IntegerSampling.Box N 3 shift) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (x j i).val

theorem integralMatrix_reduction_of_mem_orbit (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)
    (hx : (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, (integralMatrix x).map (Int.cast : ℤ → ZMod h) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hx
  refine ⟨G, ?_⟩
  change Matrix.transpose (fun i => IntegerSampling.residue h (x i)) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

theorem sl_exact_lifting_identity {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hL : 0 < L) (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (E : Finset (Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)) :
    (∑ x ∈ E, ∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * ((orbitFinset (MainGroup h) C).card : ℝ)) *
        ∑ x ∈ E.filter (fun x =>
          (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C),
          LiftingProbability.auxiliaryWeight q s w V
            (fun i => IntegerSampling.residue q (x i)) := by
  classical
  simp_rw [sl_averaged_columns_eq_liftedMass]
  exact LiftingProbability.exact_lifting_identity _ _ _ (orbitFinset_nonempty C)
    w V s h q L hs (Nat.pos_of_ne_zero (NeZero.ne h))
    (Nat.pos_of_ne_zero (NeZero.ne q)) hL E

end Problem355.OrbitSampling

end

end OAI
end

section -- MOD PRESCRIBEDDIGITS
namespace OAI

noncomputable section
namespace Problem355.DesignatedCoefficient
open Polynomial

lemma last_position_product_le (T : ℕ) (a : Fin T) :
    (T + 1) * a.val ≤ T ^ 2 := by
  have ha : a.val + 1 ≤ T := a.isLt
  have h := Nat.mul_le_mul_left (T + 1) ha
  nlinarith

lemma position_injective (T : ℕ) (i : Fin 3) :
    Function.Injective (position T i) := by
  intro a b hab
  apply Fin.ext
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · exact hab
  · change T * a.val = T * b.val at hab
    nlinarith
  · change T ^ 2 - (T + 1) * a.val = T ^ 2 - (T + 1) * b.val at hab
    have ha := Nat.sub_add_cancel (last_position_product_le T a)
    have hb := Nat.sub_add_cancel (last_position_product_le T b)
    nlinarith

lemma position_lt (T : ℕ) (i : Fin 3) (a : Fin T) :
    position T i a < T ^ 2 + 1 := by
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · change a.val < T ^ 2 + 1
    have ha := a.isLt
    nlinarith
  · change T * a.val < T ^ 2 + 1
    have ha := Nat.mul_lt_mul_of_pos_left a.isLt hT
    nlinarith
  · change T ^ 2 - (T + 1) * a.val < T ^ 2 + 1
    exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem map_eq_polynomialMatrix_of_coefficients {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ ((P i j).coeff (position T i a)) = f i a j)
    (hzero : ∀ i j n, (∀ a : Fin T, position T i a ≠ n) →
      φ ((P i j).coeff n) = 0) :
    ∀ i j, (P i j).map φ = polynomialMatrix T f i j := by
  classical
  intro i j
  ext n
  rw [Polynomial.coeff_map]
  change φ ((P i j).coeff n) =
    (∑ a : Fin T, monomial (position T i a) (f i a j)).coeff n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : ∃ a : Fin T, position T i a = n
  · obtain ⟨a, rfl⟩ := hn
    rw [hdesignated]
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      rw [Polynomial.coeff_monomial_apply, ite_eq_right]
      exact fun h => hba (position_injective T i h)
    · simp
  · have hn' : ∀ a : Fin T, position T i a ≠ n := by simpa using hn
    rw [hzero i j n hn']
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [Polynomial.coeff_monomial_apply, ite_eq_right (hn' a)]

theorem digitPolynomial_map_eq {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0) :
    ∀ i j, (DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)).map φ =
      polynomialMatrix T f i j := by
  apply map_eq_polynomialMatrix_of_coefficients φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
  · intro i j a
    rw [DigitCoefficients.coeff_digitPolynomial, ite_eq_left (position_lt T i a)]
    exact hdesignated i j a
  · intro i j n hn
    rw [DigitCoefficients.coeff_digitPolynomial]
    split_ifs with hnk
    · exact hzero i j n hnk hn
    · exact map_zero φ

theorem digit_det_designated_coefficient_ne_zero {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0) :
    (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).coeff (T ^ 2) ≠ 0 := by
  exact designated_coefficient_ne_zero φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
    (digitPolynomial_map_eq φ T d f hdesignated hzero) hne

end Problem355.DesignatedCoefficient

end

end OAI
end

section -- MOD ANISOTROPICGEOMETRY
namespace OAI

noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal

abbrev IntVector := Fin 3 → ℤ

abbrev length (v : IntVector) : ℝ := ‖LatticeBox.realVector v‖

structure PlaneData (y : IntVector) where
  first : ℝ
  second : ℝ
  one_le_first : 1 ≤ first
  first_le_second : first ≤ second
  second_le_length : second ≤ length y
  first_le : ∀ v : IntVector, v ⬝ᵥ y = 0 → v ≠ 0 → first ≤ length v
  second_le : ∀ v w : IntVector, v ⬝ᵥ y = 0 → w ⬝ᵥ y = 0 →
    v ⨯₃ w ≠ 0 → second ≤ max (length v) (length w)
  shortest : ∃ z : IntVector, IsPrimitive z ∧ z ⬝ᵥ y = 0 ∧ length z = first
  large_count : ∀ (S : Finset IntVector) (R : ℝ), second ≤ R →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / length y
  small_count : ∀ (S : Finset IntVector) (R : ℝ), first ≤ R → R < second →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 3 * R / first

theorem affine_plane_card_le (y : IntVector) (d : PlaneData y)
    (S : Finset IntVector) (center : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (hR : d.second ≤ R)
    (hsize : ∀ v ∈ S, ‖LatticeBox.realVector v - center‖ ≤ R)
    (hplane : ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ y = 0) :
    (S.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / length y := by
  classical
  have hR0 : 0 ≤ R := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (d.one_le_first.trans (d.first_le_second.trans hR))
  by_cases hS : S.Nonempty
  · obtain ⟨w, hw⟩ := hS
    let T := S.image (fun v => v - w)
    have hcard : T.card = S.card := Finset.card_image_of_injective _
      (fun _ _ h => sub_left_inj.mp h)
    have hT (v : IntVector) (hv : v ∈ T) :
        v ⬝ᵥ y = 0 ∧ length v ≤ 2 * R := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨hplane u hu w hw, ?_⟩
      have hcast : LatticeBox.realVector (u - w) =
          LatticeBox.realVector u - LatticeBox.realVector w := by
        ext i
        simp [LatticeBox.realVector]
      change ‖LatticeBox.realVector (u - w)‖ ≤ 2 * R
      rw [hcast]
      rw [show LatticeBox.realVector u - LatticeBox.realVector w =
        (LatticeBox.realVector u - center) - (LatticeBox.realVector w - center) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hsize u hu, hsize w hw])
    have h := d.large_count T (2 * R) (by linarith) hT
    rw [hcard] at h
    convert h using 1; ring
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hzero]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end Problem355.Anisotropic

end

end OAI
end

section -- MOD LIFTEDBADEVENT
namespace OAI

namespace Problem355.LiftingProbability

open Finset

noncomputable section

 theorem auxiliaryWeight_nonneg {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B)
    (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryWeight q s w V b := by
  unfold auxiliaryWeight
  exact mul_nonneg (by positivity) (inclusionMass_nonneg w V hw b)

theorem lifted_small_event_eq_zero
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (hlarge : ∀ x ∈ S, f x ∈ O → τ < |d x|) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hxS := (Finset.mem_filter.mp hx).1
  have hxτ := (Finset.mem_filter.mp hx).2
  have hnot : f x ∉ O := fun hf => (not_lt_of_ge hxτ) (hlarge x hxS hf)
  simp [liftedMass, residueMass, mainMass, hnot]

theorem lifted_small_event_eq_zero_of_polynomial
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (p : Polynomial ℤ) (base : ℤ) (hbase : 2 ≤ base) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (base - 1))
    (hk : p.coeff k ≠ 0) (hτ : τ ≤ base ^ k / 2)
    (hres : ∀ x ∈ S, f x ∈ O → d x ≡ p.eval base [ZMOD base ^ (k + 1)]) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  apply lifted_small_event_eq_zero f g d O w V s M S τ
  intro x hx hf
  exact lt_of_le_of_lt hτ
    (DigitEncoding.polynomial_obstruction p base hbase k hcoeff hk (hres x hx hf))

theorem lifted_small_event_le
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ C R : ℝ} (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        auxiliaryWeight q s w V (g x)) ≤
          C * R ^ 2 * ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s (L ^ 9) x) ≤
      (C / c₀) * R ^ 2 * (h : ℝ) * D / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  rw [exact_lifting_identity f g O hO w V s h q L hs hh hq hL]
  rw [Finset.filter_comm]
  apply Sampling.lifting_weighted_count_bound
  · exact_mod_cast hh
  · exact_mod_cast (Nat.mul_pos hL (Nat.mul_pos hh hq))
  · exact hD
  · exact hE
  · exact_mod_cast Finset.card_pos.mpr hO
  · exact hc₀
  · exact Finset.sum_nonneg fun x hx => auxiliaryWeight_nonneg q s w V hw (g x)
  · exact horbit
  · apply DeterminantResidue.sum_small_le_of_fiber_bound
      (S.filter (fun x => f x ∈ O)) d (fun x => auxiliaryWeight q s w V (g x))
      hwidth c
    · intro x hx
      exact hres x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · positivity
    · exact hcount

end
end Problem355.LiftingProbability

end OAI
end

section -- MOD ROWLATTICEMATRICES
namespace OAI

noncomputable section

namespace Problem355.RowLatticeMatrices

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev RowMatrices (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :=
  {A : IntMatrix // A *ᵥ x = 0 ∧ ∀ i, A i ∈ L}

def rowsEquiv (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    RowMatrices x L ≃ (Fin 3 → latticeIn x L) where
  toFun A i := kernelEquivIn x L ⟨A.val i, A.property.2 i, by
    change x ⬝ᵥ A.val i = 0
    rw [dotProduct_comm]
    exact congrFun A.property.1 i⟩
  invFun u := ⟨fun i => ((kernelEquivIn x L).symm (u i)).val, by
    constructor
    · funext i
      change (((kernelEquivIn x L).symm (u i)).val) ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact ((kernelEquivIn x L).symm (u i)).property.2
    · intro i
      exact ((kernelEquivIn x L).symm (u i)).property.1⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((kernelEquivIn x L).symm_apply_apply
      ⟨A.val i, A.property.2 i, by
        change x ⬝ᵥ A.val i = 0
        rw [dotProduct_comm]
        exact congrFun A.property.1 i⟩)
  right_inv u := by
    funext i
    exact (kernelEquivIn x L).apply_symm_apply (u i)

@[simp] theorem rowsEquiv_coordinate (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j : Fin 3) :
    (((rowsEquiv x L A i : plane x) : Ambient) j) = (A.val i j : ℝ) := rfl

@[simp] theorem rowsEquiv_norm (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3) :
    ‖rowsEquiv x L A i‖ = ‖castVec (A.val i)‖ := rfl

theorem rowsEquiv_independent_of_minor (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j s t : Fin 3)
    (hm : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  exact PlaneRowTransport.rows_pair_linearIndependent_of_minor x
    ⟨A.val, A.property.1⟩ i j s t hm

theorem rowsEquiv_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : PlaneRowTransport.projectedColumn A.val s ≠
      PlaneRowTransport.projectedColumn A.val t) :
    ∃ i j : Fin 3, LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  obtain ⟨i, _, hi⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
    A.val s t hs ht hne
  exact ⟨i, 2, rowsEquiv_independent_of_minor x L A i 2 s t hi⟩

theorem rowsEquiv_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rowsEquiv x L A i‖ ≤ 4 * N := by
  exact PlaneRowTransport.norm_rows_le_four_mul x ⟨A.val, A.property.1⟩ i hN hA

def rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    Finset (Fin 3 → latticeIn x L) := by
  classical
  exact S.attach.image (fun A => rowsEquiv x L ⟨A.val, hS A.val A.property⟩)

@[simp] theorem mem_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (u : Fin 3 → latticeIn x L) :
    u ∈ rowFamily x L S hS ↔ ((rowsEquiv x L).symm u).val ∈ S := by
  classical
  constructor
  · intro hu
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro hu
    apply Finset.mem_image.mpr
    refine ⟨⟨((rowsEquiv x L).symm u).val, hu⟩, Finset.mem_attach _ _, ?_⟩
    change rowsEquiv x L ((rowsEquiv x L).symm u) = u
    exact (rowsEquiv x L).apply_symm_apply u

theorem card_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    (rowFamily x L S hS).card = S.card := by
  classical
  rw [rowFamily, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro A B h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem sum_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : IntMatrix → ℝ) :
    ∑ u ∈ rowFamily x L S hS, W ((rowsEquiv x L).symm u).val =
      ∑ A ∈ S, W A := by
  classical
  rw [rowFamily, Finset.sum_image]
  · simp only [Equiv.symm_apply_apply]
    exact Finset.sum_attach S W
  · intro A hA B hB h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem rowFamily_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |(A i j : ℝ)| ≤ 2 * N) :
    ∀ u ∈ rowFamily x L S hS, ∀ i, ‖(u i : plane x)‖ ≤ 4 * N := by
  intro u hu i
  have hm := (mem_rowFamily x L S hS u).mp hu
  have h := rowsEquiv_norm_le_four_mul x L ((rowsEquiv x L).symm u) i hN
    (hbound _ hm i)
  change ‖u i‖ ≤ 4 * N
  simpa only [Equiv.apply_symm_apply] using h

theorem rowFamily_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (hproj : ∀ A ∈ S, ∃ s t : Fin 3, A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    ∀ u ∈ rowFamily x L S hS, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(u i : plane x), (u j : plane x)] := by
  intro u hu
  have hm := (mem_rowFamily x L S hS u).mp hu
  obtain ⟨s, t, hs, ht, hne⟩ := hproj _ hm
  have h := rowsEquiv_independent_of_projections x L ((rowsEquiv x L).symm u)
    s t hs ht hne
  simpa only [Equiv.apply_symm_apply] using h

end Problem355.RowLatticeMatrices

end

end OAI
end

section -- MOD RANDOMALTERATION
namespace OAI

namespace Problem355.Alteration

theorem weighted_card_eq_sum {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
      ∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0 := by
  classical
  calc
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
        ∑ ω ∈ outcomes, ∑ a ∈ E, if a ∈ A ω then weight ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hfilter : E.filter (fun a => a ∈ A ω) = A ω := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun ha => ⟨hA ω hω ha, ha⟩⟩
      have hcard : ((A ω).card : ℝ) = ∑ a ∈ E, if a ∈ A ω then 1 else 0 := by
        rw [Finset.sum_boole, hfilter]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = _ := Finset.sum_comm

theorem weighted_card_le {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α) (bound : ℝ)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E)
    (hmarginal : ∀ a ∈ E,
      (∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤ bound) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) ≤ (E.card : ℝ) * bound := by
  classical
  rw [weighted_card_eq_sum outcomes E weight A hA]
  calc
    (∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤
        ∑ _a ∈ E, bound := Finset.sum_le_sum hmarginal
    _ = _ := by simp

theorem exists_nat_lt_of_weighted_sum_lt {Ω : Type*} (outcomes : Finset Ω)
    (weight : Ω → ℝ) (g : Ω → ℕ) (m : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hmean : (∑ ω ∈ outcomes, weight ω * g ω) < (m : ℝ)) :
    ∃ ω ∈ outcomes, g ω < m := by
  by_contra hnone
  push Not at hnone
  have hle : (m : ℝ) ≤ ∑ ω ∈ outcomes, weight ω * g ω := by
    calc
      (m : ℝ) = ∑ ω ∈ outcomes, weight ω * m := by
        rw [← Finset.sum_mul, hnorm, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnone ω hω) (hweight ω hω)
  exact (not_lt_of_ge hle) hmean

theorem exists_good_sample_of_marginal_bounds {Ω ι β : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → β) (bad : β → β → β → Prop) (n : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes, if e ∈ badTripleEdges S (f ω) bad then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      Set.InjOn (f ω) (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f ω i) (f ω j) (f ω k) := by
  classical
  have hpairMean := weighted_card_le outcomes (S.powersetCard 2) weight
    (fun ω => collisionEdges S (f ω)) p
    (fun ω _ => Finset.filter_subset _ _) hpair
  have htripleMean := weighted_card_le outcomes (S.powersetCard 3) weight
    (fun ω => badTripleEdges S (f ω) bad) q
    (fun ω _ => Finset.filter_subset _ _) htriple
  simp only [Finset.card_powersetCard] at hpairMean htripleMean
  let g : Ω → ℕ := fun ω =>
    (collisionEdges S (f ω)).card + (badTripleEdges S (f ω) bad).card
  have hmean : (∑ ω ∈ outcomes, weight ω * g ω) < ((S.card - n + 1 : ℕ) : ℝ) := by
    calc
      (∑ ω ∈ outcomes, weight ω * g ω) =
          (∑ ω ∈ outcomes, weight ω * (collisionEdges S (f ω)).card) +
          (∑ ω ∈ outcomes, weight ω * (badTripleEdges S (f ω) bad).card) := by
        simp only [g, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q :=
        (add_le_add hpairMean htripleMean)
      _ < _ := hsmall
  obtain ⟨ω, hω, hg⟩ := exists_nat_lt_of_weighted_sum_lt outcomes weight g
    (S.card - n + 1) hweight hnorm hmean
  have hbudget : n + (collisionEdges S (f ω)).card +
      (badTripleEdges S (f ω) bad).card ≤ S.card := by
    dsimp [g] at hg
    omega
  obtain ⟨T, hTS, hcard, hinj, hgood⟩ :=
    exists_sample_subset_avoiding S (f ω) bad n hbudget
  exact ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩

end Problem355.Alteration

end OAI
end

section -- MOD SHORTKERNELVECTORS
namespace OAI

namespace Problem355.ShortKernelVectors

theorem pair_independent_of_coordinates {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) (i j : ι)
    (hu : u i ≠ 0) (hv : v i = 0) (hvj : v j ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  apply linearIndependent_fin2.mpr
  change v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u
  constructor
  · intro h
    apply hvj
    simp only [h, PiLp.zero_apply]
  · intro a h
    have hi := congrArg (fun x : EuclideanSpace ℝ ι => x i) h
    simp only [PiLp.smul_apply, smul_eq_mul, hv, mul_zero] at hi
    exact hu hi.symm

theorem short_kernel_pair_zero (x : Fin 3 → ℤ) (hx : x 0 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![-x 1, x 0, 0]
  let v : Fin 3 → ℤ := ![-x 2, 0, x 0]
  have hxR : (x 0 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 1 2
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 2 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 1 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem short_kernel_pair_one (x : Fin 3 → ℤ) (hx : x 1 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![x 1, -x 0, 0]
  let v : Fin 3 → ℤ := ![0, -x 2, x 1]
  have hxR : (x 1 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 0 2
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 2 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 0 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem short_kernel_pair_two (x : Fin 3 → ℤ) (hx : x 2 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![x 2, 0, -x 0]
  let v : Fin 3 → ℤ := ![0, x 2, -x 1]
  have hxR : (x 2 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 0 1
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 1 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 0 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem exists_short_kernel_pair (x : Fin 3 → ℤ) (hx : x ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  by_cases h0 : x 0 ≠ 0
  · exact short_kernel_pair_zero x h0
  by_cases h1 : x 1 ≠ 0
  · exact short_kernel_pair_one x h1
  have h2 : x 2 ≠ 0 := by
    intro h2
    apply hx
    funext i
    fin_cases i <;> simp_all
  exact short_kernel_pair_two x h2

end Problem355.ShortKernelVectors

end OAI
end

section -- MOD SPECIALRANKTWO
namespace OAI

namespace Problem355.SpecialRankTwo

open scoped BigOperators

theorem sum_weights_le {α : Type*} (A : Finset α) (W : α → ℝ)
    (M C : ℝ) (hM : 0 ≤ M) (hW : ∀ a ∈ A, W a ≤ M)
    (hc : (A.card : ℝ) ≤ C) : ∑ a ∈ A, W a ≤ M * C := by
  calc
    ∑ a ∈ A, W a ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hW
    _ = M * (A.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ M * C := mul_le_mul_of_nonneg_left hc hM

theorem weighted_bound_of_covol_cube {T N R I h M J : ℝ}
    (_hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I) (hM : 0 ≤ M)
    (hJ : 0 < J) (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3)
    (hcount : T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3) :
    T ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 / (I ^ 2 * R ^ 3) := by
  have hden : 0 < I ^ 2 * R ^ 3 := by positivity
  have hinv : 1 / J ^ 3 ≤ h ^ 2 / (I ^ 2 * R ^ 3) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    simpa using hcov
  calc
    T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 := hcount
    _ = ((144 * Real.pi) ^ 3 * M * N ^ 6) * (1 / J ^ 3) := by ring
    _ ≤ ((144 * Real.pi) ^ 3 * M * N ^ 6) *
        (h ^ 2 / (I ^ 2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

section OnePlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_spanning_triples_le
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M) :
    ∑ a ∈ A, W a ≤ M * (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  have hc : (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 :=
    LatticePacking.plane_spanning_triples_card_le (E := E) hdim L A R hR hA hpair
  exact sum_weights_le A W M _ hM hW hc

theorem weighted_spanning_triples_le_shell
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N R I h M : ℝ) (hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I)
    (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M)
    (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume L ^ 3) :
    ∑ a ∈ A, W a ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 /
      (I ^ 2 * R ^ 3) := by
  exact weighted_bound_of_covol_cube hN hR hI hM
    (ZLattice.covolume_pos L MeasureTheory.volume) hcov
    (weighted_spanning_triples_le hdim L A W (4 * N) M
      (by positivity) hM hA hpair hW)

end OnePlane

theorem covolume_cube_lower {I R r g h J : ℝ}
    (hI : 0 < I) (hR : 0 ≤ R) (hr : R ≤ r) (hg : 0 < g)
    (hJ : J = I * r / g) (hg3 : g ^ 3 ≤ I * h ^ 2) :
    I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3 := by
  have hr0 : 0 ≤ r := hR.trans hr
  have hpow : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR hr 3
  have hmul : I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 3 * r ^ 3 * h ^ 2 := by
    calc
      I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 2 * r ^ 3 * g ^ 3 := by gcongr
      _ ≤ I ^ 2 * r ^ 3 * (I * h ^ 2) :=
        mul_le_mul_of_nonneg_left hg3 (by positivity)
      _ = _ := by ring
  rw [hJ, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < g ^ 3)).mpr
  nlinarith only [hmul]

theorem special_rank_two_shell
    (E : (Fin 3 → ℤ) → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (S : Finset (Fin 3 → ℤ))
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x ∈ S, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x ∈ S, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x ∈ S,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x ∈ S, ∑ a ∈ A x, W x a ≤ F := by
    intro x hx
    exact weighted_spanning_triples_le_shell (hdim x hx) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x hx) (hpair x hx) (hW x hx) (hcov x hx)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤ ∑ _x ∈ S, F :=
      Finset.sum_le_sum hfiber
    _ = (S.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem special_rank_two_shell_subtype
    (S : Finset (Fin 3 → ℤ)) (E : S → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x : S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x : S, ∑ a ∈ A x, W x a ≤ F := by
    intro x
    exact weighted_spanning_triples_le_shell (hdim x) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x) (hpair x) (hW x) (hcov x)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x : S, ∑ a ∈ A x, W x a ≤ ∑ _x : S, F :=
      Finset.sum_le_sum (fun x _ => hfiber x)
    _ = (S.card : ℝ) * F := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

end Problem355.SpecialRankTwo

end OAI
end

section -- MOD AUXILIARYAFFINEWEIGHTS
namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

open scoped Classical

theorem sum_uniform_indicator {Ω : Type*} (A : Finset Ω) (P : Ω → Prop) :
    (∑ a : A, (A.card : ℝ)⁻¹ * (if P a.1 then 1 else 0)) =
      ((A.filter P).card : ℝ) / A.card := by
  classical
  rw [Finset.sum_coe_sort A (fun a : Ω => (A.card : ℝ)⁻¹ * (if P a then 1 else 0)),
    ← Finset.mul_sum, Finset.sum_boole]
  ring

theorem affine_pair_normalization {Q s p : ℝ} (hQ : 2 ≤ Q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 2 / (Q * (Q - 1))) :
    (Q / s) ^ 3 * p ≤ 4 * (Q / s) := by
  have hQ0 : 0 < Q := by linarith
  have hD : 0 < Q * (Q - 1) := mul_pos hQ0 (by linarith)
  have hp' : p / 2 ≤ s ^ 2 / (Q * (Q - 1)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      p ≤ 2 * s ^ 2 / (Q * (Q - 1)) := hp
      _ = (s ^ 2 / (Q * (Q - 1))) * 2 := by ring
  have hd : Q ^ 2 ≤ 2 * (Q * (Q - 1)) := by nlinarith
  have h := pair_weight_le hQ0.le hs hD hp' hd
  nlinarith

theorem affine_singleton_normalization {Q s p : ℝ} (hQ : 0 < Q) (hs : 0 < s)
    (hp : p ≤ 2 * s / Q) :
    (Q / s) ^ 3 * p ≤ 2 * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s / Q) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * (Q / s) ^ 2 := by field_simp

section FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

theorem affine_pair_weight_le_four
    (p : AffineFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 2)) =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) := by
    change Nat.card {p : Fin (1 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_one] at hp
  apply affine_pair_normalization
    (by exact_mod_cast (show 2 ≤ Fintype.card K ^ 3 by omega))
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem affine_singleton_weight_le_two
    (x : Fin 3 → K) (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => e.symm x ∈ S)).card : ℝ) / A.card) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : AffineFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, affineIndependent_of_subsingleton K _⟩
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 1)) = Fintype.card K ^ 3 := by
    change Nat.card {p : Fin (0 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_pow, pow_one] at hp
  apply affine_singleton_normalization (by positivity) (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

def affineInclusionWeight
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : ℝ :=
  ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
    (((A.filter (fun e => ∀ i, e.symm (p i) ∈ S)).card : ℝ) / A.card)

theorem affineInclusionWeight_nonneg {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : 0 ≤ affineInclusionWeight S A p := by
  unfold affineInclusionWeight
  positivity

theorem affineInclusionWeight_eq_uniform_sum {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p =
      ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
        (∑ e : A, (A.card : ℝ)⁻¹ *
          (if ∀ i, p i ∈ S.image (fun x => e.1 x) then 1 else 0)) := by
  classical
  have he (e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) :
      (∀ i, p i ∈ S.image e) ↔ (∀ i, e.symm (p i) ∈ S) := by
    constructor
    · intro h i
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (h i)
      simpa only [← hxe, e.symm_apply_apply] using hx
    · intro h i
      exact Finset.mem_image.mpr ⟨e.symm (p i), h i, e.apply_symm_apply (p i)⟩
  have hf : A.filter (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, p i ∈ S.image (fun x => e x)) =
      A.filter (fun e => ∀ i, e.symm (p i) ∈ S) := by
    ext e
    simp only [Finset.mem_filter, he]
  simp_rw [he]
  unfold affineInclusionWeight
  congr 1
  convert (sum_uniform_indicator A
    (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, e.symm (p i) ∈ S)).symm using 4
  ext e
  simp

theorem affineInclusionWeight_le_eight
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (hp : AffineIndependent K p) :
    affineInclusionWeight S A p ≤ 8 := by
  exact affine_triple_weight_le_eight ⟨p, hp⟩ S hS A hA hsize

theorem affineInclusionWeight_le_four_of_ne
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (i j : Fin 3) (hp : p i ≠ p j) :
    affineInclusionWeight S A p ≤ 4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  let t : AffineFamily K (Fin 3 → K) (Fin 2) :=
    ⟨![p i, p j], affineIndependent_of_ne K hp⟩
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    refine ⟨hea, ?_⟩
    simpa only [Fin.forall_fin_two, t, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro (he i) (he j)
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_pair_weight_le_four t S hS A hA hsize

theorem affineInclusionWeight_le_two
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p ≤ 2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => e.symm (p 0) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hea, he 0⟩
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => e.symm (p 0) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => e.symm (p 0) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_singleton_weight_le_two (p 0) S hS A hA hsize

end Problem355.AuxiliaryWeights

end

end OAI
end

section -- MOD ORBITESTIMATE
namespace OAI

namespace Problem355.Section04Orbit

open Matrix

variable {R : Type*} [CommRing R]

def slOrbit (C : Matrix (Fin 3) (Fin 3) R) : Set (Matrix (Fin 3) (Fin 3) R) :=
  Set.range fun g : Matrix.SpecialLinearGroup (Fin 3) R => (g : Matrix _ _ _) * C

theorem slOrbit_eq_kernel_orbit (C : Matrix (Fin 3) (Fin 3) R) :
    slOrbit C = MulAction.orbit
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 3) R →* Rˣ).ker C := by
  ext M
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨Matrix.SpecialLinearGroup.toGL g, ?_⟩, rfl⟩
    exact Matrix.SpecialLinearGroup.coeToGL_det g
  · rintro ⟨g, rfl⟩
    have hd : (g.1 : Matrix (Fin 3) (Fin 3) R).det = 1 := by
      exact congrArg Units.val g.2
    exact ⟨⟨g.1.val, hd⟩, rfl⟩

theorem slOrbit_lower_bound_of_diagonal_form
    {p k b e : ℕ} (hp : p.Prime) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _))
    {c : ℝ}
    (hGL : c * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) : ℝ)) :
    c * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs := Problem355.card_unit_matrix_stabilizer_le_of_diagonalization
    (p ^ k) (p ^ b) (p ^ e) (pow_dvd_pow p hb) (pow_dvd_pow p he) C P Q hC
  have hi := DiagonalDetImage.card_stabilizer_det_image_ratio_of_diagonal_form
    hp he ((p ^ b : ℕ) : ZMod (p ^ k)) P Q C hC
  rw [slOrbit_eq_kernel_orbit]
  apply OrbitCardinality.kernel_orbit_bound Matrix.GeneralLinearGroup.det
      Matrix.GeneralLinearGroup.det_surjective C
      (by exact_mod_cast pow_pos hp.pos k)
      (by exact_mod_cast pow_pos hp.pos b)
      (by exact_mod_cast pow_pos hp.pos e) hGL
  · exact_mod_cast hs
  · exact_mod_cast hi

theorem slOrbit_lower_bound
    {p k b e : ℕ} (hp : p.Prime) (hk : 0 < k) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) :=
  slOrbit_lower_bound_of_diagonal_form hp hb he C P Q hC
    (PrimePowerGL.card_GL_three_prime_power_lower p k hp hk)

end Problem355.Section04Orbit

end OAI
end

section -- MOD INTEGRALKERNELMOMENT
namespace OAI

namespace Problem355.LatticeMoment

theorem cast_mulVec_eq_zero_of_dvd_rows {m d : ℕ}
    (C : Matrix (Fin m) (Fin d) ℤ) (x : Fin d → ℤ) (g q : ℕ)
    (hqg : q ∣ g) (hrows : ∀ i, (g : ℤ) ∣ (C.mulVec x) i) :
    (C.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  ext i
  have hqgz : (q : ℤ) ∣ (g : ℤ) := by exact_mod_cast hqg
  have hz : ((C.mulVec x) i : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hqgz.trans (hrows i))
  simpa [Matrix.mulVec, dotProduct] using hz

theorem cubic_divisor_moment_of_diagonal_reductions
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i)
    (hdiag : ∀ j ≤ e,
      ∃ P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ,
        C.map (Int.castRingHom (ZMod (B ^ j))) =
          (P : Matrix _ _ _) * Matrix.diagonal
            ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
              (Q : Matrix _ _ _)) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    obtain ⟨P, Q, hC⟩ := hdiag j hj
    have hc := DiagonalKernel.card_kernel_prime_power_density B j b e hj
      (C.map (Int.castRingHom (ZMod (B ^ j)))) P Q hC
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

theorem divisor_cube_le_index_mul_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    g ^ 3 ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
  have hgE : g ≤ B ^ e := Nat.le_of_dvd (pow_pos hB _) hg
  have hEH : B ^ e ≤ B ^ k := Nat.pow_le_pow_right hB hek
  have hD : 1 ≤ B ^ b := pow_pos hB _
  calc
    g ^ 3 ≤ (B ^ e) ^ 3 := Nat.pow_le_pow_left hgE 3
    _ = B ^ e * (B ^ e) ^ 2 := by ring
    _ ≤ B ^ e * (B ^ k) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEH 2)
    _ ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
      apply Nat.mul_le_mul_right
      simpa using Nat.mul_le_mul_right (B ^ e) hD

theorem divisor_cube_div_index_le_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    (g : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤ ((B : ℝ) ^ k) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  apply (div_le_iff₀ (by positivity)).mpr
  have h := divisor_cube_le_index_mul_modulus_sq B b e k g hB hek hg
  have h' : (g : ℝ) ^ 3 ≤
      ((B : ℝ) ^ b * (B : ℝ) ^ e) * ((B : ℝ) ^ k) ^ 2 := by exact_mod_cast h
  simpa only [mul_comm] using h'

theorem cubic_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    have hc := DiagonalKernel.card_kernel_reduction_density B k j b e
      (hj.trans hek) hj (C.map (Int.castRingHom (ZMod (B ^ k)))) P Q hC
    have hmap : (C.map (Int.castRingHom (ZMod (B ^ k)))).map
        (ZMod.castHom (pow_dvd_pow B (hj.trans hek)) (ZMod (B ^ j))) =
        C.map (Int.castRingHom (ZMod (B ^ j))) := by
      ext i l
      simp
    rw [hmap] at hc
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

end Problem355.LatticeMoment

end OAI
end

end Erdos507Port
