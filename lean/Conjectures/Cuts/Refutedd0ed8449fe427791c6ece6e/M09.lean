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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M09 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD FINITEFIELDLABELS
namespace OAI

noncomputable section

namespace Problem355.FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

abbrev Label := GaloisField p heilbronnD

def labelBasis : Module.Basis (Fin heilbronnD) (ZMod p) (Label p) :=
  (Module.finBasis (ZMod p) (Label p)).reindex
    (finCongr (GaloisField.finrank p (by norm_num [heilbronnD])))

theorem card_label : Nat.card (Label p) = p ^ heilbronnD :=
  GaloisField.card p heilbronnD (by norm_num [heilbronnD])

theorem finrank_label : Module.finrank (ZMod p) (Label p) = heilbronnD :=
  GaloisField.finrank p (by norm_num [heilbronnD])

def labelNormPolynomial :
    MvPolynomial (NormDeterminant.Variables (Fin heilbronnD)) (ZMod p) :=
  NormDeterminant.normDeterminantPolynomial (F := ZMod p) (labelBasis p)

def labelVector (x : Label p) : Fin 3 × Fin heilbronnD → ZMod p :=
  NormDeterminant.labelCoordinates (labelBasis p) x

theorem swap_labelNormPolynomial {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (NormDeterminant.groupRename (Equiv.swap a b))
      (labelNormPolynomial p) = -labelNormPolynomial p := by
  apply NormDeterminant.swap_normDeterminantPolynomial _ _ hab
  rw [finrank_label]
  norm_num [heilbronnD]

theorem eval_labelNormPolynomial_ne_zero {x y z : Label p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (fun v => labelVector p (![x, y, z] v.1) v.2)
      (labelNormPolynomial p) ≠ 0 :=
  NormDeterminant.eval_normDeterminantPolynomial_labels_ne_zero (labelBasis p)
    hxy hxz hyz

end Problem355.FiniteFieldLabels

end

end OAI
end

section -- MOD NORMHOMOGENEITY
namespace OAI

noncomputable section
namespace Problem355.NormHomogeneity
open scoped BigOperators
open MvPolynomial

lemma isWeightedHomogeneous_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : P.IsWeightedHomogeneous w d) : (P.map f).IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  simp [MvPolynomial.coeff_map, hz]

lemma isWeightedHomogeneous_of_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) (hf : Function.Injective f)
    {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : (P.map f).IsWeightedHomogeneous w d) : P.IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  apply hf
  simpa only [MvPolynomial.coeff_map, map_zero] using hz

open NormDeterminant
variable {ι K : Type*} [Fintype ι] [Field K]

def groupWeight (g : Fin 3) (v : Variables ι) : ℕ := if v.1 = g then 1 else 0

lemma groupWeight_eq_sum (g : Fin 3) (m : Variables ι →₀ ℕ) :
    Finsupp.weight (groupWeight g) m = ∑ i : Fin 3, ∑ ν : ι, m (g, i, ν) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [groupWeight, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · simp
  · intro j hj hjg
    simp [hjg]
  · simp

lemma coordinateForm_isWeightedHomogeneous (β : ι → K) (g j i : Fin 3) :
    (coordinateForm β j i).IsWeightedHomogeneous (groupWeight g)
      (if j = g then 1 else 0) := by
  classical
  apply IsWeightedHomogeneous.sum
  intro ν hν
  simpa only [groupWeight] using
    (isWeightedHomogeneous_X (R := K) (groupWeight g) (j, i, ν)).C_mul (β ν)

theorem determinantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (determinantPolynomial β).IsWeightedHomogeneous (groupWeight g) 1 := by
  classical
  rw [determinantPolynomial, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ hσ
  have hp : (∏ j : Fin 3, coordinateForm β j (σ j)).IsWeightedHomogeneous
      (groupWeight g) 1 := by
    simpa using IsWeightedHomogeneous.prod Finset.univ
      (fun j : Fin 3 => coordinateForm β j (σ j))
      (fun j : Fin 3 => if j = g then 1 else 0)
      (fun j _ => coordinateForm_isWeightedHomogeneous β g j (σ j))
  simpa using hp.C_mul ((Equiv.Perm.sign σ : ℤ) : K)

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

theorem galoisProduct_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.galoisProduct (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  classical
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  unfold NormPolynomial.galoisProduct
  simpa only [Finset.sum_const, Finset.card_univ, hcard] using
    IsWeightedHomogeneous.prod Finset.univ
      (fun σ : K ≃ₐ[F] K => MvPolynomial.map σ.toRingHom P)
      (fun _ => d) (fun σ _ => isWeightedHomogeneous_map σ.toRingHom hP)

theorem normPolynomial_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.normPolynomial (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  apply isWeightedHomogeneous_of_map (algebraMap F K) (algebraMap F K).injective
  rw [NormPolynomial.map_normPolynomial]
  exact galoisProduct_isWeightedHomogeneous hP

theorem normDeterminantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (normDeterminantPolynomial (F := F) β).IsWeightedHomogeneous
      (groupWeight g) (Module.finrank F K) := by
  simpa [normDeterminantPolynomial] using
    normPolynomial_isWeightedHomogeneous (F := F)
      (determinantPolynomial_isWeightedHomogeneous β g)

theorem normDeterminantPolynomial_support_degree (β : ι → K)
    (m : Variables ι →₀ ℕ)
    (hm : (normDeterminantPolynomial (F := F) β).coeff m ≠ 0) (g : Fin 3) :
    (∑ i : Fin 3, ∑ ν : ι, m (g, i, ν)) = Module.finrank F K := by
  rw [← groupWeight_eq_sum]
  exact normDeterminantPolynomial_isWeightedHomogeneous β g hm

end Problem355.NormHomogeneity

end

end OAI
end

section -- MOD PLANEFIBERASSEMBLY
namespace OAI

namespace Problem355.PlaneFiberAssembly

open scoped Matrix
open LatticeBox

abbrev Vec := Fin 3 → ℤ
abbrev Triple := Vec × Vec × Vec

theorem triple_count_of_plane_counts
    (S : Finset Triple) (y : Vec) (t : ℤ) (R₁ R₂ R₃ B₁ B₂ B₃ : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, ‖realVector x.1‖ ≤ R₁ ∧
      ‖realVector x.2.1‖ ≤ R₂ ∧ ‖realVector x.2.2‖ ≤ R₃)
    (hcount₁ : ∀ T : Finset Vec, ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R₁) →
      (T.card : ℝ) ≤ B₁)
    (hcount₂ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₂) → (T.card : ℝ) ≤ B₂)
    (hcount₃ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₃) → (T.card : ℝ) ≤ B₃) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  classical
  let Y := S.image (fun x => x.2.1)
  let Z := S.image (fun x => x.2.2)
  have hY : (Y.card : ℝ) ≤ B₂ := by
    apply hcount₂
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(hplane x hx).1, (hnorm x hx).2.1⟩
  have hZ : (Z.card : ℝ) ≤ B₃ := by
    apply hcount₃
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hplane x hx).2, (hnorm x hx).2.2⟩
  apply NormalFiberCount.card_triples_le_mul S Y Z B₁ B₂ B₃ hB₁ hB₂ hY hZ
  · intro x hx
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  · intro v hv w hw
    let F := S.filter (fun x => x.2 = (v, w))
    change (F.card : ℝ) ≤ B₁
    rcases F.eq_empty_or_nonempty with hF | hF
    · simpa [hF] using hB₁
    · obtain ⟨x₀, hx₀⟩ := hF
      have hx₀S := (Finset.mem_filter.mp hx₀).1
      have htail₀ := (Finset.mem_filter.mp hx₀).2
      obtain ⟨a, ha, haxy⟩ := hcross x₀ hx₀S
      have haxy' : v ⨯₃ w = a • y := by
        simpa only [htail₀] using haxy
      let U := F.image Prod.fst
      have hcard : U.card = F.card := by
        apply Finset.card_image_of_injOn
        intro x hx x' hx' hfirst
        apply Prod.ext hfirst
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
      have hU : (U.card : ℝ) ≤ B₁ := by
        apply DeterminantFibers.card_determinant_fiber_le U v w y a t ha haxy'
          R₁ B₁ hB₁ _ _ hcount₁
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hd := hdet x (Finset.mem_filter.mp hx).1
          simpa only [(Finset.mem_filter.mp hx).2] using hd
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          exact (hnorm x (Finset.mem_filter.mp hx).1).1
      simpa only [hcard] using hU

end Problem355.PlaneFiberAssembly

end OAI
end

section -- MOD EQUALCOORDINATEPACKING
namespace OAI

noncomputable section

namespace Problem355.EqualCoordinatePacking

open IntegralPlaneLattice

abbrev Vector := Fin 3 → ℤ

def embedding (x : Vector) (L : Submodule ℤ Vector) :
    integerPlaneIn x L →ₗ[ℤ] plane x :=
  (latticeIn x L).subtype.comp (kernelEquivIn x L).toLinearMap

theorem embedding_injective (x : Vector) (L : Submodule ℤ Vector) :
    Function.Injective (embedding x L) :=
  (Submodule.subtype_injective _).comp (kernelEquivIn x L).injective

@[simp] theorem embedding_coe (x : Vector) (L : Submodule ℤ Vector)
    (v : integerPlaneIn x L) :
    ((embedding x L v : plane x) : Ambient) = castVec v := rfl

def equalLattice (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) : Submodule ℤ (plane x) :=
  ((PlaneFunctional.equalCoordinateSubgroup q (integerPlaneIn x L).toAddSubgroup i j).map
    (embedding x L).toAddMonoidHom).toIntSubmodule

theorem equalLattice_le (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) :
    equalLattice q x L i j ≤ latticeIn x L := by
  rintro v ⟨w, hw, rfl⟩
  exact (kernelEquivIn x L w).property

theorem equalLattice_relIndex (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j) :
    (equalLattice q x L i j).toAddSubgroup.relIndex (latticeIn x L).toAddSubgroup = q := by
  have htop : (⊤ : AddSubgroup (integerPlaneIn x L)).map
      (embedding x L).toAddMonoidHom = (latticeIn x L).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (kernelEquivIn x L w).property
    · intro hv
      refine ⟨(kernelEquivIn x L).symm ⟨v, hv⟩, trivial, ?_⟩
      exact congrArg (fun w : latticeIn x L => (w : plane x))
        ((kernelEquivIn x L).apply_symm_apply ⟨v, hv⟩)
  change ((PlaneFunctional.equalCoordinateSubgroup q
    (integerPlaneIn x L).toAddSubgroup i j).map (embedding x L).toAddMonoidHom).relIndex
      (latticeIn x L).toAddSubgroup = q
  rw [← htop, AddSubgroup.relIndex_map_map_of_injective _ _ (embedding_injective x L),
    AddSubgroup.relIndex_top_right]
  exact IntegralPlaneReduction.equalCoordinate_index q L x z hz E hE hL i j hij hspan

def row (q : ℕ) [Fact q.Prime] (x : Vector) (L : Submodule ℤ Vector)
    (i j : Fin 3) (v : integerPlaneIn x L)
    (hv : ((v : Vector) i : ZMod q) = ((v : Vector) j : ZMod q)) :
    equalLattice q x L i j :=
  ⟨embedding x L v, ⟨v,
    (PlaneFunctional.mem_equalCoordinateSubgroup q
      (integerPlaneIn x L).toAddSubgroup i j v).mpr hv, rfl⟩⟩

theorem matrices_card_le (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : Finset (Fin 3 → Vector)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a ∈ A, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ a ∈ A, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ a ∈ A, ∀ k, ‖castVec (a k)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((q : ℝ) * ZLattice.covolume (latticeIn x L))) ^ 3 := by
  classical
  have hEne : E ≠ 0 := by
    intro he
    have hu := hE.ne_zero
    simp [he] at hu
  let : IsZLattice ℝ (latticeIn x L) := latticeIn_isZLattice x z hz L E hEne hL
  let T : {a // a ∈ A} → Fin 3 → equalLattice q x L i j := fun a k =>
    row q x L i j ⟨a.val k, hrow a.val a.property k⟩ (hcoord a.val a.property k)
  have hTinj : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    funext k t
    have he := congrArg
      (fun v : equalLattice q x L i j => ((v : plane x) : Ambient) t)
      (congrFun hab k)
    change (a.val k t : ℝ) = (b.val k t : ℝ) at he
    exact_mod_cast he
  have hcard : (A.attach.image T).card = A.card := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_attach]
  have hbound := FiniteIndexPlane.spanning_triples_card_le
    (plane_finrank x z hz) (equalLattice q x L i j) (latticeIn x L)
    (equalLattice_le q x L i j) q (Fact.out : q.Prime).pos
    (equalLattice_relIndex q x z hz L E hE hL i j hij hspan)
    (A.attach.image T) R hR
    (by
      intro b hb k
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hnorm a.val a.property k)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, l, hkl⟩ := hpair a.val a.property
      refine ⟨k, l, LinearIndependent.of_comp (plane x).subtype ?_⟩
      convert hkl using 1
      ext t
      fin_cases t <;> rfl)
  rwa [hcard] at hbound

end Problem355.EqualCoordinatePacking

end

end OAI
end

section -- MOD ENCODEDDETERMINANT
namespace OAI

noncomputable section
namespace Problem355.EncodedDeterminant

open Polynomial DigitCoefficients DesignatedCoefficient DigitEncoding

theorem encoded_polynomial_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    {x : ℤ}
    (hx : x ≡ (determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |x| := by
  apply polynomial_obstruction (determinantPolynomial (T ^ 2 + 1) d)
    B hB (T ^ 2) _ _ hx
  · intro n hn
    exact coefficient_bound_normalized hbase
      (abs_coeff_determinantPolynomial_le (T ^ 2 + 1) d L hL hd n)
  · exact digit_det_designated_coefficient_ne_zero φ T d f hdesignated hzero hne

theorem encoded_integer_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hAC : ∀ i j, A i j ≡ ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * B ^ v
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  exact determinant_modEq hAC

theorem encoded_mixed_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T (B : ℤ) L (by exact_mod_cast hB)
    hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  have hm := determinant_modEq_of_specialLinear (B ^ (T ^ 2 + 1)) G A
    (Matrix.of fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v) hAC
  simpa only [Nat.cast_pow] using hm

end Problem355.EncodedDeterminant

end

end OAI
end

section -- MOD INTEGERSAMPLINGPAIRS
namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem355.IntegerSamplingPairs

open LiftCollisions

def collisionMass {X : Type*} [Fintype X] (col : X → Column)
    (p q : X → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if project (col x) = project (col y) then p x * q y else 0

theorem collisionMass_le {X : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (p q : X → ℝ)
    (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ x, q x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col p q ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  let U := Finset.univ.image col
  let S : Finset (X × X) := Finset.univ.filter
    (fun z => project (col z.1) = project (col z.2))
  let T := (U ×ˢ U).filter (fun z => project z.1 = project z.2)
  let f : X × X → Column × Column := fun z => (col z.1, col z.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, rfl⟩⟩,
      (Finset.mem_filter.mp hz).2⟩
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    exact Prod.ext (hcol (congrArg Prod.fst hab)) (hcol (congrArg Prod.snd hab))
  have hU : ∀ u ∈ U, InBox N u := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbox x
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (S.card : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hf hi).trans
      (card_equal_projection_pairs_le N hNpos U U hU hU)
  have hsum : collisionMass col p q = ∑ z ∈ S, p z.1 * q z.2 := by
    simp only [collisionMass, S, Finset.sum_filter, Fintype.sum_prod_type]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hsum]
  calc
    (∑ z ∈ S, p z.1 * q z.2) ≤
        ∑ _z ∈ S, (1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (hp z.1) (hq z.2) (hq0 z.2) (by positivity)
    _ = (S.card : ℝ) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) := by simp
    _ ≤ (8 * (N : ℝ) ^ 3) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

theorem conditionalColumnMass_le {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B)
    (s L : ℕ) (hs : 0 < s) (x : X) :
    LiftingProbability.conditionalColumnMass f g a V s L x ≤ 1 / (L : ℝ) ^ 3 := by
  classical
  unfold LiftingProbability.conditionalColumnMass
  split_ifs
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    by_cases hL : L = 0
    · simp [hL]
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 3]
  · positivity

theorem mixture_mass_le {I X : Type*} [Fintype I]
    (w : I → ℝ) (p : I → X → ℝ) (C : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hp : ∀ i x, p i x ≤ C) (x : X) :
    (∑ i, w i * p i x) ≤ C := by
  calc
    (∑ i, w i * p i x) ≤ ∑ i, w i * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i x) (hw0 i))
    _ = C := by rw [← Finset.sum_mul, hw, one_mul]

theorem conditional_collisionMass_le {X A B : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (f : X → A) (g : X → B)
    (a₁ a₂ : A) (V₁ V₂ : Finset B) (s₁ s₂ : ℕ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    collisionMass col
      (LiftingProbability.conditionalColumnMass f g a₁ V₁ s₁ L)
      (LiftingProbability.conditionalColumnMass f g a₂ V₂ s₂ L) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · exact LiftingProbability.conditionalColumnMass_nonneg f g a₂ V₂ s₂ L
  · exact conditionalColumnMass_le f g a₁ V₁ s₁ L hs₁
  · exact conditionalColumnMass_le f g a₂ V₂ s₂ L hs₂

theorem mixture_collisionMass_le {X I J : Type*}
    [Fintype X] [Fintype I] [Fintype J]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x))
    (w : I → ℝ) (v : J → ℝ) (p : I → X → ℝ) (q : J → X → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hv0 : ∀ j, 0 ≤ v j)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hq0 : ∀ j x, 0 ≤ q j x)
    (hp : ∀ i x, p i x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ j x, q j x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col (fun x => ∑ i, w i * p i x)
      (fun x => ∑ j, v j * q j x) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · intro x
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv0 j) (hq0 j x))
  · exact mixture_mass_le w p _ hw0 hw hp
  · exact mixture_mass_le v q _ hv0 hv hq

theorem collisionMass_eq_finTwo {X : Type*} [Fintype X]
    (col : X → Column) (p : X → ℝ) :
    collisionMass col p p =
      ∑ x : Fin 2 → X, (∏ i, p (x i)) *
        (if project (col (x 0)) = project (col (x 1)) then 1 else 0) := by
  classical
  symm
  calc
    _ = ∑ z : X × X,
        if project (col z.1) = project (col z.2) then p z.1 * p z.2 else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro x
      simp only [Fin.prod_univ_two]
      change (p (x 0) * p (x 1)) * (if _ then 1 else 0) = _
      split_ifs <;> simp_all
    _ = collisionMass col p p := by
      simp only [collisionMass, Fintype.sum_prod_type]

def boxColumn {N : ℕ} (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    Column := fun i => (x i).val

theorem boxColumn_injective (N : ℕ) :
    Function.Injective (@boxColumn N) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

theorem boxColumn_inBox {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    InBox N (boxColumn x) := by
  have hx := (x 0).property
  have hy := (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := (x 2).property
  simp [IntegerSampling.samplingShift] at hx hy
  change 0 ≤ (x 0).val ∧ (x 0).val < N ∧ 0 ≤ (x 1).val ∧ (x 1).val < N ∧
    (N : ℤ) ≤ (x 2).val ∧ (x 2).val < 2 * N
  omega

@[simp] theorem project_boxColumn {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    project (boxColumn x) = IntegerSampling.project x := rfl

theorem columnLaw_collision_le (h q L s₁ s₂ : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (a₁ a₂ : Fin 3 → ZMod h) (V₁ V₂ : Finset (Fin 3 → ZMod q)) :
    (∑ x : IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))), ∑ y,
      if IntegerSampling.project x = IntegerSampling.project y then
        IntegerSampling.columnLaw h q L _ a₁ V₁ s₁ x *
          IntegerSampling.columnLaw h q L _ a₂ V₂ s₂ y else 0) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  have H := conditional_collisionMass_le boxColumn (boxColumn_injective _)
    (L * (h * q)) (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
    boxColumn_inBox (IntegerSampling.residue h) (IntegerSampling.residue q)
    a₁ a₂ V₁ V₂ s₁ s₂ hs₁ hs₂
  simp only [collisionMass, project_boxColumn, IntegerSampling.columnLaw] at H ⊢
  convert H using 1
  congr 1

theorem box_finTwo_collision_le (N Q L : ℕ)
    (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (p : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3) :
    (∑ x : Fin 2 → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N),
      (∏ i, p (x i)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  have H := collisionMass_le boxColumn (boxColumn_injective N)
    N Q L hQ hL hN boxColumn_inBox p p hp0 hp hp
  rw [collisionMass_eq_finTwo] at H
  simp only [project_boxColumn] at H
  convert H using 1
  congr 1

theorem mixture_columnLaw_finTwo_collision_le {I : Type*} [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (a : I → Fin 3 → ZMod h) (V : I → Finset (Fin 3 → ZMod q))
    (s : I → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ x : Fin 2 → IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))),
      (∏ j, ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) (x j)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  let p := fun x : IntegerSampling.Box (L * (h * q)) 3
      (IntegerSampling.samplingShift (L * (h * q))) =>
    ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) x
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a i) (V i) (s i) x))
  have hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3 := by
    apply mixture_mass_le w _ _ hw0 hw
    intro i x
    exact conditionalColumnMass_le _ _ (a i) (V i) (s i) L (hs i) x
  have H := box_finTwo_collision_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) p hp0 hp
  convert H using 1

end Problem355.IntegerSamplingPairs

end

end OAI
end

section -- MOD DIGITCOLUMNLAW
namespace OAI

namespace Problem355.DigitColumnLaw

noncomputable section
open scoped BigOperators

abbrev Column (X : Type*) (k : ℕ) := Fin 3 → Fin k → X
abbrev Latent (Λ X : Type*) (k : ℕ) := Λ × Column X k
abbrev Array (X : Type*) (k : ℕ) := Fin 3 → Fin 3 → Fin k → X

def uniformWeight (α : Type*) [Fintype α] (_ : α) : ℝ := 1 / Fintype.card α

lemma uniformWeight_nonneg (α : Type*) [Fintype α] (a : α) :
    0 ≤ uniformWeight α a := by unfold uniformWeight; positivity

lemma sum_uniformWeight (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, uniformWeight α a = 1 := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hcard.ne'

lemma productWeight_uniform {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : ι → α) :
    ConditionalSamples.productWeight (uniformWeight α) s = uniformWeight (ι → α) s := by
  simp [ConditionalSamples.productWeight, uniformWeight]

def tripleEquiv {Λ X : Type*} {k : ℕ} :
    (Fin 3 → Latent Λ X k) ≃ ((Fin 3 → Λ) × Array X k) where
  toFun s := (fun c => (s c).1, fun a c v => (s c).2 a v)
  invFun t := fun c => (t.1 c, fun a v => t.2 a c v)
  left_inv s := by funext c; rfl
  right_inv t := by cases t; rfl

theorem expectation_triple {Λ X : Type*} [Fintype Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) =
      ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels *
        ∑ f : Array X k, uniformWeight (Array X k) f * F labels f := by
  simp_rw [productWeight_uniform]
  have hcard := Fintype.card_congr (tripleEquiv (Λ := Λ) (X := X) (k := k))
  have hsum := (tripleEquiv (Λ := Λ) (X := X) (k := k)).sum_comp
    (fun t => (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) * F t.1 t.2)
  change (∑ s : Fin 3 → Latent Λ X k,
    (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) *
      F (tripleEquiv s).1 (tripleEquiv s).2) = _
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro labels _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [hcard]
  simp only [uniformWeight, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv_rev]
  ring

theorem expectation_triple_le {Λ X : Type*} [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ)
    (hF : ∀ labels, (∑ f : Array X k, uniformWeight (Array X k) f * F labels f) ≤ M) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤ M := by
  rw [expectation_triple]
  calc
    _ ≤ ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels * M := by
      apply Finset.sum_le_sum
      intro labels _
      exact mul_le_mul_of_nonneg_left (hF labels) (uniformWeight_nonneg _ labels)
    _ = M := by rw [← Finset.sum_mul, sum_uniformWeight, one_mul]

def residueColumn {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B)
    (x : Latent Λ X k) : Fin 3 → ZMod (B ^ k) :=
  fun a => ((∑ v : Fin k, (digit x.1 a v (x.2 a v)).val * B ^ v.val : ℕ) : ZMod (B ^ k))

theorem residueColumn_matrix {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B) (s : Fin 3 → Latent Λ X k) :
    (fun a c => residueColumn digit (s c) a) =
      ConditionalMatrix.arrayMatrix
        (fun a c v x => digit ((tripleEquiv s).1 c) a v x) (tripleEquiv s).2 k := rfl

end
end Problem355.DigitColumnLaw

end OAI
end

section -- MOD CONDITIONALSMITH
namespace OAI

namespace Problem355.ConditionalMatrix

open scoped BigOperators

theorem arrayMatrix_map {X : Type*} {B k j : ℕ} (hjk : j ≤ k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    (arrayMatrix digit f k).map (ZMod.castHom (Nat.pow_dvd_pow B hjk) (ZMod (B ^ j))) =
      arrayMatrix digit f j := by
  ext a c
  simp only [Matrix.map_apply, arrayMatrix, map_natCast]

theorem array_moment_le_two_of_diagonal {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b e : (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hbe : ∀ f, b f ≤ e f) (hek : ∀ f, e f ≤ k)
    (P Q : (Fin 3 → Fin 3 → Fin k → X) →
      Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hdiag : ∀ f, arrayMatrix digit f k =
      (P f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
        Matrix.diagonal ![1, ((B ^ b f : ℕ) : ZMod (B ^ k)),
          ((B ^ e f : ℕ) : ZMod (B ^ k))] *
      (Q f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  apply array_moment_le_two hB hk digit hinj hpos b
    (fun f => (hbe f).trans (hek f)) _ hsmall
  intro j hjpos hj f hbf
  have h := (UnitPivot.minorsVanish_reduce_prime_power_iff hB (hbe f) hj
    (P f) (Q f) (arrayMatrix digit f k) (hdiag f)).mpr hbf
  simpa only [arrayMatrix_map hj] using h

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (val : Λ → Λ → Λ → (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hval : ∀ a b c f, val a b c f ≤ k)
    (hminor : ∀ a b c j, 1 ≤ j → j ≤ k → ∀ f, j ≤ val a b c f →
      UnitPivot.MinorsVanish (arrayMatrix (digit a b c) f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ val a b c f else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  have h := Sampling.conditional_collision_moment_le
    (α := Λ) (Ω := Fin 3 → Fin 3 → Fin k → X)
    (fun _ _ _ _ => 1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ))
    (fun a b c f => (B : ℝ) ^ val a b c f) 2 (by norm_num)
    (fun a b c => array_moment_le_two hB hk (digit a b c) (hinj a b c)
      (hpos a b c) (val a b c) (hval a b c) (hminor a b c) hsmall)
  norm_num only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h

end Problem355.ConditionalMatrix

end OAI
end

section -- MOD GEOMETRICALTERATION
namespace OAI

namespace Problem355.Alteration

def smallTriangle (a : ℝ) (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r < a

theorem image_configuration {ι : Type*} (T : Finset ι) (f : ι → Point) (a : ℝ)
    (hinj : Set.InjOn f (T : Set ι))
    (hsquare : ∀ i ∈ T, pointInUnitSquare (f i))
    (hgood : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
      i ≠ j → i ≠ k → j ≠ k → ¬ smallTriangle a (f i) (f j) (f k)) :
    ∃ P : Finset Point, P.card = T.card ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  classical
  refine ⟨T.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hsquare i hi
  · intro p hp q hq r hr hpq hpr hqr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hij : i ≠ j := fun h => hpq (congrArg f h)
    have hik : i ≠ k := fun h => hpr (congrArg f h)
    have hjk : j ≠ k := fun h => hqr (congrArg f h)
    apply le_of_not_gt
    intro harea
    exact hgood i hi j hj k hk hij hik hjk ⟨hpq, hpr, hqr, harea⟩

theorem exists_point_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ) (a : ℝ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω) (smallTriangle a) then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  obtain ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩ :=
    exists_good_sample_of_marginal_bounds outcomes weight S f (smallTriangle a) n
      hweight hnorm hn p q hpair htriple hsmall
  obtain ⟨P, hPcard, hPsquare, hParea⟩ := image_configuration T (f ω) a hinj
    (fun i hi => hsquare ω hω i (hTS hi)) hgood
  exact ⟨P, hPcard.trans hcard, hPsquare, hParea⟩

end Problem355.Alteration

end OAI
end

section -- MOD PARAMETERCONCLUSION
namespace OAI

noncomputable section

namespace Problem355.Parameters

namespace PrimeParameterData

variable {k r : ℕ}

def sampleCard (P : PrimeParameterData k r) : ℕ :=
  ⌊(r : ℝ) * Real.sqrt ((P.N : ℝ) ^ 3 / (P.tau : ℝ))⌋₊

lemma sampleCard_le_power (P : PrimeParameterData k r) :
    (P.sampleCard : ℝ) ≤ Real.rpow (r : ℝ) (100000 * (k : ℝ)) := by
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast P.r_pos
  obtain ⟨hN, ht, _, _, hbox⟩ := P.real_bounds
  apply sample_size_le_real_power hr hN ht (by have := P.two_le_k; omega) hbox
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _))

end PrimeParameterData

theorem heilbronn_power_lower_bound_of_parameter_configurations
    {r : ℕ → ℕ} (D : (j : ℕ) → PrimeParameterData heilbronnK (r j))
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = (D j).sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P ((D j).tau / (16 * ((D j).N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have hrR : Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  apply heilbronn_power_lower_bound_of_floor_configurations
    (fun j => (r j : ℝ)) (fun j => ((D j).N : ℝ))
    (fun j => ((D j).tau : ℝ)) hrR
  · exact Filter.Eventually.of_forall fun j =>
      ⟨Nat.cast_pos.mpr (D j).N_pos, Nat.cast_pos.mpr (D j).tau_pos,
        (D j).real_bounds.2.2.1⟩
  · exact Filter.Eventually.of_forall fun j => (D j).sampleCard_le_power
  · exact hconfig

theorem heilbronn_power_lower_bound_of_large_prime_configurations
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ P : Finset Point,
        P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hconstruction⟩ := hconstruction
  obtain ⟨r, D, hr, hprime⟩ := exists_heilbronn_parameter_sequence
  apply heilbronn_power_lower_bound_of_parameter_configurations D hr
  filter_upwards [hr.eventually_ge_atTop r0] with j hj
  exact hconstruction (r j) hj (hprime j).1 (hprime j).2.1 (D j)

end Problem355.Parameters

end

end OAI
end

section -- MOD FIXEDDETLATTICE
namespace OAI

noncomputable section

namespace Problem355.FixedDetLattice

open Module Submodule MeasureTheory
open scoped BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

def basisMatrix (b : Basis (Fin 3) ℝ E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => b i j

lemma orthonormal_det_eq (b : Basis (Fin 3) ℝ E) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b = (basisMatrix b).det := by
  rw [Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix b =
      (basisMatrix b).transpose := by
    ext i j
    rfl
  rw [hmat, Matrix.det_transpose]

lemma covolume_span_basis_eq_det (b : Basis (Fin 3) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |(basisMatrix b).det| := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    LatticeLowerProduct.volumeReal_fundamentalDomain_orthonormal,
    mul_one, orthonormal_det_eq]

lemma basisMatrix_det_ne_zero (b : Basis (Fin 3) ℝ E) : (basisMatrix b).det ≠ 0 := by
  apply abs_pos.mp
  rw [← covolume_span_basis_eq_det]
  exact ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) volume

lemma basisMatrix_coord_bound (b : Basis (Fin 3) ℝ E) (i j : Fin 3) :
    |basisMatrix b i j| ≤ ‖b i‖ := by
  simpa only [basisMatrix, Real.norm_eq_abs] using PiLp.norm_apply_le (b i) j

lemma relIndex_clears_rows (L : Submodule ℤ E) (b : Basis (Fin 3) ℝ E)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L) :
    ∀ i, (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup • A i ∈
      Submodule.span ℤ (Set.range (basisMatrix b)) := by
  intro i
  have h := (Submodule.span ℤ (Set.range b)).toAddSubgroup.nsmul_relIndex_mem
    (K := L.toAddSubgroup) (g := (WithLp.toLp 2 (A i) : E)) (hA i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨c, ?_⟩
  ext j
  have hh := congrArg (fun x : E => x j) hc
  simpa [basisMatrix] using hh

theorem fixed_det_count_of_successive_basis
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (b : Basis (Fin 3) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b)
    (X : ℝ) (hX : 1 ≤ X) (hlast : ‖b 2‖ ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  let L₀ := Submodule.span ℤ (Set.range b)
  let m := L₀.toAddSubgroup.relIndex L.toAddSubgroup
  have hsub : L₀ ≤ L := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hb.mem_lattice i
  have hratio : ZLattice.covolume L₀ / ZLattice.covolume L = (m : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex' L₀ L hsub
  have hm : 0 < m := by
    have hmR : (0 : ℝ) < m := by
      rw [← hratio]
      exact div_pos (ZLattice.covolume_pos L₀) (ZLattice.covolume_pos L)
    exact_mod_cast hmR
  have hm6 : m ≤ 6 := (SuccessiveEstimates.relIndex_le_five L b
    hb.mem_lattice hb.minimal).trans (by norm_num)
  have hest := SuccessiveEstimates.successive_basis_estimates
    (by norm_num : 0 < 3) L b hb.mem_lattice hb.minimal
  have hsqrt : Real.sqrt (3 : ℝ) ^ 3 ≤ 6 := by
    have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
    have heq : Real.sqrt (3 : ℝ) ^ 3 = 3 * Real.sqrt (3 : ℝ) := by
      rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [heq]
    linarith
  have hprod : (∏ i, ‖b i‖) ≤ 6 * |(basisMatrix b).det| := by
    calc
      (∏ i, ‖b i‖) ≤ Real.sqrt (3 : ℝ) ^ 3 * ZLattice.covolume L := hest.2.1
      _ ≤ 6 * ZLattice.covolume L :=
        mul_le_mul_of_nonneg_right hsqrt (ZLattice.covolume_pos L).le
      _ ≤ 6 * ZLattice.covolume L₀ :=
        mul_le_mul_of_nonneg_left (LatticeLowerProduct.covolume_mono_reverse L₀ L hsub)
          (by norm_num)
      _ = 6 * |(basisMatrix b).det| := by rw [covolume_span_basis_eq_det]
  apply FixedDetReduction.fixed_det_count_of_short_basis a ha hanis (basisMatrix b) m hm hm6
    (fun i => ‖b i‖) X (ZLattice.covolume L volume) (basisMatrix_det_ne_zero b)
    (basisMatrix_coord_bound b) _ _ hb.monotone_norm hX (ZLattice.covolume_pos L volume)
    hest.1 hprod S _ _ t ht hdet
  · intro i
    exact hunit (b i) (hb.mem_lattice i) (b.ne_zero i)
  · intro i
    exact (hb.monotone_norm (Fin.le_last i)).trans hlast
  · intro A hA
    exact relIndex_clears_rows L b A (hrows A hA)
  · intro A hA i j
    have hcoord : |A i j| ≤ ‖(WithLp.toLp 2 (A i) : E)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (A i) : E) j
    exact hcoord.trans (hnorm A hA i)

lemma last_norm_le_of_matrix (L : Submodule ℤ E)
    (b : Basis (Fin 3) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (hrows : ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (X : ℝ) (hnorm : ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X) :
    ‖b 2‖ ≤ X := by
  classical
  let v : Fin 3 → E := fun i => WithLp.toLp 2 (A i)
  have hv : LinearIndependent ℝ v := by
    convert! (Matrix.linearIndependent_rows_of_det_ne_zero hA).map'
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.injective) using 1
  let c : Basis (Fin 3) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [E])
  let W := Submodule.span ℝ (SuccessiveVectors.earlier b 2)
  have hbW : b 2 ∉ W :=
    hb.independent.notMem_span_image (by simp)
  have hex : ∃ i, v i ∉ W := by
    by_contra h
    have hall : ∀ i, v i ∈ W := by simpa using h
    have hle : Submodule.span ℝ (Set.range c) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      convert! hall i using 1
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [E])) i
    rw [c.span_eq] at hle
    exact hbW (hle (by trivial))
  obtain ⟨i, hi⟩ := hex
  exact (hb.minimal 2 (v i) (hrows i) hi).trans (hnorm i)

theorem fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (X : ℝ) (hX : 1 ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨A, hA⟩ := hS
    have hex : ∃ b : Basis (Fin 3) ℝ E, SuccessiveVectors.IsSuccessive L b := by
      obtain ⟨v, hv⟩ := SuccessiveVectors.exists_successive L 3 (by simp [E])
      refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp [E]), ?_⟩
      simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv
    obtain ⟨b, hb⟩ := hex
    have hlast : ‖b 2‖ ≤ X :=
      last_norm_le_of_matrix L b hb A (by simpa only [hdet A hA] using ht)
        (hrows A hA) X (hnorm A hA)
    exact fixed_det_count_of_successive_basis a ha hanis L hunit b hb X hX hlast
      S hrows hnorm t ht hdet
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem integer_fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (X : ℝ) (hX : 1 ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (fun j => (A i j : ℝ)) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (fun j => (A i j : ℝ)) : E)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  classical
  let f : Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun A => A.map (Int.castRingHom ℝ)
  have hf : Function.Injective f := by
    intro A B h
    ext i j
    have hh := congrArg (fun C => C i j) h
    change (A i j : ℝ) = (B i j : ℝ) at hh
    exact_mod_cast hh
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf
  rw [← hcard]
  refine fixed_det_count a ha hanis L hunit X hX (S.image f) ?_ ?_ (t : ℝ)
    (by exact_mod_cast ht) ?_
  · intro A hA i
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hrows B hB i
  · intro A hA i
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hnorm B hB i
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    change (B.map (Int.castRingHom ℝ)).det = (t : ℝ)
    have hd := (Int.castRingHom ℝ).map_det B
    change (B.det : ℝ) = (B.map (Int.castRingHom ℝ)).det at hd
    rw [← hd, hdet B hB]

end Problem355.FixedDetLattice

end

end OAI
end

section -- MOD PLANECOUNT
namespace OAI

noncomputable section

namespace Problem355.PlaneCount

open MeasureTheory

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖)
    (A : Finset L) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖(a : E)‖ ≤ R) :
    (‖b 1‖ ≤ R →
      (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
    (R < ‖b 1‖ →
      (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
      (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  classical
  have hv : b 0 ≠ 0 := b.ne_zero 0
  have horder : ‖b 0‖ ≤ ‖b 1‖ := hfirst (b 1) (hbL 1) (b.ne_zero 1)
  have hshort : ∀ u ∈ L.toAddSubgroup, u ≠ 0 → ‖b 0‖ ≤ ‖u‖ := hfirst
  constructor
  · intro hlarge
    apply LatticePacking.plane_card_le_of_short_basis L b hbL A 0 R hR
    · intro a ha
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hA a ha
    · intro i
      fin_cases i
      · exact horder.trans hlarge
      · exact hlarge
  · intro hsmall
    have hline (u : E) (hu : u ∈ L) (hnorm : ‖u‖ ≤ R) :
        ∃ r : ℝ, u = r • b 0 := by
      have hspan : u ∈ Submodule.span ℝ {b 0} := by
        by_contra hout
        exact (not_lt_of_ge (hsecond u hu hout)) (hnorm.trans_lt hsmall)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
      exact ⟨r, hr.symm⟩
    have hinteger (a : L) (ha : a ∈ A) :
        ∃ z : ℤ, (a : E) = (z : ℝ) • b 0 :=
      PrimitiveLine.integer_multiple_of_shortest L.toAddSubgroup hv (hbL 0)
        hshort a.property (hline a a.property (hA a ha))
    refine ⟨hinteger, ?_⟩
    let e : L ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    let S : Finset E := A.map e
    have hSmult : ∀ p ∈ S, ∃ z : ℤ, p = (z : ℝ) • b 0 := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      exact hinteger a ha
    have hSnorm : ∀ p ∈ S, ‖p‖ ≤ R := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      exact hA a ha
    have hcount := PrimitiveLine.card_integral_multiples_le
      (b 0) hv R hR S hSmult hSnorm
    simpa only [S, Finset.card_map] using hcount

theorem thin_plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖)
    (A : Finset L) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖(a : E)‖ ≤ R)
    (hsmall : R < ‖b 1‖) (hone : ‖b 0‖ ≤ R) :
    (A.card : ℝ) ≤ 3 * R / ‖b 0‖ := by
  have h := ((plane_lattice_count L b hbL hfirst hsecond A R hR hA).2 hsmall).2
  have hpos : 0 < ‖b 0‖ := norm_pos_iff.mpr (b.ne_zero 0)
  have hratio : 1 ≤ R / ‖b 0‖ := (le_div_iff₀ hpos).mpr (by simpa using hone)
  calc
    (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖ := h
    _ ≤ 3 * R / ‖b 0‖ := by
      simp only [mul_div_assoc]
      linarith

omit [MeasurableSpace E] [BorelSpace E] in

theorem exists_successive_plane_basis
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧
      (∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖) ∧
      (∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) := by
  obtain ⟨v, hv⟩ := SuccessiveVectors.exists_successive L 2 (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp [hdim])
  have hb : (b : Fin 2 → E) = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hzero : SuccessiveVectors.earlier v 0 = ∅ := by
    simp [SuccessiveVectors.earlier]
  have hone : SuccessiveVectors.earlier v 1 = {v 0} := by
    simp [SuccessiveVectors.earlier]
  refine ⟨b, ?_, ?_, ?_⟩
  · simpa only [hb] using hv.mem_lattice
  · intro u hu hne
    rw [hb]
    apply hv.minimal 0 u hu
    simpa only [hzero, Submodule.span_empty, Submodule.mem_bot] using hne
  · intro u hu hout
    rw [hb] at hout ⊢
    apply hv.minimal 1 u hu
    simpa only [hone] using hout

theorem exists_plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧ 0 < ‖b 0‖ ∧ ‖b 0‖ ≤ ‖b 1‖ ∧
      ∀ (A : Finset L) (R : ℝ), 0 ≤ R →
        (∀ a ∈ A, ‖(a : E)‖ ≤ R) →
        (‖b 1‖ ≤ R →
          (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
        (R < ‖b 1‖ →
          (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
          (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  obtain ⟨b, hbL, hfirst, hsecond⟩ := exists_successive_plane_basis L hdim
  refine ⟨b, hbL, norm_pos_iff.mpr (b.ne_zero 0),
    hfirst (b 1) (hbL 1) (b.ne_zero 1), ?_⟩
  intro A R hR hA
  exact plane_lattice_count L b hbL hfirst hsecond A R hR hA

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

lemma isSuccessive_of_plane_minima
    (L : Submodule ℤ E) (b : Module.Basis (Fin 2) ℝ E)
    (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) :
    SuccessiveVectors.IsSuccessive L b := by
  refine ⟨hbL, b.linearIndependent, ?_⟩
  intro i u hu hout
  fin_cases i
  · apply hfirst u hu
    simpa [SuccessiveVectors.earlier] using hout
  · apply hsecond u hu
    simpa [SuccessiveVectors.earlier] using hout

theorem plane_covolume_bounds
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) :
    ZLattice.covolume L ≤ ‖b 0‖ * ‖b 1‖ ∧
      ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤ 2 := by
  have hs := isSuccessive_of_plane_minima L b hbL hfirst hsecond
  have h := SuccessiveEstimates.successive_basis_estimates (by decide : 0 < 2)
    L b hbL hs.minimal
  simpa only [Fin.prod_univ_two, Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    using h

theorem exists_plane_lattice_estimates
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      ZLattice.covolume L ≤ ‖b 0‖ * ‖b 1‖ ∧
      ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L ∧
      ∀ (A : Finset L) (R : ℝ), 0 ≤ R →
        (∀ a ∈ A, ‖(a : E)‖ ≤ R) →
        (‖b 1‖ ≤ R →
          (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
        (R < ‖b 1‖ →
          (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
          (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  obtain ⟨b, hbL, hfirst, hsecond⟩ := exists_successive_plane_basis L hdim
  have hb := isSuccessive_of_plane_minima L b hbL hfirst hsecond
  obtain ⟨hlower, hupper, _⟩ := plane_covolume_bounds L b hbL hfirst hsecond
  refine ⟨b, hb, hlower, hupper, ?_⟩
  intro A R hR hA
  exact plane_lattice_count L b hbL hfirst hsecond A R hR hA

end Problem355.PlaneCount

end

end OAI
end

section -- MOD PLANERADIUS
namespace OAI

namespace Problem355.PlaneRadius

open Module

theorem exists_short_basis_of_minimum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ : ℝ} (hδ : 0 < δ)
    (hminimum : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ b : Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧ (∀ i, ‖b i‖ ≤ 2 * ZLattice.covolume L / δ) := by
  have hex := SuccessiveMinima.exists_basis_product_bound (L := L)
    (show 0 < finrank ℝ E by omega)
  rw [hdim] at hex
  obtain ⟨b, hb, hp⟩ := hex
  have hp' : ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L := by
    simpa only [Fin.prod_univ_two, Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hp
  have hzero : δ ≤ ‖b 0‖ := hminimum (b 0) (hb.mem_lattice 0) (b.ne_zero 0)
  have hmono : ‖b 0‖ ≤ ‖b 1‖ := hb.monotone_norm (by decide)
  have hone : ‖b 1‖ ≤ 2 * ZLattice.covolume L / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith [norm_nonneg (b 1)]
  refine ⟨b, hb.mem_lattice, ?_⟩
  intro i
  fin_cases i
  · exact hmono.trans hone
  · exact hone

theorem card_le_of_covolume_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ R : ℝ} (hδ : 0 < δ)
    (hminimum : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖)
    (hR : 2 * ZLattice.covolume L / δ ≤ R)
    (A : Finset L) (c : E)
    (hA : ∀ x ∈ A, (x : E) ∈ Metric.closedBall c R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  obtain ⟨b, hbL, hb⟩ := exists_short_basis_of_minimum hdim L hδ hminimum
  have hR0 : 0 ≤ R := (norm_nonneg (b 0)).trans ((hb 0).trans hR)
  exact LatticePacking.plane_card_le_of_short_basis L b hbL A c R hR0 hA
    (fun i => (hb i).trans hR)

end Problem355.PlaneRadius

end OAI
end

section -- MOD AUXILIARYSUPPORT
namespace OAI

namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem exists_outcome_of_inclusion_sum_pos
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ) (P : Θ → Prop)
    [DecidablePred P] (hpositive : 0 < ∑ θ ∈ T, if P θ then μ θ else 0) :
    ∃ θ ∈ T, P θ := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : (∑ θ ∈ T, if P θ then μ θ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro θ hθ
    simp [hnone θ hθ]
  rw [hzero] at hpositive
  exact lt_irrefl 0 hpositive

theorem matrix_support_of_inclusion_sum_pos
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    [DecidablePred (fun θ => ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ) then μ θ else 0) :
    (∀ j, (fun i => A i j) ≠ 0) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) ∨
        ∃ j k, j ≠ k ∧ (fun i => A i j) = (fun i => A i k)) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          A.mulVec (fun i => (x i : ZMod q)) ≠ 0) := by
  classical
  obtain ⟨θ, hθ, hcols⟩ := exists_outcome_of_inclusion_sum_pos T μ _ hpositive
  have hcap := isCap_transformed hS (a θ) (G θ)
  have hzero := zero_not_mem_of_allowed hH hbox (a θ) (ha θ hθ) (G θ)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact hzero (hj ▸ hcols j)
  · by_cases hinj : Function.Injective (fun j => fun i => A i j)
    · exact Or.inl (affineIndependent_of_mem_cap hcap hcols hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨j, k, heq, hne⟩ := hinj
      exact ⟨j, k, hne, heq⟩
  · intro hAI x hx hne hrel
    have hsum := short_relation_excluded hS hbox (a θ) (ha θ hθ) (G θ)
      hcols hAI.injective hx hHq hne
    apply hsum
    funext i
    have hi := congrFun hrel i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi

end Problem355.AuxiliarySet

end OAI
end

section -- MOD AUXILIARYSAMPLINGLAW
namespace OAI

noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators

structure Law (q H : ℕ) [Fact q.Prime] where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  weight : Outcome → ℝ
  sets : Outcome → Finset (Fin 3 → ZMod q)
  size : ℕ
  size_pos : 0 < size
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : @Finset.sum Outcome ℝ _ (@Finset.univ Outcome outcomeFintype) weight = 1
  sets_card : ∀ ω, (sets ω).card = size
  size_lower : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * size
  zero_not_mem : ∀ ω, (0 : Fin 3 → ZMod q) ∉ sets ω
  isCap : ∀ ω, AuxiliaryCap.IsCap (sets ω : Set (Fin 3 → ZMod q))
  short_relation : ∀ ω (p : Fin 3 → (Fin 3 → ZMod q)),
    (∀ i, p i ∈ sets ω) → Function.Injective p →
    ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
      (∑ i, (x i : ZMod q) • p i) ≠ 0
  weight_le_eight : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    AffineIndependent (ZMod q) p →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 8
  weight_le_four : ∀ (p : Fin 3 → (Fin 3 → ZMod q)) (i j : Fin 3), p i ≠ p j →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 4 * ((q : ℝ) ^ 3 / size)
  weight_le_two : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 2 * ((q : ℝ) ^ 3 / size) ^ 2

instance instLawOutcomeFintype {q H : ℕ} [Fact q.Prime] (L : Law q H) :
    Fintype L.Outcome := L.outcomeFintype

private theorem affine_apply_inputShift {q : ℕ} [Fact q.Prime]
    (e : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))
    (x : Fin 3 → ZMod q) :
    e x = (AffineTripleOrbit.inputShiftEquiv e).1
      ((AffineTripleOrbit.inputShiftEquiv e).2 + x) := by
  have h := congrArg
    (fun f : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q) => f x)
    (AffineTripleOrbit.inputShiftEquiv.symm_apply_apply e)
  exact h.symm.trans (AffineTripleOrbit.inputShiftEquiv_symm_apply
    (AffineTripleOrbit.inputShiftEquiv e).1 (AffineTripleOrbit.inputShiftEquiv e).2 x)

theorem nonempty_law_of_cap {q H w : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hHq : H < q)
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (hcap : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (hsize : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card)
    (A : Finset (Fin 3 → ZMod q)) (hA : q ^ 3 ≤ 2 * A.card)
    (hallowed : ∀ a ∈ A, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w)) :
    Nonempty (Law q H) := by
  classical
  let Aff := (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)
  let : Finite Aff := Finite.of_injective
    (fun e : Aff => (e : (Fin 3 → ZMod q) → (Fin 3 → ZMod q)))
    DFunLike.coe_injective
  let : Fintype Aff := Fintype.ofFinite Aff
  let T : Finset Aff := AuxiliaryWeights.affineMapsWithInputShift A
  have hA' : Fintype.card (Fin 3 → ZMod q) ≤ 2 * A.card := by
    simpa using hA
  have hT : T.Nonempty := AuxiliaryWeights.affineMapsWithInputShift_nonempty A hA'
  have hTsize : Fintype.card Aff ≤ 2 * T.card :=
    AuxiliaryWeights.affineMapsWithInputShift_halfDensity A hA'
  let μ : T → ℝ := fun _ => (T.card : ℝ)⁻¹
  let V : T → Finset (Fin 3 → ZMod q) := fun e => S.image e.1
  have hV (e : T) : V e = AuxiliarySet.transformed S
      (AffineTripleOrbit.inputShiftEquiv e.1).2
      (AffineTripleOrbit.inputShiftEquiv e.1).1 := by
    ext y
    simp only [V, Finset.mem_image, AuxiliarySet.mem_transformed]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (affine_apply_inputShift e.1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, affine_apply_inputShift e.1 x⟩
  have hall (e : T) : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * (AffineTripleOrbit.inputShiftEquiv e.1).2 0 ∉
        Auxiliary.integerWindow q (3 * H * w) := by
    apply hallowed
    exact (Finset.mem_filter.mp e.2).2
  have hprops (e : T) := AuxiliarySet.transformed_properties hH hHq hcap hbox
    (AffineTripleOrbit.inputShiftEquiv e.1).2 (hall e)
    (AffineTripleOrbit.inputShiftEquiv e.1).1
  have hW (p : Fin 3 → (Fin 3 → ZMod q)) :
      LiftingProbability.auxiliaryWeight q S.card μ V p =
        AuxiliaryWeights.affineInclusionWeight S T p := by
    rw [AuxiliaryWeights.affineInclusionWeight_eq_uniform_sum]
    simp only [LiftingProbability.auxiliaryWeight, LiftingProbability.inclusionMass,
      ZMod.card]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [LiftingProbability.TripleIn, μ, V, Finset.mem_image]
    split_ifs <;> simp_all
  refine ⟨{
    Outcome := T
    outcomeFintype := inferInstance
    weight := μ
    sets := V
    size := S.card
    size_pos := hS.card_pos
    weight_nonneg := ?_
    weight_sum := ?_
    sets_card := ?_
    size_lower := hsize
    zero_not_mem := ?_
    isCap := ?_
    short_relation := ?_
    weight_le_eight := ?_
    weight_le_four := ?_
    weight_le_two := ?_ }⟩
  · intro e
    dsimp [μ]
    positivity
  · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hT.card_pos.ne')
  · intro e
    rw [hV]
    exact (hprops e).1
  · intro e
    rw [hV]
    exact (hprops e).2.1
  · intro e
    rw [hV]
    exact (hprops e).2.2.1
  · intro e p hp hinj x hx hne
    exact (hprops e).2.2.2 p (fun i => hV e ▸ hp i) hinj x hx hne
  · intro p hp
    rw [hW]
    exact AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hTsize p hp
  · intro p i j hp
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hTsize p i j hp
  · intro p
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_two S hS T hT hTsize p

theorem nonempty_law {q H : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) : Nonempty (Law q H) := by
  classical
  let w := q / (1000 * H ^ 2)
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  have hq2 : q ≠ 2 := by
    have hHsq : 1 ≤ H ^ 2 := by nlinarith
    omega
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := AuxiliarySet.le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hc : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card := by
    have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
    have hm : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
      calc
        q * q ^ 2 = q ^ 3 := by ring
        _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
        _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
        _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
        _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
    exact Nat.le_of_mul_le_mul_left hm (Fact.out : q.Prime).pos
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    by_contra hn
    have hz : S.card = 0 := by omega
    have hp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hz, mul_zero] at hc
    omega
  let A := Auxiliary.vectorShifts (Auxiliary.allowedShifts
    (Auxiliary.positiveMultipliers q H) (Auxiliary.integerWindow q (3 * H * w)))
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  have hA : q ^ 3 ≤ 2 * A.card :=
    (Auxiliary.auxiliary_allowed_vector_card_gt_half q H w hH hq hw).le
  have hmult : 3 * H < q := Auxiliary.auxiliary_multiplier_range q H hH hq
  apply nonempty_law_of_cap hH (by omega) S hS hcap (fun v hv => hbox v hv 0) hc A hA
  intro a ha n hn hnH
  have ha' := (Auxiliary.mem_vectorShifts_iff _ a).mp ha
  have ha'' := (Auxiliary.mem_allowedShifts_iff _ _
    (Auxiliary.positiveMultipliers_ne_zero q H hmult) (a 0)).mp ha'
  apply ha''
  exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnH⟩, rfl⟩

end Problem355.AuxiliarySampling

end

end OAI
end

section -- MOD AUXILIARYTHREECASE
namespace OAI

noncomputable section

namespace Problem355.AuxiliaryThreeCase

open WeightedZeroPartition
open scoped BigOperators
open scoped Classical

def ExceptionalVector {F : Type*} [Field F] (x : Fin 3 → F) (p : Fin 3) : Prop :=
  x ∈ Submodule.span F
    {Pi.single (columnPair p).1 (1 : F) - Pi.single (columnPair p).2 1}

theorem not_exceptional_zero_one {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ¬ (ExceptionalVector x 0 ∧ ExceptionalVector x 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
  have ha2 := congrFun ha 2
  have hb2 := congrFun hb 2
  simp [columnPair] at ha2 hb2
  have hb0 : b = 0 := by simpa [← ha2] using hb2
  apply hx
  rw [← hb, hb0, zero_smul]

theorem exists_nonexceptional {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ∃ p : Fin 3, ¬ ExceptionalVector x p := by
  by_cases h0 : ExceptionalVector x 0
  · exact ⟨1, fun h1 => not_exceptional_zero_one x hx ⟨h0, h1⟩⟩
  · exact ⟨0, h0⟩

theorem three_case_cover {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (hsupport : AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) := by
  rcases hsupport with ha | ⟨p, hp⟩
  · exact Or.inl ha
  right
  by_cases he : ExceptionalVector x p
  · by_cases hn : ∃ i j : Fin 3, v i ≠ v j
    · exact Or.inr ⟨p, hp, he, hn⟩
    · obtain ⟨p', hp'⟩ := exists_nonexceptional x hx
      left
      refine ⟨p', ?_, hp'⟩
      exact not_not.mp (fun h => hn ⟨(columnPair p').1, (columnPair p').2, h⟩)
  · exact Or.inl ⟨p, hp, he⟩

theorem three_case_cover_of_cap {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (T : Set (Fin 3 → F)) (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) :=
  three_case_cover x hx v (affine_or_equalPair_of_cap v T hT hv)

theorem sum_le_three_case_sums {F α : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (S : Finset α) (W : α → ℝ)
    (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter (fun a => AffineIndependent F (v a)), W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ¬ ExceptionalVector x p), W a) +
         (∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ExceptionalVector x p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
  classical
  let eq' := fun p a => EqualPair (v a) p ∧
    (¬ ExceptionalVector x p ∨ ∃ i j : Fin 3, v a i ≠ v a j)
  have hcover : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, eq' p a := by
    intro a ha hw
    rcases three_case_cover x hx (v a) (hsupport a ha hw) with
      h | ⟨p, he, hp⟩ | ⟨p, he, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, he, Or.inl hp⟩
    · exact Or.inr ⟨p, he, Or.inr hn⟩
  have H := sum_le_four_case_sums S W
    (fun a => AffineIndependent F (v a)) eq' (ExceptionalVector x)
    (fun _ => False) hW hcover
  have heq (p : Fin 3) (a : α) :
      (eq' p a ∧ ¬ ExceptionalVector x p) ↔
        (EqualPair (v a) p ∧ ¬ ExceptionalVector x p) := by
    simp only [eq']
    tauto
  have hne (p : Fin 3) (a : α) :
      (eq' p a ∧ ExceptionalVector x p ∧ ¬ False) ↔
        (EqualPair (v a) p ∧ ExceptionalVector x p ∧
          ∃ i j : Fin 3, v a i ≠ v a j) := by
    simp only [eq']
    tauto
  simp_rw [heq, hne] at H
  simpa only [and_false, Finset.filter_false, Finset.sum_empty, add_zero] using H

theorem special_weight_le_four {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))) (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F)) ≤ 2 * T.card)
    (v : Fin 3 → (Fin 3 → F)) (hne : ∃ i j : Fin 3, v i ≠ v j) :
    AuxiliaryWeights.affineInclusionWeight S T v ≤
      4 * ((Fintype.card F : ℝ) ^ 3 / S.card) := by
  obtain ⟨i, j, hij⟩ := hne
  exact AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hsize v i j hij

theorem shell_sum_le_of_three_case_bounds {F α β : Type*} [Field F]
    (X : Finset β) (normal : β → Fin 3 → F)
    (hnormal : ∀ x ∈ X, normal x ≠ 0)
    (S : β → Finset α) (W : α → ℝ) (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p)
    (Caff Cadd Cspecial : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => AffineIndependent F (v a)), W a) ≤ Caff)
    (hadd : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ¬ ExceptionalVector (normal x) p), W a) ≤ Cadd)
    (hspecial : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ExceptionalVector (normal x) p ∧
        ∃ i j : Fin 3, v a i ≠ v a j), W a) ≤ Cspecial) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Cspecial) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_three_case_sums (normal x) (hnormal x hx) (S x) W v
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Cspecial) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = Caff + 3 * (Cadd + Cspecial) := by simp; ring

@[simp] theorem exceptionalVector_reduction (q : ℕ) [Fact q.Prime]
    (x : Fin 3 → ℤ) (p : Fin 3) :
    ExceptionalVector (fun i => (x i : ZMod q)) p ↔ Exceptional q x p := Iff.rfl

theorem matrix_sum_le_three_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ) (hx : PrimitiveNormal.IsPrimitive x)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          Exceptional q x p ∧ ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A)) := by
  obtain ⟨z, hz⟩ := (PrimitiveNormal.isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hnormal := PlaneReduction.normal_reduction_ne_zero q x z hz
  have hs : ∀ A ∈ S, 0 < W A → AffineIndependent (ZMod q) (residueColumns q A) ∨
      ∃ p : Fin 3, EqualPair (residueColumns q A) p := by
    intro A hA hp
    obtain ⟨T, hT, hcols⟩ := hcap A hA hp
    exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols
  have H := sum_le_three_case_sums (fun i => (x i : ZMod q)) hnormal S W
    (residueColumns q) hW hs
  simpa only [exceptionalVector_reduction] using H

end Problem355.AuxiliaryThreeCase

end

end OAI
end

section -- MOD ORBITROWLATTICE
namespace OAI

namespace Problem355.OrbitRowLattice

open Matrix

variable {R : Type*} [CommRing R]

theorem rowImage_mul_left_unit
    (P : Matrix.GeneralLinearGroup (Fin 3) R) (C : Matrix (Fin 3) (Fin 3) R) :
    RowLattice.rowImage ((P : Matrix _ _ _) * C) = RowLattice.rowImage C := by
  ext y
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* (P : Matrix _ _ _), ?_⟩
    change v ᵥ* (P.val * C) = y at hv
    change (v ᵥ* P.val) ᵥ* C = y
    rw [Matrix.vecMul_vecMul]
    exact hv
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _), ?_⟩
    change (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = y
    calc
      (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v ᵥ* C := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = y := hv

theorem rowImage_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    RowLattice.rowImage A = RowLattice.rowImage C := by
  obtain ⟨g, rfl⟩ := hA
  exact rowImage_mul_left_unit (Matrix.SpecialLinearGroup.toGL g) C

theorem row_mem_rowImage (C : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    C i ∈ RowLattice.rowImage C := by
  refine ⟨Pi.single i 1, ?_⟩
  ext j
  simp [Matrix.single_vecMul]

theorem row_mem_integerRowLattice_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h C := by
  change (fun j => (A i j : ZMod h)) ∈ RowLattice.rowImage C
  rw [← rowImage_eq_of_mem_slOrbit hA]
  exact row_mem_rowImage (A.map (Int.castRingHom (ZMod h))) i

theorem det_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    A.det = C.det := by
  obtain ⟨g, rfl⟩ := hA
  rw [Matrix.det_mul, g.property, one_mul]

theorem det_cast_eq_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) :
    (A.det : ZMod h) = C.det := by
  have hd := det_eq_of_mem_slOrbit hA
  change (Int.castRingHom (ZMod h)) A.det = C.det
  rw [RingHom.map_det]
  exact hd

theorem small_representative_unique {a b h T : ℤ}
    (hmod : a ≡ b [ZMOD h]) (ha : |a| ≤ T) (hb : |b| ≤ T) (hT : 2 * T < h) :
    a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hab : |b - a| < h := abs_lt.mpr ⟨by omega, by omega⟩
  have hd : h ∣ |b - a| := (dvd_abs h (b - a)).mpr (Int.modEq_iff_dvd.mp hmod)
  have hz : |b - a| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hab hd
  exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

theorem small_determinants_unique
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    (hB : B.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    {T : ℤ} (ha : |A.det| ≤ T) (hb : |B.det| ≤ T) (hT : 2 * T < h) :
    A.det = B.det := by
  apply small_representative_unique (h := (h : ℤ)) (T := T) _ ha hb hT
  apply (ZMod.intCast_eq_intCast_iff _ _ h).mp
  exact (det_cast_eq_of_reduction_mem_slOrbit h C A hA).trans
    (det_cast_eq_of_reduction_mem_slOrbit h C B hB).symm

end Problem355.OrbitRowLattice

end OAI
end

section -- MOD PRIMEPOWERDATA
namespace OAI

namespace Problem355

structure PrimePowerData (p k : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) where
  b : ℕ
  e : ℕ
  b_le_e : b ≤ e
  e_le_k : e ≤ k
  left : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  right : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  diagonalization : C = (left : Matrix _ _ _) *
    Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
      ((p ^ e : ℕ) : ZMod (p ^ k))] * (right : Matrix _ _ _)

namespace PrimePowerData

variable {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}

theorem nonempty_of_unit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    Nonempty (PrimePowerData p k C) := by
  let rel : ZMod (p ^ k) → ZMod (p ^ k) → Prop := fun x y =>
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      x = (p : ZMod (p ^ k)) ^ b ∧ y = (p : ZMod (p ^ k)) ^ e
  have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k)),
      ∃ x y : ZMod (p ^ k), rel x y ∧
        A = (P : Matrix _ _ _) * Matrix.diagonal ![x, y] * (Q : Matrix _ _ _) := by
    intro A
    obtain ⟨b, e, hbe, hek, P, Q, hA⟩ := TwoByTwoSmith.exists_prime_power_diagonal hp k A
    exact ⟨P, Q, _, _, ⟨b, e, hbe, hek, rfl, rfl⟩, hA⟩
  obtain ⟨P, Q, x, y, hrel, hC⟩ :=
    PivotAssembly.exists_factorization_of_two_by_two_units rel hdiag C hunit
  obtain ⟨b, e, hbe, hek, hx, hy⟩ := hrel
  refine ⟨⟨b, e, hbe, hek, P, Q, ?_⟩⟩
  rw [hx, hy] at hC
  simpa only [Nat.cast_pow] using hC

noncomputable def ofUnit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    PrimePowerData p k C :=
  Classical.choice (nonempty_of_unit hp hunit)

lemma b_le_k (d : PrimePowerData p k C) : d.b ≤ k :=
  d.b_le_e.trans d.e_le_k

theorem row_lattice_index (d : PrimePowerData p k C) (hp : p ≠ 0) :
    (RowLattice.integerRowLattice (p ^ k) C).index = p ^ d.b * p ^ d.e := by
  let : NeZero p := ⟨hp⟩
  apply RowLattice.integerRowLattice_index_prime_power p k d.b d.e
    d.b_le_k d.e_le_k C d.left d.right
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem multiple_mem_row_lattice (d : PrimePowerData p k C) (v : Fin 3 → ℤ) :
    (p ^ d.e) • v ∈ RowLattice.integerRowLattice (p ^ k) C := by
  apply RowLattice.nsmul_mem_integerRowLattice_prime_power p k d.b d.e
    d.b_le_e C d.left d.right _ v
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem orbit_lower_bound (d : PrimePowerData p k C) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (Section04Orbit.slOrbit C) : ℝ) :=
  Section04Orbit.slOrbit_lower_bound hp hk d.b_le_k d.e_le_k
    C d.left d.right d.diagonalization

theorem minors_vanish_iff (d : PrimePowerData p k C) (hp : p.Prime)
    {j : ℕ} (hj : j ≤ k) :
    UnitPivot.MinorsVanish
      (C.map (ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ j)))) ↔ j ≤ d.b :=
  UnitPivot.minorsVanish_reduce_prime_power_iff hp d.b_le_e hj
    d.left d.right C d.diagonalization

theorem b_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.b = d'.b := by
  apply Nat.le_antisymm
  · exact (d'.minors_vanish_iff hp d.b_le_k).mp
      ((d.minors_vanish_iff hp d.b_le_k).mpr le_rfl)
  · exact (d.minors_vanish_iff hp d'.b_le_k).mp
      ((d'.minors_vanish_iff hp d'.b_le_k).mpr le_rfl)

theorem e_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.e = d'.e := by
  have hindex := (d.row_lattice_index hp.ne_zero).symm.trans
    (d'.row_lattice_index hp.ne_zero)
  rw [d.b_unique d' hp] at hindex
  exact Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (pow_pos hp.pos _) hindex)

end PrimePowerData

end Problem355

end OAI
end

section -- MOD PAIRINGMOMENT
namespace OAI

namespace Problem355.LatticeMoment

open PairingDivisor

theorem pairing_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hprimitive : ∀ x ∈ S, ∃ z : Fin 3 → ℤ, dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  apply cubic_divisor_moment_of_diagonal_form S (pairingDivisor L) C
    B R b e k hB hR hek P Q hC hbox
  · intro x hx
    obtain ⟨z, hz⟩ := hprimitive x hx
    exact (pairingDivisor_pos_and_dvd L x z hz (B ^ e)
      (pow_pos hB.pos _) hcontain).2
  · intro x hx i
    simpa only [Matrix.mulVec, dotProduct_comm] using
      pairingDivisor_dvd_pairing L x (C i) (hrows i)

theorem pairing_divisor_cube_div_index_le
    (L : AddSubgroup (Fin 3 → ℤ)) (x z : Fin 3 → ℤ)
    (B b e k : ℕ) (hB : 0 < B) (hek : e ≤ k)
    (hprimitive : dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L) :
    (pairingDivisor L x : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤
      ((B : ℝ) ^ k) ^ 2 := by
  exact divisor_cube_div_index_le_modulus_sq B b e k (pairingDivisor L x) hB hek
    (pairingDivisor_pos_and_dvd L x z hprimitive (B ^ e)
      (pow_pos hB _) hcontain).2

end Problem355.LatticeMoment

end OAI
end

section -- MOD ZEROCOUNTNORMALIZATION
namespace OAI

noncomputable section
namespace Problem355.ZeroCountNormalization

open Matrix
open scoped BigOperators Matrix

open scoped Classical

theorem log_four_mul_le_two_log_two_mul {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) := by
  have hpos : 0 < 4 * N := by positivity
  have hscale : 4 * N ≤ (2 * N) ^ 2 := by nlinarith
  have h := Real.log_le_log hpos hscale
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem normal_log_le_squared_log {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower : Real.log (2 : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * N) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlower)
  calc
    Real.log (4 * N) / Real.log 2 ≤
        (2 * Real.log (2 * N)) / Real.log 2 :=
      div_le_div_of_nonneg_right (log_four_mul_le_two_log_two_mul hN) hlog2.le
    _ = 2 * (Real.log (2 * N) / Real.log 2) := by ring
    _ ≤ 2 * (Real.log (2 * N) / Real.log 2) ^ 2 := by nlinarith
    _ = (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by ring

theorem count_le_squared_log_of_one_log {mass C N I : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hcount : mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
      (Real.log (4 * N) / Real.log 2)) :
    mass ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * N)) ^ 2 * N ^ 6 / I ^ 2 := by
  calc
    mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
        (Real.log (4 * N) / Real.log 2) := hcount
    _ ≤ 4 * (C * N ^ 6 / I ^ 2) *
        ((2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2) :=
      mul_le_mul_of_nonneg_left (normal_log_le_squared_log hN) (by positivity)
    _ = _ := by ring

theorem weighted_count_le_squared_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (N : ℕ) (hN : 1 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ 2 * (N : ℤ))
    (C I : ℝ) (hC : 0 ≤ C)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (PrimitiveNormal.normalBox (2 * (N : ℤ))).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖PrimitiveNormal.toEuclidean w‖ ∧
          ‖PrimitiveNormal.toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ C * (N : ℝ) ^ 6 / I ^ 2) :
    ∑ A ∈ S, W A ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * (N : ℝ))) ^ 2 * (N : ℝ) ^ 6 / I ^ 2 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply count_le_squared_log_of_one_log hNR hC
  have hX : (1 : ℤ) ≤ 2 * (N : ℤ) := by omega
  have h := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound S W hW
    hdet hheight hproj (2 * (N : ℤ)) hX hbound
    (show 0 ≤ C * (N : ℝ) ^ 6 / I ^ 2 by positivity) hshell
  have harg : (2 : ℝ) * ((2 * (N : ℤ) : ℤ) : ℝ) = 4 * (N : ℝ) := by
    push_cast
    ring
  rw [harg] at h
  exact h

theorem normalization_constant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ 8 * C / (Real.log 2) ^ 2 := by positivity

theorem normalization_constant_pos {C : ℝ} (hC : 0 < C) :
    0 < 8 * C / (Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

end Problem355.ZeroCountNormalization

end

end OAI
end

section -- MOD ZEROTHREECASEPARTITION
namespace OAI

noncomputable section
namespace Problem355.ZeroThreeCasePartition

open scoped BigOperators
open PlaneFunctional

variable {K V : Type*} [Field K]

theorem eq_zero_of_parallel_differences (x : Fin 3 → K)
    (h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1)
    (h02 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 2) : x = 0 := by
  obtain ⟨a, ha⟩ := h01
  obtain ⟨b, hb⟩ := h02
  have h1 := congrFun (ha.symm.trans hb) 1
  have ha0 : a = 0 := by
    simpa [coordinateDifference, Pi.smul_apply] using h1
  simpa [ha0] using ha

theorem exists_nonspecial_pair (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ i j : Fin 3, i < j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j := by
  classical
  by_cases h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1
  · refine ⟨0, 2, by decide, ?_⟩
    intro h02
    exact hx (eq_zero_of_parallel_differences x h01 h02)
  · exact ⟨0, 1, by decide, h01⟩

def Additional (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j

def SpecialDistinct (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ (∃ a : K, x = a • coordinateDifference i j) ∧
    ∃ u v : Fin 3, p u ≠ p v

theorem additional_of_all_equal (x : Fin 3 → K) (hx : x ≠ 0)
    (p : Fin 3 → V) (hp : ∀ i j, p i = p j) :
    ∃ i j : Fin 3, Additional x p i j := by
  obtain ⟨i, j, hij, hn⟩ := exists_nonspecial_pair x hx
  exact ⟨i, j, hij, hp i j, hn⟩

theorem repeated_pair_cover (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  classical
  by_cases hadd : ∃ i j : Fin 3, Additional x p i j
  · exact Or.inl hadd
  right
  obtain ⟨i, j, hij, heq⟩ := hp
  have hordered : ∃ i j : Fin 3, i < j ∧ p i = p j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hordered
  have hspecial : ∃ a : K, x = a • coordinateDifference i j := by
    by_contra hn
    exact hadd ⟨i, j, hij, heq, hn⟩
  refine ⟨i, j, hij, heq, hspecial, ?_⟩
  by_contra hn
  have hall : ∀ u v : Fin 3, p u = p v := by
    intro u v
    by_contra huv
    exact hn ⟨u, v, huv⟩
  exact hadd (additional_of_all_equal x hx p hall)

theorem support_cover [AddCommGroup V] [Module K V]
    (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : AffineIndependent K p ∨ ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    AffineIndependent K p ∨ (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (repeated_pair_cover x hx p hp)

end Problem355.ZeroThreeCasePartition

end

end OAI
end

end Erdos507Port
