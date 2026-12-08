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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M02 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD AFFINESHELLCOUNT
namespace OAI

namespace Problem355.ZeroShell

open scoped BigOperators

theorem affine_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hmoment : ∑ x ∈ S, (g x) ^ 3 ≤ C * R ^ 3 * I) :
    ∑ x ∈ S, f x ≤ A * C / I ^ 2 := by
  have hpoint : ∀ x ∈ S, f x ≤ (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by
    intro x hx
    have hgx := hg x hx
    have hlx : 0 < len x := lt_of_lt_of_le hR (hlen x hx)
    have hlen3 : R ^ 3 ≤ (len x) ^ 3 := pow_le_pow_left₀ hR.le (hlen x hx) 3
    have hden : I ^ 3 * R ^ 3 ≤ I ^ 3 * (len x) ^ 3 :=
      mul_le_mul_of_nonneg_left hlen3 (pow_nonneg hI.le 3)
    calc
      f x ≤ A / (J x) ^ 3 := hf x hx
      _ = (A * (g x) ^ 3) / (I ^ 3 * (len x) ^ 3) := by
        rw [hJ x hx]
        field_simp
      _ ≤ (A * (g x) ^ 3) / (I ^ 3 * R ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by ring
  calc
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 :=
      Finset.sum_le_sum hpoint
    _ = (A / (I ^ 3 * R ^ 3)) * ∑ x ∈ S, (g x) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ (A / (I ^ 3 * R ^ 3)) * (C * R ^ 3 * I) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = A * C / I ^ 2 := by
      field_simp

theorem uniform_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C H : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hdivisor : ∀ x ∈ S, (g x) ^ 3 ≤ H * I)
    (hcard : (S.card : ℝ) ≤ C * R ^ 3) :
    ∑ x ∈ S, f x ≤ A * (C * H) / I ^ 2 := by
  apply affine_shell_sum_le S f g len J R I A (C * H) hR hI hA hg hlen hJ hf
  calc
    (∑ x ∈ S, (g x) ^ 3) ≤ ∑ _x ∈ S, H * I := Finset.sum_le_sum hdivisor
    _ = (S.card : ℝ) * (H * I) := by simp [nsmul_eq_mul]
    _ ≤ (C * R ^ 3) * (H * I) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hH hI.le)
    _ = C * H * R ^ 3 * I := by ring

end Problem355.ZeroShell

end OAI
end

section -- MOD AFFINETRIPLEORBIT
namespace OAI

namespace Problem355.AffineTripleOrbit
open Affine

variable {F V P ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem exists_linearEquiv_map [Finite ι] {u v : ι → V}
    (hu : LinearIndependent F u) (hv : LinearIndependent F v) :
    ∃ g : V ≃ₗ[F] V, ∀ i, g (u i) = v i := by
  classical
  let f := hu.linearCombinationEquiv.symm.trans hv.linearCombinationEquiv
  let : FiniteDimensional F (Submodule.span F (Set.range u)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range u)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have hi := hg (hu.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using hi.symm

instance linearTupleMulAction :
    MulAction (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  smul g u := ⟨g ∘ u.1, u.2.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem linearTuple_smul_apply
    (g : V ≃ₗ[F] V) (u : {u : ι → V // LinearIndependent F u}) (i : ι) :
    (g • u).1 i = g (u.1 i) := rfl

instance linearTuplePretransitive [Finite ι] :
    MulAction.IsPretransitive (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  exists_smul_eq u v := by
    obtain ⟨g, hg⟩ := exists_linearEquiv_map u.2 v.2
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem exists_affineEquiv_map [Finite ι] [AffineSpace V P]
    {p q : ι → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q)
    (i0 : ι) : ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i := by
  classical
  have hp' := (affineIndependent_iff_linearIndependent_vsub F p i0).mp hp
  have hq' := (affineIndependent_iff_linearIndependent_vsub F q i0).mp hq
  obtain ⟨g, hg⟩ := exists_linearEquiv_map hp' hq'
  refine ⟨AffineEquiv.ofLinearEquiv g (p i0) (q i0), ?_⟩
  intro i
  by_cases hi : i = i0
  · subst i
    simp [AffineEquiv.ofLinearEquiv_apply]
  · rw [AffineEquiv.ofLinearEquiv_apply, hg ⟨i, hi⟩]
    exact vsub_vadd (q i) (q i0)

theorem exists_affineEquiv_map_triple [AffineSpace V P]
    {p q : Fin 3 → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q) :
    ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i :=
  exists_affineEquiv_map hp hq 0

instance affineTupleMulAction [AffineSpace V P] :
    MulAction (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  smul g p := ⟨g ∘ p.1, g.affineIndependent_iff.mpr p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem affineTuple_smul_apply [AffineSpace V P]
    (g : P ≃ᵃ[F] P) (p : {p : ι → P // AffineIndependent F p}) (i : ι) :
    (g • p).1 i = g (p.1 i) := rfl

instance affineTuplePretransitive [Finite ι] [Nonempty ι] [AffineSpace V P] :
    MulAction.IsPretransitive (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  exists_smul_eq p q := by
    classical
    obtain ⟨g, hg⟩ := exists_affineEquiv_map p.2 q.2 (Classical.arbitrary ι)
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem affineIndependent_iff_succ_vsub {n : ℕ} (p : Fin (n + 1) → V) :
    AffineIndependent F p ↔
      LinearIndependent F (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub F p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))
      (f := fun i : {i : Fin (n + 1) // i ≠ 0} => p i - p 0)).symm

noncomputable def affineIndependentEquiv (n : ℕ) :
    {p : Fin (n + 1) → V // AffineIndependent F p} ≃
      V × {u : Fin n → V // LinearIndependent F u} where
  toFun p := (p.1 0, ⟨fun i => p.1 i.succ - p.1 0,
    (affineIndependent_iff_succ_vsub p.1).mp p.2⟩)
  invFun u := ⟨Fin.cons u.1 (fun i => u.2.1 i + u.1), by
    rw [affineIndependent_iff_succ_vsub]
    simpa using u.2.2⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

theorem card_affineIndependent_triple [Fintype F] :
    Nat.card {p : Fin 3 → (Fin 3 → F) // AffineIndependent F p} =
      Fintype.card F ^ 3 * (Fintype.card F ^ 3 - 1) *
        (Fintype.card F ^ 3 - Fintype.card F) := by
  rw [Nat.card_congr (affineIndependentEquiv (F := F) (V := Fin 3 → F) 2),
    Nat.card_prod, card_linearIndependent (by simp)]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_succ, mul_assoc]

noncomputable def inputShiftEquiv :
    (V ≃ᵃ[F] V) ≃ (V ≃ₗ[F] V) × V where
  toFun e := (e.linear, e.linear.symm (e 0))
  invFun u := AffineEquiv.ofLinearEquiv u.1 0 (u.1 u.2)
  left_inv e := by
    apply AffineEquiv.ext
    intro x
    simp only [AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero,
      vadd_eq_add, LinearEquiv.apply_symm_apply]
    simpa using (e.map_vadd 0 x).symm
  right_inv u := by
    apply Prod.ext
    · rfl
    · simp [AffineEquiv.ofLinearEquiv_apply]

@[simp] theorem inputShiftEquiv_symm_apply (g : V ≃ₗ[F] V) (a x : V) :
    (inputShiftEquiv.symm (g, a)) x = g (a + x) := by
  simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply, map_add, add_comm]

noncomputable def restrictedInputShiftEquiv (A : Set V) :
    {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} ≃ (V ≃ₗ[F] V) × A where
  toFun e := ((inputShiftEquiv e.1).1, ⟨(inputShiftEquiv e.1).2, e.2⟩)
  invFun u := ⟨inputShiftEquiv.symm (u.1, u.2.1), by simp⟩
  left_inv e := by
    apply Subtype.ext
    exact inputShiftEquiv.symm_apply_apply e.1
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply]

theorem card_restrictedInputShift (A : Set V) :
    Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} =
      Nat.card (V ≃ₗ[F] V) * Nat.card A := by
  rw [Nat.card_congr (restrictedInputShiftEquiv A), Nat.card_prod]

theorem card_affineEquiv :
    Nat.card (V ≃ᵃ[F] V) = Nat.card (V ≃ₗ[F] V) * Nat.card V := by
  rw [Nat.card_congr (inputShiftEquiv (F := F) (V := V)), Nat.card_prod]

theorem card_affineEquiv_le_two_restricted (A : Set V)
    (hA : Nat.card V ≤ 2 * Nat.card A) :
    Nat.card (V ≃ᵃ[F] V) ≤
      2 * Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} := by
  rw [card_affineEquiv, card_restrictedInputShift]
  simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (Nat.card (V ≃ₗ[F] V)) hA

end Problem355.AffineTripleOrbit

end OAI
end

section -- MOD ALTERATIONASYMPTOTICS
namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace Problem355

theorem tendsto_log_sq_div_pow_nine :
    Tendsto (fun r : ℝ => (Real.log r) ^ 2 / r ^ 9) atTop (𝓝 0) := by
  simpa only [Real.rpow_ofNat] using
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show 0 < (9 : ℝ) by norm_num)).tendsto_div_nhds_zero

theorem log_two_mul_le_of_polynomial_bound
    {r N A : ℝ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hbound : N ≤ Real.rpow r A) :
    Real.log (2 * N) ≤ (A + 1) * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hN0 : 0 < N := by linarith
  calc
    Real.log (2 * N) ≤ Real.log (r * Real.rpow r A) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul hr hbound hN0.le hr0.le
    _ = (A + 1) * Real.log r := by
      simp only [Real.rpow_eq_pow]
      rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos hr0 A).ne']
      simp only [Real.log_rpow hr0]
      ring

theorem tendsto_box_log_sq_div_pow_nine
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A) :
    Tendsto (fun i => (Real.log (2 * N i)) ^ 2 / (r i) ^ 9) l (𝓝 0) := by
  have hmajor : Tendsto (fun i => (A + 1) ^ 2 *
      ((Real.log (r i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
    simpa using (tendsto_log_sq_div_pow_nine.comp hr).const_mul ((A + 1) ^ 2)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hr.eventually_ge_atTop 2] with i hi
    positivity
  · filter_upwards [hr.eventually_ge_atTop 2, hbound] with i hi hNi
    have hlog0 : 0 ≤ Real.log (2 * N i) := Real.log_nonneg (by linarith [hNi.1])
    have hlog := log_two_mul_le_of_polynomial_bound hi hNi.1 hNi.2
    have hsq : (Real.log (2 * N i)) ^ 2 ≤
        ((A + 1) * Real.log (r i)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
        (add_nonneg hlog0 (hlog0.trans hlog))]
    calc
      (Real.log (2 * N i)) ^ 2 / (r i) ^ 9 ≤
          ((A + 1) * Real.log (r i)) ^ 2 / (r i) ^ 9 :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = (A + 1) ^ 2 * ((Real.log (r i)) ^ 2 / (r i) ^ 9) := by ring

theorem sample_half_le_nat_floor {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (⌊a⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one a
  linarith

theorem floor_sample_properties {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun i => ⌊a i⌋₊) l atTop ∧
      (∀ᶠ i in l, 3 ≤ ⌊a i⌋₊ ∧ a i / 2 ≤ (⌊a i⌋₊ : ℝ)) := by
  have hf : Tendsto (fun i => ⌊a i⌋₊) l atTop := tendsto_nat_floor_atTop.comp ha
  refine ⟨hf, ?_⟩
  filter_upwards [hf.eventually_ge_atTop 3, ha.eventually_ge_atTop 2] with i hi hi'
  exact ⟨hi, sample_half_le_nat_floor hi'⟩

theorem tendsto_real_sample_atTop
    {α : Type*} {l : Filter α} {r N τ : α → ℝ}
    (hr : Tendsto r l atTop)
    (hscale : ∀ᶠ i in l, 0 < τ i ∧ τ i ≤ (N i) ^ 3) :
    Tendsto (fun i => r i * Real.sqrt ((N i) ^ 3 / τ i)) l atTop := by
  apply tendsto_atTop_mono' l ?_ hr
  filter_upwards [hr.eventually_ge_atTop 0, hscale] with i hri hi
  have hratio : (1 : ℝ) ≤ (N i) ^ 3 / τ i :=
    (le_div_iff₀ hi.1).2 (by simpa using hi.2)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((N i) ^ 3 / τ i) := by
    simpa using Real.sqrt_le_sqrt hratio
  simpa using mul_le_mul_of_nonneg_left hsqrt hri

theorem sample_floor_le_polynomial
    {r H τ : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hτ : 1 ≤ τ) :
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤ r * H ^ 15 := by
  have hdiv : (H ^ 10) ^ 3 / τ ≤ (H ^ 10) ^ 3 :=
    div_le_self (by positivity) hτ
  calc
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤
        r * Real.sqrt ((H ^ 10) ^ 3 / τ) := Nat.floor_le (by positivity)
    _ ≤ r * Real.sqrt ((H ^ 10) ^ 3) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hr
    _ = r * H ^ 15 := by
      rw [show (H ^ 10) ^ 3 = (H ^ 15) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem pair_error_le_inverse_pow
    {n r H : ℝ} (hr : 0 < r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hH0 : 0 < H := hr.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

theorem sample_floor_square_bound
    {r N τ : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N) (hτ : 0 < τ) :
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤ r ^ 2 * N ^ 3 := by
  have ha : 0 ≤ r * Real.sqrt (N ^ 3 / τ) := by positivity
  have hf := Nat.floor_le ha
  have hf0 : 0 ≤ (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hsq : (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 ≤
      (r * Real.sqrt (N ^ 3 / τ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ha hf0)]
  calc
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤
        (r * Real.sqrt (N ^ 3 / τ)) ^ 2 * τ :=
      mul_le_mul_of_nonneg_right hsq hτ.le
    _ = r ^ 2 * N ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp

theorem triple_error_le_log_majorant
    {n r N τ h C L : ℝ} (hr : 0 < r) (hN : 0 < N) (hτ : 0 < τ)
    (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hsample : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hmodulus : h ≤ C * τ * r ^ 30) :
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) ≤ C * L / r ^ 9 := by
  have hnratio : n ^ 2 * τ / N ^ 3 ≤ r ^ 2 :=
    (div_le_iff₀ (pow_pos hN 3)).2 hsample
  have hhratio : h / τ ≤ C * r ^ 30 :=
    (div_le_iff₀ hτ).2 (by nlinarith [hmodulus])
  calc
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) =
        (n ^ 2 * τ / N ^ 3) * (h / τ) * L / r ^ 41 := by
      field_simp
    _ ≤ r ^ 2 * (C * r ^ 30) * L / r ^ 41 := by gcongr
    _ = C * L / r ^ 9 := by field_simp

theorem tendsto_alteration_error_majorant
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (Cpair Ctriple : ℝ) :
    Tendsto (fun i => Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
  have hpair : Tendsto (fun i => Cpair / (r i) ^ 8) l (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      ((tendsto_inv_atTop_zero.comp hr).pow 8).const_mul Cpair
  simpa using hpair.add
    ((tendsto_box_log_sq_div_pow_nine hr hbound).const_mul Ctriple)

theorem alteration_error_eventually_lt_one
    {α : Type*} {l : Filter α} {r N Z : α → ℝ} {A Cpair Ctriple : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (hZ : ∀ᶠ i in l, Z i ≤ Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) :
    ∀ᶠ i in l, Z i < 1 := by
  have hsmall := (tendsto_alteration_error_majorant hr hbound Cpair Ctriple).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hZ, hsmall] with i hi hi'
  exact hi.trans_lt hi'

end Problem355

end

end OAI
end

section -- MOD CRTLIFTING
namespace OAI

namespace Problem355.CRT

abbrev ResidueLift (M L a : ℕ) := {x : Fin (L * M) // x.val % M = a}

def residueLiftEquiv (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    ResidueLift M L a ≃ Fin L where
  toFun x := ⟨x.val.val / M, (Nat.div_lt_iff_lt_mul hM).2 x.val.isLt⟩
  invFun j := ⟨⟨a + M * j.val, by
    have hj := j.isLt
    nlinarith⟩, by
    change (a + M * j.val) % M = a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change a + M * (x.val.val / M) = x.val.val
    calc
      a + M * (x.val.val / M) = x.val.val % M + M * (x.val.val / M) := by
        exact congrArg (fun z => z + M * (x.val.val / M)) x.property.symm
      _ = x.val.val := Nat.mod_add_div _ _
  right_inv j := by
    apply Fin.ext
    change (a + M * j.val) / M = j.val
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, zero_add]

theorem card_residueLift (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    Fintype.card (ResidueLift M L a) = L := by
  simpa using Fintype.card_congr (residueLiftEquiv M L a hM ha)

abbrev DoubleResidueLift (h q L a b : ℕ) :=
  {x : Fin (L * (h * q)) // x.val % h = a ∧ x.val % q = b}

def crtRepresentative (h q : ℕ) (hc : h.Coprime q) (a b : ℕ) : ℕ :=
  Nat.chineseRemainder hc a b

 theorem doubleResidue_iff (h q a b x : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    (x % h = a ∧ x % q = b) ↔
      x % (h * q) = crtRepresentative h q hc a b := by
  have hr : crtRepresentative h q hc a b < h * q :=
    Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)
  have hrep := (Nat.chineseRemainder hc a b).property
  change (x % h = a ∧ x % q = b) ↔
    x % (h * q) = (Nat.chineseRemainder hc a b).val
  change (Nat.chineseRemainder hc a b).val < h * q at hr
  rw [← Nat.mod_eq_of_lt hr]
  change (x % h = a ∧ x % q = b) ↔
    Nat.ModEq (h * q) x (Nat.chineseRemainder hc a b).val
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨hxa, hxb⟩
    constructor
    · exact (show Nat.ModEq h x a from by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa).trans hrep.1.symm
    · exact (show Nat.ModEq q x b from by simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb).trans hrep.2.symm
  · rintro ⟨hxa, hxb⟩
    constructor
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa.trans hrep.1
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb.trans hrep.2

def doubleResidueLiftEquiv (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    DoubleResidueLift h q L a b ≃ Fin L :=
  (Equiv.subtypeEquivRight fun (x : Fin (L * (h * q))) => doubleResidue_iff h q a b x.val hh hq hc ha hb).trans
    (residueLiftEquiv (h * q) L (crtRepresentative h q hc a b)
      (Nat.mul_pos hh hq)
      (Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)))

theorem card_doubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    Fintype.card (DoubleResidueLift h q L a b) = L := by
  simpa using Fintype.card_congr (doubleResidueLiftEquiv h q L a b hh hq hc ha hb)

abbrev ResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) :=
  {u : Fin d → Fin (L * (h * q)) //
    ∀ i, (u i).val % h = a i ∧ (u i).val % q = b i}

theorem card_residueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L d a b) = L ^ d := by
  calc
    Fintype.card (ResidueBox h q L d a b) =
        Fintype.card (∀ i : Fin d, DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin d => Fin (L * (h * q)))
        (p := fun i x => x.val % h = a i ∧ x.val % q = b i))
    _ = ∏ i : Fin d, Fintype.card (DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_pi
    _ = L ^ d := by
      simp [card_doubleResidueLift h q L _ _ hh hq hc, ha, hb]

theorem card_column_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin 3 → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L 3 a b) = L ^ 3 :=
  card_residueBox h q L 3 hh hq hc a b ha hb

theorem translate_box_length (h q L x : ℕ) :
    (L * (h * q) + x) % h = x % h ∧
    (L * (h * q) + x) % q = x % q := by
  constructor <;> simp [Nat.add_mod, Nat.mul_mod]

def intervalEquiv (N : ℕ) (t : ℤ) : Fin N ≃ Set.Ico t (t + N) where
  toFun j := ⟨t + j.val, by constructor <;> omega⟩
  invFun x := ⟨(x.val - t).toNat, by
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    change t + ↑(x.val - t).toNat = x.val
    omega

abbrev IntegerDoubleResidueLift (h q L a b : ℕ) (t : ℤ) :=
  {x : Set.Ico t (t + (L * (h * q) : ℕ)) //
    x.val % (h : ℤ) = (a : ℤ) ∧ x.val % (q : ℤ) = (b : ℤ)}

def integerDoubleResidueLiftEquiv (h q L a b : ℕ) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    DoubleResidueLift h q L a b ≃ IntegerDoubleResidueLift h q L a b t :=
  Equiv.subtypeEquiv (intervalEquiv (L * (h * q)) t) (by
    intro x
    change (x.val % h = a ∧ x.val % q = b) ↔
      ((t + (x.val : ℤ)) % (h : ℤ) = (a : ℤ) ∧
       (t + (x.val : ℤ)) % (q : ℤ) = (b : ℤ))
    simp only [Int.add_emod, htH, htQ, zero_add, Nat.mod_mod,
      ← Int.natCast_mod, Int.natCast_inj])

theorem card_integerDoubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    Fintype.card (IntegerDoubleResidueLift h q L a b t) = L := by
  rw [← Fintype.card_congr (integerDoubleResidueLiftEquiv h q L a b t htH htQ)]
  exact card_doubleResidueLift h q L a b hh hq hc ha hb

abbrev IntegerResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :=
  ∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)

theorem card_integerResidueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    Fintype.card (IntegerResidueBox h q L d a b t) = L ^ d := by
  change Fintype.card (∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)) = _
  rw [Fintype.card_pi]
  simp [card_integerDoubleResidueLift h q L _ _ hh hq hc, ha, hb, htH, htQ]

def integerBoxColumn {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ}
    (u : IntegerResidueBox h q L d a b t) : Fin d → ℤ :=
  fun i => (u i).val.val

theorem integerBoxColumn_injective {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ} :
    Function.Injective (@integerBoxColumn h q L d a b t) := by
  intro u v huv
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact congrFun huv i

noncomputable def integerColumnLifts (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :
    Finset (Fin d → ℤ) := by
  classical
  exact Finset.univ.image (@integerBoxColumn h q L d a b t)

 theorem mem_integerColumnLifts_iff (h q L d : ℕ) (a b : Fin d → ℕ) (t v : Fin d → ℤ) :
    v ∈ integerColumnLifts h q L d a b t ↔
      ∀ i, (t i ≤ v i ∧ v i < t i + (L * (h * q) : ℕ)) ∧
        v i % (h : ℤ) = (a i : ℤ) ∧ v i % (q : ℤ) = (b i : ℤ) := by
  classical
  simp only [integerColumnLifts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨(u i).val.property, (u i).property⟩
  · intro hv
    exact ⟨fun i => ⟨⟨v i, (hv i).1⟩, (hv i).2⟩, rfl⟩

theorem card_integerColumnLifts (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    (integerColumnLifts h q L d a b t).card = L ^ d := by
  classical
  rw [integerColumnLifts, Finset.card_image_of_injective _ integerBoxColumn_injective,
    Finset.card_univ]
  exact card_integerResidueBox h q L d hh hq hc a b ha hb t htH htQ

end Problem355.CRT

noncomputable section

namespace Problem355.CRT

def zmodResidueLiftEquiv (m t : ℕ) [NeZero m] (r : ZMod m) :
    {x : Fin (t * m) // (x.val : ZMod m) = r} ≃ Fin t where
  toFun x := x.val.divNat
  invFun y := ⟨finProdFinEquiv (y, ⟨r.val, r.val_lt⟩), by
    change ((r.val + m * y.val : ℕ) : ZMod m) = r
    simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change r.val + m * (x.val.val / m) = x.val.val
    have hr : x.val.val % m = r.val := by
      simpa using congrArg ZMod.val x.property
    rw [← hr]
    exact Nat.mod_add_div _ _
  right_inv y := by
    apply Fin.ext
    change (r.val + m * y.val) / m = y.val
    rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt r.val_lt, Nat.zero_add]

theorem card_residue_lifts (m t : ℕ) [NeZero m] (r : ZMod m) :
    Fintype.card {x : Fin (t * m) // (x.val : ZMod m) = r} = t := by
  rw [Fintype.card_congr (zmodResidueLiftEquiv m t r), Fintype.card_fin]

theorem crt_residue_iff (h q : ℕ) (hc : h.Coprime q)
    (a : ZMod h) (b : ZMod q) (x : ℕ) :
    ((x : ZMod h) = a ∧ (x : ZMod q) = b) ↔
      (x : ZMod (h * q)) = (ZMod.chineseRemainder hc).symm (a, b) := by
  constructor
  · intro hx
    apply (ZMod.chineseRemainder hc).injective
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hx
  · intro hx
    have hh := congrArg (ZMod.chineseRemainder hc) hx
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hh

def crtLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t :=
  (Equiv.subtypeEquivRight fun (x : Fin (t * (h * q))) => crt_residue_iff h q hc a b x.val).trans
    (zmodResidueLiftEquiv (h * q) t ((ZMod.chineseRemainder hc).symm (a, b)))

theorem card_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (crtLiftEquiv h q t hc a b), Fintype.card_fin]

def crtVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => crtLiftEquiv h q t hc (a i) (b i))

theorem card_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (crtVectorLiftEquiv h q t d hc a b)]
  simp

def intIntervalEquiv (N : ℕ) (s : ℤ) : Fin N ≃ Set.Ico s (s + N) where
  toFun x := ⟨s + x.val, by
    constructor
    · omega
    · have hx := x.is_lt
      omega⟩
  invFun x := ⟨(x.val - s).toNat, by
    rcases x.property with ⟨hx0, hx1⟩
    omega⟩
  left_inv x := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    rcases x.property with ⟨hx0, hx1⟩
    dsimp
    omega

def intCRTLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t := by
  let e := (intIntervalEquiv (t * (h * q)) s).subtypeEquiv
    (p := fun x => (x.val : ZMod h) = a - (s : ZMod h) ∧
      (x.val : ZMod q) = b - (s : ZMod q))
    (q := fun x => (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b)
    (by
      intro x
      change ((x.val : ZMod h) = a - (s : ZMod h) ∧
        (x.val : ZMod q) = b - (s : ZMod q)) ↔
        (((s + x.val : ℤ) : ZMod h) = a ∧ ((s + x.val : ℤ) : ZMod q) = b)
      simp only [eq_sub_iff_add_eq, Int.cast_add, Int.cast_natCast]
      simp only [add_comm])
  exact e.symm.trans (crtLiftEquiv h q t hc (a - (s : ZMod h)) (b - (s : ZMod q)))

theorem card_int_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (intCRTLiftEquiv h q t hc s a b), Fintype.card_fin]

def intCRTVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => intCRTLiftEquiv h q t hc (s i) (a i) (b i))

theorem card_int_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (intCRTVectorLiftEquiv h q t d hc s a b)]
  simp

theorem card_int_crt_vector_lifts_of_dvd (h q N d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hN : h * q ∣ N) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + N) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} =
      (N / (h * q)) ^ d := by
  have heq : N / (h * q) * (h * q) = N := Nat.div_mul_cancel hN
  have H := card_int_crt_vector_lifts h q (N / (h * q)) d hc s a b
  rw [heq] at H
  exact H

theorem int_crt_vector_lifts_nonempty (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (ht : 0 < t) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Nonempty
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} :=
  ⟨(intCRTVectorLiftEquiv h q t d hc s a b).symm (fun _ => ⟨0, ht⟩)⟩

end Problem355.CRT

end

end OAI
end

section -- MOD CONDITIONALSAMPLES
namespace OAI

namespace Problem355.ConditionalSamples

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def productWeight (μ : α → ℝ) (x : ι → α) : ℝ := ∏ i, μ (x i)

lemma sum_productWeight (μ : α → ℝ) (hμ : ∑ a, μ a = 1) :
    ∑ x : ι → α, productWeight μ x = 1 := by
  classical
  have h := (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ a => μ a)).symm
  simpa [productWeight, hμ] using h

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_nonneg (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (x : ι → α) :
    0 ≤ productWeight μ x :=
  Finset.prod_nonneg fun i _ => hμ (x i)

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_split (μ : α → ℝ) (p : ι → Prop) [DecidablePred p]
    (x : ι → α) : productWeight μ x =
      productWeight μ (fun i : {i // p i} => x i) *
        productWeight μ (fun i : {i // ¬p i} => x i) := by
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun i => μ (x i))).symm

lemma sum_productWeight_restrict (μ : α → ℝ) (hμ : ∑ a, μ a = 1)
    (p : ι → Prop) [DecidablePred p] (F : ({i // p i} → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
      ∑ y : {i // p i} → α, productWeight μ y * F y := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ : ι => α)
  calc
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
        ∑ yz : ({i // p i} → α) × ({i // ¬p i} → α),
          (productWeight μ yz.1 * productWeight μ yz.2) * F yz.1 := by
      apply Fintype.sum_equiv e
      intro x
      rw [productWeight_split μ p x]
      rfl
    _ = ∑ y : {i // p i} → α, productWeight μ y * F y := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ z : {i // ¬p i} → α,
            (productWeight μ y * productWeight μ z) * F y) =
            ∑ z : {i // ¬p i} → α,
              (productWeight μ y * F y) * productWeight μ z := by
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = productWeight μ y * F y := by
          rw [← Finset.mul_sum, sum_productWeight μ hμ, mul_one]

lemma sum_productWeight_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : α → ℝ) (hμ : ∑ a, μ a = 1) (e : κ → ι)
    (he : Function.Injective e) (F : (κ → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (x ∘ e)) =
      ∑ y : κ → α, productWeight μ y * F y := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype _
  let er : κ ≃ Set.range e := Equiv.ofInjective e he
  let ar := Equiv.piCongrLeft (fun _ : Set.range e => α) er
  have hrestrict := sum_productWeight_restrict μ hμ
    (fun i => i ∈ Set.range e) (fun y => F (fun j => y (er j)))
  change (∑ x : ι → α, productWeight μ x * F (x ∘ e)) = _ at hrestrict
  rw [hrestrict]
  apply Fintype.sum_equiv ar.symm
  intro y
  have hprod : productWeight μ y = productWeight μ (ar.symm y) := by
    exact (er.prod_comp (fun i => μ (y i))).symm
  rw [hprod]
  rfl

variable {Θ : Type*}

def sharedWeight (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (z : Θ × (ι → α)) : ℝ :=
  ρ z.1 * productWeight (μ z.1) z.2

omit [Fintype α] [DecidableEq ι] in
lemma sharedWeight_nonneg (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hμ : ∀ θ a, 0 ≤ μ θ a) (z : Θ × (ι → α)) :
    0 ≤ sharedWeight ρ μ z :=
  mul_nonneg (hρ z.1) (productWeight_nonneg (μ z.1) (hμ z.1) z.2)

lemma sum_sharedWeight [Fintype Θ] (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∑ θ, ρ θ = 1) (hμ : ∀ θ, ∑ a, μ θ a = 1) :
    ∑ z : Θ × (ι → α), sharedWeight ρ μ z = 1 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_productWeight _ (hμ _), mul_one]
  exact hρ

lemma shared_marginal [Fintype Θ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    (e : κ → ι) (he : Function.Injective e) (F : Θ → (κ → α) → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 ∘ e)) =
      ∑ z : Θ × (κ → α), sharedWeight ρ μ z * F z.1 z.2 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [sum_productWeight_comp (μ θ) (hμ θ) e he (F θ)]

lemma shared_pair_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j : ι} (hij : i ≠ j) (F : Θ → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j)) =
      ∑ z : Θ × (Fin 2 → α), sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) := by
  have he : Function.Injective (![i, j] : Fin 2 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j] : Fin 2 → ι) he
    (fun θ x => F θ (x 0) (x 1))

lemma shared_triple_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Θ → α → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j) (z.2 k)) =
      ∑ z : Θ × (Fin 3 → α),
        sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) (z.2 2) := by
  have he : Function.Injective (![i, j, k] : Fin 3 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j, k] : Fin 3 → ι) he
    (fun θ x => F θ (x 0) (x 1) (x 2))

end
end Problem355.ConditionalSamples

end OAI
end

section -- MOD DIGITUNIQUENESS
namespace OAI

namespace Problem355.Digits

theorem take_eq_of_ofDigits_mod_eq {b j : ℕ} (hb : 1 < b)
    {A B : List ℕ} (hlen : A.length = B.length)
    (hA : ∀ a ∈ A, a < b) (hB : ∀ a ∈ B, a < b)
    (hmod : Nat.ofDigits b A % b ^ j = Nat.ofDigits b B % b ^ j) :
    A.take j = B.take j := by
  apply Nat.ofDigits_inj_of_len_eq hb
  · simp [hlen]
  · exact fun a ha => hA a (List.mem_of_mem_take ha)
  · exact fun a ha => hB a (List.mem_of_mem_take ha)
  · simpa only [Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) A hA,
      Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) B hB] using hmod

theorem ofDigits_ofFn_eq_sum (b : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    Nat.ofDigits b (List.ofFn d) = ∑ i : Fin k, d i * b ^ i.val := by
  simp [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn]

theorem initial_digits_eq_of_sum_mod_eq {b k j : ℕ} (hb : 1 < b)
    {d e : Fin k → ℕ} (hd : ∀ i, d i < b) (he : ∀ i, e i < b)
    (hmod : (∑ i : Fin k, d i * b ^ i.val) % b ^ j =
      (∑ i : Fin k, e i * b ^ i.val) % b ^ j) :
    ∀ i : Fin k, i.val < j → d i = e i := by
  have htake : (List.ofFn d).take j = (List.ofFn e).take j := by
    apply take_eq_of_ofDigits_mod_eq hb (by simp)
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hd i
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact he i
    · simpa only [ofDigits_ofFn_eq_sum] using hmod
  intro i hi
  have hget := congrArg (fun l : List ℕ => l[i.val]?) htake
  simpa [List.getElem?_take, hi] using hget

theorem card_residue_fiber_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card
      ≤ Fintype.card X ^ k := by
  classical
  let tail : (Fin (j + k) → X) → (Fin k → X) :=
    fun x i => x (Fin.natAdd j i)
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r))
    (t := Finset.univ) tail (by intro x hx; exact Finset.mem_univ _)
  have htail : Set.InjOn tail
      ↑(Finset.univ.filter (fun x : Fin (j + k) → X =>
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)) := by
    intro x hx y hy hxy
    have hmod :
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j =
        (∑ i : Fin (j + k), (digit i (y i)).val * b ^ i.val) % b ^ j :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hfirst := initial_digits_eq_of_sum_mod_eq hb
      (fun i => (digit i (x i)).isLt) (fun i => (digit i (y i)).isLt) hmod
    funext i
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · apply hinj (Fin.castAdd k u)
      apply Fin.ext
      exact hfirst (Fin.castAdd k u) u.isLt
    · exact congrFun hxy v
  simpa using hcard htail

theorem card_residue_fiber_mul_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card *
        Fintype.card X ^ j ≤ Fintype.card X ^ (j + k) := by
  classical
  calc
    _ ≤ Fintype.card X ^ k * Fintype.card X ^ j :=
      Nat.mul_le_mul_right _ (card_residue_fiber_le hb digit hinj r)
    _ = _ := by rw [← pow_add, Nat.add_comm k j]

theorem residue_fiber_fraction_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b) (hX : 0 < Fintype.card X)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    ((Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card : ℝ) /
        (Fintype.card X : ℝ) ^ (j + k) ≤ 1 / (Fintype.card X : ℝ) ^ j := by
  classical
  have hX' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  apply (div_le_div_iff₀ (pow_pos hX' _) (pow_pos hX' _)).2
  simp only [one_mul]
  exact_mod_cast card_residue_fiber_mul_le hb digit hinj r

end Problem355.Digits

end OAI
end

section -- MOD DIGITUNITS
namespace OAI

namespace Problem355.DigitUnits

open scoped BigOperators

def baseValue (B k : ℕ) (digit : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, digit i * B ^ i

lemma baseValue_succ (B k : ℕ) (digit : ℕ → ℕ) :
    baseValue B (k + 1) digit =
      digit 0 + B * baseValue B k (fun i => digit (i + 1)) := by
  unfold baseValue
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma baseValue_mod (B k : ℕ) (digit : ℕ → ℕ) (hk : 0 < k) :
    baseValue B k digit % B = digit 0 % B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [baseValue_succ]
  simp

theorem baseValue_isUnit {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : ℕ → ℕ) (hzero : 0 < digit 0) (hsmall : digit 0 < B) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hk).2
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  rw [baseValue_mod B k digit hk, Nat.mod_eq_of_lt hsmall] at hm
  omega

theorem baseValue_isUnit_of_digit_bounds {B k L : ℕ} (hB : B.Prime)
    (hk : 0 < k) (hLB : L < B) (digit : ℕ → ℕ)
    (hdigit : ∀ i < k, 1 ≤ digit i ∧ digit i ≤ L) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  exact baseValue_isUnit hB hk digit (hdigit 0 hk).1
    (lt_of_le_of_lt (hdigit 0 hk).2 hLB)

lemma count_mod_period {r a : ℕ} (ha : a < r) :
    Nat.count (fun n => n % r = a) r = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range r).filter (fun n => n % r = a) = {a} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, he⟩
      simpa [Nat.mod_eq_of_lt hn] using he
    · rintro rfl
      exact ⟨ha, Nat.mod_eq_of_lt ha⟩
  rw [hset]
  simp

lemma count_mod_mul {r a : ℕ} (ha : a < r) (m : ℕ) :
    Nat.count (fun n => n % r = a) (r * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [count_mod_period ha]

theorem card_positive_residue_fiber {r a : ℕ} (ha : a < r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n => n % r = a)).card = m := by
  have hperiod : Function.Periodic (fun n : ℕ => n % r = a) (r * m) := by
    intro n
    simp [Nat.add_mod]
  have hinterval : Finset.Icc 1 (r * m) = Finset.Ico 1 (1 + r * m) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval, Nat.filter_Ico_card_eq_of_periodic 1 (r * m)
    (fun n => n % r = a) hperiod, count_mod_mul ha]

theorem card_positive_residue_fiber_pow {r a : ℕ} (ha : a < r) :
    ((Finset.Icc 1 (r ^ 10)).filter (fun n => n % r = a)).card = r ^ 9 := by
  rw [show r ^ 10 = r * r ^ 9 by ring]
  exact card_positive_residue_fiber ha (r ^ 9)

theorem card_positive_zmod_fiber {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)).card = m := by
  have heq (n : ℕ) : (n : ZMod r) = a ↔ n % r = a.val := by
    constructor
    · intro h
      simpa using congrArg ZMod.val h
    · intro h
      apply ZMod.val_injective r
      simpa using h
  simp_rw [heq]
  exact card_positive_residue_fiber a.val_lt m

def digitFiber (r m : ℕ) (a : ZMod r) : Finset ℕ :=
  (Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)

noncomputable def digitFiberEquiv {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    Fin m ≃ ↥(digitFiber r m a) :=
  (Fintype.equivFinOfCardEq (by
    exact (Fintype.card_coe (digitFiber r m a)).trans (card_positive_zmod_fiber a m))).symm

lemma digitFiberEquiv_bounds {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) (i : Fin m) :
    1 ≤ (digitFiberEquiv a m i).val ∧ (digitFiberEquiv a m i).val ≤ r * m ∧
      ((digitFiberEquiv a m i).val : ZMod r) = a := by
  have h := (digitFiberEquiv a m i).property
  simpa only [digitFiber, Finset.mem_filter, Finset.mem_Icc, and_assoc] using h

end Problem355.DigitUnits

end OAI
end

section -- MOD DIVIDINGPIVOT
namespace OAI

namespace Problem355.DividingPivot

variable {R : Type*} [CommRing R]

def lowerShear (t : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; -t, 1]
  inv := !![1, 0; t, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

def upperShear (s : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, -s; 0, 1]
  inv := !![1, s; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem reduce_dividing_pivot (C : Matrix (Fin 2) (Fin 2) R) (s t : R)
    (hs : C 0 1 = C 0 0 * s) (ht : C 1 0 = t * C 0 0) :
    (lowerShear t : Matrix (Fin 2) (Fin 2) R) * C *
      (upperShear s : Matrix (Fin 2) (Fin 2) R) =
        Matrix.diagonal ![C 0 0, C 1 1 - t * C 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, hs, ht]
  ring

theorem divides_remaining_pivot (C : Matrix (Fin 2) (Fin 2) R) (t : R)
    (hb : C 0 0 ∣ C 0 1) (hd : C 0 0 ∣ C 1 1) :
    C 0 0 ∣ C 1 1 - t * C 0 1 :=
  dvd_sub hd (dvd_mul_of_dvd_right hb t)

theorem undo_reduction {M : Type*} [Monoid M] (P Q : Mˣ) (C D : M)
    (h : (P : M) * C * (Q : M) = D) :
    C = (P⁻¹ : Mˣ) * D * (Q⁻¹ : Mˣ) := by
  rw [← h]
  simp [← mul_assoc]

theorem exists_dividing_pivot_factorization (C : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i j, C 0 0 ∣ C i j) :
    ∃ (d : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      C 0 0 ∣ d ∧
      C = (P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] *
        (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨s, hs⟩ := h 0 1
  obtain ⟨t, ht⟩ := h 1 0
  refine ⟨C 1 1 - t * C 0 1, (lowerShear t)⁻¹, (upperShear s)⁻¹,
    divides_remaining_pivot C t (h 0 1) (h 1 1), ?_⟩
  exact undo_reduction _ _ _ _
    (reduce_dividing_pivot C s t hs (by simpa [mul_comm] using ht))

end Problem355.DividingPivot

end OAI
end

section -- MOD LATTICECOORDINATES
namespace OAI

namespace Problem355.LatticeCoordinates

open scoped BigOperators
open Matrix

variable {n : Type*} [finiteIndex : Fintype n] [decidableIndex : DecidableEq n]

theorem relIndex_nsmul_mem_span {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (Λ : Submodule ℤ (n → ℝ)) {u : n → ℝ} (hu : u ∈ Λ) :
    (Submodule.span ℤ (Set.range V)).toAddSubgroup.relIndex Λ.toAddSubgroup • u ∈
      Submodule.span ℤ (Set.range V) := by
  exact (Submodule.span ℤ (Set.range V)).toAddSubgroup.nsmul_relIndex_mem hu

theorem exists_integer_coordinates_of_mem_span {n : Type*} [Fintype n] [DecidableEq n] (V A : Matrix n n ℝ) (m : ℕ)
    (hA : ∀ i, m • A i ∈ Submodule.span ℤ (Set.range V)) :
    ∃ Q : Matrix n n ℤ, Q.map (Int.castRingHom ℝ) * V = (m : ℝ) • A := by
  classical
  choose Q hQ using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hA i)
  refine ⟨Matrix.of Q, ?_⟩
  ext i j
  have h := congrFun (hQ i) j
  simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, nsmul_eq_mul,
    zsmul_eq_mul] using h

theorem exists_integer_coordinates (V A : Matrix n n ℝ)
    (Λ : Submodule ℤ (n → ℝ)) (hA : ∀ i, A i ∈ Λ) :
    ∃ Q : Matrix n n ℤ, Q.map (Int.castRingHom ℝ) * V =
      ((Submodule.span ℤ (Set.range V)).toAddSubgroup.relIndex
        Λ.toAddSubgroup : ℝ) • A := by
  apply exists_integer_coordinates_of_mem_span
  intro i
  exact relIndex_nsmul_mem_span V Λ (hA i)

theorem coordinates_eq_scaled_mul_inv (V A : Matrix n n ℝ) (m : ℝ)
    (hV : V.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) :
    Q.map (Int.castRingHom ℝ) = m • (A * V⁻¹) := by
  have h := congrArg (fun M : Matrix n n ℝ => M * V⁻¹) hQ
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV),
    Matrix.smul_mul] using h

theorem coordinates_det (V A : Matrix n n ℝ) (m : ℝ)
    (hV : V.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) :
    (Q.det : ℝ) = m ^ Fintype.card n * A.det / V.det := by
  apply (eq_div_iff hV).mpr
  have h := congrArg Matrix.det hQ
  have hcast : (Q.map (Int.castRingHom ℝ)).det = (Q.det : ℝ) := by
    exact ((Int.castRingHom ℝ).map_det Q).symm
  rw [Matrix.det_mul, hcast, Matrix.det_smul] at h
  exact h

theorem coordinates_injective {n : Type*} [Fintype n] [DecidableEq n] (V A A' : Matrix n n ℝ) (m : ℝ)
    (hm : m ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hQ' : Q.map (Int.castRingHom ℝ) * V = m • A') : A = A' := by
  have h : m • A = m • A' := hQ.symm.trans hQ'
  exact (smul_right_injective _ hm) h

theorem abs_det_le_factorial_prod (V : Matrix n n ℝ) (R : n → ℝ)
    (hV : ∀ i j, |V i j| ≤ R i) :
    |V.det| ≤ (Nat.factorial (Fintype.card n) : ℝ) * ∏ i, R i := by
  calc
    |V.det| = ‖∑ σ : Equiv.Perm n, σ.sign • ∏ i, V (σ i) i‖ := by
      rw [← Matrix.det_apply, Real.norm_eq_abs]
    _ ≤ ∑ σ : Equiv.Perm n, ‖σ.sign • ∏ i, V (σ i) i‖ :=
      norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, |V (σ i) i| := by
      simp only [norm_units_zsmul, norm_prod, Real.norm_eq_abs]
    _ ≤ ∑ σ : Equiv.Perm n, ∏ i, R i := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [← Equiv.prod_comp σ R]
      exact Finset.prod_le_prod₀ (fun i hi => abs_nonneg _) (fun i hi => hV (σ i) i)
    _ = (Nat.factorial (Fintype.card n) : ℝ) * ∏ i, R i := by
      simp [Fintype.card_perm]

theorem coordinate_abs_bound (V : Matrix n n ℝ) (α u : n → ℝ)
    (R : n → ℝ) (X : ℝ) (hV : V.det ≠ 0)
    (hR : ∀ i j, |V i j| ≤ R i) (hu : ∀ j, |u j| ≤ X)
    (hα : ∑ i, α i • V i = u) (j : n) :
    |α j| ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X *
      ∏ i ∈ Finset.univ.erase j, R i) / |V.det| := by
  have hdet : (V.updateRow j u).det = α j * V.det := by
    rw [← hα, Matrix.det_updateRow_sum, smul_eq_mul]
  have hbound := abs_det_le_factorial_prod (V.updateRow j u) (Function.update R j X) ?_
  · rw [hdet, abs_mul, Finset.prod_update_of_mem (Finset.mem_univ j)] at hbound
    apply (le_div_iff₀ (abs_pos.mpr hV)).mpr
    simpa [Finset.sdiff_singleton_eq_erase, mul_assoc] using hbound
  · intro i k
    by_cases hi : i = j
    · subst i
      simpa using hu k
    · simpa [Matrix.updateRow_ne hi, Function.update_of_ne hi] using hR i k

theorem coordinate_abs_bound_of_product_bound
    (V : Matrix n n ℝ) (α u R : n → ℝ) (X C : ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hu : ∀ j, |u j| ≤ X) (hX : 0 ≤ X)
    (hα : ∑ i, α i • V i = u) (j : n) (hRj : 0 < R j)
    (hprod : (∏ i, R i) ≤ C * |V.det|) :
    |α j| ≤ (Nat.factorial (Fintype.card n) : ℝ) * C * X / R j := by
  have hd : 0 < |V.det| := abs_pos.mpr hV
  have hp : (∏ i ∈ Finset.univ.erase j, R i) / |V.det| ≤ C / R j := by
    apply (div_le_div_iff₀ hd hRj).mpr
    calc
      (∏ i ∈ Finset.univ.erase j, R i) * R j = ∏ i, R i := by
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      _ ≤ C * |V.det| := hprod
  calc
    |α j| ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X *
        ∏ i ∈ Finset.univ.erase j, R i) / |V.det| :=
      coordinate_abs_bound V α u R X hV hR hu hα j
    _ = ((Nat.factorial (Fintype.card n) : ℝ) * X) *
        ((∏ i ∈ Finset.univ.erase j, R i) / |V.det|) := by ring
    _ ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X) * (C / R j) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) hX)
    _ = (Nat.factorial (Fintype.card n) : ℝ) * C * X / R j := by ring

theorem integer_coordinates_entry_bound
    (V A : Matrix n n ℝ) (Q : Matrix n n ℤ) (m X C : ℝ) (R : n → ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hA : ∀ i j, |A i j| ≤ X) (hX : 0 ≤ X)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hprod : (∏ i, R i) ≤ C * |V.det|) (i j : n) (hRj : 0 < R j) :
    |(Q i j : ℝ)| ≤
      (Nat.factorial (Fintype.card n) : ℝ) * C * (|m| * X) / R j := by
  apply coordinate_abs_bound_of_product_bound V (fun k => (Q i k : ℝ))
    ((m • A) i) R (|m| * X) C hV hR _ (mul_nonneg (abs_nonneg _) hX)
    _ j hRj hprod
  · intro k
    change |m * A i k| ≤ |m| * X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA i k) (abs_nonneg _)
  · ext k
    have h := congrFun (congrFun hQ i) k
    simpa [Matrix.mul_apply, Matrix.map_apply] using h

theorem exists_coordinate_family (V : Matrix n n ℝ) (m : ℝ) (hm : m ≠ 0)
    (S : Finset (Matrix n n ℝ))
    (hS : ∀ A ∈ S, ∃ Q : Matrix n n ℤ,
      Q.map (Int.castRingHom ℝ) * V = m • A) :
    ∃ T : Finset (Matrix n n ℤ), T.card = S.card ∧
      (∀ Q ∈ T, ∃ A ∈ S, Q.map (Int.castRingHom ℝ) * V = m • A) ∧
      (∀ A ∈ S, ∃ Q ∈ T, Q.map (Int.castRingHom ℝ) * V = m • A) := by
  classical
  choose f hf using fun A : S => hS A A.property
  have hinj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply coordinates_injective V A B m hm (f A) (hf A)
    rw [h]
    exact hf B
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro Q hQ
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨A, A.property, hf A⟩
  · intro A hA
    exact ⟨f ⟨A, hA⟩, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_univ _, rfl⟩,
      hf ⟨A, hA⟩⟩

theorem coordinates_det_ne_zero (V A : Matrix n n ℝ) (m : ℝ)
    (hm : m ≠ 0) (hA : A.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) : Q.det ≠ 0 := by
  intro hzero
  have h := congrArg Matrix.det hQ
  have hcast : (Q.map (Int.castRingHom ℝ)).det = (Q.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det Q).symm
  rw [Matrix.det_mul, hcast, hzero, Int.cast_zero, zero_mul, Matrix.det_smul] at h
  exact (mul_ne_zero (pow_ne_zero _ hm) hA) h.symm

theorem euclidean_norm_le_of_coord_bound {n : Type*} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℝ n) (B : ℝ)
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ Real.sqrt (Fintype.card n) * B := by
  have hsum : (∑ i, ‖v i‖ ^ 2) ≤ (Fintype.card n : ℝ) * B ^ 2 := by
    calc
      (∑ i, ‖v i‖ ^ 2) ≤ ∑ _i : n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card n : ℝ) * B ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤
        Real.sqrt ((Fintype.card n : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card n) * B := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

theorem integer_coordinates_column_bound
    (V A : Matrix n n ℝ) (Q : Matrix n n ℤ) (m X C : ℝ) (R : n → ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hA : ∀ i j, |A i j| ≤ X) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hprod : (∏ i, R i) ≤ C * |V.det|) (j : n) (hRj : 0 < R j) :
    ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ n)‖ ≤
      Real.sqrt (Fintype.card n) *
        ((Nat.factorial (Fintype.card n) : ℝ) * C * (|m| * X) / R j) := by
  apply euclidean_norm_le_of_coord_bound
  · positivity
  · intro i
    exact integer_coordinates_entry_bound V A Q m X C R hV hR hA hX hQ hprod i j hRj

theorem exists_fixed_det_coordinate_family
    (V : Matrix n n ℝ) (m : ℕ) (hm : 0 < m) (R : n → ℝ) (X C : ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hRpos : ∀ j, 0 < R j) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hprod : (∏ i, R i) ≤ C * |V.det|)
    (S : Finset (Matrix n n ℝ)) (hne : S.Nonempty)
    (hspan : ∀ A ∈ S, ∀ i, m • A i ∈ Submodule.span ℤ (Set.range V))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    ∃ u : ℤ, u ≠ 0 ∧ (u : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det ∧
      ∃ T : Finset (Matrix n n ℤ), T.card = S.card ∧
        ∀ Q ∈ T, Q.det = u ∧ ∀ j,
          ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ n)‖ ≤
            Real.sqrt (Fintype.card n) *
              ((Nat.factorial (Fintype.card n) : ℝ) * C * ((m : ℝ) * X) / R j) := by
  classical
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  obtain ⟨T, hcard, hforward, hback⟩ := exists_coordinate_family V (m : ℝ) hmR S
    (fun A hA => exists_integer_coordinates_of_mem_span V A m (hspan A hA))
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨Q₀, hQ₀, hcoord₀⟩ := hback A₀ hA₀
  have ht₀ : A₀.det ≠ 0 := by rw [hdet A₀ hA₀]; exact ht
  have hdet₀ : (Q₀.det : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det := by
    simpa [hdet A₀ hA₀] using coordinates_det V A₀ (m : ℝ) hV Q₀ hcoord₀
  refine ⟨Q₀.det, coordinates_det_ne_zero V A₀ (m : ℝ) hmR ht₀ Q₀ hcoord₀,
    hdet₀, T, hcard, ?_⟩
  intro Q hQ
  obtain ⟨A, hA, hcoord⟩ := hforward Q hQ
  constructor
  · have hdetQ : (Q.det : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det := by
      simpa [hdet A hA] using coordinates_det V A (m : ℝ) hV Q hcoord
    exact_mod_cast hdetQ.trans hdet₀.symm
  · intro j
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)] using
      integer_coordinates_column_bound V A Q (m : ℝ) X C R hV hR
        (hbound A hA) hX hC hcoord hprod j (hRpos j)

end Problem355.LatticeCoordinates

end OAI
end

section -- MOD PLANECOVOLUME
namespace OAI

noncomputable section

namespace Problem355.Lattice

open Module MeasureTheory
open scoped BigOperators Matrix

theorem covolume_sq_eq_det_gram
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L ^ 2 = (Matrix.gram ℝ (fun i => (b i : E))).det := by
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [Measure.real, o.volume_parallelepiped]
  have hcov := ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis
  rw [hvol, mul_one] at hcov
  rw [hcov, sq_abs, Matrix.gram_eq_conjTranspose_mul o,
    Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [Basis.det_apply, pow_two, star_trivial]
  rfl

theorem covolume_eq_sqrt_det_gram
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  rw [← covolume_sq_eq_det_gram L b o, Real.sqrt_sq (ZLattice.covolume_pos L volume).le]

theorem normal_smul_cross_eq_det_smul
    (u v w y : Fin 3 → ℝ)
    (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) :
    (y ⬝ᵥ w) • (u ⨯₃ v) = (Matrix.det ![u, v, w]) • y := by
  have hz : (u ⨯₃ v) ⨯₃ y = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hu, hv, zero_smul, zero_smul, sub_self]
  have h := cross_cross_eq_smul_sub_smul (u ⨯₃ v) y w
  rw [hz] at h
  have ht : (u ⨯₃ v) ⬝ᵥ w = Matrix.det ![u, v, w] := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]
  have hzero : (Matrix.det ![u, v, w]) • y - (y ⬝ᵥ w) • (u ⨯₃ v) = 0 := by
    simpa only [map_zero, LinearMap.zero_apply, ht] using h.symm
  exact (sub_eq_zero.mp hzero).symm

theorem cross_norm_eq_abs_det_mul_norm_div
    (u v w y : Fin 3 → ℝ)
    (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) (hg : y ⬝ᵥ w ≠ 0) :
    ‖WithLp.toLp 2 (u ⨯₃ v)‖ =
      |Matrix.det ![u, v, w]| * ‖WithLp.toLp 2 y‖ / |y ⬝ᵥ w| := by
  have hn := congrArg (fun z : Fin 3 → ℝ => ‖WithLp.toLp 2 z‖)
    (normal_smul_cross_eq_det_smul u v w y hu hv)
  have hnorm : |y ⬝ᵥ w| * ‖WithLp.toLp 2 (u ⨯₃ v)‖ =
      |Matrix.det ![u, v, w]| * ‖WithLp.toLp 2 y‖ := by
    simpa only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs] using hn
  apply (eq_div_iff (abs_ne_zero.mpr hg)).2
  simpa only [mul_comm] using hnorm

theorem det_gram_pair_eq_cross_norm_sq
    (u v : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.gram ℝ ![u, v]).det =
      ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 := by
  rw [Matrix.det_fin_two, ← real_inner_self_eq_norm_sq]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross]
  rw [dotProduct_comm v.ofLp u.ofLp]

theorem covolume_eq_cross_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L) (o : OrthonormalBasis (Fin 2) ℝ E)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ZLattice.covolume L =
      ‖WithLp.toLp 2 ((f (b 0)).ofLp ⨯₃ (f (b 1)).ofLp)‖ := by
  apply (sq_eq_sq₀ (ZLattice.covolume_pos L volume).le (norm_nonneg _)).mp
  rw [covolume_sq_eq_det_gram L b o, ← det_gram_pair_eq_cross_norm_sq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.gram_apply, f.inner_map_map]

theorem covolume_eq_abs_det_mul_norm_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w y : Fin 3 → ℝ)
    (h0 : (f (b 0)).ofLp ⬝ᵥ y = 0)
    (h1 : (f (b 1)).ofLp ⬝ᵥ y = 0) (hg : y ⬝ᵥ w ≠ 0) :
    ZLattice.covolume L =
      |Matrix.det ![(f (b 0)).ofLp, (f (b 1)).ofLp, w]| *
        ‖WithLp.toLp 2 y‖ / |y ⬝ᵥ w| := by
  have hdim : finrank ℝ E = 2 := by
    simpa using finrank_eq_card_basis (b.ofZLatticeBasis ℝ)
  let o := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  rw [covolume_eq_cross_norm L b o f]
  exact cross_norm_eq_abs_det_mul_norm_div _ _ w y h0 h1 hg

theorem covolume_eq_index_mul_norm_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w y : Fin 3 → ℝ) (I g : ℝ)
    (h0 : (f (b 0)).ofLp ⬝ᵥ y = 0)
    (h1 : (f (b 1)).ofLp ⬝ᵥ y = 0)
    (hI : |Matrix.det ![(f (b 0)).ofLp, (f (b 1)).ofLp, w]| = I)
    (hg : y ⬝ᵥ w = g) (hgpos : 0 < g) :
    ZLattice.covolume L = I * ‖WithLp.toLp 2 y‖ / g := by
  rw [covolume_eq_abs_det_mul_norm_div L b f w y h0 h1
    (by rw [hg]; exact ne_of_gt hgpos), hI, hg, abs_of_pos hgpos]

theorem abs_det_int_basis_eq_index
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℤ)) (b : Basis ι ℤ L) :
    |(Matrix.of (fun i j => ((b i : ι → ℤ) j : ℝ))).det| =
      (L.toAddSubgroup.index : ℝ) := by
  have h : L.toAddSubgroup.index =
      (Matrix.of (fun i => (b i : ι → ℤ))).det.natAbs := by
    simpa only [Pi.basisFun_det_apply] using
      AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) L.toAddSubgroup b
  rw [h, Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  rfl

theorem abs_det_sum_basis_eq_index
    (L : Submodule ℤ (Fin 3 → ℤ)) (b : Basis (Fin 2 ⊕ Unit) ℤ L) :
    |(Matrix.det ![(fun j => ((b (Sum.inl 0) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b (Sum.inl 1) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b (Sum.inr ()) : Fin 3 → ℤ) j : ℝ))])| =
        (L.toAddSubgroup.index : ℝ) := by
  let e : Fin 2 ⊕ Unit ≃ Fin 3 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have h := abs_det_int_basis_eq_index L (b.reindex e)
  convert h using 1
  congr 2
  ext i j
  fin_cases i <;> simp [e, Basis.reindex_apply, finSumFinEquiv, Fin.addCases]

theorem euclidean_covolume_eq_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) :
    ZLattice.covolume L = |(Matrix.of (fun i => (b i : EuclideanSpace ℝ ι).ofLp)).det| := by
  let o := EuclideanSpace.basisFun ι ℝ
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [Measure.real, o.volume_parallelepiped]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis, hvol, mul_one]
  congr 1
  rw [Basis.det_apply]
  change (Matrix.of (fun i j => (b j : EuclideanSpace ℝ ι).ofLp i)).det = _
  exact Matrix.det_transpose _

end Problem355.Lattice

end

end OAI
end

section -- MOD PLANEFUNCTIONAL
namespace OAI

noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

theorem exists_kernel_dot_eq_one (x d : ι → K) (hx : x ≠ 0)
    (hd : ¬ ∃ a : K, d = a • x) :
    ∃ v : ι → K, dotProduct x v = 0 ∧ dotProduct d v = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ (d i / x i) * x j := by
    by_contra! h
    apply hd
    refine ⟨d i / x i, ?_⟩
    funext j
    exact h j
  let u : ι → K := Pi.single j 1 - (x j / x i) • Pi.single i 1
  have hxu : dotProduct x u = 0 := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi, sub_self]
  have hduval : dotProduct d u = d j - (d i / x i) * x j := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hdu : dotProduct d u ≠ 0 := by
    rw [hduval]
    exact sub_ne_zero.mpr hj
  refine ⟨(dotProduct d u)⁻¹ • u, ?_, ?_⟩
  · rw [dotProduct_smul, hxu, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdu]

def modularDotHom (q : ℕ) (d : ι → ZMod q) : (ι → ℤ) →+ ZMod q where
  toFun u := dotProduct d (fun i => (u i : ZMod q))
  map_zero' := by simp [dotProduct]
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, mul_add, Finset.sum_add_distrib]

theorem modularDot_surjective_of_plane_surjective (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    Function.Surjective ((modularDotHom q d).comp L.subtype) := by
  obtain ⟨v, hxv, hdv⟩ := exists_kernel_dot_eq_one x d hx hd
  intro a
  have hxa : dotProduct x (a • v) = 0 := by
    rw [dotProduct_smul, hxv, smul_zero]
  obtain ⟨w, hw⟩ := hL (a • v) hxa
  refine ⟨w, ?_⟩
  change dotProduct d (fun i => ((w : ι → ℤ) i : ZMod q)) = a
  simp only [hw]
  rw [dotProduct_smul, hdv, smul_eq_mul, mul_one]

theorem modular_equation_index (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    (((modularDotHom q d).comp L.subtype).ker).index = q := by
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr
      (modularDot_surjective_of_plane_surjective q x d hx hd L hL),
    AddSubgroup.card_top]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card q

end Problem355.PlaneFunctional

end

end OAI
end

section -- MOD SAMPLEUPPER
namespace OAI

namespace Problem355.Parameters

lemma sqrt_cube_div_le_square {N tau : ℝ} (hN : 1 ≤ N) (htau : 1 ≤ tau) :
    Real.sqrt (N ^ 3 / tau) ≤ N ^ 2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg N, ?_⟩
  calc
    N ^ 3 / tau ≤ N ^ 3 := div_le_self (by positivity) htau
    _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    _ = (N ^ 2) ^ 2 := by ring

lemma sample_size_le_nat_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ r ^ (100000 * k) := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  calc
    n ≤ r * Real.sqrt (N ^ 3 / tau) := hsample
    _ ≤ r * N ^ 2 := mul_le_mul_of_nonneg_left (sqrt_cube_div_le_square hN htau) hr0
    _ ≤ r * (r ^ (31620 * k)) ^ 2 := by gcongr
    _ = r ^ (63240 * k + 1) := by
      rw [← pow_mul]
      have he : 31620 * k * 2 = 63240 * k := by omega
      rw [he, pow_succ]
      ring
    _ ≤ r ^ (100000 * k) := pow_le_pow_right₀ hr (by omega)

lemma sample_size_le_real_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ Real.rpow r (100000 * (k : ℝ)) := by
  have he : (100000 : ℝ) * (k : ℝ) = ((100000 * k : ℕ) : ℝ) := by norm_cast
  simp only [Real.rpow_eq_pow]
  rw [he, Real.rpow_natCast]
  exact sample_size_le_nat_power hr hN htau hk hbox hsample

end Problem355.Parameters

end OAI
end

section -- MOD SAMPLINGERRORS
namespace OAI

namespace Problem355.SamplingErrors

lemma log_bound_of_polynomial_bound {r N : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hN1 : 1 ≤ N) (hN : N ≤ r ^ m) :
    0 ≤ Real.log (2 * N) ∧ Real.log (2 * N) ≤ (m + 1 : ℝ) * r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN1
  have hlogr : Real.log r ≤ r := Real.log_le_self hr0.le
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log N ≤ (m : ℝ) * Real.log r := by
    simpa only [Real.log_pow] using Real.log_le_log hN0 hN
  constructor
  · apply Real.log_nonneg
    linarith
  · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
    have hm : (m : ℝ) * Real.log r ≤ (m : ℝ) * r :=
      mul_le_mul_of_nonneg_left hlogr (Nat.cast_nonneg m)
    nlinarith

lemma pair_error_le {r H n : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hH0 : 0 < H := hr0.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by
      gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

lemma triple_error_le {r N n τ h B L A : ℝ}
    (hr : 1 ≤ r) (hN : 0 < N) (ht : 0 < τ)
    (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hL : L ^ 2 ≤ A ^ 2 * r ^ 2) :
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤ 3 * A ^ 2 / r ^ 6 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hn' : n ^ 2 ≤ r ^ 2 * N ^ 3 / τ := (le_div_iff₀ ht).mpr hn
  calc
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤
        (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * B * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ ≤ (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * r ^ 31 * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ = 3 * A ^ 2 / r ^ 6 := by field_simp

lemma sample_le_power {r H n τ : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (ht : 1 ≤ τ) (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3) :
    n ≤ r * H ^ 15 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hH0 : 0 ≤ H := hr0.trans hH
  have hnn : n ^ 2 ≤ n ^ 2 * τ := le_mul_of_one_le_right (sq_nonneg n) ht
  have heq : (r * H ^ 15) ^ 2 = r ^ 2 * (H ^ 10) ^ 3 := by ring
  have hpos : 0 ≤ r * H ^ 15 := by positivity
  nlinarith

lemma triple_error_log_le {r H n τ h B : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m) :
    n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) ≤ 3 * (m + 1 : ℝ) ^ 2 / r ^ 6 := by
  have hH1 : 1 ≤ H := hr.trans hH
  have hN1 : 1 ≤ H ^ 10 := one_le_pow₀ hH1
  have hlog := log_bound_of_polynomial_bound hr hN1 hpoly
  apply triple_error_le hr (lt_of_lt_of_le (by norm_num) hN1)
    (lt_of_lt_of_le (by norm_num) ht) hh0 hn hh hB
  simpa only [mul_pow] using (sq_le_sq₀ hlog.1 (by positivity)).mpr hlog.2

lemma errors_small {r A Cpair Ctriple epair etriple : ℝ}
    (hr : 1 ≤ r) (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hp : epair ≤ 1 / r ^ 8) (ht : etriple ≤ 3 * A ^ 2 / r ^ 6)
    (hlarge : 4 * Cpair + 24 * Ctriple * A ^ 2 < r) :
    4 * Cpair * epair + 8 * Ctriple * etriple < 1 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr8 : r ≤ r ^ 8 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 8))
  have hr6 : r ≤ r ^ 6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 6))
  calc
    4 * Cpair * epair + 8 * Ctriple * etriple ≤
        4 * Cpair * (1 / r ^ 8) + 8 * Ctriple * (3 * A ^ 2 / r ^ 6) :=
      (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity)))
    _ = (4 * Cpair) / r ^ 8 + (24 * Ctriple * A ^ 2) / r ^ 6 := by ring
    _ ≤ (4 * Cpair) / r + (24 * Ctriple * A ^ 2) / r :=
      (add_le_add (div_le_div_of_nonneg_left (by positivity) hr0 hr8)
        (div_le_div_of_nonneg_left (by positivity) hr0 hr6))
    _ = (4 * Cpair + 24 * Ctriple * A ^ 2) / r := by ring
    _ < 1 := (div_lt_one hr0).mpr hlarge

theorem relative_error_lt_one {r H n τ h B Cpair Ctriple : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r) :
    4 * Cpair * (n * H ^ 6 / (H ^ 10) ^ 3) +
      8 * Ctriple * (n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
  exact errors_small hr hCp hCt
    (pair_error_le hr hH (sample_le_power hr hH ht hn))
    (triple_error_log_le hr hH ht hh0 hn hh hB hpoly) hlarge

end Problem355.SamplingErrors

end OAI
end

section -- MOD SUCCESSIVEBOX
namespace OAI

namespace Problem355.SuccessiveBox

open MeasureTheory Set
open scoped BigOperators

theorem box_volume_le {ι : Type*} [Fintype ι]
    (L : AddSubgroup (ι → ℝ)) [Countable L] (F : Set (ι → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (w : ι → ℝ)
    (hempty : ∀ x : L, (∀ i, |(x : ι → ℝ) i| < w i) → x = 0) :
    (∏ i, ENNReal.ofReal (2 * w i)) ≤ volume F * 2 ^ Fintype.card ι := by
  let S : Set (ι → ℝ) := Set.pi Set.univ (fun i => Set.Ioo (-w i) (w i))
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx i hi
    have hxi := hx i hi
    change -w i < -x i ∧ -x i < w i
    constructor <;> linarith [hxi.1, hxi.2]
  have hconv : Convex ℝ S := convex_pi (by intro i hi; exact convex_Ioo _ _)
  have hvol : volume S ≤ volume F * 2 ^ Module.finrank ℝ (ι → ℝ) := by
    by_contra h
    obtain ⟨x, hx, hxS⟩ :=
      exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        hF hsymm hconv (lt_of_not_ge h)
    apply hx
    apply hempty x
    intro i
    exact abs_lt.mpr (hxS i (Set.mem_univ i))
  simpa [S, Real.volume_pi_Ioo, sub_neg_eq_add, ← two_mul,
    Module.finrank_pi] using hvol

theorem width_product_le {ι : Type*} [Fintype ι]
    (L : AddSubgroup (ι → ℝ)) [Countable L] (F : Set (ι → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (hfinite : volume F ≠ ⊤)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hempty : ∀ x : L, (∀ i, |(x : ι → ℝ) i| < w i) → x = 0) :
    (∏ i, w i) ≤ volume.real F := by
  have he := box_volume_le L F hF w hempty
  have ht : volume F * 2 ^ Fintype.card ι ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono ht he
  have hreal (i : ι) : (ENNReal.ofReal (2 * w i)).toReal = 2 * w i :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hw i))
  simp only [ENNReal.toReal_prod, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, hreal] at hr
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hr
  have hp : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  change (∏ i, w i) ≤ (volume F).toReal
  nlinarith

theorem successive_box_empty {n : ℕ} (hn : 0 < n)
    (L : AddSubgroup (Fin n → ℝ)) (ℓ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < ℓ i) (hmono : Monotone ℓ)
    (hlength : ∀ (x : L) (j : Fin n), (x : Fin n → ℝ) j ≠ 0 →
      (∀ i, j < i → (x : Fin n → ℝ) i = 0) →
      ℓ j ^ 2 ≤ ∑ i, (x : Fin n → ℝ) i ^ 2) :
    ∀ x : L, (∀ i, |(x : Fin n → ℝ) i| < ℓ i / Real.sqrt n) → x = 0 := by
  classical
  intro x hx
  by_contra hx0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (x : Fin n → ℝ) i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hs
    apply hx0
    apply Subtype.ext
    funext i
    have hi : i ∉ S := by simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa [S] using hi
  let j := S.max' hS
  have hj : (x : Fin n → ℝ) j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hlast : ∀ i, j < i → (x : Fin n → ℝ) i = 0 := by
    intro i hji
    by_contra hi
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hij : i ≤ j := S.le_max' i himem
    exact (not_lt_of_ge hij) hji
  have hb (i : Fin n) : |(x : Fin n → ℝ) i| < ℓ j / Real.sqrt n := by
    by_cases hij : i ≤ j
    · exact lt_of_lt_of_le (hx i) ((div_le_div_iff_of_pos_right hc).mpr (hmono hij))
    · rw [hlast i (lt_of_not_ge hij), abs_zero]
      exact div_pos (hpositive j) hc
  have hsq (i : Fin n) : (x : Fin n → ℝ) i ^ 2 < (ℓ j / Real.sqrt n) ^ 2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_pos (div_pos (hpositive j) hc)]
    exact hb i
  have hsum := Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun i _ => hsq i)
  have heq : (n : ℝ) * (ℓ j / Real.sqrt n) ^ 2 = ℓ j ^ 2 := by
    rw [div_pow, Real.sq_sqrt hnR.le]
    field_simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [heq] at hsum
  exact (not_lt_of_ge (hlength x j hj hlast)) hsum

theorem successive_product_le {n : ℕ} (hn : 0 < n)
    (L : AddSubgroup (Fin n → ℝ)) [Countable L] (F : Set (Fin n → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (hfinite : volume F ≠ ⊤)
    (ℓ : Fin n → ℝ) (hpositive : ∀ i, 0 < ℓ i) (hmono : Monotone ℓ)
    (hlength : ∀ (x : L) (j : Fin n), (x : Fin n → ℝ) j ≠ 0 →
      (∀ i, j < i → (x : Fin n → ℝ) i = 0) →
      ℓ j ^ 2 ≤ ∑ i, (x : Fin n → ℝ) i ^ 2) :
    (∏ i, ℓ i) ≤ Real.sqrt n ^ n * volume.real F := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hw (i : Fin n) : 0 ≤ ℓ i / Real.sqrt n := (div_pos (hpositive i) hc).le
  have hprod := width_product_le L F hF hfinite
    (fun i => ℓ i / Real.sqrt n) hw (successive_box_empty hn L ℓ hpositive hmono hlength)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpow : 0 < Real.sqrt n ^ n := pow_pos hc n
  exact (div_le_iff₀ hpow).mp hprod |>.trans_eq (mul_comm _ _)

end Problem355.SuccessiveBox

end OAI
end

section -- MOD TWOBYTWOPIVOT
namespace OAI

namespace Problem355.TwoByTwoPivot
variable {R : Type*} [CommRing R]
def swapUnit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
def pivotUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  if i = 0 then 1 else swapUnit
theorem pivotUnit_mul_apply (A : Matrix (Fin 2) (Fin 2) R) (i a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A) a b =
      A (Equiv.swap 0 i a) b := by
  fin_cases i <;> fin_cases a <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem mul_pivotUnit_apply (A : Matrix (Fin 2) (Fin 2) R) (j a b : Fin 2) :
    (A * (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A a (Equiv.swap 0 j b) := by
  fin_cases j <;> fin_cases b <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem move_pivot_apply (A : Matrix (Fin 2) (Fin 2) R) (i j a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A *
      (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
  rw [mul_pivotUnit_apply, pivotUnit_mul_apply]
theorem move_dividing_entry (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2)
    (h : ∀ a b, A i j ∣ A a b) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
      ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 = A i j ∧
      ∀ a b, ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 ∣
        ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) a b := by
  refine ⟨pivotUnit i, pivotUnit j, ?_, ?_⟩
  · simp only [move_pivot_apply, Equiv.swap_apply_left]
  · intro a b
    simpa only [move_pivot_apply, Equiv.swap_apply_left] using
      h (Equiv.swap 0 i a) (Equiv.swap 0 j b)
end Problem355.TwoByTwoPivot

end OAI
end

end Erdos507Port
