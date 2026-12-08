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
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M04
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M05
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M06
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M07
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M08
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M09
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M10
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M11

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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M12 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD INTEGERPOINTLAWPAIRS
namespace OAI

noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

theorem ofMixture_pairProbability_le {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) :
    (ofMixture h q L s hc hL hs rho p a V hrho hsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  exact IntegerSamplingPairs.shared_mixture_columnLaw_pairMass_le
    h q L (NeZero.pos h) (NeZero.pos q) hL rho hrho hsum
    (fun _ => p) (fun _ => hp) (fun _ => hpsum) a (fun θ _ => V θ)
    (fun _ _ => s) (fun _ _ => hs)

theorem ofSpecialLinear_pairProbability_le {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  unfold ofSpecialLinear ofIndependentEnvironments
  apply ofMixture_pairProbability_le

end Problem355.IntegerPointLaw

end

end OAI
end

section -- MOD PRIMELIFTPARAMETERS
namespace OAI

noncomputable section

namespace Problem355.Parameters.PrimeParameterData

variable {k r : ℕ} (D : PrimeParameterData k r)

def liftMultiplicity : ℕ := D.M ^ 9

lemma liftMultiplicity_pos : 0 < D.liftMultiplicity :=
  pow_pos D.M_pos _

lemma liftMultiplicity_mul_moduli :
    D.liftMultiplicity * (D.h * D.q) = D.N := by
  change D.M ^ 9 * D.M = D.M ^ 10
  exact (pow_succ D.M 9).symm

lemma moduli_dvd_N : D.h * D.q ∣ D.N := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact dvd_mul_left _ _

lemma N_div_moduli : D.N / (D.h * D.q) = D.liftMultiplicity := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact Nat.mul_div_left _ D.M_pos

lemma h_pos : 0 < D.h := lt_of_lt_of_le (by norm_num : 0 < 3) D.h_ge_three

end Problem355.Parameters.PrimeParameterData

namespace Problem355.PrimeLiftParameters

open Parameters Parameters.PrimeParameterData ParameterSampling

variable {k r : ℕ}

def pointLaw (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  letI : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  letI : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  exact IntegerPointLaw.ofSpecialLinear D.h D.q D.liftMultiplicity s
    D.coprime D.liftMultiplicity_pos hs w p c V hw hwsum hp hpsum hV

theorem pairProbability_le (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hpair := IntegerPointLaw.ofSpecialLinear_pairProbability_le
    D.h D.q D.liftMultiplicity s D.coprime D.liftMultiplicity_pos hs
    w p c V hw hwsum hp hpsum hV
  simpa only [pointLaw, D.liftMultiplicity_mul_moduli, M] using hpair

theorem configuration_of_triple_bound (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s)
    {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hlarge : 32 + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (htriple :
      (pointLaw D s hs w p c V hw hwsum hp hpsum hV).tripleProbability
          (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
        Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  apply configuration_of_law D
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV)
    (Cp := 8) (Ct := Ct) (by norm_num) hCt
  · simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hlarge
  · exact pairProbability_le D s hs w p c V hw hwsum hp hpsum hV
  · exact htriple

end Problem355.PrimeLiftParameters

end

end OAI
end

section -- MOD ANISOTROPICCOUNT
namespace OAI

noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal

abbrev Triple := PlaneFiberAssembly.Triple

theorem thick_fiber_card_le
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ)
    (R₁ R₂ R₃ : ℝ) (h₂₁ : R₂ ≤ R₁) (h₃₂ : R₃ ≤ R₂)
    (hlarge : d.second ≤ R₃)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 / length y ^ 3 := by
  have h := PlaneFiberAssembly.triple_count_of_plane_counts S y t R₁ R₂ R₃
    (36 * Real.pi * R₁ ^ 2 / length y)
    (9 * Real.pi * R₂ ^ 2 / length y)
    (9 * Real.pi * R₃ ^ 2 / length y)
    (by positivity) (by positivity) hdet hcross hplane hnorm
    (fun T center hT => affine_plane_card_le y d T center R₁
      (hlarge.trans (h₃₂.trans h₂₁)) (fun v hv => (hT v hv).2)
      (fun v hv w hw => by rw [sub_dotProduct, (hT v hv).1, (hT w hw).1, sub_self]))
    (fun T hT => d.large_count T R₂ (hlarge.trans h₃₂) hT)
    (fun T hT => d.large_count T R₃ hlarge hT)
  convert h using 1; ring

theorem thin_fiber_card_le
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ)
    (R₁ R₂ R₃ : ℝ) (h₂₁ : R₂ ≤ R₁)
    (hlarge : d.second ≤ R₂) (hfirst : d.first ≤ R₃) (hthin : R₃ < d.second)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 972 * Real.pi ^ 2 * R₁ ^ 2 * R₂ ^ 2 * R₃ /
      (length y ^ 2 * d.first) := by
  have h := PlaneFiberAssembly.triple_count_of_plane_counts S y t R₁ R₂ R₃
    (36 * Real.pi * R₁ ^ 2 / length y)
    (9 * Real.pi * R₂ ^ 2 / length y) (3 * R₃ / d.first)
    (by positivity) (by positivity) hdet hcross hplane hnorm
    (fun T center hT => affine_plane_card_le y d T center R₁
      (hlarge.trans h₂₁) (fun v hv => (hT v hv).2)
      (fun v hv w hw => by rw [sub_dotProduct, (hT v hv).1, (hT w hw).1, sub_self]))
    (fun T hT => d.large_count T R₂ hlarge hT)
    (fun T hT => d.small_count T R₃ hfirst hthin hT)
  convert h using 1; ring

theorem scales_le_of_nonempty
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ) (ht : t ≠ 0)
    (R₂ R₃ : ℝ) (h₃₂ : R₃ ≤ R₂) (hS : S.Nonempty)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    d.first ≤ R₃ ∧ d.second ≤ R₂ := by
  obtain ⟨x, hx⟩ := hS
  have hc : x.2.1 ⨯₃ x.2.2 ≠ 0 := by
    intro hc
    apply ht
    have h := hdet x hx
    simpa [hc] using h.symm
  have hv : x.2.2 ≠ 0 := by
    intro hv
    apply hc
    simp [hv]
  refine ⟨(d.first_le _ (hplane x hx).2 hv).trans (hnorm x hx).2, ?_⟩
  exact (d.second_le _ _ (hplane x hx).1 (hplane x hx).2 hc).trans
    (max_le (hnorm x hx).1 ((hnorm x hx).2.trans h₃₂))

theorem thin_shell_sum_le
    (S : Finset IntVector) (first weight : IntVector → ℝ)
    (R₁ R₂ R₃ U Y C₀ C₁ : ℝ)
    (hU : 0 < U) (hY : 0 < Y) (hR₃ : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcard : (S.card : ℝ) ≤ C₀ * U ^ 2 * Y ^ 2)
    (hrange : ∀ y ∈ S, U ≤ first y ∧ Y ≤ length y)
    (hweight : ∀ y ∈ S, weight y ≤
      C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (length y ^ 2 * first y)) :
    ∑ y ∈ S, weight y ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by
  have hB : 0 ≤ C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U) := by positivity
  calc
    ∑ y ∈ S, weight y ≤
        ∑ _y ∈ S, C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U) := by
      apply Finset.sum_le_sum
      intro y hy
      apply (hweight y hy).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hY.le (hrange y hy).2 2)
        (hrange y hy).1 hU.le (sq_nonneg _)
    _ = (S.card : ℝ) * (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U)) := by simp
    _ ≤ (C₀ * U ^ 2 * Y ^ 2) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U)) :=
      mul_le_mul_of_nonneg_right hcard hB
    _ = (C₀ * C₁) * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
        (R₂ ^ 2 / Y) * (R₃ / U) := by field_simp
    _ ≤ (C₀ * C₁) * (R₁ * R₂ * R₃) ^ 2 :=
      thin_normal_group_numeric hU hY hR₃ hUR (mul_nonneg hC₀ hC₁)

theorem thin_normal_sum_le
    (S : Finset IntVector) (first weight : IntVector → ℝ)
    (R₁ R₂ R₃ C₀ C₁ : ℝ)
    (h₂ : 1 ≤ R₂) (h₃ : 1 ≤ R₃)
    (h₂₁ : R₂ ≤ R₁) (h₃₁ : R₃ ≤ R₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hweight0 : ∀ y ∈ S, 0 ≤ weight y)
    (hrange : ∀ y ∈ S, 1 ≤ first y ∧ first y ≤ R₃ ∧
      1 ≤ length y ∧ length y ≤ R₂ * R₃)
    (hweight : ∀ y ∈ S, weight y ≤
      C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (length y ^ 2 * first y))
    (hgroup : ∀ (T : Finset IntVector), T ⊆ S → ∀ U Y : ℝ,
      1 ≤ U → 1 ≤ Y →
      (∀ y ∈ T, U ≤ first y ∧ first y ≤ 2 * U ∧
        Y ≤ length y ∧ length y ≤ 2 * Y) →
      (T.card : ℝ) ≤ C₀ * U ^ 2 * Y ^ 2) :
    ∑ y ∈ S, weight y ≤
      2 * C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  classical
  have hprod : 1 ≤ R₂ * R₃ := by nlinarith
  have hA : 0 ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by positivity
  have h := sum_le_of_dyadic_shell_estimates S first length weight h₃ hprod hA
    hweight0 hrange (by
      intro i j
      let T := S.filter fun y => (2 : ℝ) ^ i ≤ first y ∧ first y < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ length y ∧ length y < 2 ^ (j + 1)
      have hU : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hY : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hT (y : IntVector) (hy : y ∈ T) :
          (2 : ℝ) ^ i ≤ first y ∧ first y ≤ 2 * 2 ^ i ∧
          (2 : ℝ) ^ j ≤ length y ∧ length y ≤ 2 * 2 ^ j := by
        obtain ⟨_, h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.mp hy
        exact ⟨h₁, by simpa [pow_succ, mul_comm] using h₂.le,
          h₃, by simpa [pow_succ, mul_comm] using h₄.le⟩
      change ∑ y ∈ T, weight y ≤ _
      by_cases hne : T.Nonempty
      · obtain ⟨y, hy⟩ := hne
        exact thin_shell_sum_le T first weight R₁ R₂ R₃ _ _ C₀ C₁
          (by positivity) (by positivity) (by linarith)
          ((hT y hy).1.trans (hrange y (hTS hy)).2.1) hC₀ hC₁
          (hgroup T hTS _ _ hU hY hT)
          (fun z hz => ⟨(hT z hz).1, (hT z hz).2.2.1⟩)
          (fun z hz => hweight z (hTS hz))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simpa using hA)
  calc
    ∑ y ∈ S, weight y ≤
        (C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2) *
          ((Real.log (2 * R₃) / Real.log 2) *
          (Real.log (2 * (R₂ * R₃)) / Real.log 2)) := by
      simpa only [mul_assoc] using h
    _ ≤ (C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2) *
        (2 * (Real.log (2 * R₁) / Real.log 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (dyadic_log_product_le h₂ h₃ h₂₁ h₃₁) hA
    _ = _ := by ring

theorem triple_card_le_of_normal_assignment
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    (S : Finset Triple) (normal : Triple → IntVector) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hprim : ∀ x ∈ S, IsPrimitive (normal x))
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • normal x)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ normal x = 0 ∧ x.2.2 ⬝ᵥ normal x = 0)
    (hnormal : ∀ x ∈ S, length (normal x) ≤ R₂ * R₃)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 35721000 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 *
      (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  classical
  let Y := S.image normal
  let F (y : IntVector) := S.filter (fun x => normal x = y)
  let weight (y : IntVector) : ℝ := (F y).card
  let data (y : IntVector) (hy : IsPrimitive y) : PlaneData y :=
    Classical.choice (hplanes y hy)
  let first (y : IntVector) := if hy : IsPrimitive y then (data y hy).first else 1
  let second (y : IntVector) := if hy : IsPrimitive y then (data y hy).second else 1
  have hY (y : IntVector) (hy : y ∈ Y) : IsPrimitive y ∧
      1 ≤ length y ∧ length y ≤ R₂ * R₃ ∧ (F y).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨hprim x hx, LatticeBox.one_le_norm_realVector (hprim x hx).ne_zero,
      hnormal x hx, ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  have hFdet (y : IntVector) : ∀ x ∈ F y,
      x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t :=
    fun x hx => hdet x (Finset.mem_filter.mp hx).1
  have hFcross (y : IntVector) : ∀ x ∈ F y,
      ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y := by
    intro x hx
    obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
    simpa only [hxy] using hcross x hxS
  have hFplane (y : IntVector) : ∀ x ∈ F y,
      x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0 := by
    intro x hx
    obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
    simpa only [hxy] using hplane x hxS
  have hFnorm (y : IntVector) : ∀ x ∈ F y, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃ :=
    fun x hx => hnorm x (Finset.mem_filter.mp hx).1
  have hscale (y : IntVector) (hy : y ∈ Y) :
      1 ≤ first y ∧ first y ≤ R₃ ∧ second y ≤ R₂ := by
    have hp := (hY y hy).1
    have hs := scales_le_of_nonempty (F y) y (data y hp) t ht R₂ R₃ h₃₂
      (hY y hy).2.2.2 (hFdet y) (hFplane y) (fun x hx => (hFnorm y x hx).2)
    simpa only [first, second, dite_eq_left hp] using
      And.intro (data y hp).one_le_first hs
  let E := Y.filter (fun y => second y ≤ R₃)
  let T := Y.filter (fun y => ¬ second y ≤ R₃)
  have h₂ : 1 ≤ R₂ := h₃.trans h₃₂
  have h₁ : 1 ≤ R₁ := h₂.trans h₂₁
  have hRprod : 1 ≤ R₂ * R₃ := by nlinarith
  have hthin : ∑ y ∈ T, weight y ≤
      2 * (18000 * Real.pi) * (972 * Real.pi ^ 2) * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    apply thin_normal_sum_le T first weight R₁ R₂ R₃ _ _ h₂ h₃ h₂₁ (h₃₂.trans h₂₁)
      (by positivity) (by positivity)
    · intro y hy
      exact Nat.cast_nonneg _
    · intro y hy
      have hyY := (Finset.mem_filter.mp hy).1
      exact ⟨(hscale y hyY).1, (hscale y hyY).2.1,
        (hY y hyY).2.1, (hY y hyY).2.2.1⟩
    · intro y hy
      obtain ⟨hyY, hyt⟩ := Finset.mem_filter.mp hy
      have hp := (hY y hyY).1
      have hlarge : (data y hp).second ≤ R₂ := by
        simpa only [second, dite_eq_left hp] using (hscale y hyY).2.2
      have hfirst : (data y hp).first ≤ R₃ := by
        simpa only [first, dite_eq_left hp] using (hscale y hyY).2.1
      have hlow : R₃ < (data y hp).second := by
        simpa only [second, dite_eq_left hp] using lt_of_not_ge hyt
      simpa only [first, dite_eq_left hp, weight] using
        thin_fiber_card_le (F y) y (data y hp) t R₁ R₂ R₃ h₂₁
          hlarge hfirst hlow (hFdet y) (hFcross y) (hFplane y) (hFnorm y)
    · intro A hAT U Z hU hZ hA
      apply normal_shell_card_le hplanes hU (by linarith) A
      intro y hy
      have hyY := (Finset.mem_filter.mp (hAT hy)).1
      have hp := (hY y hyY).1
      refine ⟨hp, (hA y hy).2.2.2, data y hp, ?_, ?_⟩
      · simpa only [first, dite_eq_left hp] using (hA y hy).1
      · simpa only [first, dite_eq_left hp] using (hA y hy).2.1
  have heasy : ∑ y ∈ E, weight y ≤
      (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
        ((125 / Real.log 2) * Real.log (2 * (R₂ * R₃))) := by
    calc
      ∑ y ∈ E, weight y ≤ ∑ y ∈ E,
          (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) / length y ^ 3 := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hyY, hye⟩ := Finset.mem_filter.mp hy
        have hp := (hY y hyY).1
        have hlarge : (data y hp).second ≤ R₃ := by
          simpa only [second, dite_eq_left hp] using hye
        exact thick_fiber_card_le (F y) y (data y hp) t R₁ R₂ R₃ h₂₁ h₃₂
          hlarge (hFdet y) (hFcross y) (hFplane y) (hFnorm y)
      _ = (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          ∑ y ∈ E, 1 / length y ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (LatticeBox.reciprocal_cube_sum_le_log hRprod E (by
          intro y hy
          have h := hY y (Finset.mem_filter.mp hy).1
          exact ⟨h.1.ne_zero, h.2.2.1⟩)) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogprod : 0 ≤ Real.log (2 * (R₂ * R₃)) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by nlinarith)
  have hlog3 : 1 ≤ Real.log (2 * R₃) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * R₃)
  have hlogbound : Real.log (2 * (R₂ * R₃)) / Real.log 2 ≤
      2 * (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    exact (le_mul_of_one_le_left hlogprod hlog3).trans
      (dyadic_log_product_le h₂ h₃ h₂₁ (h₃₂.trans h₂₁))
  have heasy' : ∑ y ∈ E, weight y ≤
      250 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    calc
      ∑ y ∈ E, weight y ≤ _ := heasy
      _ = (125 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          (Real.log (2 * (R₂ * R₃)) / Real.log 2) := by ring
      _ ≤ (125 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          (2 * (Real.log (2 * R₁) / Real.log 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogbound (by positivity)
      _ = _ := by ring
  have hcard : (S.card : ℝ) = ∑ y ∈ Y, weight y := by
    dsimp only [weight, F]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (s := S) (t := Y) (f := normal) (fun x hx => Finset.mem_image_of_mem normal hx))
  have hsplit : (∑ y ∈ E, weight y) + (∑ y ∈ T, weight y) =
      ∑ y ∈ Y, weight y := Finset.sum_filter_add_sum_filter_not Y _ _
  rw [hcard, ← hsplit]
  calc
    _ ≤ _ := add_le_add heasy' hthin
    _ = _ := by ring

theorem anisotropic_count_of_planeData
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    (S : Finset Triple) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ (35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2) *
      (R₁ * R₂ * R₃) ^ 2 * Real.log (2 * R₁) ^ 2 := by
  classical
  have hex : ∀ x : Triple, ∃ y : IntVector, x ∈ S →
      IsPrimitive y ∧ (∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y) ∧
      (x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0) ∧ length y ≤ R₂ * R₃ := by
    intro x
    by_cases hx : x ∈ S
    · have hnz : x.2.1 ⨯₃ x.2.2 ≠ 0 := by
        intro hc
        apply ht
        have hd := hdet x hx
        simpa [hc] using hd.symm
      obtain ⟨a, ha, y, hyp, hfactor, horth₁, horth₂, hyl, _⟩ :=
        CrossNormal.exists_bounded_primitive_cross_factor x.2.1 x.2.2 hnz
      refine ⟨y, fun _ => ⟨hyp, ⟨a, ne_of_gt ha, hfactor⟩, ⟨horth₁, horth₂⟩, ?_⟩⟩
      exact hyl.trans (mul_le_mul (hnorm x hx).2.1 (hnorm x hx).2.2
        (norm_nonneg _) ((norm_nonneg _).trans (hnorm x hx).2.1))
    · exact ⟨0, fun h => (hx h).elim⟩
  choose normal hnormal using hex
  have h := triple_card_le_of_normal_assignment hplanes S normal t ht
    R₁ R₂ R₃ h₃ h₃₂ h₂₁ hdet (fun x hx => (hnormal x hx).1)
    (fun x hx => (hnormal x hx).2.1) (fun x hx => (hnormal x hx).2.2.1)
    (fun x hx => (hnormal x hx).2.2.2) hnorm
  convert h using 1; simp only [div_pow]; ring

theorem anisotropic_count
    (S : Finset Triple) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ (35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2) *
      (R₁ * R₂ * R₃) ^ 2 * Real.log (2 * R₁) ^ 2 :=
  anisotropic_count_of_planeData exists_planeData S t ht R₁ R₂ R₃
    h₃ h₃₂ h₂₁ hdet hnorm

theorem anisotropic_constant_pos :
    0 < 35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end Problem355.Anisotropic

end

end OAI
end

section -- MOD NONZEROWEIGHTEDCOUNT
namespace OAI

noncomputable section
namespace Problem355.NonzeroWeightedCount

open Matrix
open scoped BigOperators Matrix

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

def columnTriple (A : IntMatrix) : Anisotropic.Triple :=
  (A.col 0, A.col 1, A.col 2)

lemma columnTriple_injective : Function.Injective columnTriple := by
  intro A B h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun x : Anisotropic.Triple => x.2.1) h
  have h2 := congrArg (fun x : Anisotropic.Triple => x.2.2) h
  ext i j
  fin_cases j
  · exact congrFun h0 i
  · exact congrFun h1 i
  · exact congrFun h2 i

lemma columnTriple_det (A : IntMatrix) :
    (columnTriple A).1 ⬝ᵥ ((columnTriple A).2.1 ⨯₃ (columnTriple A).2.2) = A.det := by
  simp [columnTriple, Matrix.det_fin_three, dotProduct, Fin.sum_univ_succ,
    crossProduct, Matrix.col]
  ring

def anisotropicConstant : ℝ := 35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2

lemma anisotropicConstant_pos : 0 < anisotropicConstant :=
  Anisotropic.anisotropic_constant_pos

theorem anisotropic_estimate :
    FixedDetReduction.AnisotropicEstimate anisotropicConstant := by
  classical
  intro r u T hr hr2 hu hT
  have hcount := Anisotropic.anisotropic_count (T.image columnTriple) u hu
    (r 0) (r 1) (r 2) hr2 (hr (by decide : (1 : Fin 3) ≤ 2))
    (hr (by decide : (0 : Fin 3) ≤ 1))
    (by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      rw [columnTriple_det]
      exact (hT A hA).1)
    (by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hT A hA).2 0, (hT A hA).2 1, (hT A hA).2 2⟩)
  simpa [anisotropicConstant, Finset.card_image_of_injective _ columnTriple_injective,
    Fin.prod_univ_succ, mul_assoc] using hcount

def latticeConstant : ℝ := anisotropicConstant * 1000 ^ 6 * 144

lemma latticeConstant_pos : 0 < latticeConstant := by
  unfold latticeConstant
  exact mul_pos (mul_pos anisotropicConstant_pos (by positivity)) (by norm_num)

theorem lattice_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ latticeConstant * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 :=
  FullIntegralLattice.fixed_det_count anisotropicConstant anisotropicConstant_pos.le
    anisotropic_estimate L m hm hL X hX S hrows hnorm t ht hdet

theorem weighted_lattice_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * latticeConstant) * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  calc
    (∑ A ∈ S, W A) ≤ ∑ _A ∈ S, w := Finset.sum_le_sum hW
    _ = w * (S.card : ℝ) := by simp [mul_comm]
    _ ≤ w * (latticeConstant * Real.log (2 * X) ^ 2 * X ^ 6 /
        (L.toAddSubgroup.index : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (lattice_count L m hm hL X hX S hrows hnorm t ht hdet) hw
    _ = _ := by ring

def boxConstant : ℝ := latticeConstant * 144 * 4 ^ 6

lemma boxConstant_pos : 0 < boxConstant := by
  unfold boxConstant
  exact mul_pos (mul_pos latticeConstant_pos (by norm_num)) (by positivity)

theorem weighted_box_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * N)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * boxConstant) * Real.log (2 * N) ^ 2 * N ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  have hcount := weighted_lattice_count L m hm hL (4 * N) (by linarith)
    S hrows hnorm t ht hdet W w hw hW
  have hlog := FixedDetReduction.log_radius_bound N (4 * N) hN
    (by linarith) (by nlinarith)
  have hlog0 : 0 ≤ Real.log (2 * (4 * N)) := Real.log_nonneg (by linarith)
  have hlog2 := pow_le_pow_left₀ hlog0 hlog 2
  have hfactor : 0 ≤ w * latticeConstant := mul_nonneg hw latticeConstant_pos.le
  calc
    (∑ A ∈ S, W A) ≤ _ := hcount
    _ ≤ (w * latticeConstant) * (12 * Real.log (2 * N)) ^ 2 * (4 * N) ^ 6 /
        (L.toAddSubgroup.index : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2 hfactor) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold boxConstant; ring

lemma row_norm_le_four_mul (A : IntMatrix) (N : ℝ) (hN : 0 ≤ N)
    (hbox : ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ))) (i : Fin 3) :
    ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * N := by
  have hcoord : ∀ j, |(IntegralPlaneLattice.castVec (A i)) j| ≤ 2 * N := by
    intro j
    have hj := hbox j
    fin_cases i
    · change |(A 0 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg hj.1]
      linarith [hj.2.1]
    · change |(A 1 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg hj.2.2.1]
      linarith [hj.2.2.2.1]
    · change |(A 2 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg (hN.trans hj.2.2.2.2.1)]
      exact hj.2.2.2.2.2.le
  have h := LatticeCoordinates.euclidean_norm_le_of_coord_bound
    (IntegralPlaneLattice.castVec (A i)) (2 * N) (by positivity) hcoord
  have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  simp only [Fintype.card_fin] at h
  apply h.trans
  calc
    Real.sqrt (3 : ℝ) * (2 * N) ≤ 2 * (2 * N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 4 * N := by ring

theorem weighted_orbit_count
    (B k b e : ℕ) (hB : 0 < B) (hb : b ≤ k) (he : e ≤ k) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
        (Q : Matrix _ _ _))
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * boxConstant) * Real.log (2 * N) ^ 2 * N ^ 6 /
      ((B : ℝ) ^ b * (B : ℝ) ^ e) ^ 2 := by
  let : NeZero B := ⟨ne_of_gt hB⟩
  let L := (RowLattice.integerRowLattice (B ^ k) C).toIntSubmodule
  have hL : ∀ v, (B ^ e : ℤ) • v ∈ L := by
    intro v
    change (B ^ e : ℤ) • v ∈ RowLattice.integerRowLattice (B ^ k) C
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact RowLattice.nsmul_mem_integerRowLattice_prime_power B k b e hbe C P Q hC v
  have hm : (B ^ e : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero e (ne_of_gt hB)
  have hc := weighted_box_count L (B ^ e : ℤ) hm hL N hN S
    (fun A hA i => OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
      (B ^ k) C A (horbit A hA) i)
    (fun A hA i => row_norm_le_four_mul A N (by linarith) (hbox A hA) i)
    t ht hdet W w hw hW
  have hi : L.toAddSubgroup.index = B ^ b * B ^ e :=
    RowLattice.integerRowLattice_index_prime_power B k b e hb he C P Q hC
  simpa only [hi, Nat.cast_mul, Nat.cast_pow] using hc

end Problem355.NonzeroWeightedCount

end

end OAI
end

section -- MOD NONZEROAUXILIARYCOUNT
namespace OAI

noncomputable section
namespace Problem355.NonzeroAuxiliaryCount

open NonzeroWeightedCount
open scoped BigOperators

def countConstant : ℝ := 8 * boxConstant

lemma countConstant_pos : 0 < countConstant := mul_pos (by norm_num) boxConstant_pos

theorem weighted_orbit_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (U : Finset (Fin 3 → ZMod q)) (hU : U.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, AuxiliaryWeights.affineInclusionWeight U T
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    exact SmallDeterminantWeight.weight_le_eight U hU T hT hsize A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem weighted_law_count
    {B k q H : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (aux : AuxiliarySampling.Law q H)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    apply aux.weight_le_eight
    exact SmallDeterminantWeight.affineIndependent_columns A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

end Problem355.NonzeroAuxiliaryCount

end

end OAI
end

section -- MOD POINTLAWBADTRIPLEBOUND
namespace OAI

noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open ConditionalBadTripleBound DigitColumnLaw OrbitSampling LiftingProbability
open scoped Classical

def projectedDistinctTriples (N : ℕ) :
    Finset (Fin 3 → Box N 3 (samplingShift N)) := by
  classical
  exact Finset.univ.filter fun x =>
    project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
      project (x 1) ≠ project (x 2)

theorem badDeterminantEvent_filter (N : ℕ) (τ : ℤ) :
    Finset.univ.filter (badDeterminantEvent (N := N) τ) =
      (projectedDistinctTriples N).filter
        (fun x => |(OrbitSampling.integralMatrix x).det| ≤ τ) := by
  classical
  ext x
  simp only [projectedDistinctTriples, Finset.mem_filter, Finset.mem_univ,
    true_and, badDeterminantEvent, and_assoc]

theorem ofSpecialLinear_tripleProbability_le_smallMass {Ω D : Type}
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
      ∑ z : Fin 3 → D, productWeight p z *
        smallMass h q L s (samplingShift (L * (h * q))) (fun j => c (z j))
          w V (projectedDistinctTriples (L * (h * q))) τ := by
  classical
  have hbound := ofSpecialLinear_tripleProbability_le_badDeterminant
    h q L s hc hL hs w p c V hw hwsum hp hpsum hV hτ
  simpa only [badDeterminantEvent_filter, smallMass] using hbound

theorem ofSpecialLinear_tripleProbability_le
    {Λ X Ω : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Nonempty X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) [NeZero q] (hc : (p ^ k).Coprime q) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hV : ∀ ω, (V ω).card = s)
    {τ : ℤ} (hτ : 0 ≤ τ) (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ projectedDistinctTriples (L * (p ^ k * q)), (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ ((projectedDistinctTriples (L * (p ^ k * q))).filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (ofSpecialLinear (p ^ k) q L s hc hL hs w
      (uniformWeight (Latent Λ X k)) c V hw hwsum
      (uniformWeight_nonneg _) (sum_uniformWeight _) hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3)) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  apply le_trans (ofSpecialLinear_tripleProbability_le_smallMass
    (p ^ k) q L s hc hL hs w (uniformWeight (Latent Λ X k)) c V
    hw hwsum (uniformWeight_nonneg _) (sum_uniformWeight _) hV hτ)
  exact averaged_small_mass_le hp hk q L s hq hL hs
    (samplingShift (L * (p ^ k * q))) c d w V hw
    (projectedDistinctTriples (L * (p ^ k * q))) hwidth hK
    hmoment hseparate hcount

end Problem355.IntegerPointLaw

end

end OAI
end

section -- MOD ACTUALPOINTLAW
namespace OAI

noncomputable section

namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels

section WithAuxiliary
variable {r : ℕ} [Fact r.Prime] [Fintype (Label r)]

def withAuxiliary (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    ParameterSampling.PointLaw := by
  letI : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimeLiftParameters.pointLaw D A.size A.size_pos A.weight
    (DigitColumnLaw.uniformWeight (MainDigitLaw.Latent r))
    (MainDigitLaw.column D) A.sets A.weight_nonneg A.weight_sum
    (DigitColumnLaw.uniformWeight_nonneg _) (DigitColumnLaw.sum_uniformWeight _)
    A.sets_card

theorem withAuxiliary_pairProbability_le
    (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    (withAuxiliary D A).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  unfold withAuxiliary
  apply PrimeLiftParameters.pairProbability_le

end WithAuxiliary

variable {r : ℕ} [Fact r.Prime]

def pointLaw (D : PrimeParameterData heilbronnK r) : ParameterSampling.PointLaw := by
  letI : Fintype (Label r) := Fintype.ofFinite (Label r)
  letI : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  have hH : 1 ≤ D.h ^ 2 := Nat.one_le_pow _ _ D.h_pos
  exact withAuxiliary D (Classical.choice
    (AuxiliarySampling.nonempty_law hH D.auxiliary_large))

theorem pairProbability_le (D : PrimeParameterData heilbronnK r) :
    (pointLaw D).pairProbability ≤ 8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  apply withAuxiliary_pairProbability_le

end Problem355.ActualPointLaw

end

end OAI
end

section -- MOD MAINDIGITORBITOBSTRUCTION
namespace OAI

noncomputable section

namespace Problem355.MainDigitOrbitObstruction

open Parameters FiniteFieldLabels MainDigitLaw OrbitSampling

open scoped Classical

variable {r : ℕ} [Fact r.Prime]
variable (D : PrimeParameterData heilbronnK r)

def columns (h : ℕ) (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v : Fin heilbronnK,
    (digit D (labels j) i v (f i j v)).val * D.B ^ v.val : ℕ) : ZMod h)

lemma columns_eq_matrix (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    columns D (D.B ^ heilbronnK) labels f =
      Matrix.transpose (MainDigitLaw.matrix D labels f) := rfl

lemma columns_eq_latent (z : Fin 3 → MainDigitLaw.Latent r) :
    columns D (D.B ^ heilbronnK) (DigitColumnLaw.tripleEquiv z).1
      (DigitColumnLaw.tripleEquiv z).2 = (fun j => MainDigitLaw.column D (z j)) := rfl

theorem small_det_forces_repeated_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := MainOrbitObstruction.reduction_of_mem_orbit h
    (columns D h labels f) A hA
  exact MainDigitObstruction.finite_small_det_forces_repeated_labels hr D h hh labels
    (fun i j v => (digit D (labels j) i v (f i j v)).val)
    (fun i j v => digit_le D (labels j) i v (f i j v))
    (fun i j v => digit_residue D (labels j) i v (f i j v)) A G hG hsmall

theorem det_abs_gt_of_injective_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f)) :
    (D.tau : ℤ) < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels D hr h hh labels f A hA
    (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x => MainOrbitObstruction.columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact det_abs_gt_of_injective_labels D hr h hh labels hinj f (A x) hx

theorem badDeterminant_mass_eq_zero {Ω : Type*} [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (N q s M : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → IntegerSampling.Box N 3
        (IntegerSampling.samplingShift N))).filter
          (IntegerPointLaw.badDeterminantEvent (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hsmall : |(integralMatrix x).det| ≤ (D.tau : ℤ) :=
    (Finset.mem_filter.mp hx).2.2.2.2
  have hnot : (fun i => IntegerSampling.residue h (x i)) ∉
      orbitFinset (MainGroup h) (columns D h labels f) := by
    intro hOrbit
    exact (not_lt_of_ge hsmall)
      (det_abs_gt_of_injective_labels D hr h hh labels hinj f (integralMatrix x) hOrbit)
  simp only [LiftingProbability.liftedMass, LiftingProbability.residueMass,
    LiftingProbability.mainMass, hnot, ite_false, zero_mul, zero_div]

end Problem355.MainDigitOrbitObstruction

end

end OAI
end

section -- MOD ACTUALPOINTLAWTRIPLES
namespace OAI

noncomputable section

namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels DigitColumnLaw OrbitSampling IntegerSampling
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

def latentSmith (D : PrimeParameterData heilbronnK r)
    (z : Fin 3 → MainDigitLaw.Latent r) :
    PrimePowerData D.B heilbronnK
      (Matrix.transpose (fun j => MainDigitLaw.column D (z j))) :=
  MainDigitLaw.smith D (tripleEquiv z).1 (tripleEquiv z).2

theorem latentSmith_moment (D : PrimeParameterData heilbronnK r)
    (labels : Fin 3 → Label r) :
    (∑ f : MainDigitLaw.Array r,
      uniformWeight (MainDigitLaw.Array r) f *
        ((D.B ^ (latentSmith D (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2 := by
  change (∑ f : MainDigitLaw.Array r,
    uniformWeight (MainDigitLaw.Array r) f *
      ((D.B ^ (MainDigitLaw.smith D labels f).b : ℕ) : ℝ)) ≤ 2
  simpa only [Nat.cast_pow] using
    MainDigitLaw.conditional_moment D labels

theorem two_lt_label_prime {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) : 2 < r := by
  have hk := D.two_le_k
  have hr := D.large_r
  have hk2 : 4 ≤ heilbronnK ^ 2 := by nlinarith
  omega

theorem latent_separation (D : PrimeParameterData heilbronnK r)
    [NeZero (D.B ^ heilbronnK)] (z : Fin 3 → MainDigitLaw.Latent r)
    (h01 : (z 0).1 ≠ (z 1).1) (h02 : (z 0).1 ≠ (z 2).1)
    (h12 : (z 1).1 ≠ (z 2).1)
    {N : ℕ} {shift : Fin 3 → ℤ} (x : Fin 3 → Box N 3 shift)
    (hx : (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
      orbitFinset (MainGroup (D.B ^ heilbronnK)) (fun j => MainDigitLaw.column D (z j))) :
    (D.tau : ℤ) < |(integralMatrix x).det| := by
  have hinj : Function.Injective (fun i => (z i).1) := by
    have hz : (![ (z 0).1, (z 1).1, (z 2).1 ] : Fin 3 → Label r) =
        (fun i => (z i).1) := by
      funext i
      fin_cases i <;> rfl
    rw [← hz]
    exact DigitBadTripleAverage.injective_labels h01 h02 h12
  exact MainDigitOrbitObstruction.det_abs_gt_of_injective_labels D
    (two_lt_label_prime D) (D.B ^ heilbronnK) rfl (tripleEquiv z).1 hinj
    (tripleEquiv z).2 (integralMatrix x) hx

def WeightedFiberBound (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) (K : ℝ) : Prop := by
  classical
  letI : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  exact ∀ z : Fin 3 → MainDigitLaw.Latent r, ∀ t : ℤ, |t| ≤ (D.tau : ℤ) →
    (∑ x ∈ ((IntegerPointLaw.projectedDistinctTriples D.N).filter
      (fun x => (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
        orbitFinset (MainGroup (D.B ^ heilbronnK))
          (fun j => MainDigitLaw.column D (z j)))).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight D.q A.size A.weight A.sets
        (fun i => residue D.q (x i))) ≤
      K * (Real.log (2 * (D.N : ℝ))) ^ 2 * (D.N : ℝ) ^ 6 /
        (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
          ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2)

theorem withAuxiliary_tripleProbability_le_of_count
    [Fintype (Label r)] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2))
    {K : ℝ} (hK : 0 ≤ K) (hcount : WeightedFiberBound D A K) :
    (withAuxiliary D A).tripleProbability
      (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  classical
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hN : D.liftMultiplicity * (D.B ^ heilbronnK * D.q) = D.N :=
    D.liftMultiplicity_mul_moduli
  have hwidth : 2 * (D.tau : ℤ) < (D.B ^ heilbronnK : ℕ) := by
    exact_mod_cast D.twice_tau_lt_h
  have hcard : Fintype.card (Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  have hb := IntegerPointLaw.ofSpecialLinear_tripleProbability_le
    (R := Real.log (2 * (D.N : ℝ)))
    D.base_prime heilbronnK_pos D.q D.liftMultiplicity A.size
    D.coprime D.auxiliary_prime.pos D.liftMultiplicity_pos A.size_pos
    (MainDigitLaw.column D) (latentSmith D) A.weight A.sets
    A.weight_nonneg A.weight_sum A.sets_card
    (show (0 : ℤ) ≤ D.tau by positivity) hwidth hK
    (latentSmith_moment D)
    (fun z h01 h02 h12 x _ hx => latent_separation D z h01 h02 h12 x hx)
    (by
      unfold WeightedFiberBound at hcount
      rw [hN]
      exact hcount)
  have hcardreal : (Fintype.card (Label r) : ℝ) = (r : ℝ) ^ 41 := by
    rw [hcard, Nat.cast_pow]
  rw [hN, hcardreal, Int.cast_natCast] at hb
  change (withAuxiliary D A).tripleProbability
    (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
    6 * (K / (21 / 64)) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) at hb
  convert hb using 1; ring

theorem tripleProbability_le_of_count
    (D : PrimeParameterData heilbronnK r) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ A : @AuxiliarySampling.Law D.q (D.h ^ 2) ⟨D.auxiliary_prime⟩,
      @WeightedFiberBound r _ D ⟨D.auxiliary_prime⟩ A K) :
    (pointLaw D).tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  exact withAuxiliary_tripleProbability_le_of_count D _ hK (hcount _)

end Problem355.ActualPointLaw

end

end OAI
end

section -- MOD ZEROCOMBINEDSHELL
namespace OAI

noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal WeightedZeroPartition AuxiliaryThreeCase
open scoped BigOperators Matrix
open scoped Classical

private lemma sum_filter_normal {α β : Type*} (T : Finset β)
    (F : β → Finset α) (W : α → ℝ) (P : β → Prop) (Q : β → α → Prop) :
    (∑ x ∈ T, ∑ a ∈ (F x).filter (fun a => Q x a ∧ P x), W a) =
      ∑ x ∈ T.filter P, ∑ a ∈ (F x).filter (Q x), W a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : P x <;> simp [hp]

private theorem additional_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (_ : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (hCg : 0 ≤ Cg) (_ : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
    125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ¬ ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p)
  have hij : (columnPair p).1 ≠ (columnPair p).2 := by
    fin_cases p <;> decide
  have hspan : ∀ x ∈ T', ¬ ∃ a : ZMod q,
      (fun s => (x s : ZMod q)) =
        a • PlaneFunctional.coordinateDifference (columnPair p).1 (columnPair p).2 := by
    intro x hx he
    apply (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := he
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [ha]
    congr 1
    ext t
    simp only [PlaneFunctional.coordinateDifference, Pi.single_apply, Pi.sub_apply]
    split_ifs <;> rfl
  have hb := additional_shell_le D q hEq hparam (columnPair p).1 (columnPair p).2
    hij T' (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1) hspan F'
    (fun x hx A hA => hF x A (Finset.mem_filter.mp hA).1) W (R : ℝ) N Cg
    (by exact_mod_cast hR) hN hCg
    (fun x hx => ⟨(hnorm x (Finset.mem_filter.mp hx).1).1,
      (hnorm x (Finset.mem_filter.mp hx).1).2.le⟩)
    (fun x hx A hA s => congrFun (Finset.mem_filter.mp hA).2 s)
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwall x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
  calc
    _ = ∑ x ∈ T', ∑ A ∈ F' x, W A := by
      simp only [T', F', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
      · simp [hp]
      · simp [hp]
    _ ≤ _ := hb

private theorem special_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (_ : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (_ : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
    512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
    ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j)
  let l : Fin 3 := ![2, 1, 0] p
  have hli : l ≠ (columnPair p).1 := by fin_cases p <;> decide
  have hlj : l ≠ (columnPair p).2 := by fin_cases p <;> decide
  have h14 : D.h ^ 14 ≤ (q : ℝ) :=
    (pow_le_pow_right₀ D.h_one (by norm_num : 14 ≤ 26)).trans hparam
  have hb := special_shell_le D q R (Fact.out : q.Prime).pos hR T'
    (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1)
    (fun x hx => hnorm x (Finset.mem_filter.mp hx).1)
    (columnPair p).1 (columnPair p).2 l hli hlj
    (fun x hx => hnonzero x (Finset.mem_filter.mp hx).1 l)
    (fun x hx => (Finset.mem_filter.mp hx).2) F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1) W N Cd hN hCd h14
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwdist x (Finset.mem_filter.mp hx).1 A
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2.2)
  have heq : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) =
      ∑ x ∈ T', ∑ A ∈ F' x, W A := by
    simp only [T', F', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
    · simp [hp]
    · simp [hp]
  rw [heq]
  exact hb

private theorem combine_case_bounds (D : RowData) (q : ℕ) [Fact q.Prime]
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (F : IntVector → Finset IntMatrix) (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (haff : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
      (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2)
    (hspecial : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  let faff := fun x => ∑ A ∈ (F x).filter
    (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A
  let fadd := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A
  let fspecial := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ExceptionalVector (fun i => (x i : ZMod q)) p ∧
      ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A
  have hpoint (x : IntVector) (hx : x ∈ T) :
      (∑ A ∈ F x, W A) ≤ faff x + ∑ p : Fin 3, (fadd p x + fspecial p x) := by
    have hh := matrix_sum_le_three_case_sums q x (hprimitive x hx) (F x) W
      (hW x hx) (hcap x hx)
    simpa only [faff, fadd, fspecial, exceptionalVector_reduction] using hh
  have haff' : (∑ x ∈ T, faff x) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
    calc
      _ = ∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
          (A.map (Int.castRingHom (ZMod q))).col), W A := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr
        · apply Finset.filter_congr
          intro A hA
          rfl
        · intro A hA
          rfl
      _ ≤ _ := haff
  calc
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
        ∑ x ∈ T, (faff x + ∑ p : Fin 3, (fadd p x + fspecial p x)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ x ∈ T, faff x) + ∑ p : Fin 3,
        ((∑ x ∈ T, fadd p x) + (∑ x ∈ T, fspecial p x)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ (1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2) +
        ∑ _p : Fin 3, ((125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) +
          (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2)) := by
      apply add_le_add haff'
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = _ := by simp; ring

theorem combined_shell_le (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (hwaff : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  have haff := affine_shell_le D q R T hR hprimitive hnorm F hF W N Ca hN hCa
    hcoord hproj hwaff hexclude
  have hadd := additional_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  have hspecial := special_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  exact combine_case_bounds D q T hprimitive F W N Ca Cg Cd hW hcap haff hadd hspecial

end Problem355.ZeroDeterminantCount

end

end OAI
end

section -- MOD ZEROGLOBALCOUNT
namespace OAI

noncomputable section
namespace Problem355.ZeroGlobalCount

open Matrix PrimitiveNormal ZeroDeterminantCount
open scoped BigOperators
open scoped Classical

def countConstant (Ca Cg Cd : ℝ) : ℝ :=
  4 * (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant

lemma countConstant_nonneg {Ca Cg Cd : ℝ}
    (ha : 0 ≤ Ca) (hg : 0 ≤ Cg) (hd : 0 ≤ Cd) :
    0 ≤ countConstant Ca Cg Cd := by
  unfold countConstant planeConstant
  positivity

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (Ca Cg Cd : ℝ) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ))
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, (A.map (Int.castRingHom (ZMod q))).col i ∈ T)
    (haffine : ∀ A ∈ S,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hwide : ∀ A ∈ S, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hdistinct : ∀ A ∈ S,
      (∃ i j : Fin 3, (A.map (Int.castRingHom (ZMod q))).col i ≠
        (A.map (Int.castRingHom (ZMod q))).col j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12)
    (hexclude : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, IsPrimitive x → A *ᵥ x = 0 →
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ A ∈ S, W A) ≤ countConstant Ca Cg Cd * (N : ℝ) ^ 6 /
      (D.I : ℝ) ^ 2 * (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  classical
  let K : ℝ := (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) *
    planeConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K, planeConstant]; positivity
  have htotal := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound
    S W hW hdet hheight hproj (2 * N) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound) hK
  have hshell : ∀ i : ℕ,
      ∑ x ∈ (normalBox (2 * N)).filter (fun x =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ x = 0), W A ≤ K := by
    intro i
    let T := (normalBox (2 * N)).filter (fun x =>
      (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1))
    let F := fun x => S.filter (fun A => A *ᵥ x = 0)
    have hp : ∀ x ∈ T, IsPrimitive x := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).1
    have hxne : ∀ x ∈ T, ∀ j, x j ≠ 0 := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).2.1
    have hn : ∀ x ∈ T, ((2 ^ i : ℕ) : ℝ) ≤ ‖toEuclidean x‖ ∧
        ‖toEuclidean x‖ < 2 * ((2 ^ i : ℕ) : ℝ) := by
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hh
    have hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ j, A j ∈ D.L := by
      intro x A hA
      exact ⟨(Finset.mem_filter.mp hA).2, hrows A (Finset.mem_filter.mp hA).1⟩
    have hc : ∀ x ∈ T, ∀ A ∈ F x, ∀ j k, |(A j k : ℝ)| ≤ 2 * (N : ℝ) := by
      intro x hx A hA j k
      exact_mod_cast hbound A (Finset.mem_filter.mp hA).1 j k
    have hpr : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
        A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
        PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t := by
      intro x hx A hA
      have ha := (Finset.mem_filter.mp hA).1
      exact ⟨0, 1, hheight A ha 0, hheight A ha 1, hproj A ha 0 1 (by decide)⟩
    exact ZeroDeterminantCount.combined_shell_le D q (2 ^ i) hEq hparam T
      (pow_pos (by decide) _) hp hxne hn F hF W (N : ℝ) Ca Cg Cd
      (Nat.cast_nonneg _) hCa hCg hCd
      hc hpr
      (fun x hx A hA => hW A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hw => hcap A (Finset.mem_filter.mp hA).1 hw)
      (fun x hx A hA ha => haffine A (Finset.mem_filter.mp hA).1 ha)
      (fun x hx A hA ha hw => hexclude A (Finset.mem_filter.mp hA).1 x
        (hp x hx) (Finset.mem_filter.mp hA).2 ha hw)
      (fun x hx A hA => hwide A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hne => hdistinct A (Finset.mem_filter.mp hA).1 hne)
  have hb := htotal hshell
  convert hb using 1 ; dsimp [K, countConstant] ; push_cast ; ring_nf

end Problem355.ZeroGlobalCount

end

end OAI
end

section -- MOD AUXILIARYZEROCOUNT
namespace OAI

noncomputable section

namespace Problem355.AuxiliaryZeroCount

open Matrix PrimitiveNormal ZeroDeterminantCount LiftingProbability
open scoped BigOperators

def countConstant : ℝ :=
  ZeroGlobalCount.countConstant 8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  ZeroGlobalCount.countConstant_nonneg (by norm_num) (by positivity) (by positivity)

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (L : AuxiliarySampling.Law q ((D.B ^ D.k) ^ 2))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ)) :
    (∑ A ∈ S, auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2 *
        (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  apply ZeroGlobalCount.weighted_count_le_log D q N hN hEq hparam S
    (fun A => auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)
    (by norm_num) (by positivity) (by positivity)
    (fun A _ => auxiliaryWeight_nonneg q L.size L.weight L.sets L.weight_nonneg _)
    hdet hrows hheight hproj hbound
  · intro A hA hpositive
    obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos
      (A.map (Int.castRingHom (ZMod q))).col hpositive
    exact ⟨L.sets ω, L.isCap ω, hω⟩
  · intro A hA hAI
    exact L.weight_le_eight _ hAI
  · intro A hA
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_two_main_square (A.map (Int.castRingHom (ZMod q))).col
  · intro A hA hne
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_four_main_square (A.map (Int.castRingHom (ZMod q))).col hne
  · intro A hA x hx hkernel hAI hpositive
    simpa only [RowData.h, Nat.cast_pow] using
      L.kernel_norm_gt_main_square A hpositive hAI hx.ne_zero hkernel

end Problem355.AuxiliaryZeroCount

end

end OAI
end

section -- MOD ZEROROWDATA
namespace OAI

noncomputable section

namespace Problem355.PrimePowerData

open ZeroDeterminantCount

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

def toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime) : RowData where
  B := B
  b := d.b
  e := d.e
  k := k
  prime := hB
  e_le_k := d.e_le_k
  L := PrimePowerRowData.rowModule C
  C := PrimePowerRowData.integerLift C
  P := d.left
  Q := d.right
  diagonal := PrimePowerRowData.integerLift_diagonalization d hB
  contains := PrimePowerRowData.larger_divisor_nsmul_mem d
  rows := PrimePowerRowData.integerLift_row_mem hB
  index_eq := PrimePowerRowData.rowModule_index d hB

@[simp] theorem toZeroRowData_L (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).L =
      (RowLattice.integerRowLattice (B ^ k) C).toIntSubmodule := rfl

@[simp] theorem toZeroRowData_h (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).h = (B : ℝ) ^ k := rfl

@[simp] theorem toZeroRowData_I (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).I = B ^ (d.b + d.e) := rfl

@[simp] theorem toZeroRowData_E (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).E = B ^ d.e := rfl

theorem toZeroRowData_index_real (d : PrimePowerData B k C) (hB : B.Prime) :
    ((d.toZeroRowData hB).I : ℝ) = (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
  simp only [toZeroRowData_I, pow_add, Nat.cast_mul, Nat.cast_pow]

theorem orbit_rows_mem_toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ (d.toZeroRowData hB).L :=
  PrimePowerRowData.orbit_rows_mem A hA i

theorem toZeroRowData_E_isUnit (d : PrimePowerData B k C) (hB : B.Prime)
    {q : ℕ} (hcop : (B ^ k).Coprime q) :
    IsUnit ((d.toZeroRowData hB).E : ZMod q) := by
  simpa only [toZeroRowData_E, Int.cast_natCast] using
    PrimePowerRowData.larger_divisor_isUnit d hcop

end Problem355.PrimePowerData

end

end OAI
end

section -- MOD UNIFORMFIXEDFIBERCOUNT
namespace OAI

noncomputable section

namespace Problem355.UniformFixedFiberCount

open Finset

lemma log_four_mul_le {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) :=
  ZeroCountNormalization.log_four_mul_le_two_log_two_mul hN

lemma normal_log_le_log_square {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 :=
  ZeroCountNormalization.normal_log_le_squared_log hN

def commonConstant (Czero Cnonzero : ℝ) : ℝ :=
  Cnonzero + 2 * Czero / (Real.log 2) ^ 2

lemma commonConstant_nonneg {Czero Cnonzero : ℝ}
    (hzero : 0 ≤ Czero) (hnonzero : 0 ≤ Cnonzero) :
    0 ≤ commonConstant Czero Cnonzero := by
  unfold commonConstant
  positivity

theorem sum_fiber_le {α : Type*} (S : Finset α) (d : α → ℤ) (W : α → ℝ)
    {N U Czero Cnonzero : ℝ} (hN : 1 ≤ N) (hU : 0 ≤ U)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (hzero : (∑ x ∈ S.filter (fun x => d x = 0), W x) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * U)
    (t : ℤ) (hnonzero : t ≠ 0 →
      (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
        Cnonzero * (Real.log (2 * N)) ^ 2 * U) :
    (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
      commonConstant Czero Cnonzero * (Real.log (2 * N)) ^ 2 * U := by
  classical
  by_cases ht : t = 0
  · subst t
    apply hzero.trans
    have habs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normal_log_le_log_square hN) hCzero) hU
    have hextra : 0 ≤ Cnonzero * (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at habs ⊢
    nlinarith only [habs, hextra]
  · apply (hnonzero ht).trans
    have hextra : 0 ≤ (2 * Czero / (Real.log 2) ^ 2) *
        (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at hextra ⊢
    nlinarith only [hextra]

theorem lifted_small_event_le_of_cases
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ Czero Cnonzero : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hzero :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2))
    (hnonzero : ∀ t : ℤ, |t| ≤ τ → t ≠ 0 →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Cnonzero * (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ),
      LiftingProbability.liftedMass f g O w V s (L ^ 9) x) ≤
        (commonConstant Czero Cnonzero / c₀) *
          (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 * (h : ℝ) * D /
            ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  apply LiftingProbability.lifted_small_event_le f g d O hO w V s h q L
    hs hh hq hL hw S hwidth c hres hD hE hc₀
    (commonConstant_nonneg hCzero hCnonzero) horbit
  intro t ht
  have hN : (1 : ℝ) ≤ ((L * (h * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hL (Nat.mul_pos hh hq)
  have hz :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            (((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) := by
    simpa only [mul_div_assoc] using hzero
  have hb := sum_fiber_le (S.filter (fun x => f x ∈ O)) d
    (fun x => LiftingProbability.auxiliaryWeight q s w V (g x))
    hN (show 0 ≤ ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2) by positivity)
    hCzero hCnonzero hz t (fun hne => by
      simpa only [mul_div_assoc] using hnonzero t ht hne)
  simpa only [mul_div_assoc] using hb

theorem matrix_fiber_le_of_zero_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (W : NonzeroWeightedCount.IntMatrix → ℝ) (w Czero : ℝ)
    (hw : 0 ≤ w) (hCzero : 0 ≤ Czero)
    (hW : ∀ A ∈ S,
      AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) → W A ≤ w)
    (hzero : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * N ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t), W A) ≤
      commonConstant Czero (w * NonzeroWeightedCount.boxConstant) *
        Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) *
        (N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2) := by
    simpa only [mul_div_assoc] using hzero
  have hdiag : C = (d.left : Matrix _ _ _) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ d.b) (B ^ d.e) *
        (d.right : Matrix _ _ _) := by
    simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization
  have hb := sum_fiber_le S Matrix.det W hN
    (show 0 ≤ N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 by positivity)
    hCzero (mul_nonneg hw NonzeroWeightedCount.boxConstant_pos.le) hz t (by
      intro ht
      have hc := NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB
        d.b_le_k d.e_le_k d.b_le_e C d.left d.right hdiag N hN
        (S.filter (fun A => A.det = t))
        (fun A hA => horbit A (Finset.mem_filter.mp hA).1)
        (fun A hA => hbox A (Finset.mem_filter.mp hA).1)
        t ht (fun A hA => (Finset.mem_filter.mp hA).2) W w hw (by
          intro A hA
          obtain ⟨hAS, hAt⟩ := Finset.mem_filter.mp hA
          exact hW A hAS (SmallDeterminantWeight.affineIndependent_columns A
            (by simpa only [hAt] using ht) (by simpa only [hAt] using htq)))
      simpa only [mul_div_assoc] using hc)
  simpa only [mul_div_assoc] using hb

lemma box_height_ne_zero {N : ℕ} (hN : 1 ≤ N)
    (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (j : Fin 3) : A 2 j ≠ 0 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hp : (0 : ℝ) < A 2 j := hNp.trans_le (hbox j).2.2.2.2.1
  intro hz
  simp only [hz, Int.cast_zero, lt_self_iff_false] at hp

lemma box_abs_le_two_mul {N : ℕ} (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (i j : Fin 3) : |A i j| ≤ (2 * N : ℕ) := by
  have hr : |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
    have hj := hbox j
    fin_cases i
    · change |(A 0 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.1]
      linarith [hj.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 1 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.2.2.1]
      linarith [hj.2.2.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 2 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg ((Nat.cast_nonneg N).trans hj.2.2.2.2.1)]
      exact hj.2.2.2.2.2.le
  exact_mod_cast hr

def countConstant : ℝ :=
  commonConstant AuxiliaryZeroCount.countConstant (8 * NonzeroWeightedCount.boxConstant)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  commonConstant_nonneg AuxiliaryZeroCount.countConstant_nonneg
    (mul_nonneg (by norm_num) NonzeroWeightedCount.boxConstant_pos.le)

lemma countConstant_pos : 0 < countConstant := by
  unfold countConstant commonConstant
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) NonzeroWeightedCount.boxConstant_pos)
    (by have := AuxiliaryZeroCount.countConstant_nonneg; positivity)

theorem matrix_fiber_le
    {B k q : ℕ} (hB : B.Prime) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (L : AuxiliarySampling.Law q ((B ^ k) ^ 2))
    (hcop : (B ^ k).Coprime q) (hparam : ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ))
    (N : ℕ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz := AuxiliaryZeroCount.weighted_count_le_log (d.toZeroRowData hB) q N hN
    (d.toZeroRowData_E_isUnit hB hcop)
    (by simpa only [PrimePowerData.toZeroRowData_h] using hparam) L
    (S.filter (fun A => A.det = 0))
    (fun A hA => (Finset.mem_filter.mp hA).2)
    (fun A hA i => d.orbit_rows_mem_toZeroRowData hB A
      (horbit A (Finset.mem_filter.mp hA).1) i)
    (fun A hA => box_height_ne_zero hN A (hbox A (Finset.mem_filter.mp hA).1))
    (fun A hA => hproj A (Finset.mem_filter.mp hA).1)
    (fun A hA => box_abs_le_two_mul A (hbox A (Finset.mem_filter.mp hA).1))
  have hzero : (∑ A ∈ S.filter (fun A => A.det = 0),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      AuxiliaryZeroCount.countConstant * (Real.log (4 * (N : ℝ)) / Real.log 2) *
        (N : ℝ) ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    rw [d.toZeroRowData_index_real hB] at hz
    convert hz using 1
    ring
  exact matrix_fiber_le_of_zero_count hB.pos C d (N : ℝ)
    (by exact_mod_cast hN) S horbit hbox
    (fun A => LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 AuxiliaryZeroCount.countConstant (by norm_num)
    AuxiliaryZeroCount.countConstant_nonneg
    (fun A _ hAI => L.weight_le_eight _ hAI) hzero t htq

end Problem355.UniformFixedFiberCount

end

end OAI
end

section -- MOD TYPEDFIXEDFIBERCOUNT
namespace OAI

noncomputable section
namespace Problem355.TypedFixedFiberCount

open Matrix IntegerSampling OrbitSampling IntegerMatrixEvents
open scoped BigOperators
open scoped Classical

def orbitEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fun A =>
    Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C)

theorem orbitEvent_filter_det (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) :
    (orbitEvent N h C).filter (fun A => A.det = t) = fixedDetEvent N h C t := by
  ext A
  simp only [orbitEvent, fixedDetEvent, fixedDetProperty, Finset.mem_filter]
  tauto

theorem orbitEvent_reduction {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (transpose C) := by
  exact fixedDetProperty_reduction
    (show fixedDetProperty h C A.det A from ⟨(Finset.mem_filter.mp hA).2.1,
      (Finset.mem_filter.mp hA).2.2, rfl⟩)

theorem orbitEvent_box {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (j : Fin 3) :
    Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)) := by
  have hAm := (Finset.mem_filter.mp hA).1
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hAm
  exact IntegerPointLaw.column_inBox (x j)

theorem orbitEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  apply fixedDetEvent_projections (t := A.det) (h := h) (C := C) (N := N) _ i j hij
  rw [← orbitEvent_filter_det]
  exact Finset.mem_filter.mpr ⟨hA, rfl⟩

theorem raw_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ fixedDetEvent N (B ^ k) C t,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
          Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
            ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  have hz : (∑ A ∈ (orbitEvent N (B ^ k) C).filter (fun A => A.det = 0),
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    simpa only [orbitEvent_filter_det] using hzero
  have hb := UniformFixedFiberCount.matrix_fiber_le_of_zero_count hB
    (transpose C) d (N : ℝ) (by exact_mod_cast hN) (orbitEvent N (B ^ k) C)
    (fun A hA => orbitEvent_reduction hA) (fun A hA j => orbitEvent_box hA j)
    (matrixWeight q aux.size aux.weight aux.sets) 8 Czero (by norm_num) hCzero
    (fun A _ hAI => aux.weight_le_eight _ hAI) hz t htq
  simpa only [orbitEvent_filter_det, NonzeroAuxiliaryCount.countConstant] using hb

theorem typed_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
        project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue (B ^ k) (x j)) ∈ orbitFinset (MainGroup (B ^ k)) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
        (fun j => residue q (x j))) ≤
      UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
        Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          (((B : ℝ) ^ d.b) ^ 2 * ((B : ℝ) ^ d.e) ^ 2) := by
  rw [sum_fixedDet_nested_event]
  simpa only [mul_pow] using raw_fiber_le_of_zero_count hB C d aux hN Czero hCzero
    hzero t htq

end Problem355.TypedFixedFiberCount

end

end OAI
end

section -- MOD ACTUALWEIGHTEDFIBERCOUNT
namespace OAI

noncomputable section

namespace Problem355.ActualPointLaw

open Matrix Parameters IntegerSampling OrbitSampling IntegerMatrixEvents
open TypedFixedFiberCount
open scoped BigOperators
open scoped Classical

theorem weightedFiberBound_of_matrix_count (K : ℝ)
    (hraw : ∀ {B k q : ℕ} (_ : B.Prime) [Fact q.Prime],
      ∀ (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
        (d : PrimePowerData B k C)
        (L : AuxiliarySampling.Law q ((B ^ k) ^ 2)),
      (B ^ k).Coprime q → ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ) →
      ∀ (N : ℕ), 1 ≤ N → ∀ (S : Finset IntMatrix),
      (∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
        Section04Orbit.slOrbit C) →
      (∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ))) →
      (∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
        PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j) →
      ∀ t : ℤ, |t| < (q : ℤ) →
      (∑ A ∈ S.filter (fun A => A.det = t),
        LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
          (A.map (Int.castRingHom (ZMod q))).col) ≤
        K * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    {r : ℕ} [Fact r.Prime] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux K := by
  classical
  let : NeZero D.B := ⟨D.base_prime.ne_zero⟩
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  unfold WeightedFiberBound
  intro z t ht
  have hparam : ((D.B : ℝ) ^ heilbronnK) ^ 26 ≤ (D.q : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (pow_pos D.base_prime.pos heilbronnK)
      (by norm_num : 26 ≤ 100)).trans D.auxiliary_lower.le
  have htq : |t| < (D.q : ℤ) :=
    ht.trans_lt (by exact_mod_cast D.tau_lt_q)
  have hb := hraw D.base_prime
    (transpose (fun j => MainDigitLaw.column D (z j))) (latentSmith D z) aux
    D.coprime hparam D.N D.N_pos
    (orbitEvent D.N (D.B ^ heilbronnK) (fun j => MainDigitLaw.column D (z j)))
    (fun A hA => orbitEvent_reduction hA)
    (fun A hA j => orbitEvent_box hA j)
    (fun A hA i j hij => orbitEvent_projections hA i j hij) t htq
  change (∑ A ∈ (orbitEvent D.N (D.B ^ heilbronnK)
      (fun j => MainDigitLaw.column D (z j))).filter (fun A => A.det = t),
      matrixWeight D.q aux.size aux.weight aux.sets A) ≤ _ at hb
  rw [orbitEvent_filter_det, ← sum_fixedDet_nested_event] at hb
  have hden : ((D.B : ℝ) ^ (latentSmith D z).b *
      (D.B : ℝ) ^ (latentSmith D z).e) ^ 2 =
      (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
        ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2) := by
    rw [Nat.cast_pow, Nat.cast_pow, mul_pow]
  rw [hden] at hb
  exact hb

theorem weightedFiberBound {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) [Fact D.q.Prime]
    (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux UniformFixedFiberCount.countConstant :=
  weightedFiberBound_of_matrix_count _ UniformFixedFiberCount.matrix_fiber_le D aux

end Problem355.ActualPointLaw

end

end OAI
end

section -- MOD MAIN
namespace OAI

noncomputable section

namespace Problem355

theorem heilbronn_power_lower_bound :
    0 < heilbronnExponent ∧ ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point, Filter.Tendsto n Filter.atTop Filter.atTop ∧ ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧ triangleAreasAtLeast (P j) (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  let Ct : ℝ := (128 / 7 : ℝ) * UniformFixedFiberCount.countConstant
  have hCt : 0 ≤ Ct :=
    mul_nonneg (by norm_num) UniformFixedFiberCount.countConstant_nonneg
  apply ParameterSampling.heilbronn_power_lower_bound_of_point_laws
    8 Ct (by norm_num) hCt
  refine ⟨0, ?_⟩
  intro r _ hr _ D
  let : Fact r.Prime := ⟨hr⟩
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  refine ⟨ActualPointLaw.pointLaw D, ActualPointLaw.pairProbability_le D, ?_⟩
  exact ActualPointLaw.tripleProbability_le_of_count D
    UniformFixedFiberCount.countConstant_nonneg
    (fun A => ActualPointLaw.weightedFiberBound_of_matrix_count
      UniformFixedFiberCount.countConstant
      @UniformFixedFiberCount.matrix_fiber_le D A)

end Problem355

end

end OAI
end

end Erdos507Port
