import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part000DivisorBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part032DegreeEstimate
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part039ThreeTerms
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part042HeightProperties
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part059RadicalExtension

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.PlaneCurve
section

/-!
# Four-term plane curves

We work on the affine chart `[1:x:y:-1-x-y]`, which contains the boundary
complement. The irreducible projective curves not contained in the boundary
are thus specified by irreducible bivariate polynomials whose loci meet the
boundary complement (take the projective closure). We normalize leading
coefficient lex to one.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

abbrev Poly := MvPolynomial (Fin 2) K

def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]

def U (x : Fin 2 → K) : Prop :=
  ∀ i, coords x i ≠ 0

def locus (p : Poly) : Set (Fin 2 → K) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}

structure PlaneCurve (p : Poly) : Prop where
  irr : Irreducible p
  monic : MonomialOrder.lex.leadingCoeff p = 1
  meets : (locus p).Nonempty

/-- Curves encoded as above. -/
structure Curve where
  poly : Poly
  valid : PlaneCurve poly

/-- Plane degree. -/
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.FunctionField
section

/-!
# Function field of a plane curve
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve

variable (s : Curve)

def ideal : Ideal Poly := Ideal.span {s.poly}

instance : s.ideal.IsPrime := by
  let _ : IsPrincipalIdealRing K := DivisionSemiring.isPrincipalIdealRing K
  exact (Ideal.span_singleton_prime s.valid.irr.ne_zero).mpr s.valid.irr.prime

abbrev CoordRing := Poly ⧸ s.ideal

/-- Fraction field of the coordinate ring. -/
def Fn := FractionRing s.CoordRing

/-- Field structure on the fraction ring of the plane coordinate ring. -/
abbrev coordinateFractionField : Field (FractionRing s.CoordRing) :=
  inferInstance

instance : Field s.Fn := s.coordinateFractionField
instance : Algebra K s.Fn := by
  change Algebra K (FractionRing s.CoordRing)
  infer_instance
instance : Algebra s.CoordRing s.Fn := by
  change Algebra s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsScalarTower K s.CoordRing s.Fn := by
  change IsScalarTower K s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsFractionRing s.CoordRing s.Fn := by
  change IsFractionRing s.CoordRing (FractionRing s.CoordRing)
  infer_instance

/-- Coordinate functions of affine chart. -/
def χ (i : Fin 2) : s.Fn :=
  algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk _ (MvPolynomial.X i))

/-- Four coordinate functions. -/
def f : Fin 4 → s.Fn := coords s.χ

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
section

/-!
# The smallest exception (Theorem C)

* `K` fixed algebraic closure of ℚ, `coords x` the four coordinates,
  `U` the boundary complement.
* `Curve` represents an irreducible plane curve (over `K`) meeting `U`
  by its normalized irreducible equation in this chart; projective
  closure understood. `Curve.m` is its plane degree (total degree).
* We use classical function-field definitions on the normalization:
  the field `Fn` of the irreducible plane equation, genus by Riemann
  spaces, points by places. Marks are points above boundary: the four
  coordinate functions have nonconstant vector of orders there
  (after making minimum zero, some coordinate vanishes).
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-- Normalization genus. -/
def Curve.g (s : Curve) : ℕ := genus s.Fn

/-- Number of distinct geometric points of the normalization over the boundary. -/
def Curve.r (s : Curve) : ℕ := (marks s.f).ncard

/-- Both tests include equality. -/
def Box (c : ℝ) (s : Curve) : Prop :=
  s.g = 0 ∧ (s.m : ℝ) ≥ c * ((s.r : ℝ) - 2) ∨
  s.g = 1 ∧ (s.m : ℝ) ≥ c * (s.r : ℝ)

/-- Normalized equations passing the test. -/
def bad (c : ℝ) : Set Poly :=
  {p | ∃ s : Curve, Box c s ∧ s.poly = p}

/-- The claimed locus: union in U. -/
def exceptional (c : ℝ) : Set (Fin 2 → K) :=
  ⋃ p ∈ bad c, locus p

def equation (c : ℝ) : Poly := ∏ᶠ p ∈ bad c, p

/-- Zariski closed subset of U. -/
def Closed (Z : Set (Fin 2 → K)) : Prop :=
  ∃ ps : Set Poly, Z = {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0}

/-- Inequality on a set (intersected with U). For number fields inside K,
coordinates in E. -/
def Estimate (c : ℝ) (S : Set (Fin 2 → K)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : Num) [NumberField E] (x : Fin 2 → K),
    U x → x ∈ S → (∀ i, coords x i ∈ E) →
      hgt (coords x) ≤ c * rad E (coords x) + C * cost u E

/-- Unbounded excess on the curve (even in intersection with any
basic open meeting the curve here), already over a fixed field. -/
def Forced (c : ℝ) (s : Curve) : Prop :=
  ∃ (E : Num) (_hE : NumberField E),
    ∀ (M : ℝ) (p : Poly), (locus s.poly \ locus p).Nonempty →
      ∃ x ∈ locus s.poly \ locus p, (∀ i, coords x i ∈ E) ∧
        c * rad E (coords x) + M < hgt (coords x)

/-- The closed exception result at c. -/
structure Smallest (c : ℝ) : Prop where
  /-- Finitely many such curves. -/
  finite : (bad c).Finite
  /-- Their product equation is nonzero and cuts out their union. -/
  nonzero : equation c ≠ 0
  union_eq : exceptional c = locus (equation c)
  /-- Defined over ℚ. -/
  rational : ∃ q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.map (algebraMap ℚ K) q = equation c
  closed : Closed (exceptional c)
  proper : ∃ x, U x ∧ x ∉ exceptional c
  /-- Not even a nonempty relatively open finite set in this locus. -/
  no_isolated : ∀ p : Poly, (exceptional c \ locus p).Nonempty →
    (exceptional c \ locus p).Infinite
  /-- The inequality holds outside. -/
  upper : Estimate c (exceptional c)ᶜ
  /-- Smallest among all closed exceptions. -/
  minimal : ∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z
  /-- Curve-wise versions. -/
  good : ∀ s : Curve, ¬ Box c s → Estimate c (locus s.poly)
  forced : ∀ s : Curve, Box c s → Forced c s

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.TripleBound
section

/-!
# The initial exception and the triple estimate for C

* Absolute triple inequality
* Initial estimate outside an equation of bounded degree (apply
  `ComputableExceptionalDegree 3 D` then dehomogenize its form; paper 5798–5812)
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open MvPolynomial

theorem triple (hb : AbsoluteTriple) : Triple := by
  intro c hc u hu
  obtain ⟨C, h⟩ := hb c hc u hu
  refine ⟨C, fun E _ x hx hn hsum => ?_⟩
  rw [hgt_eq hx, rad_eq hx]
  let y : Fin 3 → E := fun i => ⟨x i, hx i⟩
  apply h E y
  · exact E.val.injective (by rw [map_sum, map_zero]; exact hsum)
  · intro i hi
    exact hn i (by simpa [y] using congrArg Subtype.val hi)

private lemma slice {P : MvPolynomial (Fin 3) ℚ} (hn : P ≠ 0)
    (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin 2) K, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x q = aeval ![1, x 0, x 1] P := by
  obtain ⟨p, pn, pd, pe⟩ := HigherAbc.slice (m := 2) (by decide) hn hp
  let f := algebraMap ℚ K
  refine ⟨map f p, ?_, ?_, ?_⟩
  · intro h
    exact pn (map_injective _ f.injective (h.trans (map_zero _).symm))
  · rw [totalDegree, support_map_of_injective _ f.injective]
    exact pd
  · intro x
    rw [eval_map, ← pe K _ (by simp)]
    have h : ![1, x 0, x 1] ∘ Fin.succ = x := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    rfl

/-- Some admissible exception with computable degree bound. -/
def Initial (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / (n : ℝ) ≤ c →
      ∃ p : Poly, p ≠ 0 ∧ p.totalDegree ≤ D n ∧ Estimate c (locus p)ᶜ

theorem initial {D} (he : ComputableExceptionalDegree 3 D) : Initial D := by
  obtain ⟨hc, h⟩ := he
  refine ⟨hc, fun n hn c hc => ?_⟩
  obtain ⟨P, hPn, hPh, hPd, hP⟩ := h n hn
  obtain ⟨p, pn, pdeg, pe⟩ := slice hPn hPh
  refine ⟨p, pn, pdeg.trans hPd, fun u hu => ?_⟩
  obtain ⟨C, hU⟩ := hP u hu
  refine ⟨C, fun E _ x hx hg hmem => ?_⟩
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right hc (rad_nonneg E _)) le_rfl)
  rw [hgt_eq hmem, rad_eq hmem]
  let y : Fin 4 → E := fun i => ⟨coords x i, hmem i⟩
  apply hU E y
  · apply E.val.injective
    rw [map_sum, map_zero]
    change ∑ i, coords x i = 0
    simp [Fin.sum_univ_succ, coords]
  · intro i hi
    exact hx i (congrArg Subtype.val hi)
  · intro hz
    apply hg
    refine ⟨hx, ?_⟩
    have hh : ![1, x 0, x 1] = (fun i => E.val ((y ∘ Fin.castSucc) i)) := by
      funext i
      fin_cases i <;> rfl
    rw [pe, hh, ← comp_aeval_apply]
    exact (congrArg E.val hz).trans (map_zero _)

end OAI.NumberTheory.Vojta.Unbounded.Four

end
