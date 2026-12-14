import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part000Degree
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part008UniformBound
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part000DivisorBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic
section

/-!
# Arithmetic conventions for C

We take number fields inside our fixed algebraic closure `K`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-- For number fields, use with `[NumberField E]`. -/
abbrev Num := IntermediateField ℚ K

/-- Absolute logarithmic projective height. -/
abbrev hgt {ι : Type} (x : ι → K) : ℝ := OAI.NumberTheory.Transcendence.Arith.projectiveHeight x

open Classical in
/-- Logarithmic radical in E. Intended for tuples defined over E. -/
def rad (E : Num) [NumberField E] {ι : Type} (x : ι → K) : ℝ :=
  if h : ∀ i, x i ∈ E then radical (fun i => (⟨x i, h i⟩ : E)) else 0

lemma rad_eq {E : Num} [NumberField E] {ι : Type} {x : ι → K} (h : ∀ i, x i ∈ E) :
    rad E x = radical (fun i => (⟨x i, h i⟩ : E)) := dite_eq_left h

def Triple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u → ∃ C : ℝ,
    ∀ (E : Num) [NumberField E] (x : Fin 3 → K),
      (∀ i, x i ∈ E) → (∀ i, x i ≠ 0) → ∑ i, x i = 0 →
        hgt x ≤ c * rad E x + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
section

/-!
# A curve height

An elementary Weil function for a point divisor, by two rational functions (one local
parameter and one function with a single pole). Classical function-field language.
At exceptional evaluations (zero/pole), individual values may be junk; absolute heights
are determined up to bounded terms so changing finitely many values is harmless.
All global heights here are absolute logarithmic.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

namespace CurveHeight

def parameter (P : Place F) : F := Classical.epsilon fun x => P.ord x = 1

def singlePole (P : Place F) : F := Classical.epsilon fun x =>
  P.ord x < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord x

def ld (x : F) (P : Place F) (v : Emb K) : ℝ := Real.log (v.abv (P.res x))

def detector (P Q : Place F) (v : Emb K) : ℝ :=
  max 0 (min (-ld (parameter P) Q v) (ld (singlePole P) Q v))

def loc (Q : Place F) : Divisor F →+ (Emb K → ℝ) :=
  Finsupp.liftAddHom fun P =>
    AddMonoidHom.mk' (fun n => n • detector P Q) (fun _ _ => add_smul ..)

end CurveHeight

/-- Additive height on divisors. -/
def divHt (Q : Place F) : Divisor F →+ ℝ :=
  (Emb.mean K).toAddMonoidHom.comp (CurveHeight.loc Q)

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
section

/-!
# Height interface for curves

In the radical comparison, `marks x ⊆ marks y ∪ D.support` compares the support of poles and
zeros of coordinate ratios. The fields must contain the evaluations of a finite set of
rational functions at the point; `res_mem` lets one reduce to evaluating given generators.

See `HeightMachine.lean` for the proof of this API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open OAI.NumberTheory.Transcendence.Arith Filter

class HeightMachine : Prop where

  divHt_nonneg {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
      {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ divHt P D

  divHt_lineDiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place F, |divHt P (lineDiv x) - hgt (fun i => P.res (x i))| ≤ C

  divHt_poles {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (poles x) - height (P.res x)| ≤ C

  divHt_divs {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (divs x)| ≤ C

  divHt_equiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (σ : F ≃ₐ[K] F) (j : Place F ≃ Place F)
      (hord : ∀ P x, (j P).ord x = P.ord (σ x))
      (hres : ∀ P x, (j P).res x = P.res (σ x))
      (D D' : Divisor F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place F, |divHt (j P) D - divHt P D'| ≤ C

  divHt_lower {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Fintype ι] (D : ι → Divisor F) (c : ι → ℝ)
      (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place F, C ≤ ∑ i, c i * divHt P (D i)

  rad_compare {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D + C

  rad_compare_save {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support)
      (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb K, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D - M / m + C

  res_mem {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
      (s : Finset F) :
    ∃ E₀ : Num, NumberField E₀ ∧
      ∀ᶠ P : Place F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E

export HeightMachine (divHt_nonneg divHt_lineDiv divHt_poles divHt_divs divHt_equiv divHt_lower
  rad_compare rad_compare_save)

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end
