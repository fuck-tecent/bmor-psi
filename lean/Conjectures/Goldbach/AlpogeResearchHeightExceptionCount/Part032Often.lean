import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part003Factor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part018Tile
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part105Square
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.Ultrafilter.Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.FrameTypes
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part000Degree
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part024PadicSpread
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part031Galois

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Drive.Defs
section

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

/-- A period matrix and an integral Galois action.
Continuity can be carried separately as `Continuous gal`. -/

structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The action mod n. -/
def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal

/-- Transport to dR coordinates. -/
def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))

lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]

/-- The auxiliary sheets and labels, common to several gates. -/
structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ

instance fieldvojpack32p0 : OAI.linearFormFieldType (@Deck.decEq) := @Deck.decEq
instance fieldvojpack32p1 : OAI.linearFormFieldType (@Deck.fin) := @Deck.fin
instance fieldvojpack32p2 : OAI.linearFormFieldType (@Deck.ne) := @Deck.ne

variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]

/-- Bounds on the polynomial representation used in a gate.
Variables include the inverse, so e.g. duals cause no difficulty here. -/
structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j

/-- Allowed integral translation vectors. -/
def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}

instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

namespace Deck

variable (D : Deck K ι n)

/-- Center of the tile. -/
def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h

structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b

/-- Sheets + jets + representation coordinates. -/
abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J

variable {m : ℕ}

/-- Galois covariance, formulated entrywise. -/
def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)

variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)

def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0

/-- After conjugation by the tile gauges, identity on the representation factor,
and preserving the center. -/
def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j

end Deck

/-- An arithmetic translation gate for `ρ`.
Parameters:
* `k` arbitrary fixed reference precision multiplier
* `c` cost constant
* `A` max localization/rank budget; also bounds translations
* `B` localization scales up to `A`; translation limited to `B` there
* `d` bounds representation
* `m` jet length -/
structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M

/-- `D` is a good deck enabling all the required gates. -/
structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)

/-- `c` works as cost constant at precision multiplier `k`. -/
def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A

/-- Drive readiness; if `Q`, quantitative thresholds. -/
def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c

variable {Q Q' : Prop}

lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩

lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩

end OAI.NumberTheory.Transcendence.Drive

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Scale.Defs
section

/-!
# Sequence fields at a given scale (P4)

Following P4 Section `sec:4`, we encode extraordinarily small values as
zeros in a new field. The field consists of sequences of controlled growth modulo
sequences smaller than every exponential in the scale, with bounds interpreted
on sets large for the ultrafilter.

**Representation convention:** we use a copy of `ℂ` also for this field. Indeed
it is algebraically closed of cardinality continuum. We use an isomorphism
identifying constant sequences of algebraic numbers with the corresponding
algebraic numbers. **Do not** identify general complex numbers with classes
of constant sequences: use the explicit map `σ.ι`.

The structure `Scale` bundles a choice of scale, ultrafilter and presentation
of the quotient as just described; `ScaleExistence` asserts availability for
every sequence and ultrafilter as in P4. The presentation is by the map
`σ.valSeq` which on moderate sequences is a surjective ring hom with exactly
the kernel in P4. Also bundled are data such as `σ.S` for the field of small
parameters, precisely specified as part of this presentation.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith
open Filter

section Predicates

variable (h : ℕ → ℕ) (ultra : Ultrafilter ℕ)

/-- Representatives for the sequence quotient. -/
def ScaleModerate (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in ultra, ‖z n‖ ≤ (2 : ℝ) ^ (C * h n)

/-- Representatives of zero in the sequence quotient. -/
def ScaleNegligible (z : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in ultra, ‖z n‖ < (2 : ℝ) ^ (-C * h n)

/-- The small parameters of P4 are classes admitting light representatives:
values in some fixed number field, logarithmic heights O(h), on a large set.
We use natural log in the height, giving the same O(h) as base two. -/
def ScaleLight (z : ℕ → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in ultra, z n ∈ F ∧ height (z n) ≤ C * h n

/-- Variant allowing varying number fields of bounded degree. -/
def ScaleLight' (z : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in ultra,
    IsAlgebraic ℚ (z n) ∧ (minpoly ℚ (z n)).natDegree ≤ d ∧ height (z n) ≤ C * h n

end Predicates

/-- Scale data with a presentation of the sequence field and small parameter fields. -/
structure Scale where
  h : ℕ → ℕ
  pos : ∀ n, 0 < h n
  tends : Tendsto h atTop atTop
  ultra : Ultrafilter ℕ
  ultra_free : (ultra : Filter ℕ) ≤ atTop

  /-- Quotient map, with unspecified values on non-moderate sequences. -/
  valSeq : (ℕ → ℂ) → ℂ
  valSeq_add {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x + y) = valSeq x + valSeq y
  valSeq_mul {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x * y) = valSeq x * valSeq y
  valSeq_surj (w : ℂ) : ∃ x, ScaleModerate h ultra x ∧ valSeq x = w
  valSeq_eq_zero {x} : ScaleModerate h ultra x →
    (valSeq x = 0 ↔ ScaleNegligible h ultra x)

  /-- Embedding by constant sequences; by convention fixes the algebraic numbers. -/
  ι : ℂ →ₐ[qbar] ℂ
  valSeq_const (x : ℂ) : valSeq (fun _ ↦ x) = ι x

  /-- Involution induced by conjugation. -/
  conj : ℂ ≃+* ℂ
  conj_spec {x} : ScaleModerate h ultra x →
    conj (valSeq x) = valSeq (fun n ↦ star (x n))

  /-- Small parameters (P4 S). -/
  S : IntermediateField qbar ℂ
  S_spec (w : ℂ) :
    w ∈ S ↔ ∃ x, ScaleLight h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

  /-- Allowing varying number fields (P4 S'). -/
  S' : IntermediateField qbar ℂ
  S'_spec (w : ℂ) :
    w ∈ S' ↔ ∃ x, ScaleLight' h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

namespace Scale

variable (σ : Scale)

abbrev Moderate := ScaleModerate σ.h σ.ultra
abbrev Negligible := ScaleNegligible σ.h σ.ultra
abbrev Light := ScaleLight σ.h σ.ultra
abbrev Light' := ScaleLight' σ.h σ.ultra

/-- `σ.Rep x w` says `x` represents `w` in the sequence quotient. -/
def Rep (x : ℕ → ℂ) (w : ℂ) : Prop := σ.Moderate x ∧ σ.valSeq x = w

end Scale

/-- Availability of the sequence field presentation for every scale and ultrafilter. -/
def ScaleExistence : Prop :=
  ∀ (h : ℕ → ℕ), (∀ n, 0 < h n) → Tendsto h atTop atTop →
  ∀ ultra : Ultrafilter ℕ, (ultra : Filter ℕ) ≤ atTop →
    ∃ σ : Scale, σ.h = h ∧ σ.ultra = ultra

end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.Arith.Often
section

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory

namespace Often

scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩

end Often
open scoped Often

abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩

lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩

lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩

lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)

end Often

end OAI.NumberTheory.Transcendence.Arith

end
end
end
