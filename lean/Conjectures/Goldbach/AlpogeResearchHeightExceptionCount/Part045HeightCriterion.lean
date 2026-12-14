import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part000Degree

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
section

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- Logarithmic differential, extended by zero at zero. -/
def dlog (x : K) : Ω[K⁄k] := x⁻¹ • KaehlerDifferential.D k K x

/-- Lattice of logarithmic differentials (no finite generation implied). -/
def logLattice (O : ValuationSubring K) : Submodule O Ω[K⁄k] :=
  Submodule.span O (Set.range (dlog k))

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

@[simp] lemma dlog_zero : dlog k (0 : K) = 0 := by simp [dlog]
@[simp] lemma dlog_one : dlog k (1 : K) = 0 := by simp [dlog]

lemma self_smul_dlog (x : K) : x • dlog k x = KaehlerDifferential.D k K x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dlog, smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma dlog_inv (x : K) : dlog k x⁻¹ = - dlog k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← dlog_mul _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, dlog_one]

lemma dlog_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x / y) = dlog k x - dlog k y := by
  rw [div_eq_mul_inv, dlog_mul _ hx (inv_ne_zero hy), dlog_inv, sub_eq_add_neg]

lemma map_dlog (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (x : K) :
    KaehlerDifferential.map k k K L (dlog k x) = dlog k (algebraMap K L x) := by
  unfold dlog
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, IsScalarTower.algebraMap_smul]

lemma span_dlog : Submodule.span K (Set.range (dlog k (K := K))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/--
Two basic lemmas on the log lattice: isometry on passing to a subfield,
and valuative residues. The valuation is assumed trivial on the
characteristic-zero base field.
-/
structure DlogIsometry : Prop where
  /-- If an integral log differential comes from a subfield (up to
  extension of scalars), then it is an integral combination of dlogs of
  elements of the subfield. -/
  restrict (k E : Type) {K : Type} [Field k] [CharZero k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k O)
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span O (Set.range (fun x => dlog k (algebraMap E K x)))

  /-- For an additive map out of the value group into any residue extension,
  applying this map is consistent with all integral dlog relations. -/
  residue (k : Type) {K κ : Type} [Field k] [CharZero k] [Field K] [Field κ]
    [Algebra k K] (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (red : O →+* κ) [IsLocalHom red]
    (ord : K → κ)
    (hz : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    {ι : Type} (s : Finset ι) (a : ι → O) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0

end OAI.NumberTheory.Vojta.Geometry

end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
section

/-!
# Arithmetic Jacobian estimate in bounded degree

The milestone `BoundedDegreeJacobianBound` is stated in terms of function fields; this allows its
proof, using a valuation-wise limit (variant) and a tensor norm over conjugates
(as in [CV]), to be developed independently of the scheme layer.

* The values `J` are logarithmic Jacobians relative to one reference
  determinant.  At a place, choose any one among a fixed finite list of
  these logarithmic Jacobians. We bound the weighted sum of logarithms.
* For the chosen chart only, a penalty is charged if one of the coordinate
  functions is not a unit at a finite place. Regardless of how many
  coordinates are nonunits, the cost is one step `log p / e`, so the cost
  times the local weight is log norm divided by field degree.
* Evaluation on specializing `K` is expressed by `IsEval`, equivalently
  evaluation into the ultraproduct field together with choices of
  representatives. Thus any fixed finite list of nonzero elements of `K`
  eventually specializes to nonzero elements.
* The scale `H` tends to infinity. The fields are allowed to change,
  of bounded degree. The discriminant term has exactly the normalization
  of Theorem A of Main (and `logDiscr`).

This asymptotic Jacobian estimate will be used on a finite system of log
charts to give a proof of Theorem A.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

open scoped Classical in
def penalty {K : Type} [Field K] [NumberField K] {I : Type}
    (v : Place K) (f : I → K) : ℝ :=
  if ∀ i, v.abv (f i) = 1 then 0 else step v

def BoundedDegreeJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, F i} (_heval : IsEval u eval)
    (_hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        penalty v (fun j => eval (f (sel v) j) i))) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + ε * H i

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

end
end
end
