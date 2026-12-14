import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part050Patching
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part055Place
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part087Different
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part094ArithmeticBridge
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part015Headline
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part090Kaehler
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Topology.Instances.ZMod
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Statement
section

/-! # Schanuel's conjecture (statement)

Manuscript on Schanuel, thm:SC. `Fin n` indexes the finite tuple,
`Complex.exp` is Mathlib's complex exponential, and
`IntermediateField.adjoin` forms the field generated over `ℚ`.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel

def Conjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Counterexample
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {ι K : Type} [Field K] [CharZero K]

/-- The discrepancy, in affine exponential coordinates. -/
def disc (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (z i) - D (y i) / y i
  map_add' D E := by
    funext i
    rw [Pi.add_apply, Derivation.add_apply, Derivation.add_apply, add_div, add_sub_add_comm]
  map_smul' c D := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, smul_sub,
      Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

lemma disc_apply (y z : ι → K) (D : Derivation ℚ K K) (i : ι) :
    disc y z D i = D (z i) - D (y i) / y i := rfl

/-!
The first pair of coordinates will correspond to `(1, 2πi)`.
Among `Option ι`, `none` is the index of that pair.
-/

/-- Configuration that will be shown impossible in the arithmetic step. -/
structure Counterexample [Fintype ι] (y z : Option ι → K) (j : K →+* ℂ) : Prop where
  tau : j (z none) = 2 * Real.pi * Complex.I
  exp : ∀ i, Complex.exp (j (z i)) = j (y i)
  li : LinearIndependent ℚ z
  mov : ∃ i, Transcendental ℚ (j (y i))
  generated : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤
  trdeg : Algebra.trdeg ℚ K = (Fintype.card ι : Cardinal)
  finite_der : Module.Finite K (Derivation ℚ K K)
  finrank_der : Module.finrank K (Derivation ℚ K K) = Fintype.card ι
  disc_injective : Function.Injective (disc y z)
  /-- In any overfield, if the discrepancy on a derivation `D` lands in
  a `D`-constant plane and `D` moves some `y i`, then the sum of the plane
  and the absolute discrepancy image is the whole space. -/
  ax {F : Type} [Field F] [CharZero F] (f : K →+* F)
      (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
      (hc : ∀ k i, D (v k i) = 0)
      (hd : disc (f ∘ y) (f ∘ z) D ∈ Submodule.span F (Set.range v))
      (hm : ∃ i, D (f (y i)) ≠ 0) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ Submodule.span F (Set.range v) = ⊤

/-- Exclusion of tuples satisfying the conditions above. -/
def NoCounterexample : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom → False

variable [Fintype ι] {y z : Option ι → K} {j : K →+* ℂ}

lemma Counterexample.y_ne (h : Counterexample y z j) (i) : y i ≠ 0 := by
  apply (map_ne_zero j).mp
  rw [← h.exp]
  exact Complex.exp_ne_zero _

lemma Counterexample.y_none (h : Counterexample y z j) : y none = 1 :=
  j.injective (by rw [map_one, ← h.exp, h.tau, Complex.exp_two_pi_mul_I])

lemma Counterexample.z_ne (h : Counterexample y z j) (i) : z i ≠ 0 :=
  h.li.ne_zero i

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Kummer.Displacement
section

/-!
# Kummer displacement on exponential fibers

For an automorphism σ of ℂ over ℚ and logarithms satisfying σ(exp x) = exp y,
`shiftHat` measures the displacement of the compatible roots exp(x/n) under
σ relative to exp(y/n). The point exp x need not be algebraic.
The 2-adic component `shift` satisfies the cocycle identity with respect
to the cyclotomic character `χ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Kummer

open scoped Real
open Complex

variable (σ : Gal(ℂ/ℚ))

/-- Adelic cyclotomic character via restriction to qbar. -/
def χHat : Gal(ℂ/ℚ) →* ZHatˣ := cycHat.comp galRes

lemma χHat_spec (n : ℕ) [NeZero n] (u : ZMod n) :
    σ (tateChar n u) = tateChar n (ZHat.mod n (χHat σ) * u) := by
  unfold χHat
  rw [← coe_galRes, MonoidHom.comp_apply, mod_cycHat, gal_tateChar]

private lemma exp_div_pow {m n : ℕ} [NeZero n] (d : m ∣ n) (x : ℂ) :
    exp (x / n) ^ (n / m) = exp (x / m) := by
  have hn := NeZero.ne n
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn d
  rw [← exp_nat_mul, Nat.cast_div d (by exact_mod_cast hm)]
  congr 1
  field_simp

private lemma exists_mod {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) [NeZero n] :
    ∃ u : ZMod n, σ (exp (x / n)) = exp (y / n) * tateChar n u := by
  let z := σ (exp (x / n)) / exp (y / n)
  have hz : z ^ n = 1 := by
    unfold z
    have hem (x : ℂ) : exp (x / n) ^ n = exp x := by
      simpa using exp_div_pow (one_dvd n) x
    rw [div_pow, ← map_pow, hem, hem, h, div_self (exp_ne_zero _)]
  let a : qbar := ⟨z, by
    change IsIntegral ℚ _
    exact IsIntegral.of_pow (NeZero.pos n) (by rw [hz]; exact isIntegral_one)⟩
  obtain ⟨u, hu⟩ := exists_tateChar (z := a) (Subtype.ext hz)
  exact ⟨u, by rw [hu]; change _ = _ * (_ / _); field_simp⟩

lemma exists_shiftHat (x y : ℂ) :
    ∃ u : ZHat, σ (exp x) = exp y → ∀ (n : ℕ) [NeZero n],
      σ (exp (x / n)) = exp (y / n) * tateChar n (ZHat.mod n u) := by
  by_cases h : σ (exp x) = exp y
  · choose a ha using fun n : ℕ+ => exists_mod σ h n
    have ha' (m n : ℕ+) (d : (m : ℕ) ∣ n) : (a n).cast = a m := by
      have hm := ha m
      rw [← exp_div_pow d _, map_pow, ha n, mul_pow, exp_div_pow d] at hm
      apply injective_tateChar
      rw [← tateChar_pow_div d]
      exact Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) hm)
    refine ⟨ZHat.lift a ha', fun _ n _ => ?_⟩
    rw [show ZHat.mod n (ZHat.lift a ha') = a ⟨n, NeZero.pos n⟩ from
      ZHat.mod_lift _ ha' ⟨_, _⟩]
    exact ha ⟨_, _⟩
  · exact ⟨0, fun hh => (h hh).elim⟩

/-- Adelic Kummer displacement. Requires σ(eˣ) = eʸ; otherwise unspecified. -/
def shiftHat (x y : ℂ) : ZHat := (exists_shiftHat σ x y).choose

variable {σ}

lemma shiftHat_spec {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) [NeZero n] :
    σ (exp (x / n)) = exp (y / n) * tateChar n (ZHat.mod n (shiftHat σ x y)) :=
  (exists_shiftHat ..).choose_spec h n

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- 2-adic cyclotomic character. -/
def χ : Gal(ℂ/ℚ) →* ℤ_[2]ˣ :=
  (Units.map (ZHat.proj two).toMonoidHom).comp χHat

/-- 2-adic Kummer displacement. Requires σ(eˣ) = eʸ; otherwise unspecified. -/
def shift (σ : Gal(ℂ/ℚ)) (x y : ℂ) : ℤ_[2] :=
  ZHat.proj two (shiftHat σ x y)

lemma χ_spec (σ : Gal(ℂ/ℚ)) (n : ℕ) (u : ZMod (2^n)) :
    σ (tateChar (2^n) u) = tateChar (2^n) (PadicInt.toZModPow n (χ σ) * u) := by
  rw [χHat_spec]
  congr 3
  exact ZHat.mod_prime_pow two n _

lemma shift_spec {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) :
    σ (exp (x / 2^n)) =
      exp (y / 2^n) * tateChar (2^n) (PadicInt.toZModPow n (shift σ x y)) := by
  have hh := shiftHat_spec h (2^n)
  push_cast at hh
  rw [hh]
  congr 3
  exact ZHat.mod_prime_pow two n _

lemma toZModPow_shift {x y : ℂ} (h : σ (exp x) = exp y) {n : ℕ} {a : ZMod (2^n)}
    (ha : σ (exp (x / 2^n)) = exp (y / 2^n) * tateChar (2^n) a) :
    PadicInt.toZModPow n (shift σ x y) = a := by
  rw [shift_spec h] at ha
  exact injective_tateChar _ (Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) ha))

lemma shift_eq {x y : ℂ} (h : σ (exp x) = exp y) {a : ℤ_[2]}
    (ha : ∀ n : ℕ, σ (exp (x / 2^n)) =
      exp (y / 2^n) * tateChar (2^n) (PadicInt.toZModPow n a)) : shift σ x y = a :=
  PadicInt.ext_of_toZModPow.mp fun n => toZModPow_shift h (ha n)

@[simp]
lemma shift_one (x : ℂ) : shift 1 x x = 0 :=
  shift_eq rfl (by simp)

lemma shift_comp {τ : Gal(ℂ/ℚ)} {x y z : ℂ} (h : σ (exp x) = exp y)
    (i : τ (exp y) = exp z) :
    shift (τ * σ) x z = shift τ y z + (χ τ).val * shift σ x y := by
  apply shift_eq (show τ (σ (exp x)) = exp z by rw [h, i])
  intro n
  change τ (σ _) = _
  rw [shift_spec h, map_mul, shift_spec i, χ_spec, mul_assoc, map_add,
    map_mul (PadicInt.toZModPow n), AddChar.map_add_eq_mul]
  rfl

lemma shift_add {x y x' y' : ℂ} (h : σ (exp x) = exp y)
    (h' : σ (exp x') = exp y') :
    shift σ (x + x') (y + y') = shift σ x y + shift σ x' y' := by
  apply shift_eq (by rw [exp_add, map_mul, h, h', exp_add])
  intro n
  rw [add_div, exp_add, map_mul, shift_spec h, shift_spec h', mul_mul_mul_comm, ← exp_add,
    ← add_div, map_add, AddChar.map_add_eq_mul]
  rfl

@[simp]
lemma shift_zero (σ : Gal(ℂ/ℚ)) : shift σ 0 0 = 0 :=
  shift_eq (by simp) (by simp)

lemma shift_neg {x y : ℂ} (h : σ (exp x) = exp y) :
    shift σ (-x) (-y) = -shift σ x y := by
  rw [eq_neg_iff_add_eq_zero, ← shift_add (by rw [exp_neg, map_inv₀, h, exp_neg]) h]
  simp

lemma shift_zsmul {x y : ℂ} (h : σ (exp x) = exp y) (n : ℤ) :
    shift σ (n • x) (n • y) = n • shift σ x y := by
  have hc (m : ℤ) : σ (exp (m • x)) = exp (m • y) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, exp_int_mul, exp_int_mul, map_zpow₀, h]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_smul, add_smul, add_smul, one_smul, one_smul, one_smul,
      shift_add (hc _) h, ih]
  | pred n ih =>
    rw [sub_smul, sub_smul, sub_smul, one_smul, one_smul, one_smul]
    simp only [sub_eq_add_neg]
    rw [shift_add (hc _) (by rw [exp_neg, map_inv₀, h, exp_neg]), shift_neg h, ih]

lemma shift_sum {ι : Type*} (s : Finset ι) {x y : ι → ℂ}
    (h : ∀ i, σ (exp (x i)) = exp (y i)) :
    shift σ (∑ i ∈ s, x i) (∑ i ∈ s, y i) = ∑ i ∈ s, shift σ (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has,
      shift_add (h _) (by simp [exp_sum, h]), ih]

@[simp]
lemma shift_theta_zero (σ : Gal(ℂ/ℚ)) :
    shift σ (2 * π * I) 0 = (χ σ).val := by
  apply shift_eq (by simp)
  intro n
  have := χ_spec σ n 1
  rw [tateChar_one, mul_one, coe_tateRoot] at this
  simpa using this

@[simp]
lemma shift_zero_theta (σ : Gal(ℂ/ℚ)) :
    shift σ 0 (2 * π * I) = -1 := by
  apply shift_eq (by simp)
  intro n
  rw [map_neg, map_one, show (-1 : ZMod (2^n)) = ((-1 : ℤ) : _) by simp,
    coe_tateChar_intCast, ← exp_add]
  simp [neg_div]

@[simp]
lemma shift_theta (σ : Gal(ℂ/ℚ)) :
    shift σ (2 * π * I) (2 * π * I) = (χ σ).val - 1 := by
  simpa [sub_eq_add_neg] using shift_add (σ := σ) (x := 2 * π * I) (y := 0)
    (x' := 0) (y' := 2 * π * I) (by simp) (by simp)

end OAI.NumberTheory.Transcendence.Schanuel.Kummer

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.PadicMod
section

/-! # Continuity and norm comparison for finite quotients of ℤ_[p] -/

section

namespace PadicInt

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

lemma toZModPow_eq_iff_norm (e : ℕ) (x y : ℤ_[p]) :
    toZModPow e x = toZModPow e y ↔ ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ e := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow]
  simpa using (norm_le_pow_iff_mem_span_pow (x-y) e).symm

lemma continuous_toZModPow (e : ℕ) : Continuous (toZModPow (p := p) e) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  change Tendsto _ _ _
  apply tendsto_nhds_of_eventually_eq
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.closedBall_mem_nhds x (pow_pos (inv_pos.mpr hp) e)] with y hy
  rwa [toZModPow_eq_iff_norm, ← dist_eq_norm]

end PadicInt

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Ax.Residue
section

/-! # A residue calculation for exponential discrepancies

The residue of a logarithmic differential is the order, while an exact
differential has residue zero. In consequence, if one multiplicative
coordinate of a discrepancy system is nonconstant, we can detect an
integral vector (nonzero on that coordinate) through the discrepancies
modulo constants-linear tests.

We implement this using Puiseux and Laurent series. The ambient field
need *not* be finitely generated.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open LaurentSeries

variable {k : Type} [Field k]

section Euler

open HahnSeries

private lemma coeff_dlog (s : k⸨X⸩) : (euler s / s).coeff 0 = (s.order : k) := by
  by_cases hs : s = 0
  · simp [hs]
  have eq : s.order + (s⁻¹).order = 0 := by
    rw [← order_mul hs (inv_ne_zero hs), mul_inv_cancel₀ hs, order_one]
  have a := hasOrder_order s
  have b := hasOrder_order (s⁻¹)
  rw [div_eq_mul_inv, ← eq, a.euler.coeff_mul_add b, coeff_euler,
      mul_assoc, ← a.coeff_mul_add b, mul_inv_cancel₀ hs, eq]
  simp

private def eulerDer : Derivation k k⸨X⸩ k⸨X⸩ :=
  Derivation.mk' euler (by
    intro a b
    rw [smul_eq_mul, smul_eq_mul, euler_mul, mul_comm (euler a), add_comm])

private lemma transc [CharZero k] : Transcendental k (single (1 : ℤ) (1 : k)) := by
  intro h
  have res := coeff_dlog (single (1 : ℤ) (1 : k))
  rw [show euler _ = 0 from FieldDerivation.deriv_zero_of_isAlgebraic eulerDer h,
    order_single one_ne_zero] at res
  simp at res

end Euler

variable {F E L : Type} [Field F] [Field E] [Field L]

private lemma extend [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed L]
    (φ : F →+* L) :
    ∃ g : E →+* L, ∀ a, g (algebraMap F E a) = φ a :=
  letI := φ.toAlgebra
  let g : E →ₐ[F] L := IsAlgClosed.lift
  ⟨g.toRingHom, g.commutes⟩

section Expand

open HahnSeries

variable [CharZero k] [IsAlgClosed k]
  [Algebra k⸨X⸩ E] [Algebra.IsAlgebraic k⸨X⸩ E] [IsAlgClosed E]

private lemma expand_in (s : Set E) (hs : s.Finite) :
    ∃ (g : E →+* E) (e : ℕ+),
      (∀ x, g (algebraMap k⸨X⸩ E x) = algebraMap k⸨X⸩ E (expand e x)) ∧
      ∀ a ∈ s, ∃ x, algebraMap k⸨X⸩ E x = g a := by
  let L := IntermediateField.adjoin k⸨X⸩ s
  have := hs.to_subtype
  have : FiniteDimensional k⸨X⸩ L :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨e, φ, hφ⟩ := MumfordTate.Puiseux.exists_expand_lift k L
  obtain ⟨g, hg⟩ := extend (E := E) ((algebraMap k⸨X⸩ E).comp φ)
  refine ⟨g, e, fun x => ?_, fun a ha => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k⸨X⸩ L E x, hg, RingHom.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hφ x)
  · exact ⟨_, (hg ⟨a, IntermediateField.subset_adjoin _ _ ha⟩).symm⟩

/-- Moving along a Laurent arc through the generic point. First, by
homogeneity, embed into an algebraic closure of the Laurent series field,
sending the distinguished variable to the series variable. Then, by
Puiseux, after expansion the finite test set lands in honest Laurent
series. -/
private lemma move [Algebra L F] (u : F →+* k)
    {x : F} (hx : Transcendental L x) (s : Set F) (hs : s.Finite) :
    ∃ (f : F →+* E) (e : ℕ+),
      (∀ a : L, f (algebraMap L F a) =
        algebraMap k⸨X⸩ E (C (u (algebraMap L F a)))) ∧
      f x = algebraMap k⸨X⸩ E (single (e : ℤ) 1) ∧
      ∀ a ∈ s, ∃ t, algebraMap k⸨X⸩ E t = f a := by
  let := (u.comp (algebraMap L F)).toAlgebra
  let j := algebraMap k⸨X⸩ E
  let := (j.comp (algebraMap L k⸨X⸩)).toAlgebra
  have : IsScalarTower L k⸨X⸩ E := .of_algebraMap_eq fun _ => rfl
  let ι : F →ₐ[L] E := { j.comp (C.comp u) with commutes' := fun _ => rfl }
  have h1 : Transcendental L (ι x) :=
    fun h => hx ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have h2 : Transcendental L (j (single 1 1)) :=
    fun h => (transc.restrictScalars (algebraMap L k).injective)
      ((isAlgebraic_algebraMap_iff j.injective).mp h)
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_transcendental h1 h2
  let h := σ.toAlgHom.comp ι
  obtain ⟨g, e, hg, hgs⟩ := expand_in (k := k) (h '' s) (hs.image h)
  refine ⟨g.comp h.toRingHom, e, fun a => ?_, ?_, fun a ha => hgs _ ⟨a, ha, rfl⟩⟩
  · change g (h _) = _
    rw [h.commutes]
    exact (hg (C (u (algebraMap L F a)))).trans (congrArg _ (expand_C _ _))
  · change g (σ (ι x)) = _
    rw [hσ, show j = algebraMap _ _ from rfl, hg, expand_single, mul_one]

end Expand

section Projection

variable {ι : Type} [CharZero F] [CharZero E]

section

variable [Algebra F E]

/-- Pulling a derivation and its discrepancies through an arbitrary
linear projection. -/
lemma project (y z : ι → F) (D : Derivation ℚ E E) (p : E →ₗ[F] F) :
    ∃ D' : Derivation ℚ F F,
      (∀ a, D' a = p (D (algebraMap F E a))) ∧
      ∀ i, p (disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D i) = disc y z D' i := by
  let d := p.restrictScalars ℚ ∘ₗ D.toLinearMap ∘ₗ (Algebra.linearMap F E).restrictScalars ℚ
  let D' := Derivation.mk' d (by
    intro a b
    change p (D (algebraMap F E _)) = _
    rw [map_mul, Derivation.leibniz, map_add, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, map_smul, map_smul]
    rfl)
  refine ⟨D', fun _ => rfl, fun i => ?_⟩
  rw [disc_apply, Function.comp_apply, Function.comp_apply, map_sub, div_eq_inv_mul,
    ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  rfl
end

private lemma project_dot [Fintype ι] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (D : Derivation ℚ E E)
    (h : ∀ d : Derivation ℚ F F, (∀ x ∈ L, d x = 0) → c ⬝ᵥ disc y z d = 0)
    (hD : ∀ x ∈ L, D (f x) = 0) :
    (f ∘ c) ⬝ᵥ disc (f ∘ y) (f ∘ z) D = 0 := by
  let := f.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  obtain ⟨d, hd, hd'⟩ := project y z D p
  change p (((algebraMap F E) ∘ c) ⬝ᵥ
    disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D) = 0
  simp_rw [dotProduct, map_sum, Function.comp_apply, ← Algebra.smul_def, map_smul, hd']
  apply h d
  intro x hx
  rw [hd, show D (algebraMap F E x) = 0 from hD x hx, map_zero]
end Projection

variable [CharZero F] [CharZero E]

lemma prolong (d : Derivation ℚ F F) (f : F →+* E) :
    ∃ D : Derivation ℚ E E, ∀ x, D (f x) = f (d x) := by
  let := f.toAlgebra
  obtain ⟨D, h, -⟩ := FieldDerivation.extend_derivation (E := E) algebraicIndependent_empty d 0
  exact ⟨D, h⟩

variable {ι : Type} [Fintype ι]

open HahnSeries

section Residue
variable [CharZero k]

private lemma laurent_relation [Algebra k⸨X⸩ E] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (u : F →+* k)
    (hf : ∀ a ∈ L, f a = algebraMap k⸨X⸩ E (C (u a)))
    (Y Z : ι → k⸨X⸩)
    (hY : ∀ i, algebraMap k⸨X⸩ E (Y i) = f (y i))
    (hZ : ∀ i, algebraMap k⸨X⸩ E (Z i) = f (z i))
    (hc : ∀ i, c i ∈ L)
    (hw : ∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) :
    c ⬝ᵥ (fun i => ((Y i).order : F)) = 0 := by
  obtain ⟨D, hD⟩ := prolong (eulerDer.restrictScalars ℚ) (algebraMap k⸨X⸩ E)
  change ∀ t, D _ = algebraMap _ _ (euler t) at hD
  have h : ∑ i, C (u (c i)) * (euler (Z i) - euler (Y i) / Y i) = 0 := by
    apply (algebraMap k⸨X⸩ E).injective
    have hc' i := (hf _ (hc i)).symm
    simp_rw [map_zero, map_sum, map_mul, hc', map_sub, map_div₀, ← hD, hY, hZ]
    exact project_dot L y z c f D hw fun a ha => by rw [hf a ha, hD, euler_C, map_zero]
  have r := congrArg (fun t => t.coeff 0) h
  apply u.injective
  simpa [coeff_sum, coeff_dlog, dotProduct] using r

/-- Residue principle: annihilating the discrepancy image over constants
forces annihilating an integral order vector. We prescribe a nonzero
order at one transcendental coordinate. -/
theorem residue
    (L : IntermediateField ℚ F)
    (y z : ι → F) (i : ι) (hi : Transcendental L (y i)) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      ∀ c : ι → F, (∀ j, c j ∈ L) →
      (∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) →
      c ⬝ᵥ (fun j => (m j : F)) = 0 := by
  let k := AlgebraicClosure F
  let u := algebraMap F k
  let E := AlgebraicClosure k⸨X⸩
  obtain ⟨f, e, hf, hi, hm⟩ := move (E := E) u hi _
    ((Set.finite_range y).union (Set.finite_range z))
  choose Y hY using fun j => hm (y j) (.inl ⟨j, rfl⟩)
  choose Z hZ using fun j => hm (z j) (.inr ⟨j, rfl⟩)
  have hyi := (algebraMap k⸨X⸩ E).injective ((hY i).trans hi)
  refine ⟨fun j => (Y j).order, ?_, fun j hj => ?_, fun c =>
    laurent_relation L y z c f u (fun a ha => hf ⟨a, ha⟩) Y Z hY hZ⟩
  all_goals dsimp only
  · rw [hyi, order_single one_ne_zero]
    positivity
  · have h : Y j = 1 := (algebraMap k⸨X⸩ E).injective (by rw [hY, hj, map_one, map_one])
    rw [h, order_one]

end Residue

end OAI.NumberTheory.Transcendence.Schanuel.Ax

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Approximation
section

/-! # Approximation data for the arithmetic plane

For any counterexample obtained in the Ax-differential step of our proof
of Schanuel, we will prepare scales, approximation data, packets and
arithmetic in the form specified here. This specification packages
the main inputs to our affine counterpart of the manuscript's final
packet argument.

Definitions are relative to a fixed ultrafilter on the natural numbers
and all limits hereafter are along that ultrafilter.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane

open Filter Places

scoped instance germCharZero {I : Type*} {R : Type*} (l : Filter I) [l.NeBot]
    [Field R] [CharZero R] : CharZero (Germ l R) where
  cast_injective n m h := by
    change (↑(fun _ : I => (n : R)) : Germ l R) = ↑(fun _ : I => (m : R)) at h
    exact Nat.cast_injective (Germ.coe_eq.mp h).exists.choose_spec

/-- Approximation and the arithmetic plane. -/
structure ApproxData {ι : Type} [Fintype ι] (J : Type) [Fintype J]
    {K : IntermediateField ℚ ℂ} (y z : Option ι → K) (U : Ultrafilter ℕ) where
  adv : Counterexample y z K.val.toRingHom

  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  k_grows : Tendsto k U atTop
  η : ℝ
  margin : η ∈ Set.Ioo (0 : ℝ) 1
  d : ℕ → ℕ
  depth (n) : (k n : ℝ)^η ≤ 2^(d n) ∧ 2^(d n) ≤ (k n : ℝ)^(2*η)

  p : ℕ → ℕ
  pos (n) : 0 < p n
  W : ℕ → Matrix (Option ι) J ℤ
  pivot : J → Option ι

  pivot_injective : Function.Injective pivot
  pivot_none : none ∈ Set.range pivot
  diag (n j) : W n (pivot j) j = p n
  offdiag (n) {i j} : i ≠ j → W n (pivot i) j = 0
  p_small (c : ℝ) : 0 < c → ∀ᶠ n in U, (p n : ℝ) ≤ (k n : ℝ)^c
  W_small (c : ℝ) : 0 < c → ∀ᶠ n in U, ∀ i j, |(W n i j : ℝ)| ≤ (k n : ℝ)^c

  μ : ℕ → Law
  packet : ℕ → (J → ℤ) → Set Arch
  mass (n u) : (k n : ℝ)^(η-1) ≤ (μ n).mass (packet n u)
  center (n) : 1 ∈ packet n 0
  fixes {n u σ} : σ ∈ packet n u → σ Complex.I = Complex.I

  eval : K → ℕ → ℂ
  height (x : K) (c : ℝ) : 0 < c → ∀ᶠ n in U, (μ n).h (eval x n) ≤ (k n : ℝ)^c
  close (x : K) : ∀ᶠ n in U, ∀ u σ, σ ∈ packet n u →
    dist (σ (eval x n)) (x : ℂ) ≤ Real.exp (-((k n : ℝ)^(1+η)))

  L : ℕ → Arch → Option ι → ℂ
  period {n u σ} : σ ∈ packet n u → L n σ none = (2 * (Real.pi : ℂ) * Complex.I)
  exp {n u σ} : σ ∈ packet n u → ∀ i, Complex.exp (L n σ i) = σ (eval (y i) n)
  L_close {n u σ} : σ ∈ packet n u → ∀ i,
    dist (L n σ i) (z i : ℂ) ≤ Real.exp (-((k n : ℝ)^(1+η)))
  linear {n u σ} : σ ∈ packet n u → ∀ i,
    (p n : ℂ) * L n σ i = ∑ j, (W n i j : ℂ) * L n σ (pivot j)
  shoot {n u σ} : σ ∈ packet n u → ∀ i,
    σ (Complex.exp ((L n 1 i + (2 * (Real.pi : ℂ) * Complex.I) * ((W n).mulVec u i : ℂ)) / 2^(d n))) =
      Complex.exp (L n σ i / 2^(d n))

  M : Subfield (Germ (U : Filter ℕ) ℂ)
  lift : K →+* M
  lift_eq (x : K) : (lift x : Germ (U : Filter ℕ) ℂ) = (eval x : ℕ → ℂ)
  Q : Matrix (Option ι) J M
  Q_eq (i j) : (Q i j : Germ (U : Filter ℕ) ℂ) =
    (fun n : ℕ ↦ (W n i j : ℂ) / (p n : ℂ))
  p_mem : (↑(fun n : ℕ => (p n : ℂ)) : Germ (U : Filter ℕ) ℂ) ∈ M
  tame (a : ℕ → ℂ) : (a : Germ (U : Filter ℕ) ℂ) ∈ M →
    ∀ᶠ n in U, ‖a n‖ ≤ Real.exp ((k n : ℝ)^(1-η))
  transverse :
    LinearMap.range (disc (lift ∘ y) (lift ∘ z)) ⊔
      Submodule.span M (Set.range fun j i => Q i j) = ⊤

/-- Target for the final experiment eliminating the premise. -/
def NoApproxData : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] (J : Type) [Fintype J]
      (K : IntermediateField ℚ ℂ) (y z : Option ι → K)
      (U : Ultrafilter ℕ) (P : ApproxData J y z U), (∀ n, good (P.μ n)) → False

end OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Kummer.Grading
section

/-!
# Scalar Kummer displacement and letter-grading

`GM.Galois` computes affine transformations in level 1 on Gₘ, using
aligned endpoints and bases of paths. Here: analogous calculation on
path representatives, without alignment or rational endpoints, for
an arbitrary unit (later the pole coordinates). Plus diagonal consequence
for conjugation matrices in higher degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Kummer

open Curves Matrix Complex

variable {A : Type} [CommRing A] [Algebra ℚ A]
variable {x y z x' y' : Sol (algebraMap ℚ ℂ) A}

def code (n : ℕ) (ℓ : ℂ) (w : ℤ_[2]) : ℂ :=
  exp (ℓ / 2^n) * tateChar (2^n) (PadicInt.toZModPow n w)

/-- On nth roots, transport is exponential to ℓ + τw (formal). -/
structure Turns (t : A) (p : ProPath x y) (ℓ : ℂ) (w : ℤ_[2]) : Prop where
  unit : IsUnit t
  val : exp ℓ = y t / x t
  move (n : ℕ) (B : FinEt ℚ A) (r : B)
    (hr : r ^ (2^n : ℕ) = algebraMap A B t) (u : B.Fiber x) :
    B.tr p u r = u r * code n ℓ w

lemma code_add (n : ℕ) (ℓ ℓ' : ℂ) (w w' : ℤ_[2]) :
    code n (ℓ+ℓ') (w+w') = code n ℓ w * code n ℓ' w' := by
  rw [code, add_div, exp_add, map_add, AddChar.map_add_eq_mul, code, code]
  change _ * (_ * _ : ℂ) = _
  exact mul_mul_mul_comm ..

lemma code_zero (n : ℕ) : code n 0 0 = 1 := by simp [code]

variable {t : A} {p : ProPath x y} {ℓ ℓ' : ℂ} {w w' : ℤ_[2]}

lemma Turns.trans {q : ProPath y z} (h : Turns t p ℓ w) (h' : Turns t q ℓ' w') :
    Turns t (p.trans q) (ℓ+ℓ') (w+w') where
  unit := h.unit
  val := by rw [exp_add, h.val, h'.val, mul_comm, div_mul_div_cancel₀ (h.unit.map y).ne_zero]
  move _ _ _ hr _ := by
    rw [FinEt.tr_trans, h'.move _ _ _ hr, h.move _ _ _ hr, mul_assoc, code_add]

lemma Turns.symm (h : Turns t p ℓ w) : Turns t p.symm (-ℓ) (-w) where
  unit := h.unit
  val := by rw [exp_neg, h.val, inv_div]
  move n B r hr u := by
    rw [FinEt.tr_symm]
    nth_rw 2 [← (B.tr p).apply_symm_apply u]
    rw [h.move _ _ _ hr, mul_assoc, ← code_add, add_neg_cancel, add_neg_cancel, code_zero,
      mul_one]

lemma Turns.transfer {m : ℤ} (h : Turns t p (ℓ + (2*Real.pi*I)*m) 0) : Turns t p ℓ m where
  unit := h.unit
  val := by rw [← h.val, exp_add, mul_comm _ (m : ℂ), exp_int_mul]; simp
  move _ _ _ hr _ := by
    rw [h.move _ _ _ hr, code, code, map_zero, map_intCast, coe_tateChar_intCast]
    simp [add_div, exp_add]

lemma Turns.extend (ht : IsUnit t) (f : ProPath x y → ℤ_[2]) (hf : Continuous f)
    (h : ∀ p : πpath x y, Turns t (.of p) ℓ (f (.of p))) (p : ProPath x y) :
    Turns t p ℓ (f p) where
  unit := ht
  val := by
    induction p using ProPath.induction with
    | closed => exact isClosed_const
    | of p => exact (h p).val
  move n B r hr u := by
    induction p using ProPath.induction with
    | of p => exact (h p).move n B r hr u
    | closed =>
      refine isClosed_eq (((B.lc x y u).comp (fun v => v r)).continuous)
        (continuous_const.mul <| continuous_const.mul <|
          (continuous_of_discreteTopology (f := fun a => (tateChar (2^n) a : ℂ))).comp ?_)
      exact (PadicInt.continuous_toZModPow n).comp hf

private lemma one_sheet (ht : IsUnit t) (x : Sol (algebraMap ℚ ℂ) A) (n : ℕ) :
    ∃ (B : FinEt ℚ A) (r : B) (_ : B.Fiber x),
      r ^ (2^n : ℕ) = algebraMap A B t ∧ IsUnit r := by
  have ht' : IsUnit ((2^n : ℕ) : A) := by
    rw [← map_natCast (algebraMap ℚ A)]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).map _
  let E : EtRoot A := ⟨2^n, by positivity, t, ht, ht'⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x t) (n := 2^n) (by positivity)
  refine ⟨FinEt.of ℚ A E.Alg, E.root, E.lift _ z hz, E.root_pow, ?_⟩
  change IsUnit E.root
  exact (isUnit_pow_iff E.ne).mp (by rw [E.root_pow]; exact E.t_unit.map _)

lemma Turns.galois {σ : Gal(ℂ/ℚ)} {q : ProPath x' y'}
    (h : Turns t p ℓ w) (h' : Turns t q ℓ' w') (e : p.GalRel σ q) :
    w' = (χ σ).val * w + shift σ ℓ ℓ' := by
  have val : σ (exp ℓ) = exp ℓ' := by
    rw [h.val, h'.val, map_div₀, e.source, e.target]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨B,r,u,hr,unit⟩ := one_sheet h.unit x n
  have tr := e.tr B (.conj σ e.source u) r
  erw [h.move _ _ _ hr, h'.move _ _ _ hr, Sol.conj_apply, map_mul] at tr
  have tt := (mul_left_cancel₀ ((unit.map u).map σ).ne_zero tr).symm
  rw [code, code, map_mul, shift_spec val, χ_spec, mul_assoc] at tt
  apply injective_tateChar
  rw [add_comm, map_add, map_mul, AddChar.map_add_eq_mul]
  exact Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) tt)

lemma Turns.of_log (ht : IsUnit t) (γ : Path x y) (l : unitInterval → ℂ)
    (hc : Continuous l) (hl : ∀ s, exp (l s - l 0) = γ s t / x t) :
    Turns t (.of (.mk γ)) (l 1 - l 0) 0 where
  unit := ht
  val := by rw [hl, γ.target]
  move n B r hr u := by
    let cov := (B.proj_finCovering (algebraMap ℚ ℂ)).covering
    let e := cov.liftPath γ (B.point u) (γ.source.trans (B.proj_point u).symm)
    have base : e 0 r = u r := by simp [e, IsCoveringMap.liftPath_zero]
    have endpt : B.tr (.of (.mk γ)) u r = e 1 r := by
      rw [FinEt.tr, PathAction.proAct_of]; rfl
    have lift (s) : (e s r) ^ (2^n : ℕ) = γ s t := by
      rw [← map_pow, hr]
      exact congrArg (fun a => a t) (congrFun (cov.liftPath_lifts γ _ _) s)
    have ne (s) : e s r ≠ 0 := by
      intro eq
      apply (ht.map (γ s)).ne_zero
      rw [← lift, eq, zero_pow (by positivity)]
    let f (s) : {z : ℂ // z ≠ 0} := ⟨e s r, ne s⟩
    let g (s) : {z : ℂ // z ≠ 0} := ⟨e 0 r * exp ((l s - l 0) / 2^n),
      mul_ne_zero (ne _) (exp_ne_zero _)⟩
    have fg : f = g := by
      apply (isCoveringMap_npow (2^n) (NeZero.ne ((2^n : ℕ) : ℂ))).eq_of_comp_eq _ _ _ 0
      · simp [f,g]
      · exact ((Sol.continuous_apply _).comp e.continuous).subtype_mk _
      · unfold g; fun_prop
      funext s
      apply Subtype.ext
      dsimp [f,g]
      rw [lift, mul_pow, lift, γ.source, ← exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ (NeZero.ne (2^n : ℂ)), hl, mul_div_cancel₀ _ (ht.map x).ne_zero]
    rw [endpt]
    simpa [f,g,base,code] using congrArg Subtype.val (congrFun fg 1)

variable {α : Type} {b : PathBasis (Sol (algebraMap ℚ ℂ) A) α} {u : α → A}

/-- Standard residues on all loops. -/
def Standard (b : PathBasis (Sol (algebraMap ℚ ℂ) A) α) (u : α → A) : Prop :=
  ∀ {x} (p : ProPath x x) (i), Turns (u i) p 0 (b.proBetti ℤ_[2] 1 p [i])

lemma Standard.diagonal [Finite α] [DecidableEq α] [SmoothCurve ℚ A] [ProGalois]
    (h : Standard b u) {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (n : ℕ) (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    (GeneralLinearGroup.map (ZHat.proj two)
      (b.galMatrix n b x y x' y' σ)).val v w =
      if v = w then (χ σ).val ^ w.val.length else 0 := by
  rw [b.map_galMatrix_eq _ _ (ZHat.continuous_proj _) hx hy, PathBasis.proPushGL_val,
    PathBasis.proPush]
  apply b.tri_lift _ _ _ _ v w he
  intro hn i j
  rw [PathBasis.firstMatrix, Matrix.of_apply, PathBasis.proPull_app]
  let p := ProPath.of (b.gen x j)
  let q := (ProPathMap.gal σ hx.base).map p
  change b.proBetti ℤ_[2] n q [i] = _
  have less : Bound.fin 1 ≤ .fin n := by simpa
  have e : p.GalRel σ q := ProPath.galRel ..
  rw [← Series.trunc_apply less _ (by simp), b.trunc_proBetti, (h p i).galois (h q i) e]
  simp [p, Series.X_apply, eq_comm, mul_ite]
  congr 1

end OAI.NumberTheory.Transcendence.Schanuel.Kummer

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Ax.Tangents
section

/-! # A tangential Ax-type lemma

In a field with derivation D, the discrepancy of D gives a single vector.
Suppose this vector lies in a plane spanned by D-constant directions.
If some multiplicative coordinate moves, then

    (that plane) + (discrepancy image on all derivations)

contains a nonzero integral vector in the translation coordinates
(outside the `2πi` coordinate). The point is that the same sum with derivations
relative to D-constants descends to constants. So the residue
argument applies.

For primitive counterexamples, by minimality this forces full spanning!
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open OAI.NumberTheory.Transcendence.Groups

variable {ι F : Type} [Field F] [CharZero F]

private theorem diff_dot [Fintype ι] (D : Derivation ℚ F F) (c x : ι → F) :
    D (c ⬝ᵥ x) = c ⬝ᵥ (D ∘ x) + (D ∘ c) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, Function.comp_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]

-- A D-stable subspace can be tested by D-constant rows alone. If m were
-- outside S, we'd have ⟨c,m⟩=1 for some c orthogonal to S. Minimizing support
-- forces Dc=0 (otherwise eliminate an entry by adding a multiple of Dc).
private theorem descend [Fintype ι] (D : Derivation ℚ F F)
    (S : Submodule F (ι → F)) (hS : ∀ x ∈ S, D ∘ x ∈ S)
    (m : ι → F) (hm : D ∘ m = 0)
    (h : ∀ c ∈ dotPerp S, (∀ i, D (c i) = 0) → c ⬝ᵥ m = 0) :
    m ∈ S := by
  classical
  rw [← dotPerp_dotPerp S, mem_dotPerp]
  intro b hb
  rw [dotProduct_comm]
  by_contra he
  let support (c : ι → F) := Finset.univ.filter (fun i => c i ≠ 0)
  have ex : ∃ n, ∃ c ∈ dotPerp S, c ⬝ᵥ m = 1 ∧ (support c).card = n :=
    ⟨_, _, (dotPerp S).smul_mem ((b ⬝ᵥ m)⁻¹) hb,
      by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ he], rfl⟩
  obtain ⟨c, hc, hc1, hcs⟩ := Nat.find_spec ex
  refine one_ne_zero (hc1.symm.trans (h c hc ?_))
  have hd : D ∘ c ∈ dotPerp S := by
    rw [mem_dotPerp]
    intro x hx
    have := diff_dot D c x
    rw [mem_dotPerp.mp hc _ hx, mem_dotPerp.mp hc _ (hS x hx), map_zero, zero_add] at this
    exact this.symm
  have hd0 : (D ∘ c) ⬝ᵥ m = 0 := by
    simpa [hm, hc1] using (diff_dot D c m).symm
  intro i
  by_contra hi
  let c' := c - (c i / D (c i)) • (D ∘ c)
  have lt : (support c').card < Nat.find ex := by
    rw [← hcs]
    apply Finset.card_lt_card
    constructor
    · intro j
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      contrapose!
      intro hj
      simp [c', hj]
    · have hci : c i ≠ 0 := fun z => hi (by rw [z, map_zero])
      exact fun h => by simpa [support, c', hi] using h (show i ∈ support c by simpa [support])
  exact Nat.find_min ex lt ⟨c', sub_mem hc ((dotPerp S).smul_mem _ hd),
    by dsimp only [c']; rw [sub_dotProduct, hc1, smul_dotProduct, hd0, smul_zero, sub_zero],
    rfl⟩

private theorem closed (y z : ι → F) (D E : Derivation ℚ F F) :
    D ∘ disc y z E = disc y z ⁅D, E⁆ + E ∘ disc y z D := by
  funext i
  -- Use product rule on dy / y; the Hessian-like term is symmetric.
  simp only [Function.comp_apply, Pi.add_apply, disc_apply, map_sub, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

private theorem stable (D : Derivation ℚ F F)
    {s : Set (ι → F)} (h : ∀ x ∈ s, D ∘ x ∈ Submodule.span F s) :
    ∀ x ∈ Submodule.span F s, D ∘ x ∈ Submodule.span F s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [show D ∘ (0 : ι → F) = 0 from funext fun _ => map_zero D]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [show D ∘ (x + y) = D ∘ x + D ∘ y from funext fun _ => map_add ..]
    exact add_mem hx hy
  | smul c x hx h =>
    rw [show D ∘ (c • x) = c • (D ∘ x) + (D c) • x by
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
        Pi.add_apply]
      rw [mul_comm (D c)]]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

private theorem integral_vector [Fintype ι] (y z : ι → F)
    (D : Derivation ℚ F F) {J : Type} (v : J → ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (i : ι) (hi : D (y i) ≠ 0) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      (fun j => (m j : F)) ∈ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
  let C := {a | D a = 0}
  let L := IntermediateField.adjoin ℚ C
  obtain ⟨m, hmi, hm0, hm⟩ := residue L y z i (fun h =>
    hi (FieldDerivation.deriv_zero_of_isAlgebraic_adjoin h (fun _ ha => ha)))
  refine ⟨m, hmi, hm0, ?_⟩
  let r := {E : Derivation ℚ F F | ∀ a ∈ C, E a = 0}
  let S := Submodule.span F (disc y z '' r ∪ Set.range v)
  have hrel E (hE : E ∈ r) : disc y z E ∈ S := Submodule.subset_span (.inl ⟨E, hE, rfl⟩)
  have hp : Submodule.span F (Set.range v) ≤ S := Submodule.span_mono Set.subset_union_right
  have leS : S ≤ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
    unfold S
    rw [Submodule.span_union]
    apply sup_le_sup ?_ le_rfl
    exact Submodule.span_le.mpr (Set.image_subset_range ..)
  apply leS
  apply descend D
  · -- Lie derivative: discrepancy forms are closed.
    apply stable
    rintro _ (⟨E, hE, rfl⟩ | ⟨k, rfl⟩)
    · rw [closed]
      apply add_mem
      · apply hrel
        intro a ha
        rw [Derivation.commutator_apply, hE a ha, show D a = 0 from ha, map_zero, map_zero,
          sub_self]
      · apply hp
        refine stable E ?_ _ hd
        rintro _ ⟨k, rfl⟩
        rw [show E ∘ v k = 0 from funext fun j => hE _ (hc k j)]
        exact zero_mem _
    · rw [show D ∘ v k = 0 from funext fun j => hc k j]
      exact zero_mem _
  · ext
    simp
  · -- Test against constant rows by residue.
    intro c hc hc'
    apply hm c (fun j => IntermediateField.subset_adjoin ℚ C (hc' j))
    intro E hE
    apply mem_dotPerp.mp hc
    exact hrel E (fun a ha => hE a (IntermediateField.subset_adjoin ℚ C ha))

variable {E : Type} [Field E] [CharZero E]

/-- Surjectivity modulo a plane, invariant under embeddings: descend by linear
projection, ascend by extending derivations. -/
theorem disc_cover_map_iff [Finite ι] {J : Type} [Finite J]
    (y z : ι → F) (v : J → ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
          Submodule.span E (Set.range (fun j => f ∘ v j)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  classical
  let := Fintype.ofFinite J
  constructor
  · intro h
    apply top_unique
    intro x _
    have : f ∘ x ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨D, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    let := f.toAlgebra
    obtain ⟨p, hp⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr f.injective)
    obtain ⟨d, -, hd⟩ := project y z D p
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨d, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨p ∘ c, rfl⟩, ?_⟩
    funext i
    have hx' : p (f (x i)) = x i := DFunLike.congr_fun hp _
    rw [← hx', ← Function.comp_apply (f := f), ← hx, Pi.add_apply, Pi.add_apply, map_add,
      ← hd]
    apply congrArg (_ + ·)
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p (c j) * v j i = p (c j * algebraMap F E (v j i))
    rw [mul_comm (c j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro h
    apply top_unique
    rw [← (Pi.basisFun E ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply, show (Pi.single i 1 : ι → E) = f ∘ Pi.single i 1 by
      ext; simp [Pi.single_apply, apply_ite f]]
    have : Pi.single i 1 ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨d, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    obtain ⟨D, hD⟩ := prolong d f
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨D, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨f ∘ c, rfl⟩, ?_⟩
    rw [← hx]
    ext
    simp [disc_apply, hD, Finset.sum_apply]

theorem disc_range_map_iff [Finite ι]
    (y z : ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) = ⊤ ↔
      LinearMap.range (disc y z) = ⊤ := by
  simpa using disc_cover_map_iff y z (J := Unit) (fun _ => 0) f

section

/-- Primitivity coming from minimality of the counterexample. -/
structure Primitive (y z : Option ι → F) : Prop where
  one : y none = 1
  bad : LinearMap.range (disc y z) ≠ ⊤
  fills (m : Option ι → ℤ) (hz : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤

end

theorem primitive_map_iff [Finite ι]
    (y z : Option ι → F) (f : F →+* E) :
    Primitive (f ∘ y) (f ∘ z) ↔ Primitive y z := by
  have ho : (f ∘ y) none = 1 ↔ y none = 1 := by
    rw [Function.comp_apply, ← f.injective.eq_iff, map_one]
  have hb := not_congr (disc_range_map_iff y z f)
  have hf (m : Option ι → ℤ) :
      LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ E ∙ (fun i => (m i : E)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤ := by
    simpa [Function.comp_def] using
      disc_cover_map_iff y z (fun _ : Unit => fun i => (m i : F)) f
  exact ⟨fun h => ⟨ho.mp h.one, hb.mp h.bad, fun m h₀ h₁ => (hf m).mp (h.fills m h₀ h₁)⟩,
    fun h => ⟨ho.mpr h.one, hb.mpr h.bad, fun m h₀ h₁ => (hf m).mpr (h.fills m h₀ h₁)⟩⟩

namespace Primitive

variable [Fintype ι] {y z : Option ι → F}

theorem ax (h : Primitive y z)
    (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (hm : ∃ i, D (y i) ≠ 0) :
    LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨m, hmi, hm0, hm⟩ := integral_vector y z D v hc hd i hi
  apply top_unique
  rw [← h.fills m (hm0 _ h.one) (fun e => hmi (congrFun e i))]
  exact sup_le le_sup_left (Submodule.span_singleton_le_iff_mem .. |>.mpr hm)

theorem injective (h : Primitive y z)
    (hgen : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Function.Injective (disc y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  have hy (i) : D (y i) = 0 := by
    by_contra hi
    apply h.bad
    simpa using h.ax D (fun _ : Unit => 0) (by simp) (by rw [hD]; exact zero_mem _) ⟨i, hi⟩
  ext a
  apply FieldDerivation.deriv_zero_of_isAlgebraic_adjoin (s := Set.range y ∪ Set.range z)
  · rw [hgen]
    exact isAlgebraic_algebraMap (A := F) (R := (⊤ : IntermediateField ℚ F)) ⟨a, trivial⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hy i
    · simpa [disc_apply, hy] using congrFun hD i

theorem finrank (h : Primitive y z) :
    Module.finrank F (LinearMap.range (disc y z)) = Fintype.card ι := by
  classical
  have upper := Submodule.finrank_lt h.bad
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at upper
  refine le_antisymm (by omega) ?_
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr hι =>
    obtain ⟨i⟩ := hι
    let m : Option ι → ℤ := Pi.single (some i) 1
    have hm : m ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (disc y z)) (F ∙ fun j => (m j : F))
    have hv : (fun j => (m j : F)) ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    rw [h.fills m (by simp [m]) hm, finrank_span_singleton hv,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hd
    omega

end Primitive

end OAI.NumberTheory.Transcendence.Schanuel.Ax

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Displacements
section

/-!
# Kummer displacement vectors on a packet

They lie on the 2-adic plane defined by `W`. Together with the
cyclotomic character they describe transport of lifts in the Kummer
tower. The `shoot` condition says the affine transport sends a
certain prescribed point to zero modulo the finite level.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.ApproxData

open Places Kummer

variable {ι : Type} [Fintype ι] {J : Type} [Fintype J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
  (P : ApproxData J y z U) {n : ℕ} {σ : Arch} {u : J → ℤ}

/-- Kummer displacement from the center. -/
def b (n : ℕ) (σ : Arch) (i : Option ι) : ℤ_[2] :=
  shift σ (P.L n 1 i) (P.L n σ i)

lemma b_none (hσ : σ ∈ P.packet n u) : P.b n σ none = (χ σ).val - 1 := by
  rw [b, P.period hσ, P.period (P.center n), shift_theta]

lemma b_valid (hσ : σ ∈ P.packet n u) (i) :
    σ (Complex.exp (P.L n 1 i)) = Complex.exp (P.L n σ i) := by
  rw [P.exp hσ, P.exp (P.center n)]
  rfl

lemma b_linear (hσ : σ ∈ P.packet n u) (i) :
    (P.p n : ℤ_[2]) * P.b n σ i =
      ∑ j, (P.W n i j : ℤ_[2]) * P.b n σ (P.pivot j) := by
  have lin (a : ℤ) k :
      (a : ℤ_[2]) * P.b n σ k =
        shift σ (a * P.L n 1 k) (a * P.L n σ k) := by
    simpa only [b, zsmul_eq_mul] using (shift_zsmul (P.b_valid hσ k) a).symm
  rw [← Int.cast_natCast, lin, Int.cast_natCast, P.linear hσ, P.linear (P.center _)]
  simp only [lin]
  apply shift_sum
  intro j
  rw [Complex.exp_int_mul, Complex.exp_int_mul, map_zpow₀, P.b_valid hσ]

lemma b_shoot (hσ : σ ∈ P.packet n u) (i) :
    (2 : ℤ_[2]) ^ P.d n ∣ P.b n σ i + (χ σ).val * ((P.W n).mulVec u i : ℤ_[2]) := by
  let t := (P.W n).mulVec u i
  have h₁ : σ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I)) = Complex.exp 0 := by simp
  have h₂ : σ (Complex.exp (t • (2 * (Real.pi : ℂ) * Complex.I))) = Complex.exp (t • (0 : ℂ)) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, Complex.exp_int_mul, Complex.exp_int_mul, map_zpow₀, h₁]
  rw [mul_comm, ← shift_theta_zero σ, ← zsmul_eq_mul, ← shift_zsmul h₁,
    b, ← shift_add (P.b_valid hσ i) h₂]
  rw [← Ideal.mem_span_singleton, ← Nat.cast_ofNat (R := ℤ_[2]), ← PadicInt.ker_toZModPow,
    RingHom.mem_ker]
  apply toZModPow_shift
  · rw [Complex.exp_add, map_mul, P.b_valid hσ, h₂, Complex.exp_add]
  · rw [smul_zero, add_zero, zsmul_eq_mul, mul_comm _ (2 * (Real.pi : ℂ) * Complex.I), P.shoot hσ]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.ApproxData

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Reduction
section

/-! # Reduction to a special configuration

Affine Ax-type step. Assuming `NoCounterexample` (and our existing independence
theorem about logarithms of algebraic numbers), we prove a finite discrepancy
form of Schanuel; it implies Schanuel itself by dimension.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Ax

open KaehlerDifferential

variable {ι : Type}

private theorem rank {F : Type} [Field F] [CharZero F] [Finite ι] (y z : ι → F)
    (hg : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Module.Finite F (Derivation ℚ F F) ∧
      Algebra.trdeg ℚ F = (Module.finrank F (Derivation ℚ F F) : Cardinal) := by
  let s := Set.range y ∪ Set.range z
  have fs : s.Finite := (Set.finite_range y).union (Set.finite_range z)
  have gen : Fields.dSpan ℚ s = ⊤ :=
    Fields.dSpan_eq_top.mpr (top_unique (hg ▸ IntermediateField.le_acl _))
  have : Module.Finite F Ω[F⁄ℚ] := by
    constructor
    rw [← gen]
    exact Submodule.fg_span (fs.image _)
  let e : Module.Dual F Ω[F⁄ℚ] ≃ₗ[F] Derivation ℚ F F :=
    linearMapEquivDerivation ℚ F
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_eq_rank, Fields.rank_kaehler]

private theorem lift (y z : ι → ℂ) (K : IntermediateField ℚ ℂ)
    (hK : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = K) :
    ∃ y' z' : ι → K, y = K.val ∘ y' ∧ z = K.val ∘ z' ∧
      IntermediateField.adjoin ℚ (Set.range y' ∪ Set.range z') = ⊤ := by
  subst K
  let K := IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z)
  refine ⟨fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩, rfl, rfl, ?_⟩
  apply IntermediateField.map_injective K.val
  erw [IntermediateField.adjoin_map, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  change K = _
  ext a
  exact ⟨fun h => ⟨⟨a, h⟩, trivial, rfl⟩, by rintro ⟨b, -, rfl⟩; exact b.2⟩

private theorem trdeg [Fintype ι] (y z : ι → ℂ)
    (h : LinearMap.range (disc y z) = ⊤) :
    (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y)) := by
  generalize hK : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y) = K
  rw [Set.union_comm] at hK
  obtain ⟨y', z', hy', hz', gen⟩ := lift y z K hK
  obtain ⟨fin, rk⟩ := rank y' z' gen
  rw [hy', hz'] at h
  rw [rk, ← Module.finrank_fintype_fun_eq_card (R := K)]
  exact Nat.cast_le.mpr <| LinearMap.finrank_le_finrank_of_surjective
    (LinearMap.range_eq_top.mp ((disc_range_map_iff y' z' K.val.toRingHom).mp h))

private theorem movable (hai : Exponential.LogAI.{0}) (z : ι → ℂ) (hli : LinearIndependent ℚ z)
    (hb : LinearMap.range (disc (Complex.exp ∘ z) z) ≠ ⊤) :
    ∃ i, Transcendental ℚ (Complex.exp (z i)) := by
  unfold Transcendental
  by_contra! halg
  have ai : AlgebraicIndependent ℚ z :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ qbar).injective <|
      hai ι z (fun i => mem_algebraicClosure_iff.mpr (halg i)) hli
  apply hb
  apply LinearMap.range_eq_top.mpr
  intro w
  obtain ⟨D, hD⟩ := FieldDerivation.derivation_of_independent ai w
  refine ⟨D, funext fun i => ?_⟩
  rw [disc_apply, Function.comp_apply, FieldDerivation.deriv_zero_of_isAlgebraic D (halg i),
    zero_div, sub_zero, hD]

private theorem not_primitive [Fintype ι] (hai : Exponential.LogAI.{0}) (good : NoCounterexample)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) (hτ : z none = ((2 * Real.pi * Complex.I : ℂ))) :
    ¬ Primitive (Complex.exp ∘ z) z := by
  intro bad
  obtain ⟨K, hK⟩ : ∃ K, IntermediateField.adjoin ℚ
      (Set.range (Complex.exp ∘ z) ∪ Set.range z) = K := ⟨_, rfl⟩
  obtain ⟨y', z', hy', hz', gen⟩ := lift (Complex.exp ∘ z) z K hK
  have mov : ∃ i, Transcendental ℚ ((K.val ∘ y') i) := by
    rw [← hy']
    exact movable hai z hli bad.bad
  rw [hy', hz'] at bad
  subst z
  have b := (primitive_map_iff y' z' K.val.toRingHom).mp bad
  have inj := b.injective gen
  have fr := (LinearMap.finrank_range_of_inj inj).symm.trans b.finrank
  obtain ⟨fin, rk⟩ := rank y' z' gen
  rw [fr] at rk
  exact good ι K y' z' {
    tau := hτ
    exp := congrFun hy'
    li := LinearIndependent.of_comp K.val.toLinearMap hli
    mov := mov
    generated := gen
    trdeg := rk
    finite_der := fin
    finrank_der := fr
    disc_injective := inj
    ax := fun f => ((primitive_map_iff y' z' f).mpr b).ax
  }

/-- The discrepancy on a derivation, additive in the input logarithm. -/
private def delta (D : Derivation ℚ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  let s : ℂ →+ ℂ := {
    toFun z := D z - D (Complex.exp z) / Complex.exp z
    map_zero' := by simp
    map_add' z w := by
      rw [map_add, Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  }
  { s with map_smul' := map_rat_smul s }

private theorem basis (V : Submodule ℚ ℂ) (h : ((2 * Real.pi * Complex.I : ℂ)) ∈ V) :
    ∃ (ι : Type) (b : Module.Basis (Option ι) ℚ V), (b none : ℂ) = ((2 * Real.pi * Complex.I : ℂ)) := by
  classical
  let x : V := ⟨((2 * Real.pi * Complex.I : ℂ)), h⟩
  have hs : LinearIndepOn ℚ id {x} := by
    rw [linearIndepOn_singleton_iff, id_eq]
    have : ((2 * Real.pi * Complex.I : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    exact fun e => this (congrArg Subtype.val e)
  let i : hs.extend (Set.subset_univ _) := ⟨x, hs.subset_extend _ (Set.mem_singleton x)⟩
  refine ⟨_, (Module.Basis.extend hs).reindex (Equiv.optionSubtypeNe i).symm, ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.optionSubtypeNe_none,
    Module.Basis.extend_apply_self]

private def Good (V : Submodule ℚ ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ] ℂ, ∃ D, ∀ x ∈ V, delta D x = f x

private theorem fill (V : Submodule ℚ ℂ) (hτ : ((2 * Real.pi * Complex.I : ℂ)) ∈ V)
    (ih : ∀ U, U < V → ((2 * Real.pi * Complex.I : ℂ)) ∈ U → Good U)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) (hz : ∀ i, z i ∈ V) (ht : z none = ((2 * Real.pi * Complex.I : ℂ)))
    (m : Option ι → ℤ) (hm₀ : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc (Complex.exp ∘ z) z) ⊔ ℂ ∙ (fun i => (m i : ℂ)) = ⊤ := by
  obtain ⟨p, hp⟩ := Fields.exists_linearMap hli (fun i => (m i : ℚ))
  obtain ⟨t, htV, ht1⟩ : ∃ t ∈ V, p t = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! he
      exact hm (funext he)
    exact ⟨_, V.smul_mem (m j : ℚ)⁻¹ (hz j), by simp [hp, hj]⟩
  have good : Good (V ⊓ LinearMap.ker p) :=
    ih _ (lt_of_le_not_ge inf_le_left (fun h => one_ne_zero <|
      ht1.symm.trans (LinearMap.mem_ker.mp ((h htV).2))))
      ⟨hτ, LinearMap.mem_ker.mpr (by rw [← ht, hp, hm₀, Int.cast_zero])⟩
  apply top_unique
  intro w _
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hli w
  obtain ⟨D, hD⟩ := good f
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨D, rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨f t - delta D t, rfl⟩, ?_⟩
  funext i
  have h := hD (z i - (m i : ℚ) • t)
    ⟨sub_mem (hz i) (V.smul_mem _ htV), LinearMap.mem_ker.mpr (by simp [hp, ht1])⟩
  rw [map_sub, map_sub, hf, map_smul, map_smul, Rat.smul_def, Rat.smul_def,
    Rat.cast_intCast] at h
  change delta D (z i) + (f t - delta D t) * m i = w i
  linear_combination h

private theorem achieve (hai : Exponential.LogAI.{0}) (good : NoCounterexample)
    (V : Submodule ℚ ℂ) [Module.Finite ℚ V] (hτ : ((2 * Real.pi * Complex.I : ℂ)) ∈ V) :
    Good V := by
  induction hn : Module.finrank ℚ V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨ι, b, hb⟩ := basis V hτ
    have : Finite (Option ι) := Module.Finite.finite_basis b
    have := Finite.of_injective some (Option.some_injective ι)
    let := Fintype.ofFinite ι
    let z := V.subtype ∘ b
    change z none = ((2 * Real.pi * Complex.I : ℂ)) at hb
    have hli : LinearIndependent ℚ z :=
      b.linearIndependent.map' V.subtype V.ker_subtype
    have surj : LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
      by_contra bad
      -- If proper, we would have a primitive tuple.
      refine not_primitive hai good z hli hb
        ⟨by rw [Function.comp_apply, hb, Complex.exp_two_pi_mul_I], bad,
          fill V hτ ?_ z hli (fun i => (b i).2) hb⟩
      intro U hU hτU
      have := Submodule.finiteDimensional_of_le hU.le
      exact ih _ ((Submodule.finrank_lt_finrank_of_lt hU).trans_eq hn) U hτU rfl
    intro f
    obtain ⟨D, hD⟩ := LinearMap.range_eq_top.mp surj (f ∘ z)
    refine ⟨D, fun x hx => ?_⟩
    have : (delta D).comp V.subtype = f.comp V.subtype :=
      b.ext (congrFun hD)
    have hx' := DFunLike.congr_fun this (⟨x, hx⟩ : V)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hx'
    exact hx'

/-- Discrepancy conclusion on any finite tuple. -/
theorem disc_complex [Finite ι] (hai : Exponential.LogAI.{0}) (good : NoCounterexample)
    (z : ι → ℂ) (hz : LinearIndependent ℚ z) :
    LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
  let V := Submodule.span ℚ (insert ((2 * Real.pi * Complex.I : ℂ)) (Set.range z))
  have : Module.Finite ℚ V :=
    Module.Finite.span_of_finite _ ((Set.finite_range z).insert ((2 * Real.pi * Complex.I : ℂ)))
  apply LinearMap.range_eq_top.mpr
  intro w
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hz w
  obtain ⟨D, hD⟩ := achieve hai good V (Submodule.subset_span (.inl rfl)) f
  exact ⟨D, funext fun i =>
    (hD _ (Submodule.subset_span (.inr ⟨i, rfl⟩))).trans (hf i)⟩

end Ax

theorem Conjecture.of_noCounterexample : Exponential.LogAI.{0} → NoCounterexample → Conjecture := by
  intro hai good n z hz
  simpa using Ax.trdeg _ _ (Ax.disc_complex hai good z hz)

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Grading
section

/-!
# Kernel and quotient gradings of limit states
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

section

section

variable {ι : Type*} {X Q K : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

/-- Family of good charts. -/
def Tile (e : ∀ i, X i ≃ Q i × K i) : Prop := ∀ i, GoodChart (e i)

namespace Tile

theorem refl : Tile (fun i => Equiv.refl (Q i × K i)) := fun _ => GoodChart.refl

theorem diff : Tile (fun i => diffChart (X i)) := fun _ => GoodChart.diff

variable {Y R L : ι → Type}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]

theorem zip {e : ∀ i, X i ≃ Q i × K i} {d : ∀ i, Y i ≃ R i × L i}
    (he : Tile e) (hd : Tile d) : Tile (fun i => zipChart (e i) (d i)) :=
  fun i => (he i).zip (hd i)

end Tile
end

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}

variable [StateSpace.Facts]

def gradeQuotient (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) : StateFamily B Q :=
  fun i => StateSpace.gradeQuotient (e i) (x i)

def gradeKernel (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) : StateFamily B K :=
  fun i => StateSpace.gradeKernel (e i) (x i)

theorem length_grade (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) :
    length (gradeQuotient e x) + length (gradeKernel e x) = length x := by
  simp only [length, gradeQuotient, gradeKernel, ← Scale.eval_add, StateSpace.grade_length]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {x y : StateFamily B X} {e : ∀ i, X i ≃ Q i × K i} {l u : ℝ}

theorem Caps.gradeQuotient (hx : Caps l u x) (he : Tile e) : Caps l u (gradeQuotient e x) :=
  hx.mono fun i h => h.gradeQuotient (he i)

theorem Bounded.gradeQuotient (hx : x.Bounded) (he : Tile e) : (gradeQuotient e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeQuotient he⟩

theorem Caps.gradeKernel (hx : Caps l u x) (he : Tile e) : Caps l u (gradeKernel e x) :=
  hx.mono fun i h => h.gradeKernel (he i)

theorem Bounded.gradeKernel (hx : x.Bounded) (he : Tile e) : (gradeKernel e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeKernel he⟩

theorem D_grade (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    D (gradeQuotient e x) (gradeQuotient e y) + D (gradeKernel e x) (gradeKernel e y) ≤ D x y := by
  simp only [D, defect, ← Scale.eval_add]
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  apply B.eval_mono
  filter_upwards [hx, hy] with i hx hy
  have h : Triangular (e i) (e i) id id id :=
    ⟨fun _ => 0, by simp⟩
  exact StateSpace.defect_grade (he i) h hy.lower hx

omit [StateSpace.Facts] in
private theorem zero_pair {a b c : RealGerm B.U} (h : a + b ≤ c)
    (hc : c = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

theorem Equivalent.grade (h : x.Equivalent y) (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    (gradeQuotient e x).Equivalent (gradeQuotient e y) ∧ (gradeKernel e x).Equivalent (gradeKernel e y) := by
  have h₁ := zero_pair (D_grade he hx hy) h.le (D_nonneg ..) (D_nonneg ..)
  have h₂ := zero_pair (D_grade he hy hx) h.ge (D_nonneg ..) (D_nonneg ..)
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

theorem Admissible.grade (hx : x.Admissible) (he : Tile e) :
    (gradeQuotient e x).Admissible ∧ (gradeKernel e x).Admissible := by
  have h₁ := hx.equivalent.grade he hx.bounded hx.bounded
  have hn :
      defect (fun _ a => -a) (gradeQuotient e x) (gradeQuotient e x) +
      defect (fun _ a => -a) (gradeKernel e x) (gradeKernel e x) ≤
      defect (fun _ a => -a) x x := by
    simp only [defect, ← Scale.eval_add]
    obtain ⟨_, _, hc⟩ := hx.bounded
    apply B.eval_mono
    filter_upwards [hc] with i hi
    have h : Triangular (e i) (e i) Neg.neg Neg.neg Neg.neg :=
      (he i).triangular (he i) (-AddMonoidHom.id _) Neg.neg Neg.neg
        (by simp) (by simp)
    exact StateSpace.defect_grade (he i) h hi.lower hi
  have h₂ := zero_pair hn hx.self_neg (defect_nonneg ..) (defect_nonneg ..)
  exact ⟨⟨hx.bounded.gradeQuotient he, h₁.1.le, h₂.1⟩, ⟨hx.bounded.gradeKernel he, h₁.2.le, h₂.2⟩⟩

theorem Admissible.gradeQuotient (hx : x.Admissible) (he : Tile e) : (gradeQuotient e x).Admissible :=
  (hx.grade he).1

theorem Admissible.gradeKernel (hx : x.Admissible) (he : Tile e) : (gradeKernel e x).Admissible :=
  (hx.grade he).2

end StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

namespace LimitState

/-- Quotient in a flag. -/
def gradeQuotient [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : LimitState B X) : LimitState B Q :=
  (StateFamily.gradeQuotient e a.rep).obj

/-- Kernel in a flag. -/
def gradeKernel [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : LimitState B X) : LimitState B K :=
  (StateFamily.gradeKernel e a.rep).obj

end LimitState

variable [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Q i × K i}

namespace StateFamily

theorem Represents.gradeQuotient {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) (he : Tile e) :
    (gradeQuotient e x).Represents (a.gradeQuotient e) :=
  (a.live_rep.gradeQuotient he).represents.congr (hx.live.gradeQuotient he)
    ((hx.equivalent a.represents).grade he hx.live.bounded a.live_rep.bounded).1

theorem Represents.gradeKernel {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) (he : Tile e) :
    (gradeKernel e x).Represents (a.gradeKernel e) :=
  (a.live_rep.gradeKernel he).represents.congr (hx.live.gradeKernel he)
    ((hx.equivalent a.represents).grade he hx.live.bounded a.live_rep.bounded).2

end StateFamily

namespace LimitState

theorem length_grade (he : Tile e) (a : LimitState B X) :
    length (gradeQuotient e a) + length (gradeKernel e a) = length a := by
  rw [← (a.represents.gradeQuotient he).length_eq, ← (a.represents.gradeKernel he).length_eq,
    ← a.represents.length_eq]
  exact StateFamily.length_grade ..

theorem D_grade (he : Tile e) (a b : LimitState B X) :
    D (gradeQuotient e a) (gradeQuotient e b) + D (gradeKernel e a) (gradeKernel e b) ≤ D a b := by
  rw [← (a.represents.gradeQuotient he).D_eq (b.represents.gradeQuotient he),
    ← (a.represents.gradeKernel he).D_eq (b.represents.gradeKernel he), ← a.represents.D_eq b.represents]
  exact StateFamily.D_grade he a.live_rep.bounded b.live_rep.bounded

theorem D_gradeQuotient (he : Tile e) (a b : LimitState B X) :
    D (gradeQuotient e a) (gradeQuotient e b) ≤ D a b :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_grade he a b)

theorem D_gradeKernel (he : Tile e) (a b : LimitState B X) :
    D (gradeKernel e a) (gradeKernel e b) ≤ D a b :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_grade he a b)

theorem gradeQuotient_mono (he : Tile e) {a b : LimitState B X} (h : a ≤ b) :
    gradeQuotient e a ≤ gradeQuotient e b :=
  le_def.mpr (le_antisymm ((D_gradeQuotient he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeQuotient_shift (he : Tile e) (a : LimitState B X) (s : ℝ) :
    gradeQuotient e (shift a s) = shift (gradeQuotient e a) s :=
  ((a.represents.shift s).gradeQuotient he).unique ((a.represents.gradeQuotient he).shift s)
    (funext fun _ => StateSpace.gradeQuotient_shift ..)

theorem gradeKernel_mono (he : Tile e) {a b : LimitState B X} (h : a ≤ b) :
    gradeKernel e a ≤ gradeKernel e b :=
  le_def.mpr (le_antisymm ((D_gradeKernel he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeKernel_shift (he : Tile e) (a : LimitState B X) (s : ℝ) :
    gradeKernel e (shift a s) = shift (gradeKernel e a) s :=
  ((a.represents.shift s).gradeKernel he).unique ((a.represents.gradeKernel he).shift s)
    (funext fun _ => StateSpace.gradeKernel_shift ..)

variable (B) in
theorem gradeQuotient_anchor (he : Tile e) (s : ℝ) :
    gradeQuotient e (anchor B X s) = anchor B Q s :=
  ((StateFamily.represents_anchor B X s).gradeQuotient he).unique (StateFamily.represents_anchor B Q s)
    (funext fun _ => StateSpace.gradeQuotient_anchor ..)

theorem Band.gradeQuotient {l u : ℝ} {a : LimitState B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeQuotient e a) :=
  ⟨ha.ordered, by rw [← gradeQuotient_anchor B he]; exact gradeQuotient_mono he ha.lower,
    by rw [← gradeQuotient_anchor B he]; exact gradeQuotient_mono he ha.upper⟩

variable (B) in
theorem gradeKernel_anchor (he : Tile e) (s : ℝ) :
    gradeKernel e (anchor B X s) = anchor B K s :=
  ((StateFamily.represents_anchor B X s).gradeKernel he).unique (StateFamily.represents_anchor B K s)
    (funext fun _ => StateSpace.gradeKernel_anchor ..)

theorem Band.gradeKernel {l u : ℝ} {a : LimitState B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeKernel e a) :=
  ⟨ha.ordered, by rw [← gradeKernel_anchor B he]; exact gradeKernel_mono he ha.lower,
    by rw [← gradeKernel_anchor B he]; exact gradeKernel_mono he ha.upper⟩

variable {Y R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (Y i)] [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

theorem gradeQuotient_zip (he : Tile e) (hd : Tile d) (a : LimitState B X) (b : LimitState B Y) :
    gradeQuotient (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeQuotient e a) (gradeQuotient d b) :=
  ((a.represents.pack b.represents).gradeQuotient (he.zip hd)).unique ((a.represents.gradeQuotient he).pack (b.represents.gradeQuotient hd))
    (funext fun _ => StateSpace.gradeQuotient_zip ..)

theorem gradeKernel_zip (he : Tile e) (hd : Tile d) (a : LimitState B X) (b : LimitState B Y) :
    gradeKernel (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeKernel e a) (gradeKernel d b) :=
  ((a.represents.pack b.represents).gradeKernel (he.zip hd)).unique ((a.represents.gradeKernel he).pack (b.represents.gradeKernel hd))
    (funext fun _ => StateSpace.gradeKernel_zip ..)

end LimitState

end

/-! ## Universal properties

Quotient and kernel are characterized by mapping out and
mapping in, respectively. In fact the corresponding defects are unchanged.
-/

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}

variable [StateSpace.Facts]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

omit [∀ i, AddCommGroup (X i)] in
theorem defect_gradeQuotient_out (e : ∀ i, X i ≃ Q i × K i) (f : ∀ i, Q i → Y i)
    (x : StateFamily B X) (y : StateFamily B Y) :
    defect f (gradeQuotient e x) y ≤ defect (fun i p => f i (e i p).1) x y :=
  B.eval_mono (Eventually.of_forall fun i => StateSpace.defect_gradeQuotient_out (e i) (x i) (y i) (f i))

variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

omit [∀ i, AddCommGroup (Y i)] in
theorem defect_gradeKernel_in (he : Tile e) (f : ∀ i, Y i → K i)
    (x : StateFamily B X) (y : StateFamily B Y) :
    defect f y (gradeKernel e x) ≤ defect (fun i p => (e i).symm (0, f i p)) y x :=
  B.eval_mono (Eventually.of_forall fun i => StateSpace.defect_gradeKernel_in (he i) (y i) (x i) (f i))

end StateFamily

namespace Tile

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {e : ∀ i, X i ≃ Q i × K i} (B)

theorem quasi_proj (he : Tile e) : B.QuasiAdditive (fun i p => (e i p).1) :=
  .of_additive (fun i => (he i).add)

theorem quasi_incl (he : Tile e) : B.QuasiAdditive (fun i p => (e i).symm (0, p)) :=
  .addHom (fun i => (he i).incl)

end Tile

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem map_proj (he : Tile e) (a : LimitState B X) :
    Map (fun i p => (e i p).1) a (gradeQuotient e a) := by
  apply map_of_nonpos (he.quasi_proj B)
  rw [← a.represents.defect_eq (a.represents.gradeQuotient he) (he.quasi_proj B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => StateSpace.defect_gradeQuotient_in (he i) hi)

theorem map_incl (he : Tile e) (a : LimitState B X) :
    Map (fun i p => (e i).symm (0, p)) (gradeKernel e a) a := by
  apply map_of_nonpos (he.quasi_incl B)
  rw [← (a.represents.gradeKernel he).defect_eq a.represents (he.quasi_incl B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => StateSpace.defect_gradeKernel_out (he i) hi)

theorem defect_gradeQuotient (he : Tile e) {f : ∀ i, Q i → Y i}
    (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f (gradeQuotient e a) b = defect (fun i p => f i (e i p).1) a b := by
  apply le_antisymm _ ((map_proj he a).defect_comp_le hf b)
  rw [← (a.represents.gradeQuotient he).defect_eq b.represents hf, ← defect_rep]
  exact StateFamily.defect_gradeQuotient_out e f a.rep b.rep

theorem defect_gradeKernel (he : Tile e) {f : ∀ i, Y i → K i}
    (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f b (gradeKernel e a) = defect (fun i p => (e i).symm (0, f i p)) b a := by
  apply le_antisymm _ ((map_incl he a).defect_precomp_le f b)
  rw [← b.represents.defect_eq (a.represents.gradeKernel he) hf, ← defect_rep]
  exact StateFamily.defect_gradeKernel_in he f a.rep b.rep

end LimitState

namespace Tile

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem quasi_of_proj (he : Tile e) {f : ∀ i, Q i → Y i}
    (h : B.QuasiAdditive (fun i p => f i (e i p).1)) : B.QuasiAdditive f := by
  have := h.map_add
    (fun i (p : Q i × Q i) => (e i).symm (p.1, 0))
    (fun i p => (e i).symm (p.2, 0))
  simpa only [Scale.QuasiAdditive, show ∀ i x y, (e i (x+y)).1 = (e i x).1 + (e i y).1 from
      fun i => (he i).add, Equiv.apply_symm_apply] using this

theorem quasi_of_incl (he : Tile e) {f : ∀ i, Y i → K i}
    (h : B.QuasiAdditive (fun i p => (e i).symm (0, f i p))) : B.QuasiAdditive f := by
  apply (he.quasi_incl B).near_of_map (k := fun i x => (e i x).2)
    (.of_forall fun _ _ => by simp)
  apply Scale.Near.congr_right h
  intro i p
  exact (map_add (he i).incl ..).symm

end Tile

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i} {a : LimitState B X} {b : LimitState B Y}

theorem map_gradeQuotient (he : Tile e) {f : ∀ i, Q i → Y i} :
    Map f (gradeQuotient e a) b ↔ Map (fun i p => f i (e i p).1) a b :=
  ⟨fun h => h.comp (map_proj he a),
    fun h => let hf := he.quasi_of_proj h.quasi; ⟨hf, (defect_gradeQuotient he hf a b).trans h.vanishes⟩⟩

theorem map_gradeKernel (he : Tile e) {f : ∀ i, Y i → K i} :
    Map f b (gradeKernel e a) ↔ Map (fun i p => (e i).symm (0, f i p)) b a :=
  ⟨fun h => (map_incl he a).comp h,
    fun h => let hf := he.quasi_of_incl h.quasi; ⟨hf, (defect_gradeKernel he hf a b).trans h.vanishes⟩⟩

theorem le_gradeQuotient (he : Tile e) {q : LimitState B Q} :
    q ≤ gradeQuotient e a ↔ Map (fun i p => (e i p).1) a q :=
  map_id_iff.symm.trans (map_gradeQuotient he)

theorem gradeKernel_le (he : Tile e) {k : LimitState B K} :
    gradeKernel e a ≤ k ↔ Map (fun i p => (e i).symm (0, p)) k a :=
  map_id_iff.symm.trans (map_gradeKernel he)

@[simp] theorem gradeQuotient_pack (q : LimitState B Q) (k : LimitState B K) :
    gradeQuotient (fun _ => Equiv.refl _) (pack q k) = q := by
  apply le_antisymm
  · exact le_of_map_id ((map_proj Tile.refl (pack q k)).comp (map_inl q k))
  · exact (le_gradeQuotient Tile.refl).mpr (map_fst q k)

@[simp] theorem gradeKernel_pack (q : LimitState B Q) (k : LimitState B K) :
    gradeKernel (fun _ => Equiv.refl _) (pack q k) = k := by
  apply le_antisymm
  · exact (gradeKernel_le Tile.refl).mpr (map_inr q k)
  · exact le_of_map_id ((map_snd q k).comp (map_incl Tile.refl (pack q k)))

variable {R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

variable {f : ∀ i, X i → Y i}

theorem Map.gradeQuotient (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, Q i → R i}
    (h : B.Near (fun i p => (d i (f i p)).1) (fun i p => g i (e i p).1)) :
    Map g (gradeQuotient e a) (gradeQuotient d b) :=
  (map_gradeQuotient he).mpr (((map_proj hd b).comp hf).of_near h)

theorem Map.gradeKernel (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, K i → L i}
    (h : B.Near (fun i p => f i ((e i).symm (0, p))) (fun i p => (d i).symm (0, g i p))) :
    Map g (gradeKernel e a) (gradeKernel d b) :=
  (map_gradeKernel hd).mpr ((hf.comp (map_incl he a)).of_near h)

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice
section

/-!
# The modular lattice of limit states

Grading a product along the difference map constructs the meet and join.
Length is a strictly increasing valuation.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval
variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

namespace LimitState

/-- Lower output of comparator (use meet symbol). -/
def low (a b : LimitState B X) : LimitState B X := gradeQuotient (fun _ => diffChart _) (pack a b)

/-- Upper output of comparator (use join symbol). -/
def high (a b : LimitState B X) : LimitState B X := gradeKernel (fun _ => diffChart _) (pack a b)

variable {a b c : LimitState B X}

theorem le_low : c ≤ low a b ↔ c ≤ a ∧ c ≤ b := by
  unfold low
  rw [le_gradeQuotient Tile.diff]
  simp only [diffChart_apply, sub_eq_add_neg]
  exact (map_row_iff (f := fun _ => id) (g := fun _ p => -(id p))).trans
    (and_congr map_id_iff ((map_neg_iff (f := fun _ => id)).trans map_id_iff))

theorem high_le : high a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold high
  rw [gradeKernel_le Tile.diff]
  simp only [diffChart_symm_apply, zero_add]
  exact map_to_pack.trans (and_congr map_id_iff map_id_iff)

instance : Lattice (LimitState B X) where
  inf := low
  sup := high
  inf_le_left a b := (le_low.mp (le_refl (low a b))).1
  inf_le_right a b := (le_low.mp (le_refl (low a b))).2
  le_inf _ _ _ h k := le_low.mpr ⟨h, k⟩
  le_sup_left a b := (high_le.mp (le_refl (high a b))).1
  le_sup_right a b := (high_le.mp (le_refl (high a b))).2
  sup_le _ _ _ h k := high_le.mpr ⟨h, k⟩

theorem gradeQuotient_diff (a b : LimitState B X) :
    gradeQuotient (fun _ => diffChart _) (pack a b) = a ⊓ b := by rfl

theorem gradeKernel_diff (a b : LimitState B X) :
    gradeKernel (fun _ => diffChart _) (pack a b) = a ⊔ b := by rfl

end LimitState

namespace StateFamily

def lowOut (x y : StateFamily B X) : StateFamily B X :=
  fun i => StateSpace.lowOut (x i) (y i)
def highOut (x y : StateFamily B X) : StateFamily B X :=
  fun i => StateSpace.highOut (x i) (y i)

variable {x y : StateFamily B X} {a b : LimitState B X}

theorem Represents.inf (hx : x.Represents a) (hy : y.Represents b) :
    (lowOut x y).Represents (a ⊓ b) :=
  (hx.pack hy).gradeQuotient Tile.diff

theorem Represents.sup (hx : x.Represents a) (hy : y.Represents b) :
    (highOut x y).Represents (a ⊔ b) :=
  (hx.pack hy).gradeKernel Tile.diff

omit [∀ i, Alphabet (X i)] in
theorem length_lowOut (x y : StateFamily B X) :
    length (lowOut x y) = length x - D x y := by
  simp only [length, D, defect, ← Scale.eval_sub]
  exact B.eval_congr (Eventually.of_forall fun _ => StateSpace.length_lowOut ..)

end StateFamily

namespace LimitState

theorem length_inf (a b : LimitState B X) : length (a ⊓ b) = length a - D a b := by
  rw [← (a.represents.inf b.represents).length_eq, StateFamily.length_lowOut,
    a.represents.length_eq, a.represents.D_eq b.represents]

theorem valuation (a b : LimitState B X) :
    length (a ⊓ b) + length (a ⊔ b) = length a + length b :=
  (length_grade Tile.diff (pack a b)).trans (length_pack a b)

theorem length_sup (a b : LimitState B X) : length (a ⊔ b) = length b + D a b := by
  linarith [valuation a b, length_inf a b]

theorem D_via_inf (a b : LimitState B X) : D a b = length a - length (a ⊓ b) := by
  rw [length_inf, sub_sub_cancel]

theorem D_via_sup (a b : LimitState B X) : D a b = length (a ⊔ b) - length b := by
  rw [length_sup, add_sub_cancel_left]

variable {a a' b c : LimitState B X} {p p' : LimitState B Y}

theorem D_inf_right_of_le (h : a ≤ c) (b : LimitState B X) : D a (b ⊓ c) = D a b := by
  rw [D_via_inf, D_via_inf a b, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans h : a ⊓ b ≤ c)]

theorem D_sup_left_of_le (h : c ≤ b) (a : LimitState B X) : D (a ⊔ c) b = D a b := by
  rw [D_via_sup, D_via_sup a b, sup_assoc, sup_eq_right.mpr h]

instance : IsModularLattice (LimitState B X) where
  sup_inf_le_assoc_of_le {a} b {c} h := by
    have le : a ⊔ b ⊓ c ≤ (a ⊔ b) ⊓ c :=
      le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)
    apply Eq.ge
    apply eq_of_length_le le
    rw [length_sup, length_inf b c, D_inf_right_of_le h]
    -- LHS expansion
    have eq : length ((a ⊔ b) ⊓ c) = length b + D a b - D b c := by
      rw [length_inf, length_sup, sup_comm a b, D_sup_left_of_le h]
    rw [eq]
    linarith

theorem map_from_inf {f : ∀ i, X i → Y i} :
    Map f (a ⊓ a') p ↔ Map f a p ∧ Map f a' p := by
  constructor
  · intro h; exact ⟨h.mono_left inf_le_left, h.mono_left inf_le_right⟩
  · rintro ⟨h, h'⟩
    rw [← gradeQuotient_diff, map_gradeQuotient Tile.diff]
    exact (h.row h'.neg).of_near (by
      simpa [sub_eq_add_neg] using
        (h.quasi.map_sub (fun i (p : X i × X i) => p.1) (fun _ p => p.2)).symm)

theorem map_to_sup {f : ∀ i, X i → Y i} :
    Map f a (p ⊔ p') ↔ Map f a p ∧ Map f a p' := by
  rw [← gradeKernel_diff, map_gradeKernel Tile.diff]
  simp only [diffChart_symm_apply, zero_add]
  exact map_to_pack

theorem Map.inf {f : ∀ i, X i → Y i} (h : Map f a p) (h' : Map f a' p') :
    Map f (a ⊓ a') (p ⊓ p') :=
  map_from_inf.mpr ⟨h.anti_right inf_le_left, h'.anti_right inf_le_right⟩

theorem Map.sup {f : ∀ i, X i → Y i} (h : Map f a p) (h' : Map f a' p') :
    Map f (a ⊔ a') (p ⊔ p') :=
  map_to_sup.mpr ⟨h.mono_left le_sup_left, h'.mono_left le_sup_right⟩

theorem pack_inf (a a' : LimitState B X) (b b' : LimitState B Y) :
    pack (a ⊓ a') (b ⊓ b') = pack a b ⊓ pack a' b' := by
  refine eq_of_length_le (le_inf (pack_mono inf_le_left inf_le_left)
    (pack_mono inf_le_right inf_le_right)) ?_
  rw [length_inf, length_pack, D_pack, length_pack, length_inf, length_inf]
  linarith

theorem pack_sup (a a' : LimitState B X) (b b' : LimitState B Y) :
    pack (a ⊔ a') (b ⊔ b') = pack a b ⊔ pack a' b' := by
  symm
  refine eq_of_length_le (sup_le (pack_mono le_sup_left le_sup_left)
    (pack_mono le_sup_right le_sup_right)) ?_
  rw [length_pack, length_sup (pack a b), D_pack, length_pack, length_sup, length_sup]
  linarith

theorem shift_inf (a b : LimitState B X) (s : ℝ) :
    shift (a ⊓ b) s = shift a s ⊓ shift b s := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_shift_iff, le_inf_iff, le_inf_iff, ← le_shift_iff, ← le_shift_iff]

theorem shift_sup (a b : LimitState B X) (s : ℝ) :
    shift (a ⊔ b) s = shift a s ⊔ shift b s := by
  apply eq_of_forall_ge_iff
  intro z
  rw [shift_le_iff, sup_le_iff, sup_le_iff, ← shift_le_iff, ← shift_le_iff]

variable {l u : ℝ}

theorem Band.inf (ha : Band l u a) (hb : Band l u b) : Band l u (a ⊓ b) :=
  ⟨ha.ordered, le_inf ha.lower hb.lower, inf_le_left.trans ha.upper⟩

theorem Band.sup (ha : Band l u a) (hb : Band l u b) : Band l u (a ⊔ b) :=
  ⟨ha.ordered, ha.lower.trans le_sup_left, sup_le ha.upper hb.upper⟩

variable {Q K : ι → Type}
variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem gradeQuotient_inf (he : Tile e) (a b : LimitState B X) :
    gradeQuotient e (a ⊓ b) = gradeQuotient e a ⊓ gradeQuotient e b := by
  apply eq_of_forall_le_iff
  intro q
  rw [le_gradeQuotient he, map_from_inf, le_inf_iff, le_gradeQuotient he, le_gradeQuotient he]

theorem gradeKernel_sup (he : Tile e) (a b : LimitState B X) :
    gradeKernel e (a ⊔ b) = gradeKernel e a ⊔ gradeKernel e b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [gradeKernel_le he, map_to_sup, sup_le_iff, gradeKernel_le he, gradeKernel_le he]

end LimitState

namespace LimitState

variable {l u l' u' : ℝ} {a b : LimitState B X}

/-- Impose lower and upper bounds by lattice operations. -/
def clip (l u : ℝ) (a : LimitState B X) : LimitState B X :=
  (a ⊔ anchor B X l) ⊓ anchor B X u

theorem clip_alt (h : l ≤ u) (a : LimitState B X) :
    clip l u a = (a ⊓ anchor B X u) ⊔ anchor B X l := by
  rw [clip, sup_comm a, sup_inf_assoc_of_le a (anchor_mono h), sup_comm]

theorem band_clip (h : l ≤ u) (a : LimitState B X) : Band l u (clip l u a) :=
  ⟨h, le_inf le_sup_right (anchor_mono h), inf_le_right⟩

theorem clip_mono (hl : l ≤ l') (hu : u ≤ u') (ha : a ≤ b) :
    clip l u a ≤ clip l' u' b :=
  inf_le_inf (sup_le_sup ha (anchor_mono hl)) (anchor_mono hu)

theorem Band.clip_self (ha : Band l u a) : clip l u a = a := by
  rw [clip, sup_eq_left.mpr ha.lower, inf_eq_left.mpr ha.upper]

theorem clip_sup_eq (hb : b ≤ anchor B X l) (a : LimitState B X) (u : ℝ) :
    clip l u (a ⊔ b) = clip l u a := by
  rw [clip, clip, sup_assoc, sup_eq_right.mpr hb]

theorem clip_inf_eq (hl : l ≤ u) (hb : anchor B X u ≤ b) (a : LimitState B X) :
    clip l u (a ⊓ b) = clip l u a := by
  rw [clip_alt hl, clip_alt hl, inf_assoc, inf_eq_right.mpr hb]

theorem clip_clip (hl : l ≤ l') (h : l' ≤ u') (hu : u' ≤ u) (a : LimitState B X) :
    clip l' u' (clip l u a) = clip l' u' a := by
  rw [show clip l u a = (_ ⊔ _) ⊓ _ from rfl,
    clip_inf_eq h (anchor_mono hu), clip_sup_eq (anchor_mono hl)]

theorem shift_clip (a : LimitState B X) (l u s : ℝ) :
    shift (clip l u a) s = clip (l+s) (u+s) (shift a s) := by
  simp [clip, shift_inf, shift_sup]

theorem clip_pack (a : LimitState B X) (b : LimitState B Y) (l u : ℝ) :
    clip l u (pack a b) = pack (clip l u a) (clip l u b) := by
  simp only [clip, pack_inf, pack_sup, pack_anchor]

theorem Map.clip {f : ∀ i, X i → Y i} {b : LimitState B Y}
    (h : Map f a b) (l u : ℝ) : Map f (clip l u a) (clip l u b) :=
  (h.sup (map_anchor h.quasi l)).inf (map_anchor h.quasi u)

end LimitState

namespace StateFamily

def clip (l u : ℝ) (x : StateFamily B X) :=
  lowOut (highOut x (anchor B X l)) (anchor B X u)

variable {l u : ℝ} {x : StateFamily B X}

theorem Bounded.caps_clip (hx : x.Bounded) (h : l ≤ u) : Caps l u (clip l u x) := by
  obtain ⟨_, _, hx⟩ := hx
  unfold clip
  filter_upwards [hx] with i hi
  exact ((hi.highOut (StateSpace.caps_anchor _ (le_refl l) le_rfl)).lowOut
    (StateSpace.caps_anchor _ (le_refl u) le_rfl)).mono
      (le_min (le_max_right ..) h) (min_le_right ..)

theorem Represents.clip {a : LimitState B X} (hx : x.Represents a) (l u : ℝ) :
    (clip l u x).Represents (LimitState.clip l u a) :=
  (hx.sup (represents_anchor B X l)).inf (represents_anchor B X u)

end StateFamily

theorem LimitState.Band.exists_rep {l u : ℝ} {a : LimitState B X} (ha : Band l u a) :
    ∃ x : StateFamily B X, x.Represents a ∧ x.Caps l u := by
  have hx := a.represents.clip l u
  rw [ha.clip_self] at hx
  exact ⟨_, hx, a.live_rep.bounded.caps_clip ha.ordered⟩

/-- Also available with bounds everywhere. -/
theorem LimitState.Band.exists_caps {l u : ℝ} {a : LimitState B X} (ha : Band l u a) :
    ∃ x : StateFamily B X, x.Represents a ∧ ∀ i, StateSpace.Caps l u (x i) := by
  classical
  obtain ⟨x, hx, hc⟩ := ha.exists_rep
  refine ⟨fun i => if StateSpace.Caps l u (x i) then (x i) else (B.arena i).anchor (X i) l,
    hx.congr_eventually (hc.mono fun i h => (ite_eq_left h).symm), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact StateSpace.caps_anchor _ le_rfl ha.ordered

namespace LimitState

theorem D_comparator (a b c d : LimitState B X) :
    D (a ⊓ b) (c ⊓ d) + D (a ⊔ b) (c ⊔ d) ≤ D a c + D b d := by
  rw [← D_pack a]
  exact D_grade Tile.diff (pack a b) (pack c d)

theorem D_inf (a b c d : LimitState B X) :
    D (a ⊓ b) (c ⊓ d) ≤ D a c + D b d :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_comparator ..)

theorem D_inf_right (a b c : LimitState B X) : D (a ⊓ c) (b ⊓ c) ≤ D a b := by
  simpa only [D_self, add_zero] using D_inf a c b c

theorem D_sup (a b c d : LimitState B X) :
    D (a ⊔ b) (c ⊔ d) ≤ D a c + D b d :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_comparator ..)

theorem D_sup_right (a b c : LimitState B X) : D (a ⊔ c) (b ⊔ c) ≤ D a b := by
  simpa only [D_self, add_zero] using D_sup a c b c

theorem D_clip (l u : ℝ) (a b : LimitState B X) :
    D (clip l u a) (clip l u b) ≤ D a b :=
  (D_inf_right ..).trans (D_sup_right ..)

end LimitState

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
section

/-!
# Discs of limit states

A disc is represented by a family of holomorphic discs in finite state spaces.
Subharmonic scalar profiles yield a maximum principle and uniqueness of the
extension from the boundary circle.
-/

section
noncomputable section

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

variable {ι : Type*}

section

/-- Closed unit disk. -/
abbrev ClosedUnitDisc : Type := ↥(closedBall (0 : ℂ) 1)

/-- Boundary inclusion. -/
def rim (z : ι → Circle) : ι → ClosedUnitDisc :=
  fun i => ⟨z i, sphere_subset_closedBall (z i).property⟩

@[simp] theorem rim_val (z : ι → Circle) (i : ι) :
    (rim z i : ℂ) = z i := rfl

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

def Disc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop :=
  ∃ p : ∀ i, ℂ → B.arena i (X i),
    (∀ i, WHolo (p i) (closedBall 0 1)) ∧
    (∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z)) ∧
    ∀ z : ι → ClosedUnitDisc, StateFamily.Represents (fun i => p i (z i)) (x z)

/-- A family of limit states has representatives varying
continuously for each index, respecting caps [0,1]. -/
def HasContinuousRep {K : Type*} [TopologicalSpace K] (x : (ι → K) → LimitState B X) : Prop :=
  ∃ p : ∀ i, K → B.arena i (X i),
    (∀ i, Continuous (p i)) ∧
    (∀ i z, StateSpace.Caps 0 1 (p i z)) ∧
    ∀ z : ι → K, StateFamily.Represents (fun i => p i (z i)) (x z)

/-- Scalar test represented by subharmonic functions modulo infinitesimals. -/
def SubharmonicProfile {U : Ultrafilter ι} (v : (ι → ClosedUnitDisc) → RealGerm U) : Prop :=
  ∃ p : ι → ℂ → ℝ,
    (∀ i, Subharmonic (p i) (closedBall 0 1)) ∧
    ∀ z, trim U (fun i => p i (z i)) = v z

end

variable {U : Ultrafilter ι} {v w : (ι → ClosedUnitDisc) → RealGerm U}

theorem SubharmonicProfile.congr (h : SubharmonicProfile v) (he : ∀ z, v z = w z) : SubharmonicProfile w :=
  (funext he : v = w) ▸ h

theorem SubharmonicProfile.const (a : ι → ℝ) : SubharmonicProfile (fun _ => trim U a) :=
  ⟨fun i _ => a i, fun _ => Subharmonic.const _, fun _ => rfl⟩

theorem SubharmonicProfile.add (h : SubharmonicProfile v) (k : SubharmonicProfile w) : SubharmonicProfile (fun z => v z + w z) := by
  obtain ⟨p, hp, hpv⟩ := h
  obtain ⟨q, hq, hqw⟩ := k
  exact ⟨_, fun i => (hp i).add (hq i), fun z => by rw [trim_add, hpv, hqw]⟩

/-- A subharmonic profile attains its maximum on the boundary circle. -/
theorem SubharmonicProfile.maximum (h : SubharmonicProfile v) : ∃ ζ, ∀ z, v z ≤ v (rim ζ) := by
  obtain ⟨p, hp, hpv⟩ := h
  have hi (i) : ∃ ζ : Circle, ∀ z ∈ closedBall 0 1, p i z ≤ p i ζ := by
    obtain ⟨ζ, hζ, hζm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
      ⟨1, by simp⟩ ((hp i).continuousOn.mono sphere_subset_closedBall)
    exact ⟨⟨ζ, hζ⟩, (hp i).le_const_closedBall one_pos (fun _ hz => hζm hz)⟩
  choose ζ hζ using hi
  refine ⟨ζ, fun z => ?_⟩
  rw [← hpv, ← hpv]
  exact trim_mono (.of_forall fun i => hζ i _ (z i).property)

theorem SubharmonicProfile.le_of_rim (h : SubharmonicProfile v) {a : RealGerm U} (hr : ∀ z, v (rim z) ≤ a)
    (z) : v z ≤ a :=
  let ⟨ζ, hζ⟩ := h.maximum
  (hζ z).trans (hr ζ)

/-- A pair of sub/superharmonic profiles. -/
structure HarmonicProfile (v : (ι → ClosedUnitDisc) → RealGerm U) : Prop where
  pos : SubharmonicProfile v
  neg : SubharmonicProfile (fun z => - v z)

theorem HarmonicProfile.le_of_rim (h : HarmonicProfile v) (k : HarmonicProfile w)
    (hr : ∀ z, v (rim z) ≤ w (rim z)) (z) : v z ≤ w z := by
  rw [← sub_nonpos, sub_eq_add_neg]
  exact (h.pos.add k.neg).le_of_rim (fun ζ => by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr (hr ζ)) z

theorem HarmonicProfile.eq_of_rim (h : HarmonicProfile v) (k : HarmonicProfile w)
    (hr : ∀ z, v (rim z) = w (rim z)) (z) : v z = w z :=
  (h.le_of_rim k (fun ζ => (hr ζ).le) z).antisymm
    (k.le_of_rim h (fun ζ => (hr ζ).ge) z)

theorem HarmonicProfile.const_of_rim (h : HarmonicProfile v) {a : RealGerm U}
    (hr : ∀ z, v (rim z) = a) (z) : v z = a :=
  (h.pos.le_of_rim (fun ζ => (hr ζ).le) z).antisymm
    (neg_le_neg_iff.mp (h.neg.le_of_rim (fun ζ => neg_le_neg (hr ζ).ge) z))

theorem HarmonicProfile.congr (h : HarmonicProfile v) (he : ∀ z, v z = w z) : HarmonicProfile w :=
  (funext he : v = w) ▸ h

theorem HarmonicProfile.sub (h : HarmonicProfile v) (k : HarmonicProfile w) :
    HarmonicProfile (fun z => v z - w z) :=
  ⟨(h.pos.add k.neg).congr (fun _ => (sub_eq_add_neg ..).symm),
   (k.pos.add h.neg).congr (fun _ => by rw [neg_sub, sub_eq_add_neg])⟩

theorem subharmonicProfile_eval (s : Scale ι) {p : ι → ℂ → ℝ}
    (hp : ∀ i, Subharmonic (p i) (closedBall 0 1)) :
    SubharmonicProfile (fun z => s.eval fun i => p i (z i)) :=
  ⟨_, fun i => (hp i).nonneg_mul (s.nonneg i), fun _ => rfl⟩

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Strengthened version of Band.exists_rep with everywhere caps. -/
theorem LimitState.Band.exists_everywhere {l u : ℝ} {a : LimitState B X} (h : LimitState.Band l u a) :
    ∃ x : StateFamily B X, x.Represents a ∧ ∀ i, StateSpace.Caps l u (x i) := by
  classical
  obtain ⟨x, hx, hc⟩ := h.exists_rep
  exact ⟨fun i => if StateSpace.Caps l u (x i) then x i else (B.arena i).anchor (X i) l,
    hx.congr_eventually (hc.mono (fun _ hi => (ite_eq_left hi).symm)),
    fun i => by dsimp only; split; assumption; exact StateSpace.caps_anchor _ le_rfl h.ordered⟩

namespace HasContinuousRep

variable {x x' : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem congr (h : HasContinuousRep x) (e : ∀ z, x z = x' z) : HasContinuousRep x' :=
  (funext e : x = x') ▸ h

theorem band (h : HasContinuousRep x) (z) : LimitState.Band 0 1 (x z) :=
  let ⟨_, _, hc, hs⟩ := h
  (hs z).band (.of_forall fun i => hc i (z i))

theorem eq_of_eventually (h : HasContinuousRep x) {z z'} (he : ∀ᶠ i in B.U, z i = z' i) : x z = x z' :=
  let ⟨p, _, _, hs⟩ := h
  ((hs z).congr_eventually (he.mono fun i => congrArg (p i))).unique (hs z') rfl

theorem const {a : LimitState B X} (h : LimitState.Band 0 1 a) : HasContinuousRep (fun _ : ι → K => a) :=
  let ⟨p, hs, hc⟩ := h.exists_everywhere
  ⟨fun i _ => p i, fun _ => continuous_const, fun i _ => hc i, fun _ => hs⟩

theorem comp (h : HasContinuousRep x) {φ : ι → L → K} (hφ : ∀ i, Continuous (φ i)) :
    HasContinuousRep (fun z => x (fun i => φ i (z i))) :=
  let ⟨_, hp, hc, hs⟩ := h
  ⟨_, fun i => (hp i).comp (hφ i), fun i _ => hc i _, fun _ => hs _⟩

theorem pack (h : HasContinuousRep x) (k : HasContinuousRep y) :
    HasContinuousRep (fun z => (x z).pack (y z)) :=
  let ⟨p, hp, hc, hs⟩ := h
  let ⟨q, kq, kc, ks⟩ := k
  ⟨fun i z => Circuit.pack (p i z) (q i z),
   fun i => Circuit.continuous_pack.comp ((hp i).prodMk (kq i)),
   fun i z => (hc i z).pack (kc i z), fun z => (hs z).pack (ks z)⟩

theorem on_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (h : HasContinuousRep x) :
    HasContinuousRep (fun z => x (Growth.rim z)) :=
  h.comp (φ := fun _ (z : Circle) =>
    ⟨z, sphere_subset_closedBall z.property⟩)
    (fun _ => continuous_subtype_val.subtype_mk _)

end HasContinuousRep

variable {x x' : (ι → ClosedUnitDisc) → LimitState B X} {y : (ι → ClosedUnitDisc) → LimitState B Y}

namespace Disc

theorem congr (h : Disc x) (e : ∀ z, x z = x' z) : Disc x' :=
  (funext e : x = x') ▸ h

theorem hasContinuousRep (h : Disc x) : HasContinuousRep x :=
  let ⟨p, hp, hc, hs⟩ := h
  ⟨fun i z => p i z,
   fun i => continuousOn_iff_continuous_domRestrict.mp (hp i).continuousOn,
   fun i z => hc i z z.property, hs⟩

theorem band (h : Disc x) (z) : LimitState.Band 0 1 (x z) := h.hasContinuousRep.band z

theorem const {a : LimitState B X} (h : LimitState.Band 0 1 a) : Disc (fun _ => a) :=
  let ⟨p, hs, hc⟩ := h.exists_everywhere
  ⟨fun i _ => p i, fun _ => WHolo.const .., fun i _ _ => hc i, fun _ => hs⟩

theorem comp (h : Disc x) {φ : ι → ℂ → ℂ}
    (hc : ∀ i, ContinuousOn (φ i) (closedBall 0 1))
    (hd : ∀ i, DifferentiableOn ℂ (φ i) (ball 0 1))
    (hm : ∀ i, Set.MapsTo (φ i) (closedBall 0 1) (closedBall 0 1)) :
    Disc (fun z => x (fun i => ⟨φ i (z i), hm i (z i).property⟩)) :=
  let ⟨_, hp, ha, hs⟩ := h
  ⟨_, fun i => (hp i).comp (hc i) (by
     rw [interior_closedBall _ one_ne_zero]
     exact hd i) (hm i),
   fun i _ hz => ha i _ (hm i hz), fun z => hs (fun i => ⟨φ i (z i), hm i (z i).property⟩)⟩

theorem pack (h : Disc x) (k : Disc y) :
    Disc (fun z => (x z).pack (y z)) :=
  let ⟨_, hp, hc, hs⟩ := h
  let ⟨_, kq, kc, ks⟩ := k
  ⟨_, fun i => (hp i).map₂ (kq i) Circuit.PreservesInterpolation.wMap_pack,
   fun i z hz => (hc i z hz).pack (kc i z hz), fun z => (hs z).pack (ks z)⟩

end Disc

omit [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] in
theorem StateFamily.subharmonicProfile_defect
    {p : ∀ i, ℂ → B.arena i (X i)}
    {q : ∀ i, ℂ → B.arena i (Y i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hq : ∀ i, WHolo (q i) (closedBall 0 1))
    (f : ∀ i, X i → Y i) :
    SubharmonicProfile (fun z => StateFamily.defect f (fun i => p i (z i)) (fun i => q i (z i))) :=
  subharmonicProfile_eval B.toScale (fun i => (hp i).psh₂ (P := StateSpace.defect (f i)) (hq i)
    (StateSpace.continuous_defect (f i)) (StateSpace.defect_wCenter (f i)))

namespace Disc

theorem subharmonicProfile_defect (h : Disc x) (k : Disc y)
    {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f) :
    SubharmonicProfile (fun z => LimitState.defect f (x z) (y z)) :=
  let ⟨_, hp, _, hs⟩ := h
  let ⟨_, kq, _, ks⟩ := k
  (StateFamily.subharmonicProfile_defect hp kq f).congr (fun z => (hs z).defect_eq (ks z) hf)

theorem subharmonicProfile_D (h : Disc x) (k : Disc x') :
    SubharmonicProfile (fun z => LimitState.D (x z) (x' z)) :=
  k.subharmonicProfile_defect h .id

theorem map_of_rim (h : Disc x) (k : Disc y)
    {f : ∀ i, X i → Y i}
    (hr : ∀ ζ, LimitState.Map f (x (rim ζ)) (y (rim ζ))) (z) :
    LimitState.Map f (x z) (y z) :=
  let hf := (hr 1).quasi
  ⟨hf, le_antisymm ((h.subharmonicProfile_defect k hf).le_of_rim
    (fun ζ => (hr ζ).vanishes.le) z) (LimitState.defect_nonneg ..)⟩

theorem le_of_rim (h : Disc x) (k : Disc x')
    (hr : ∀ ζ, x (rim ζ) ≤ x' (rim ζ)) (z) :
    x z ≤ x' z :=
  LimitState.map_id_iff.mp (k.map_of_rim h (fun ζ => LimitState.map_id_iff.mpr (hr ζ)) z)

theorem eq_of_rim (h : Disc x) (k : Disc x')
    (hr : ∀ ζ, x (rim ζ) = x' (rim ζ)) (z) :
    x z = x' z :=
  (h.le_of_rim k (fun ζ => (hr ζ).le) z).antisymm
    (k.le_of_rim h (fun ζ => (hr ζ).ge) z)

/-- Disc length and its negative are subharmonic profiles. This also follows from
length being harmonic on the representing disks. -/
theorem levelShade_length (h : Disc x) : HarmonicProfile (fun z => (x z).length) := by
  constructor
  · refine (h.subharmonicProfile_D (.const (LimitState.band_anchor B X le_rfl zero_le_one))).congr ?_
    intro z
    rw [LimitState.D_of_le (h.band z).lower]
    simp
  · have hs : SubharmonicProfile (fun _ => -(LimitState.anchor B X 1).length) := by
      unfold LimitState.length StateFamily.length Scale.eval
      rw [← trim_neg]
      exact SubharmonicProfile.const _
    refine (((const (LimitState.band_anchor B X zero_le_one le_rfl)).subharmonicProfile_D h).add hs).congr ?_
    intro z
    rw [LimitState.D_of_le (h.band z).upper]
    abel

theorem length_of_rim (h : Disc x) {a : RealGerm B.U}
    (hr : ∀ ζ, (x (rim ζ)).length = a) (z) :
    (x z).length = a :=
  h.levelShade_length.const_of_rim hr z

end Disc

variable {loop : (ι → Circle) → LimitState B X}

omit [∀ i, Alphabet (X i)] in
theorem StateFamily.live_of_rim
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hl : ∀ ζ : ι → Circle, StateFamily.Admissible (fun i => p i (ζ i))) (z : ι → ClosedUnitDisc) :
    StateFamily.Admissible (fun i => p i (z i)) where
  bounded := ⟨_, _, .of_forall fun i => hc i _ (z i).property⟩
  self_id := le_antisymm
    ((StateFamily.subharmonicProfile_defect hp hp (fun _ => id)).le_of_rim (fun ζ => (hl ζ).self_id.le) z)
    (StateFamily.defect_nonneg ..)
  self_neg := le_antisymm
    ((StateFamily.subharmonicProfile_defect hp hp (fun _ a => -a)).le_of_rim (fun ζ => (hl ζ).self_neg.le) z)
    (StateFamily.defect_nonneg ..)

private theorem liftLoop
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    ∃ y, Disc y ∧ (∀ ζ, y (rim ζ) = loop ζ) ∧
      ∀ z : ι → ClosedUnitDisc, StateFamily.Represents (fun i => p i (z i)) (y z) :=
  let hl := StateFamily.live_of_rim hp hc (fun ζ => (hs ζ).live)
  ⟨_, ⟨p, hp, hc, fun z => (hl z).represents⟩,
    (fun ζ => (hs ζ).eq), fun z => (hl z).represents⟩

private theorem extendLoop
    (p : ∀ i, C(Circle, B.arena i (X i)))
    (hc : ∀ i ζ, StateSpace.Caps 0 1 (p i ζ))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    ∃ y, Disc y ∧ (∀ ζ, y (rim ζ) = loop ζ) ∧
      StateFamily.Represents (fun i => wCenter (p i)) (y 0) := by
  have hc' (i) (z : ℂ) (hz : z ∈ closedBall 0 1) : StateSpace.Caps 0 1 (fill (p i) z) := by
    rcases disk_cases hz with h|⟨ζ,rfl⟩
    · rw [fill_eq h]
      exact StateSpace.caps_wCenter _ fun _ => hc i _
    · rw [fill_circle]; exact hc i _
  obtain ⟨y, hd, hr, he⟩ := liftLoop (loop := loop) (fun i => wholo_fill (p i)) hc'
    (fun ζ => by simpa only [fill_circle] using hs ζ)
  refine ⟨y, hd, hr, ?_⟩
  simpa using he 0

/-- Every hasContinuousRep loop extends to a disk, necessarily uniquely. -/
theorem HasContinuousRep.extend (h : HasContinuousRep loop) : ∃ y, Disc y ∧ ∀ ζ, y (rim ζ) = loop ζ :=
  let ⟨p, hp, hc, hs⟩ := h
  let ⟨y, hd, hr, _⟩ := extendLoop (fun i => ⟨p i, hp i⟩) hc hs
  ⟨y, hd, hr⟩

open Classical in
/-- Extend a loop with continuous representatives to a disc.
The default is the constant value at 1. -/
def extendBoundary (loop : (ι → Circle) → LimitState B X) : (ι → ClosedUnitDisc) → LimitState B X :=
  if h : HasContinuousRep loop then h.extend.choose else fun _ => loop 1

theorem HasContinuousRep.disc_extendBoundary (h : HasContinuousRep loop) : Disc (extendBoundary loop) := by
  rw [extendBoundary, dite_eq_left h]; exact h.extend.choose_spec.1

theorem HasContinuousRep.extendBoundary_rim (h : HasContinuousRep loop) (ζ) : extendBoundary loop (rim ζ) = loop ζ := by
  rw [extendBoundary, dite_eq_left h]; exact h.extend.choose_spec.2 _

theorem Disc.eq_extendBoundary (h : Disc x) (he : ∀ ζ, x (rim ζ) = loop ζ) (z) :
    x z = extendBoundary loop z :=
  have hc := h.hasContinuousRep.on_rim.congr he
  h.eq_of_rim hc.disc_extendBoundary (fun ζ => (he ζ).trans (hc.extendBoundary_rim ζ).symm) z

theorem StateFamily.represents_extendBoundary
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ))
    (z) : StateFamily.Represents (fun i => p i (z i)) (extendBoundary loop z) := by
  obtain ⟨_, hd, hr, he⟩ := liftLoop hp hc hs
  rw [← hd.eq_extendBoundary hr]
  exact he z

theorem StateFamily.represents_extendBoundary_zero
    (p : ∀ i, C(Circle, B.arena i (X i)))
    (hc : ∀ i ζ, StateSpace.Caps 0 1 (p i ζ))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    StateFamily.Represents (fun i => wCenter (p i)) (extendBoundary loop 0) := by
  obtain ⟨_, hd, hr, he⟩ := extendLoop p hc hs
  rw [← hd.eq_extendBoundary hr]
  exact he

section

/-- Reinterpolate from rim values. -/
def discExtension (x : (ι → ClosedUnitDisc) → LimitState B X) := extendBoundary (fun ζ => x (rim ζ))

/-- A family lying below the disc extension of its boundary values.
The comparison is required only on the given disc. -/
structure SubDisc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop where
  hasContinuousRep : HasContinuousRep x
  le : ∀ z, x z ≤ discExtension x z

/-- Super-disk (dual of SubDisc). -/
structure SuperDisc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop where
  hasContinuousRep : HasContinuousRep x
  ge : ∀ z, discExtension x z ≤ x z

end

theorem HasContinuousRep.disc_discExtension (h : HasContinuousRep x) : Disc (discExtension x) := h.on_rim.disc_extendBoundary

theorem HasContinuousRep.discExtension_rim (h : HasContinuousRep x) (ζ) : discExtension x (rim ζ) = x (rim ζ) :=
  h.on_rim.extendBoundary_rim _

theorem Disc.discExtension_eq (h : Disc x) (z) : discExtension x z = x z :=
  (h.eq_extendBoundary (fun _ => rfl) z).symm

theorem Disc.subDisc (h : Disc x) : SubDisc x :=
  ⟨h.hasContinuousRep, fun z => (h.discExtension_eq z).ge⟩

theorem Disc.superDisc (h : Disc x) : SuperDisc x :=
  ⟨h.hasContinuousRep, fun z => (h.discExtension_eq z).le⟩

theorem disc_iff : Disc x ↔ SubDisc x ∧ SuperDisc x :=
  ⟨fun h => ⟨h.subDisc, h.superDisc⟩,
   fun ⟨h,k⟩ => h.hasContinuousRep.disc_discExtension.congr (fun z => (k.ge z).antisymm (h.le z))⟩

theorem HasContinuousRep.map_discExtension (h : HasContinuousRep x) (k : HasContinuousRep y)
    {f : ∀ i, X i → Y i}
    (hr : ∀ ζ, LimitState.Map f (x (rim ζ)) (y (rim ζ))) (z) :
    LimitState.Map f (discExtension x z) (discExtension y z) :=
  h.disc_discExtension.map_of_rim k.disc_discExtension
    (fun ζ => by rw [h.discExtension_rim, k.discExtension_rim]; exact hr ζ) z

theorem HasContinuousRep.discExtension_le (h : HasContinuousRep x) (k : HasContinuousRep x')
    (hr : ∀ ζ, x (rim ζ) ≤ x' (rim ζ)) (z) :
    discExtension x z ≤ discExtension x' z :=
  h.disc_discExtension.le_of_rim k.disc_discExtension
    (fun ζ => by rw [h.discExtension_rim, k.discExtension_rim]; exact hr ζ) z

theorem HasContinuousRep.discExtension_pack (h : HasContinuousRep x) (k : HasContinuousRep y) (z) :
    discExtension (fun z => (x z).pack (y z)) z =
      (discExtension x z).pack (discExtension y z) :=
  (h.pack k).disc_discExtension.eq_of_rim (h.disc_discExtension.pack k.disc_discExtension)
    (fun ζ => by rw [(h.pack k).discExtension_rim, h.discExtension_rim, k.discExtension_rim]) z

theorem SubDisc.pack (h : SubDisc x) (k : SubDisc y) :
    SubDisc (fun z => (x z).pack (y z)) := by
  refine ⟨h.hasContinuousRep.pack k.hasContinuousRep, fun z => ?_⟩
  rw [h.hasContinuousRep.discExtension_pack k.hasContinuousRep]
  exact LimitState.pack_mono (h.le z) (k.le z)

theorem SuperDisc.pack (h : SuperDisc x) (k : SuperDisc y) :
    SuperDisc (fun z => (x z).pack (y z)) := by
  refine ⟨h.hasContinuousRep.pack k.hasContinuousRep, fun z => ?_⟩
  rw [h.hasContinuousRep.discExtension_pack k.hasContinuousRep]
  exact LimitState.pack_mono (h.ge z) (k.ge z)

theorem SubDisc.disc (h : SubDisc x) {a : RealGerm B.U} (hl : ∀ z, (x z).length = a) :
    Disc x := by
  have g := h.hasContinuousRep.disc_discExtension
  have e := g.length_of_rim (a := a) fun ζ => by rw [h.hasContinuousRep.discExtension_rim, hl]
  exact g.congr fun z =>
    (LimitState.eq_of_length_le (h.le z) ((e z).trans (hl z).symm).le).symm

theorem SuperDisc.disc (h : SuperDisc x) {a : RealGerm B.U} (hl : ∀ z, (x z).length = a) :
    Disc x := by
  have g := h.hasContinuousRep.disc_discExtension
  have e := g.length_of_rim (a := a) fun ζ => by rw [h.hasContinuousRep.discExtension_rim, hl]
  exact g.congr fun z =>
    LimitState.eq_of_length_le (h.ge z) ((e z).trans (hl z).symm).ge

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end
