import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part009SlabExact
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part027ComparisonPower
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Spec
section

/-!
# Jet estimate interface

Paper 6. Version of lem:jets for use in booster. After pumping (the
jet substitution), test coefficients for which the weighted degree of
the displacement variable (lane `k`) is at most `δ` times block mass.
We assert that some such coefficient is not too small.

Here only ordinary integer coefficients are needed. There is no
restriction on degrees outside the pumped block.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

class JetEstimate : Prop where
  detect {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
      {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)
      (H : ℕ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (δ : ℝ), 0 < δ →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (w : Fin m → ℕ) (U : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (U j)) →
      (∀ j, B ≤ w j) →
      (∀ j k, j < k → B * w j ≤ (w k : ℝ)) →
    ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ) (β : ℓ × Fin m →₀ ℕ) (G : ℝ),
      G = blockMass e w β →
      B ≤ G →
      (∀ j, B * w j ≤ G) →
    ∀ f : MvPolynomial (ℓ × Fin m) ℂ,
      coeff β f ≠ 0 →
      (∀ d, ∃ z : ℤ, coeff d f = z) →
      (∀ d, ‖coeff d f‖ ≤ exp (c * G)) →
    ∃ d, SameGrade e β d ∧ laneMass w d (e D.k) ≤ δ * G ∧
      exp (-C * G) ≤ ‖coeff d (pump e (fun j ↦ D.HighX H (U j)) f)‖

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.RestrictedOperator
section

/-! # A restricted operator for the jet estimate

The operator multiplies coefficients diagonally by a polynomial in one
exponent from each sample, then restricts to a product of hyperplanes.
A finite-difference identity shows the output only depends on low jets.
On the other hand one particular tail coefficient of the output is
an explicit short sum; later a slab detector leaves one dominant term.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets

open MvPolynomial fwdDiff
open scoped Classical

variable {n Λ K : Type} {m : ℕ}

/-- Selected lanes with y and z distinguished. -/
structure Slice (n Λ : Type) where
  lane : n ↪ Λ
  y : n
  z : n
  ne : y ≠ z

namespace Slice

variable (S : Slice n Λ)

section algebra
variable [Field K]

def tail (d : ((Λ × Fin m →₀ ℕ))) : ((Λ × Fin m →₀ ℕ)) :=
  d.filter (fun s => s.1 ≠ S.lane S.z ∧ s.1 ≠ S.lane S.y)

def last (d : ((Λ × Fin m →₀ ℕ))) : ((Fin m → ℤ)) :=
  fun i => d (S.lane S.z, i)

lemma eq_of_tail_last [Fintype n] {d e : ((Λ × Fin m →₀ ℕ))}
    (hsum : ∀ i, ∑ j : n, d (S.lane j, i) = ∑ j : n, e (S.lane j, i))
    (ht : S.tail d = S.tail e) (hz : S.last d = S.last e) :
    d = e := by
  ext ⟨l, i⟩
  have eq (a : Λ) (ha : a ≠ S.lane S.y) : d (a,i) = e (a,i) := by
    by_cases h : a = S.lane S.z
    · subst a
      simpa [last] using congrFun hz i
    · simpa [tail, Finsupp.filter_apply, h, ha] using DFunLike.congr_fun ht (a, i)
  by_cases h : l = S.lane S.y
  · subst l
    specialize hsum i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.y),
      ← Finset.sum_erase_add Finset.univ (fun j => e (S.lane j,i)) (Finset.mem_univ S.y)]
      at hsum
    rw [Finset.sum_congr rfl (fun j hj => eq (S.lane j)
      (S.lane.injective.ne (Finset.mem_erase.mp hj).1))] at hsum
    exact add_left_cancel hsum
  · exact eq _ h

/-! ## Diagonal operator -/

def diagFun (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) : (MvPolynomial (Λ × Fin m) K) :=
  ∑ d ∈ p.support, monomial d (coeff d p * (q (S.last d) : K))

lemma coeff_diagFun (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) (d : ((Λ × Fin m →₀ ℕ))) :
    coeff d (S.diagFun q p) = coeff d p * (q (S.last d) : K) := by
  simp [diagFun, coeff_sum, coeff_monomial]
  exact Or.inl

def diag (q : ((Fin m → ℤ)) → ℤ) : (MvPolynomial (Λ × Fin m) K) →ₗ[K] (MvPolynomial (Λ × Fin m) K) where
  toFun := S.diagFun q
  map_add' := by intros; ext; simp [coeff_diagFun, coeff_add_apply, add_mul]
  map_smul' := by intros; ext; simp [coeff_diagFun, mul_assoc]

lemma coeff_diag (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) (d : ((Λ × Fin m →₀ ℕ))) :
    coeff d (S.diag q p) = coeff d p * (q (S.last d) : K) :=
  coeff_diagFun ..

lemma support_diag (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) :
    (S.diag q p).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd
  change coeff d (S.diag q p) ≠ 0 at hd
  rw [coeff_diag] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

lemma diag_X_mul (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) (j : n) (i : Fin m) :
    S.diag q (X (S.lane j, i) * p) =
      X (S.lane j, i) * S.diag q p +
        (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0) := by
  ext d
  change coeff d (S.diag q (X (S.lane j, i) * p)) =
    coeff d (X (S.lane j, i) * S.diag q p +
      (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0))
  by_cases h : (S.lane j, i) ∈ d.support
  · obtain ⟨d, rfl⟩ : ∃ e : ((Λ × Fin m →₀ ℕ)), d = Finsupp.single (S.lane j, i) 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))
    have hx (f : (MvPolynomial (Λ × Fin m) K)) :
        coeff (Finsupp.single (S.lane j, i) 1 + d) (X (S.lane j, i) * f) = coeff d f :=
      coeff_X_mul d _ f
    rw [coeff_diag, hx, coeff_add_apply, hx, coeff_diag]
    by_cases hj : j = S.z
    · rw [ite_eq_left hj, hx, coeff_diag]
      have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d + Pi.single i 1 := by
        ext k
        by_cases hk : i = k
        · simp [last, hj, hk, add_comm]
        · simp [last, Ne.symm hk]
      rw [e, fwdDiff, Int.cast_sub]
      ring
    · have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d := by
        ext k
        simp [last, hj]
      rw [ite_eq_right hj, coeff_zero_apply, add_zero, e]
  · split <;> simp only [coeff_diag, coeff_X_mul_apply, h, ite_false, zero_mul,
      coeff_add_apply, add_zero]

variable [Fintype n]

/-- The linear form defining the hyperplane at sample i. -/
def form (i : Fin m) (a : n → K) : (MvPolynomial (Λ × Fin m) K) :=
  ∑ j, a j • X (S.lane j, i)

lemma diag_form_mul (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) (i : Fin m) (a : n → K) :
    S.diag q (S.form i a * p) =
      S.form i a * S.diag q p +
      a S.z • X (S.lane S.z, i) * S.diag (Δ_[Pi.single i 1] q) p := by
  simp [form, Finset.sum_mul, diag_X_mul, smul_add, smul_ite,
    Finset.sum_add_distrib]

/-! ## Restricting to tilted hyperplanes -/

def slope (a : n → K) : K := -(a S.y / a S.z)

def liftZ (i : Fin m) (a : n → K) : (MvPolynomial (Λ × Fin m) K) :=
  ∑ j ∈ Finset.univ.erase S.z,
    (-(a j / a S.z)) • if j = S.y then 1 else X (S.lane j, i)

lemma liftZ_constantCoeff (i : Fin m) (a : n → K) :
    constantCoeff (S.liftZ i a) = S.slope a := by
  simp [liftZ, smul_eq_C_mul, slope, apply_ite constantCoeff, Ne.symm S.ne]

def subst (a : Fin m → n → K) (x : Λ × Fin m) : (MvPolynomial (Λ × Fin m) K) :=
  if x.1 = S.lane S.z then S.liftZ x.2 (a x.2)
  else if x.1 = S.lane S.y then 1 else X x

def restrict (a : Fin m → n → K) : (MvPolynomial (Λ × Fin m) K) →ₐ[K] (MvPolynomial (Λ × Fin m) K) :=
  bind₁ (S.subst a)

lemma restrict_form (a : Fin m → n → K) (i : Fin m) (ha : a i S.z ≠ 0) :
    S.restrict a (S.form i (a i)) = 0 := by
  unfold restrict form
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.z)]
  simp only [map_add, map_sum, map_smul, bind₁_X_right, subst, S.lane.injective.eq_iff,
    ite_true, liftZ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, smul_smul, mul_neg, mul_div_cancel₀ _ ha, neg_smul, add_neg_cancel]

/-- Composite: diagonal, then restrict. -/
def op (a : Fin m → n → K) (q : ((Fin m → ℤ)) → ℤ) : (MvPolynomial (Λ × Fin m) K) →ₗ[K] (MvPolynomial (Λ × Fin m) K) :=
  (S.restrict a).toLinearMap.comp (S.diag q)

lemma op_kills (a : Fin m → n → K) (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K))
    (i : Fin m) (ha : a i S.z ≠ 0)
    (d : ℕ) (hd : Δ_[Pi.single i 1]^[d] q = 0)
    (hp : S.form i (a i) ^ d ∣ p) :
    S.op a q p = 0 := by
  change S.restrict a (S.diag q p) = 0
  induction d generalizing q p with
  | zero =>
    change q = 0 at hd
    have eq : S.diag q p = 0 := by ext; simp [hd, coeff_diag]
    rw [eq, map_zero]
  | succ d ih =>
    obtain ⟨f, rfl⟩ := hp
    rw [pow_succ', mul_assoc, diag_form_mul, map_add, map_mul, restrict_form _ _ _ ha,
      zero_mul, zero_add, map_mul, ih _ _ hd (dvd_mul_right _ _), mul_zero]

variable [Fintype Λ]

lemma restrict_monomial (a : Fin m → n → K) (d : ((Λ × Fin m →₀ ℕ))) (c : K) :
    S.restrict a (monomial d c) =
      monomial (S.tail d) c * ∏ i, S.liftZ i (a i) ^ d (S.lane S.z, i) := by
  rw [restrict, bind₁_monomial, ← Finsupp.prod, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp), mul_assoc,
    Fintype.prod_prod_type_right, Fintype.prod_prod_type_right,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
  apply congrArg₂ (· * ·)
  · symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
    have hz : S.tail d (S.lane S.z, i) = 0 := by simp [tail]
    rw [hz, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun l hl => ?_
    by_cases h : l = S.lane S.y <;>
      simp only [tail, Finsupp.filter_apply, Ne, (Finset.mem_erase.mp hl).1, subst] <;>
      simp [h]
  · simp [subst]

lemma coeff_op_minimal (a : Fin m → n → K) (q : ((Fin m → ℤ)) → ℤ) (p : (MvPolynomial (Λ × Fin m) K)) (t : ((Λ × Fin m →₀ ℕ)))
    (hmin : ∀ d ∈ p.support, S.tail d ≤ t → S.tail d = t) :
    coeff t (S.op a q p) =
      ∑ d ∈ p.support.filter (fun d => S.tail d = t),
        (coeff d p * (q (S.last d) : K)) * ∏ i, S.slope (a i) ^ d (S.lane S.z, i) := by
  change coeff t (S.restrict a (S.diagFun q p)) = _
  rw [diagFun, map_sum, coeff_sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [restrict_monomial]
  have coeffMul (s : ((Λ × Fin m →₀ ℕ))) (r : K) (f : (MvPolynomial (Λ × Fin m) K)) :
      coeff t (monomial s r * f) = if s ≤ t then r * coeff (t - s) f else 0 :=
    coeff_monomial_mul' t s r f
  rw [coeffMul]
  by_cases h : S.tail d ≤ t
  · have hc (f : (MvPolynomial (Λ × Fin m) K)) : constantCoeff f = coeff 0 f := constantCoeff_eq f
    rw [ite_eq_left h, ite_eq_left (hmin d hd h), hmin d hd h, tsub_self, ← hc, map_prod]
    simp_rw [map_pow, liftZ_constantCoeff]
  · rw [ite_eq_right h, ite_eq_right (ne_of_not_ge h).symm]

end algebra

/-! ## Large restricted coefficient -/

open Real (exp)

lemma last_sub_inBox {D : Fin m → ℝ} (hD : ∀ i, 0 < D i) {d e : (Λ × Fin m →₀ ℕ)}
    (hd : Slab.level D (S.last d) ≤ 1) (he : Slab.level D (S.last e) ≤ 1) :
    Slab.InBox D 1 (S.last d - S.last e) := by
  have pos (b : (Λ × Fin m →₀ ℕ)) (i) : (0 : ℝ) ≤ S.last b i := by simp [last]
  have le (b : (Λ × Fin m →₀ ℕ)) (h : Slab.level D (S.last b) ≤ 1) (i) :
      (S.last b i : ℝ) ≤ 1 * D i := by
    rw [← div_le_iff₀ (hD i)]
    exact (Finset.single_le_sum (f := fun j => (S.last b j : ℝ) / D j)
      (fun j _ => div_nonneg (pos b j) (hD j).le) (Finset.mem_univ i)).trans h
  intro i
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith only [le d hd i, le e he i, pos d i, pos e i]

variable [NormedField K]

lemma norm_intCast_le (z : ℤ) : ‖(z : K)‖ ≤ ‖z‖ := by
  simpa using norm_zsmul_le z (1 : K)

/-- Very simple Liouville input used for integer coefficients. -/
def IntegerBound (K : Type) [NormedField K] :=
  ∀ z : ℤ, z ≠ 0 → 1 ≤ ‖(z : K)‖ * ‖z‖

lemma IntegerBound.exp_le_norm (h : IntegerBound K) {z : ℤ} (hz : z ≠ 0)
    {A : ℝ} (hb : ‖z‖ ≤ exp A) : exp (-A) ≤ ‖(z : K)‖ := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact (h z hz).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private lemma sum_large {ι : Type} (s : Finset ι) (f : ι → K) {x : ι} (hx : x ∈ s)
    {A L : ℝ} (hA : 1 ≤ A) (hcard : (s.card : ℝ) ≤ exp A)
    (hmain : exp (-2*A + L) ≤ ‖f x‖)
    (hoff : ∀ y ∈ s, y ≠ x → ‖f y‖ ≤ exp (-4*A + L)) :
    exp (-3*A + L) ≤ ‖∑ y ∈ s, f y‖ := by
  have hrest : ‖∑ y ∈ s.erase x, f y‖ ≤ exp (-3*A + L) := by
    refine (norm_sum_le_of_le _ (fun y hy =>
      hoff y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, show -3*A + L = A + (-4*A + L) by ring,
      Real.exp_add A]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
      (Finset.erase_subset ..))).trans hcard) (by positivity)
  have hbig : 2 * exp (-3*A + L) ≤ ‖f x‖ := by
    refine le_trans ?_ hmain
    rw [show -2*A + L = A + (-3*A + L) by ring, Real.exp_add A]
    gcongr
    linarith only [hA, Real.add_one_le_exp A]
  have h := norm_sub_le (∑ y ∈ s, f y) (∑ y ∈ s.erase x, f y)
  have e := Finset.sum_erase_add s f hx
  rw [← e, add_sub_cancel_left] at h
  rw [e] at h
  linarith only [hrest, hbig, h]

lemma op_large [Fintype n] [Fintype Λ]
    (hint : IntegerBound K) {D : Fin m → ℝ} (hD : ∀ i, 0 < D i)
    {A L c δ : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L) (hsep : 6*A ≤ L*c)
    {r : (Fin m → ℤ) → ℤ} (hr : Slab.Detects D c δ A r)
    (a : Fin m → n → K) (hslope : ∀ i, ‖S.slope (a i)‖ = exp (-L / D i))
    (p : (MvPolynomial (Λ × Fin m) K)) (hne : p ≠ 0)
    (hsum : ∀ d ∈ p.support, ∀ e ∈ p.support,
      ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i))
    (hlevel : ∀ d ∈ p.support, Slab.level D (S.last d) ≤ 1)
    (hcard : (p.support.card : ℝ) ≤ exp A)
    (hb : ∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp A) :
    ∃ q : (Fin m → ℤ) → ℤ, (∀ i, Slab.Degree q (Pi.single i 1) (δ * D i)) ∧
      (∀ d : (Λ × Fin m →₀ ℕ), Slab.level D (S.last d) ≤ 1 → ‖q (S.last d)‖ ≤ exp A) ∧
      ∃ t : (Λ × Fin m →₀ ℕ), exp (-3*A-L) ≤ ‖coeff t (S.op a q p)‖ := by
  -- A componentwise minimal tail. At this tail only exponents with
  -- exactly the same tail can contribute.
  obtain ⟨b, hbmem, hbt⟩ := p.support.exists_minimalFor S.tail
    (support_nonempty.mpr hne)
  let t := S.tail b
  let s := p.support.filter (fun d => S.tail d = t)
  let w (d : (Λ × Fin m →₀ ℕ)) := Slab.level D (S.last d)
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image s w
    ⟨b, Finset.mem_filter.mpr ⟨hbmem, rfl⟩⟩
  obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
  -- Center the detector at x; it kills terms of similar level.
  let q (z : (Fin m → ℤ)) := r (z - S.last x)
  have hqb (d : (Λ × Fin m →₀ ℕ)) (hd : w d ≤ 1) : ‖q (S.last d)‖ ≤ exp A :=
    hr.2.2.1 _ (S.last_sub_inBox hD hd (hlevel x hxp))
  refine ⟨q, fun i => (hr.2.1 i).shift (-S.last x), hqb, t, ?_⟩
  have wt (d : (Λ × Fin m →₀ ℕ)) :
      ‖∏ i, S.slope (a i) ^ d (S.lane S.z, i)‖ = exp (-L * w d) := by
    simp only [norm_prod, norm_pow, hslope, ← Real.exp_nat_mul, ← Real.exp_sum]
    unfold w last Slab.level
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [S.coeff_op_minimal a q p t (fun _ hd h => h.antisymm (hbt hd h))]
  refine (le_trans ?_ (sum_large s _ hx hA ((Nat.cast_le.mpr
    (Finset.card_filter_le ..)).trans hcard) (L := -L * w x) ?_ ?_))
  · have h : w x ≤ 1 := hlevel x hxp
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hL]
  · -- Nonzero integer coefficients, giving the lower bound.
    obtain ⟨z, hz, hzb⟩ := hb x
    rw [norm_mul, wt, norm_mul, hz, Real.exp_add (-2*A), show -2*A = -A + -A by ring,
      Real.exp_add (-A)]
    have hz0 : z ≠ 0 := by
      intro e
      rw [e, Int.cast_zero] at hz
      exact mem_support_iff.mp hxp hz
    have hq0 : q (S.last x) ≠ 0 := by simpa [q] using hr.1
    gcongr
    · exact hint.exp_le_norm hz0 hzb
    · exact hint.exp_le_norm hq0 (hqb x (hlevel x hxp))
  · intro y hy hyx
    obtain ⟨hyp, hyt⟩ := Finset.mem_filter.mp hy
    have hylevel := hlevel y hyp
    by_cases hclose : w y - w x ≤ c
    · have hk : q (S.last y) = 0 := by
        apply hr.2.2.2
        · refine Slab.mem_slab.mpr ⟨S.last_sub_inBox hD hylevel (hlevel x hxp), ?_⟩
          rw [show Slab.level D (S.last y - S.last x) = w y - w x by
            simp [Slab.level, w, sub_div, Finset.sum_sub_distrib]]
          rwa [abs_of_nonneg (sub_nonneg.mpr (hxmin y hy)), one_mul]
        · exact fun h => hyx (S.eq_of_tail_last (hsum y hyp x hxp)
            (hyt.trans hxt.symm) (sub_eq_zero.mp h))
      rw [hk, Int.cast_zero, mul_zero, zero_mul, norm_zero]
      positivity
    · -- Terms beyond the thin slab are tiny because of the tilt.
      obtain ⟨z, hz, hzb⟩ := hb y
      rw [norm_mul, wt, norm_mul, hz]
      calc
        _ ≤ exp A * exp A * exp (-L * w y) := by
          gcongr
          · exact (norm_intCast_le z).trans hzb
          · exact (norm_intCast_le _).trans (hqb y hylevel)
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith only [hsep, mul_le_mul_of_nonneg_left (lt_of_not_ge hclose).le hL]

open Real (log)

/-- Quantifiers for convenience. `w` are sample scales, `G` is the total
degree budget after weighting by those scales. `u` and `v` are the lower
and upper tilt rates. The output exponent does not deteriorate as the
number of samples grows or `δ` shrinks. This uniformity is important for
boosting. -/
theorem large_restriction (hint : IntegerBound K) (m : ℕ)
    {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ B ≥ (1 : ℝ),
      ∀ (w : Fin m → ℝ) (G : ℝ), (∀ i, B ≤ w i) →
      (∀ i j, i < j → B * w i ≤ w j) → (∀ i, B * w i ≤ G) → B ≤ G →
      ∀ {n Λ : Type} [Fintype n] [Fintype Λ] (S : Slice n Λ) (a : Fin m → n → K),
      (∀ i, exp (-v * w i) ≤ ‖S.slope (a i)‖ ∧ ‖S.slope (a i)‖ ≤ exp (-u * w i)) →
      ∀ p : MvPolynomial (Λ × Fin m) K, p ≠ 0 →
      (∀ d ∈ p.support, ∀ e ∈ p.support,
        ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i)) →
      (∀ d ∈ p.support, ∑ i, w i * d (S.lane S.z, i) ≤ G) →
      (p.support.card : ℝ) ≤ exp (b*G) →
      (∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (b*G)) →
      ∃ q : (Fin m → ℤ) → ℤ,
        (∀ i, Slab.Degree q (Pi.single i 1) (δ*G / w i)) ∧
        (∀ d : Λ × Fin m →₀ ℕ, ∑ i, w i * d (S.lane S.z, i) ≤ G →
          ‖q (S.last d)‖ ≤ exp (b*G)) ∧
        ∃ t, exp (-(3+v)*G) ≤ ‖coeff t (S.op a q p)‖ := by
  let ρ := min 1 (δ*u/v)
  have hρ : 0 < ρ := by positivity
  have hρ' : ρ*v ≤ δ*u := (le_div_iff₀ hv).mp (min_le_right ..)
  obtain ⟨c, hc, C, hC, R, hR, hdet⟩ := Slab.detector m hρ (min_le_left ..)
  let b := min 1 (v*c/6)
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_left ..
  have hb' : 6*b ≤ v*c := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  let B := max (max R (R*v/u)) (max (1/b) (C*v/(b*u)))
  have BR : R ≤ B := le_max_of_le_left (le_max_left ..)
  have BR' : R*v ≤ B*u :=
    (div_le_iff₀ hu).mp (le_max_of_le_left (le_max_right ..))
  have Bb : 1/b ≤ B := le_max_of_le_right (le_max_left ..)
  have BC : C*v ≤ B * (b*u) :=
    (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (le_max_right ..))
  have B1 := hR.trans BR
  refine ⟨b, hb, hb1, B, B1, ?_⟩
  intro w G hw hr hgw hg n Λ _ _ S a hs p hp hsum hd hcard hcoeff
  have wp (i) : 0 < w i := zero_lt_one.trans_le (B1.trans (hw i))
  have gp : 0 < G := zero_lt_one.trans_le (B1.trans hg)
  have hA : 1 ≤ b*G := (div_le_iff₀' hb).mp (Bb.trans hg)
  let s (i : Fin m) := -log ‖S.slope (a i)‖
  have es (i) : ‖S.slope (a i)‖ = exp (- s i) := by
    rw [show - s i = log ‖S.slope (a i)‖ from neg_neg _,
      Real.exp_log ((Real.exp_pos _).trans_le (hs i).1)]
  have slo (i) : u*w i ≤ s i := by
    have := (hs i).2
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have shi (i) : s i ≤ v*w i := by
    have := (hs i).1
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have sp (i) : 0 < s i := (mul_pos hu (wp i)).trans_le (slo i)
  let L := v*G
  have hL : 0 < L := by positivity
  let D (i : Fin m) := L / s i
  have hD (i) : R ≤ D i := by
    rw [show D i = L/s i from rfl, le_div_iff₀ (sp i)]
    calc
      _ ≤ B * (v*w i) := by
        have := sp i
        gcongr
        exact shi i
      _ = v * (B*w i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgw i) hv.le
  have dp (i) : 0 < D i := div_pos hL (sp i)
  have hDr (i j) (hij : i < j) : R * D j ≤ D i := by
    unfold D
    rw [← mul_div_assoc, div_le_div_iff₀ (sp j) (sp i),
      mul_comm R L, mul_assoc, mul_le_mul_iff_right₀ hL]
    calc
      _ ≤ R * (v*w i) := mul_le_mul_of_nonneg_left (shi i) (by positivity)
      _ ≤ u * (B*w i) := by
        linarith only [mul_le_mul_of_nonneg_right BR' (wp i).le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hr i j hij) hu.le).trans (slo j)
  have hDT (i) : D i ≤ (b*G)/C := by
    rw [show D i = v*G / s i from rfl, div_le_div_iff₀ (sp i) hC]
    have : u*B ≤ s i := (mul_le_mul_of_nonneg_left (hw i) hu.le).trans (slo i)
    linarith only [mul_le_mul_of_nonneg_right BC gp.le,
      mul_le_mul_of_nonneg_left this (mul_pos hb gp).le]
  obtain ⟨r, hr⟩ := hdet D _ (by positivity) hD hDr hDT
  rw [mul_div_cancel₀ _ hC.ne'] at hr
  have hlev (d : Λ × Fin m →₀ ℕ)
      (h : ∑ i, w i * d (S.lane S.z, i) ≤ G) :
      Slab.level D (S.last d) ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hL, mul_one, Slab.level, Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hv.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [last, Int.cast_natCast, D]
    rw [div_div_eq_mul_div, mul_div_cancel₀ _ hL.ne', ← mul_assoc,
      mul_comm _ (s i)]
    exact mul_le_mul_of_nonneg_right (shi i) (by positivity)
  have sep : 6 * (b*G) ≤ L*c := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hb' gp.le]
  have slope (i) : ‖S.slope (a i)‖ = exp (-L / D i) := by
    unfold D
    rw [neg_div, div_div_cancel₀ hL.ne', ← es]
  obtain ⟨q, hqd, hqb, t, ht⟩ := S.op_large hint dp hA hL.le sep hr a slope p hp hsum
    (fun d hd' => hlev d (hd d hd')) hcard hcoeff
  refine ⟨q, fun i => (hqd i).mono ?_, fun d h => hqb d (hlev d h), t,
    le_trans (Real.exp_le_exp.mpr ?_) ht⟩
  · unfold D L
    rw [← mul_div_assoc, div_le_div_iff₀ (sp i) (wp i)]
    linarith only [mul_le_mul_of_nonneg_right hρ' (mul_pos gp (wp i)).le,
      mul_le_mul_of_nonneg_left (slo i) (mul_pos hδ gp).le]
  · unfold L
    linarith only [mul_le_mul_of_nonneg_right hb1 gp.le]

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Local
section

/-!
# Local jet estimate

Here all absolute values are taken at the **tilted place**, which could
be archimedean or finite. The input polynomial has integer coefficients.
Pumping makes lane `k` a hyperplane degree: its variables (one per
sample) represent linear forms cutting out a product of hyperplanes.
We detect a substantial jet coefficient of low *weighted* degree in
this lane.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets
open MvPolynomial
open Real (exp)
open scoped Classical MvPolynomialNorm

variable {K n ℓ : Type} [NormedField K] [Fintype n] {m : ℕ}

private lemma component (e : n ↪ ℓ) (β : ((ℓ × Fin m →₀ ℕ))) (f : (MvPolynomial (ℓ × Fin m) K)) (hf : coeff β f ≠ 0)
    (M : Fin m → Matrix n n K) :
    ∃ p : (MvPolynomial (ℓ × Fin m) K), p ≠ 0 ∧ (∀ d ∈ p.support, SameGrade e d β) ∧
      (∀ d, coeff d p = 0 ∨ coeff d p = coeff d f) ∧
      ∀ d, SameGrade e d β → coeff d (pump e M p) = coeff d (pump e M f) := by
  let p : (MvPolynomial (ℓ × Fin m) K) := ∑ d ∈ f.support.filter (fun d ↦ SameGrade e d β), monomial d (coeff d f)
  have hp (d) : coeff d p = if SameGrade e d β then coeff d f else 0 := by
    by_cases h : coeff d f = 0 <;> simp [p, coeff_sum, coeff_monomial, h]
  refine ⟨p, fun h ↦ hf ?_, fun d hd ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · simpa [SameGrade.refl, h] using (hp β).symm
  · by_contra h
    exact mem_support_iff.mp hd ((hp d).trans (ite_eq_right h))
  · rw [hp]; split <;> simp
  · rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
    by_contra h
    obtain ⟨d', hd', hgr⟩ := mem_support_pump (mem_support_iff.mpr h)
    apply mem_support_iff.mp hd'
    exact (coeff_sub_apply d' p f).trans (sub_eq_zero.mpr ((hp d').trans (ite_eq_left (hgr.trans hd))))

namespace Slice

variable (S : Slice n ℓ)

private lemma exponent_le {M : Fin m → Matrix n n K} {k : n}
    {q : ((Fin m → ℤ)) → ℤ} {d : ((ℓ × Fin m →₀ ℕ))} {c : K}
    (hn : S.op (fun i ↦ M i k) q (pump S.lane M (monomial d c)) ≠ 0)
    (i : Fin m) (hz : M i k S.z ≠ 0) {x : ℝ}
    (hdeg : Slab.Degree q (Pi.single i 1) x) :
    (d (S.lane k, i) : ℝ) ≤ x := by
  by_contra! hd
  apply hn
  apply S.op_kills (i := i) (ha := hz) (hd := hdeg _ hd)
  obtain ⟨b, hb⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (le_refl (d (S.lane k, i))))
  conv_rhs => rw [hb, add_comm, monomial_add_single]
  rw [map_mul, map_pow, pump_X, form]
  simp_rw [smul_eq_C_mul]
  exact dvd_mul_left ..

private lemma liftZ_le (a : n → K)
    (hm : ∀ j, ‖a j‖ ≤ ‖a S.z‖) (i : Fin m) :
    ‖S.liftZ i a‖ ≤ exp ((Fintype.card n : ℝ)) := by
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase S.z, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul, norm_neg, norm_div]
      split <;> simpa using div_le_one_of_le₀ (hm j) (norm_nonneg _)
    _ ≤ ((Fintype.card n : ℝ)) := by simp
    _ ≤ _ := by linarith only [Real.add_one_le_exp ((Fintype.card n : ℝ))]

variable [Fintype ℓ]

private lemma restrict_monomial_le (a : Fin m → n → K)
    (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖) (d : ((ℓ × Fin m →₀ ℕ))) (c : K) :
    ‖S.restrict a (monomial d c)‖ ≤ ‖c‖ * exp (((Fintype.card n : ℝ)) * selectedDegree S.lane d) := by
  rw [restrict_monomial]
  refine (norm_mul_le ..).trans ?_
  rw [norm_monomial]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le ..).trans ?_) (norm_nonneg _)
  rw [selectedDegree, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [mul_comm, Real.exp_nat_mul]
  refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (S.liftZ_le _ (hm i) i) _).trans (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_))
  exact Finset.single_le_sum (f := fun j ↦ d (S.lane j, i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S.z)

private lemma op_pump_monomial_le {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    {A G : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (a : Fin m → n → K) (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖)
    (d : ((ℓ × Fin m →₀ ℕ))) (hG : blockMass S.lane w d = G)
    (hd : ((Fintype.card n : ℝ)) * selectedDegree S.lane d ≤ G) (c : K)
    (q : ((Fin m → ℤ)) → ℤ)
    (hq : ∀ b, SameGrade S.lane b d → ‖q (S.last b)‖ ≤ exp G) :
    ‖S.op a q (pump S.lane M (monomial d c))‖ ≤ ‖c‖ * exp ((A + 4) * G) := by
  rw [show monomial d c = c • monomial d (1 : K) by rw [smul_eq_C_mul, C_mul_monomial, mul_one],
      map_smul, map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let p := pump S.lane M (monomial d (1 : K))
  change ‖S.restrict a (S.diagFun q p)‖ ≤ _
  have grade b (hb : b ∈ p.support) : SameGrade S.lane b d :=
    (sameGrade_of_pump_monomial (mem_support_iff.mp hb)).symm
  have hcard := (card_le_exp_of_sameGrade _ grade).trans (Real.exp_le_exp.mpr hd)
  rw [show (A + 4) * G = G + ((G + A*G) + G + G) by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [diagFun, map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun b hb ↦ ?_
  refine (S.restrict_monomial_le a hm _ _).trans ?_
  have g := grade b hb
  rw [norm_mul, g.selectedDegree_eq, Real.exp_add _ G, Real.exp_add (G + A*G) G]
  gcongr
  · refine (abv_coeff_pump_monomial S.lane (NormedField.toAbsoluteValue K)
      (M := M) (R₀ := 0) w (fun _ ↦ 0) (fun _ ↦ A) ?_ d b).trans ?_
    · simp only [sub_zero, zero_add]
      exact hM
    rw [charge_const, charge_const, g.blockMass_eq, hG, zero_mul, sub_zero, zero_add]
    gcongr
  · exact (norm_intCast_le _).trans (hq b g)

private lemma extract {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    (hw : ∀ i, 0 < (w i : ℝ))
    {A G L δ : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (k : n) (hm : ∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖)
    (hz : ∀ i, M i k S.z ≠ 0)
    (β : ((ℓ × Fin m →₀ ℕ))) (hG : blockMass S.lane w β = G)
    (hd : ((Fintype.card n : ℝ)) * selectedDegree S.lane β ≤ G)
    (p : (MvPolynomial (ℓ × Fin m) K)) (hgr : ∀ d ∈ p.support, SameGrade S.lane d β)
    (q : ((Fin m → ℤ)) → ℤ) (hδ : 0 ≤ δ * G)
    (hdeg : ∀ i, Slab.Degree q (Pi.single i 1) (δ/(m+1)*G / w i))
    (hq : ∀ d, SameGrade S.lane d β → ‖q (S.last d)‖ ≤ exp G)
    (hl : exp (-L * G) ≤ ‖S.op (fun i ↦ M i k) q (pump S.lane M p)‖) :
    ∃ d, SameGrade S.lane d β ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(L+A+5)*G) ≤ ‖coeff d p‖ := by
  let a i := M i k
  let T d := S.op a q (pump S.lane M (monomial d (coeff d p)))
  have hs : exp (-L * G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    rw [p.as_sum, map_sum, map_sum] at hl
    exact hl.trans (norm_sum_le ..)
  have hs' : ∑ _d ∈ p.support, exp (-(L+1)*G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    refine le_trans ?_ hs
    rw [Finset.sum_const, nsmul_eq_mul, show -L*G = G + (-(L+1)*G) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr hd)) (by positivity)
  obtain ⟨d, hd', hdT⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero ((Real.exp_pos _).trans_le hs).ne') hs'
  have g := hgr d hd'
  refine ⟨d, g, ?_, ?_⟩
  · have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le hdT)
    calc
      _ ≤ ∑ _i : Fin m, δ/(m+1)*G :=
        Finset.sum_le_sum fun i _ ↦
          (le_div_iff₀' (hw i)).mp (S.exponent_le hn i (hz i) (hdeg i))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hδ]
  · rw [← mul_le_mul_iff_left₀ (Real.exp_pos ((A + 4) * G)), ← Real.exp_add,
      show -(L+A+5)*G + (A+4)*G = -(L+1)*G by ring]
    exact hdT.trans (S.op_pump_monomial_le hM a hm _ ((g.blockMass_eq w).trans hG)
      (by rwa [g.selectedDegree_eq]) _ q (fun _ h ↦ hq _ (h.trans g)))

/-- Coherent jet detection at a tilted place. `M` is a right inverse
to the high-view matrix family `H`. Its `k`-th rows are normals to the
hyperplanes spanned (in this chart) by the sample vectors outside slot `k`.
-/
theorem detect (hint : IntegerBound K) (n : Type) [Fintype n] [DecidableEq n]
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (A : ℝ)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (w : Fin m → ℕ),
      (∀ j, B ≤ w j) →
      (∀ j k, j < k → B * w j ≤ (w k : ℝ)) →
    ∀ {ℓ : Type} [Fintype ℓ] (S : Slice n ℓ) (k : n) (H M : Fin m → Matrix n n K),
      (∀ i, H i * M i = 1) →
      (∀ i j k, ‖M i j k‖ ≤ exp (A * w i)) →
      (∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖) →
      (∀ i, exp (-v * w i) ≤ ‖M i k S.y‖ / ‖M i k S.z‖ ∧
        ‖M i k S.y‖ / ‖M i k S.z‖ ≤ exp (-u * w i)) →
    ∀ (β : ℓ × Fin m →₀ ℕ) (G : ℝ),
      G = blockMass S.lane w β →
      B ≤ G →
      (∀ i, B * w i ≤ G) →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      coeff β f ≠ 0 →
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c * G)) →
    ∃ d, SameGrade S.lane β d ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(3+v+A+5) * G) ≤ ‖coeff d (pump S.lane H f)‖ := by
  obtain ⟨c, hc, hc1, B, hB, h⟩ := large_restriction hint m hu hv (δ := δ/(m+1))
    (by positivity)
  refine ⟨c, hc, hc1, max B (Fintype.card n / c), le_max_of_le_left hB, ?_⟩
  intro w hw hr ℓ _ S k H M hinv hM hm ht β G hG hg hgw f hβ hf
  have wb i := (le_max_left ..).trans (hw i)
  have wp i := zero_lt_one.trans_le (hB.trans (wb i))
  have gb := (le_max_left ..).trans hg
  have gp := zero_lt_one.trans_le (hB.trans gb)
  have dc : Fintype.card n * (selectedDegree S.lane β : ℝ) ≤ c * G := by
    rw [← div_le_iff₀' hc, ← div_mul_eq_mul_div, hG]
    exact selectedDegree_mul_le_blockMass _ _ (fun i ↦ (le_max_right ..).trans (hw i)) _
  have cl : c * G ≤ G := mul_le_of_le_one_left gp.le hc1
  obtain ⟨p, hp, hgr, hcoeff, hjet⟩ := component S.lane β f hβ H
  have lane d (hd : SameGrade S.lane d β) : laneMass w d (S.lane S.z) ≤ G := by
    rw [hG, ← hd.blockMass_eq]
    exact laneMass_le_blockMass ..
  have hb d : ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (c * G) := by
    rcases hcoeff d with h' | h' <;> rw [h']
    · exact ⟨0, by simp, by simpa using (Real.exp_pos _).le⟩
    · exact hf d
  obtain ⟨q, hd, hq, t, hl⟩ := h (fun i ↦ w i) G wb
    (fun i j hij ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hr i j hij))
    (fun i ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hgw i)) gb
    S (fun i ↦ M i k) (fun i ↦ by simpa only [slope, norm_neg, norm_div] using ht i)
    p hp (fun d hd d' hd' ↦ congrFun ((hgr d hd).block.trans (hgr d' hd').symm.block))
    (fun d hd ↦ lane d (hgr d hd))
    ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr dc)) hb
  obtain ⟨d, g, hd', hc'⟩ := S.extract wp hM k hm (by
      intro i hi
      have := (Real.exp_pos _).trans_le (ht i).1
      simp [hi] at this) β hG.symm (dc.trans cl)
    (pump S.lane H p) (fun b hb ↦ by
      obtain ⟨a, ha, g⟩ := mem_support_pump hb
      exact g.symm.trans (hgr a ha)) q (mul_pos hδ gp).le hd
    (fun d g ↦ (hq d (lane d g)).trans (Real.exp_le_exp.mpr cl))
    (L := 3+v) (by
      rw [pump_pump, show H * M = 1 from funext hinv, pump_one]
      exact hl.trans (norm_coeff_le ..))
  exact ⟨d, g.symm, hd', (hjet d g) ▸ hc'⟩

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets

end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Global
section

/-!
# Global jet estimate

We detect jets over the completion at the tilted place. If that place
is finite, we are in the trivial-comparison case; here detection is
needed only for nonvanishing. We have to transfer it to the high
chart at the distinguished archimedean place with a lower bound,
which comes from the product formula.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField MvPolynomial
open Real (exp)

namespace KeyData
open Jets

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)

omit [DecidableEq n] in
private lemma abv_left {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (P : Matrix n n F) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : ℝ), 1 ≤ z → ∀ X : Matrix n n F,
      (∀ j k, v (X j k) ≤ exp (A * z)) → ∀ j k,
      v ((P * X) j k) ≤ exp (B * z) := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun j ↦ ∑ k, v (P j k)
  refine ⟨max 0 b + A, by positivity, ?_⟩
  intro z hz X hX j k
  have h : ∑ t, v (P j t) ≤ exp (max 0 b * z) :=
    (hb j).trans <| (le_max_right ..).trans <|
      (le_mul_of_one_le_right (le_max_left ..) hz).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [add_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact (v.sum_le ..).trans (Finset.sum_le_sum fun t _ ↦
    (map_mul v _ _).le.trans (mul_le_mul_of_nonneg_left (hX t k) (v.nonneg _)))

private def localHigh (H : ℕ) (u : S) (X : Matrix n n K) : Matrix n n u.val.Completion :=
  (H : u.val.Completion) • D.eval i u X

private def normalHigh (H : ℕ) (X : Matrix n n K) :
    Matrix n n D.tilt.val.Completion :=
  (H : D.tilt.val.Completion)⁻¹ • (D.eval i D.tilt X)⁻¹

private lemma normalHigh_bound (H : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w X}, D.Sample w X → ∀ j k,
      ‖D.normalHigh H X j k‖ ≤ exp (A * w) := by
  let P := (H : D.tilt.val.Completion)⁻¹ • (D.test i D.tilt)⁻¹
  obtain ⟨A, hA, h⟩ := abv_left (NormedField.toAbsoluteValue _) P.transpose D.A_pos
  refine ⟨A, hA, fun {w X} hX j k ↦ ?_⟩
  rw [normalHigh, Betti.eval, Matrix.mul_inv_rev, ← mul_smul_comm, ← map_matrix_inv]
  change ‖Matrix.transpose _ k j‖ ≤ _
  rw [Matrix.transpose_mul]
  refine h w (by exact_mod_cast hX.pos) _ ?_ _ _
  intro j k
  rw [Matrix.transpose_apply, Matrix.map_apply]
  change ‖(_ : D.tilt.val.Completion)‖ ≤ _
  rw [Place.norm_algebraMap]
  exact hX.bound_inv _ _ _

private lemma high_mul {H : ℕ} (hH : 0 < H)
    {w X} (hX : D.Sample w X) :
    D.localHigh H D.tilt X * D.normalHigh H X = 1 := by
  have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
  rw [localHigh, normalHigh, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ h0, one_smul, Matrix.mul_nonsing_inv]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (D.unit_eval i _ hX.unit)

private lemma normalHigh_norm (H : ℕ) (X : Matrix n n K) (j : n) :
    ‖D.normalHigh H X D.k j‖ =
      ‖(H : D.tilt.val.Completion)‖⁻¹ * D.tiltAbs X j := by
  simp [normalHigh, tiltAbs]

/-! ## Product formula in the algebraic case -/

open Filter

-- Polynomial coefficients after a pump by P times sample matrices.
private lemma exists_lower (P : Matrix n n K) (v : Place K) :
    ∃ A : ℝ, ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
      (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      coeff d (pump e (fun j ↦ P * X j) f) ≠ 0 →
      exp (-A * G) ≤ v.abv (coeff d (pump e (fun j ↦ P * X j) f)) := by
  let R (u : Place K) (C : ℝ) := ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
    (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
    (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
    (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
    u.abv (coeff d (pump e (fun j ↦ P * X j) f)) ≤ exp (G * C)
  have hall (u) : ∃ C, R u C := by
    obtain ⟨A, -, hA⟩ := abv_left u.abv P D.A_pos
    refine ⟨1 + A + 2*Fintype.card n, ?_⟩
    intro ℓ _ e m w X hX d G hG f hf
    have wp (j) : (1 : ℝ) ≤ w j := by exact_mod_cast (hX j).pos
    refine (abv_coeff_pump (A := A) (R₀ := 0) (B := G) e u.abv w ?_ ?_).trans ?_
    · intro j a b
      rw [zero_add]
      apply hA _ (wp j)
      by_cases hu : u ∈ S
      · exact (hX j).bound ⟨_, hu⟩
      · intro a b
        exact ((hX j).integral hu a b).trans
          (Real.one_le_exp (mul_nonneg D.A_pos.le (Nat.cast_nonneg _)))
    · intro a _ _ _
      obtain ⟨z, hz, h⟩ := hf a
      rw [hz]
      exact (u.abv_intCast_le z).trans h
    · have hd := selectedDegree_mul_le_blockMass e _ wp d
      rw [one_mul, ← hG] at hd
      rw [← hG, zero_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]
  have he : ∀ᶠ u in cofinite, R u 0 := by
    have ns : ∀ᶠ u in cofinite, u ∉ S := by simpa [eventually_cofinite] using S.finite_set
    have hp : ∀ᶠ u : Place K in cofinite, ∀ j k, u.abv (P j k) ≤ 1 := by
      simp only [eventually_all]
      exact fun j k ↦ Place.eventually_le_one _
    filter_upwards [ns, hp] with u hu hpu
    intro ℓ _ e m w X hX d G hG f hf
    have hn := u.isNonarchimedean (mt S.mem_of_isInf hu)
    let s : Subring K :=
      { carrier := {x | u.abv x ≤ 1}
        one_mem' := (map_one u.abv).le
        mul_mem' := fun {x y} h g ↦ (map_mul u.abv x y).le.trans
          ((mul_le_of_le_one_left (u.abv.nonneg _) h).trans g)
        zero_mem' := (map_zero u.abv).le.trans zero_le_one
        , add_mem' := fun h g ↦ (hn _ _).trans (max_le h g)
        neg_mem' := fun h ↦ (u.abv.map_neg _).le.trans h }
    rw [mul_zero, Real.exp_zero]
    refine pump_mem_coeffsSubring e _ (s := s) ?_ ?_ d
    · intro j a b
      rw [Matrix.mul_apply]
      exact sum_mem (fun t _ ↦ mul_mem (hpu a t) ((hX j).integral hu t b))
    · intro a
      obtain ⟨z, hz, -⟩ := hf a
      rw [hz]; exact intCast_mem s z
  obtain ⟨E, hE, h⟩ := Gauge.exists_light_of_eventually hall he
  refine ⟨Gauge.mean E / v.weight - E v, ?_⟩
  intro ℓ _ e m w X hX d G hG f hf hne
  refine le_trans ?_ ((hE.hasMean.const_mul G).lower_bound
    (fun u ↦ h u e m w X hX d G hG f hf) hne v)
  exact (congrArg exp (by ring)).le

omit [Fintype n] [DecidableEq n] in
private lemma map_scale {F L : Type} [Field F] [Field L]
    (g : F →+* L) (H : ℕ) (P : Matrix n n F) :
    ((H : F) • P).map g = (H : L) • P.map g := by
  ext; simp

private lemma transfer (H : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ) (m : ℕ) (w : Fin m → ℕ)
      (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      exp (-C * G) ≤
        ‖coeff d (pump e (fun j ↦ D.localHigh H D.tilt (X j)) (map (algebraMap K _) f))‖ →
      exp (-A * G) ≤
        ‖coeff d (pump e (fun j ↦ D.HighX H (X j)) (map (i.embedding D.star) f))‖ := by
  rcases D.tilt_case with ht | ⟨hcmp, p, ht⟩
  · refine ⟨C, hC, ?_⟩
    intro ℓ _ e m w X _ d G _ f _ h
    let g := (i.equiv D.star).toRingHom
    have eq : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (D.localHigh H (S.inf D.star) (X j)).map g) := by
      funext j
      rw [HighX, High, ht, smul_mul_assoc, localHigh, map_scale, ← D.eval_inf]
      rfl
    rw [eq,
        show i.embedding D.star = g.comp (algebraMap K _) from rfl, ← MvPolynomial.map_map,
        ← map_pump, coeff_map_apply]
    rw [ht] at h
    exact h.trans_eq (i.norm_equiv D.star _).symm
  · let P := (H : K) • D.finiteTest p
    obtain ⟨A, hA⟩ := D.exists_lower P (.inf D.star)
    refine ⟨max C A, hC.trans_le (le_max_left ..), ?_⟩
    intro ℓ _ e m w X hX d G hG f hf h
    have el : (fun j ↦ D.localHigh H (S.fin p) (X j)) =
        (fun j ↦ (P * X j).map (algebraMap K _)) := by
      funext j
      rw [localHigh, D.eval_fin]
      unfold P
      rw [smul_mul_assoc, map_scale]
    have ec : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (P * X j).map (i.embedding D.star)) := by
      have cm : cmp.mat D.star = 1 := by rw [congrArg Comparison.mat hcmp, Comparison.mat_one]

      funext j
      unfold P
      rw [HighX, High, ht, Betti.chart, cm, Matrix.transpose_one, mul_one,
        Matrix.map_mul, map_scale, D.map_finiteTest]
    rw [ht, el, ← map_pump, coeff_map_apply] at h
    rw [ec, ← map_pump, coeff_map_apply, i.norm_embedding]
    refine le_trans ?_ (hA e m w X hX d G hG f hf ?_)
    · have h0 : 0 ≤ G := hG ▸ blockMass_nonneg ..
      gcongr
      exact le_max_right ..
    · intro hz
      rw [hz, map_zero, norm_zero] at h
      exact (Real.exp_pos _).not_ge h

end

end KeyData

/-! ## Assembly -/

open Jets

theorem JetEstimate.assemblyStep : JetEstimate where
  detect := by
    intro K _ _ n _ _ i cmp S D H hH
    obtain ⟨A, hA, hb⟩ := D.normalHigh_bound H
    obtain ⟨C, hC, ht⟩ := D.transfer H (3+D.A+A+5) (by have := D.A_pos; positivity)
    refine ⟨C, hC, ?_⟩
    intro m δ hδ
    have hint : Slice.IntegerBound D.tilt.val.Completion := by
      intro z hz
      simpa only [← Place.norm_algebraMap, map_intCast]
        using D.tilt.val.one_le_abv_intCast_mul hz
    obtain ⟨c, hc, hc1, B, hB, h⟩ :=
      Slice.detect hint n D.a_pos D.A_pos A m hδ
    refine ⟨c, hc, hc1, B, hB, ?_⟩
    intro w X hX hw hr ℓ _ e β G hG hg hgw f hβ hf hf'
    obtain ⟨f, rfl⟩ : f ∈ (map (i.embedding D.star)).range := by
      rw [range_map_eq_coeffsSubring]
      intro d
      obtain ⟨z, hz⟩ := hf d
      rw [hz]
      exact ⟨(z : K), map_intCast _ _⟩
    have hcoeff d : ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz⟩ := hf d
      refine ⟨z, (i.embedding D.star).injective ?_, ?_⟩
      · rw [← coeff_map_apply, hz, map_intCast]
      · simpa [hz, Int.norm_eq_abs] using hf' d
    let g := map (algebraMap K D.tilt.val.Completion) f
    have hgcoeff d : ∃ z : ℤ, coeff d g = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz, hz'⟩ := hcoeff d
      exact ⟨z, by rw [show g = map _ f from rfl, coeff_map_apply, hz, map_intCast], hz'⟩
    have hgβ : coeff β g ≠ 0 := by
      simpa [g, coeff_map_apply] using hβ
    obtain ⟨d, hd, hlane, hloc⟩ := h w hw hr ⟨e, D.y, D.z, D.yz⟩ D.k
      _ _ (fun j ↦ D.high_mul hH (hX j)) (fun j ↦ hb (hX j))
      (fun j a ↦ by
        rw [D.normalHigh_norm, D.normalHigh_norm]
        exact mul_le_mul_of_nonneg_left ((hX j).tilt_max a) (by positivity))
      (fun j ↦ by
        have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
        rw [D.normalHigh_norm, D.normalHigh_norm, mul_div_mul_left _ _ (by simp [h0])]
        exact ⟨(hX j).tilt_lo, (hX j).tilt_hi⟩)
      β G hG hg hgw g hgβ hgcoeff
    refine ⟨d, hd, hlane, ht e m w X hX d G (hG.trans (hd.blockMass_eq w)) f ?_ hloc⟩
    intro a
    obtain ⟨z, hz, hm⟩ := hcoeff a
    exact ⟨z, hz, hm.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) hc1))⟩

end OAI.NumberTheory.Transcendence.CurvePeriods

end
