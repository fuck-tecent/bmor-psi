import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
section

/-! Specifications: main theorem of paper 5, measure, four exponentials. -/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

/-- The algebraic numbers, realized inside Cp. -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- Theorem `thm:main`, independence. -/
def Independence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

/-- Theorem `thm:main`, ideal of relations (including empty list). -/
def Relations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z}

/-- Theorem `thm:measure`, explicit bound. Pairing with nonvanishing so
the logarithm in the bound has the intended meaning. -/
def MeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

/-- `cor:four`, p-adic four exponentials. -/
def FourExponentials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j))

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
section

/-!
# A specialization principle, in universal form

This also handles specialization on a subgroup of algebraic numbers
and specialization to algebras with nilpotents.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

variable {p : ℕ} [Fact p.Prime]

/-- The set of logarithms of algebraic numbers. -/
def logs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ PadicComplex.log a = x}

/-- The algebra of polynomial expressions in logarithms of algebraic numbers. -/
abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)

/-- Universal specialization on logarithms.

Given elements `g x` that are logarithms, suppose we have desired images
`h x` in `A` respecting additive relations (`g`, `h` additive, kernels
nested). There exists a specialization realizing all these images.
Even if not every `g x` is a logarithm, we can still realize all the
requests for logarithms. -/
def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered
section

/-!
# Centered specialization

Taking either the archimedean or p-adic absolute value on the algebraic
numbers, real log absolute value minus its conjugate mean kills p. So
it gives a valid specialization of Log. The mean is expressed using
the norm down to the rationals; its well-definedness follows from a
minimal-polynomial expression for the norm.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

section Center
variable {E : Type} [NormedField E] [CharZero E]

/-- Mean log absolute value over conjugates. -/
def logMean (x : E) : ℝ :=
  Real.log ‖((minpoly ℚ x).aroots E).prod‖ / (minpoly ℚ x).natDegree

/-- Centered log absolute value. -/
def logCentered (x : E) : ℝ :=
  Real.log ‖x‖ - logMean x

variable [IsAlgClosed E]

open IntermediateField

lemma logMean_apply {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) (x : F) :
    logMean (i x) =
      Real.log ‖algebraMap ℚ E (Algebra.norm ℚ x)‖ / Module.finrank ℚ F := by
  have hne : (Module.finrank ℚ⟮x⟯ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logMean, minpoly.algHom_eq i i.injective, Algebra.norm_eq_prod_roots E (IsAlgClosed.splits _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯, Nat.cast_mul,
    adjoin.finrank (Algebra.IsIntegral.isIntegral x), norm_pow, Real.log_pow,
    mul_comm _ (Real.log _), mul_div_mul_right _ _ hne]

private lemma logMean_mul_aux {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logMean (i x * i y) = logMean (i x) + logMean (i y) := by
  rw [← map_mul, logMean_apply, logMean_apply, logMean_apply, map_mul, map_mul,
    norm_mul, Real.log_mul, add_div]
  all_goals simp [Algebra.norm_eq_zero_iff, hx, hy]

lemma logMean_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logMean (x*y) = logMean x + logMean y := by
  let F := ℚ⟮x,y⟯
  have := finiteDimensional_adjoin_pair ax.isIntegral ay.isIntegral
  let x' : F := ⟨x, subset_adjoin ℚ _ (by simp)⟩
  let y' : F := ⟨y, subset_adjoin ℚ _ (by simp)⟩
  exact logMean_mul_aux F.val (x := x') (y := y')
    (fun h => hx (congrArg Subtype.val h)) (fun h => hy (congrArg Subtype.val h))

lemma logCentered_rat (q : ℚ) : logCentered (algebraMap ℚ E q) = 0 := by
  have h := logMean_apply (Algebra.ofId ℚ E) q
  rw [logCentered, show logMean (algebraMap ℚ E q) = _ from h]
  simp

lemma logCentered_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logCentered (x*y) = logCentered x + logCentered y := by
  rw [logCentered, norm_mul, Real.log_mul (by simpa) (by simpa), logMean_mul hx hy ax ay,
    logCentered, logCentered]
  ring

end Center

variable {p : ℕ} [hp : Fact p.Prime]

open PadicComplex

/-- A logarithm tagged with its membership in the rational log ring.
This includes `log 0 = 0`. -/
def logElt (x : ℂ_[p]) (hx : IsAlgebraic ℚ x) : logRing p ℚ :=
  ⟨log x, by
    by_cases h : x = 0
    · rw [h, log_zero]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨x, h, hx, rfl⟩⟩

/-- Specialize along a homomorphism on an algebraic field of numbers,
given as a plain function additive on nonzero products. -/
lemma specialize_field (hs : Specialization) {L : Type} [Field L] (j : L →+* ℂ_[p])
    {A : Type} [Field A] [CharZero A] (f : L → A)
    (hf : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) (hfp : f p = 0) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] A, ∀ x : L, x ≠ 0 → ∀ h, φ (logElt (j x) h) = f x := by
  have := j.charZero
  have ne (x : Lˣ) : j x ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  let g : Additive Lˣ →+ ℂ_[p] := AddMonoidHom.mk' (fun x => log (j x.toMul)) (by
    intro x y
    change log (j (_ * _)) = _
    rw [map_mul, log_mul (ne _) (ne _)])
  let h : Additive Lˣ →+ A := AddMonoidHom.mk' (fun x => f x.toMul)
    (fun x y => hf _ _ x.toMul.ne_zero y.toMul.ne_zero)
  have hk (x) (hx : g x = 0) : h x = 0 := by
    obtain ⟨n, hn, z, hz⟩ := (log_eq_zero (ne x.toMul)).mp hx
    let t : Additive Lˣ := .ofMul (Units.mk0 (p : L) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have he : n • x = z • t := by
      change x.toMul ^ n = t.toMul ^ z
      apply Units.ext
      apply j.injective
      simpa [t] using hz
    have hh := congrArg h he
    rw [map_nsmul, map_zsmul, show h t = 0 from hfp, smul_zero, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap g h hk
  exact ⟨φ, fun x hx ha => hφ (.ofMul (Units.mk0 x hx))
    ⟨j x, (map_ne_zero _).mpr hx, ha, rfl⟩⟩

/-- Specialize to centered log absolute value on any algebraically
closed normed field of characteristic zero. -/
lemma specialize_centered (hs : Specialization) {E : Type} [NormedField E]
    [CharZero E] [IsAlgClosed E] (j : algebraicClosure ℚ E →+* ℂ_[p]) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : algebraicClosure ℚ E, x ≠ 0 →
      ∀ h, φ (logElt (j x) h) = logCentered (x : E) := by
  refine specialize_field hs j (fun x => logCentered (x : E)) (fun x y hx hy =>
    logCentered_mul (by exact_mod_cast hx) (by exact_mod_cast hy)
      (mem_algebraicClosure_iff.mp x.property) (mem_algebraicClosure_iff.mp y.property)) ?_
  simpa using logCentered_rat (E := E) p

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.Arith.SUnit
section

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

def SIntegers : Subalgebra (𝓞 K) K := {
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  , add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x }

variable {K S}

lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl

lemma SIntegers_mono {T : Set Nat.Primes} (h : S ⊆ T) :
    SIntegers K S ≤ SIntegers K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))

lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]

lemma mem_SIntegers_of_integral {x : K} (h : IsIntegral ℤ x) : x ∈ SIntegers K S :=
  SIntegers_mono (Set.empty_subset _) (mem_SIntegers_empty.mpr h)

/-- The possible denominators. -/
def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩

lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂

lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d

lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]

private lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)

lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v

lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]

variable {L : Type*} [Field L] [NumberField L]

lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective

lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi

def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl

lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))

lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv

lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)

lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩

namespace SUnits

lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))

def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType

def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)

def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)

def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)

def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)

end SUnits

section P

abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}

abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}

variable {p : ℕ} [hp : Fact p.Prime]

lemma mem_PUnits {x : Kˣ} :
    x ∈ PUnits K p ↔ ∀ v : FinPlace K, v.resPrime.val ≠ p → v.abv x = 1 := by
  exact mem_SUnits.trans (forall_congr' fun _ => imp_congr (not_congr Subtype.ext_iff) Iff.rfl)

lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm

def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)

lemma mem_puncturedIntegers {x : K} :
    x ∈ puncturedIntegers K p ↔ ∃ n : ℕ, IsIntegral ℤ ((p : K)^n * x) := by
  rw [puncturedIntegers_eq, mem_SIntegers_iff_exists]
  erw [SDenoms, Set.image_singleton]
  simp [Submonoid.mem_closure_singleton]

lemma PUnits.rat {x : ℚˣ} (hx : x ∈ PUnits ℚ p) :
    ∃ z : ℤ, (x : ℚ) = (p : ℚ)^z ∨ (x : ℚ) = -(p : ℚ)^z := by
  have num (y : ℚ) (hy : y ∈ SIntegers ℚ {⟨p,hp.out⟩}) :
      ∃ (n : ℕ) (r : ℤ), (r : ℚ) = (p : ℚ)^n * y := by
    rw [← puncturedIntegers_eq, mem_puncturedIntegers] at hy
    obtain ⟨n, hi⟩ := hy
    exact ⟨n, (isIntegrallyClosed_iff ℚ).mp (by infer_instance) hi⟩
  obtain ⟨n,r,hr⟩ := num x (mem_SUnits_iff.mp hx).1
  obtain ⟨m,s,hs⟩ := num _ (mem_SUnits_iff.mp hx).2
  have he : r.natAbs ∣ p ^ (n+m) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    use s
    apply_fun (fun t : ℤ => (t : ℚ))
    · push_cast
      rw [hr, hs, mul_mul_mul_comm, Units.mul_inv, mul_one, pow_add]
    · exact Int.cast_injective
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp he
  have pne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  use (k:ℤ) - n
  rw [zpow_sub₀ pne, zpow_natCast, zpow_natCast, ← neg_div, eq_div_iff (pow_ne_zero n pne),
    eq_div_iff (pow_ne_zero n pne), mul_comm, ← hr]
  exact_mod_cast Int.natAbs_eq_iff.mp hk

lemma PUnits.norm_rat {x : Kˣ} (hx : x ∈ PUnits K p) :
    ∃ z : ℤ, Algebra.norm ℚ (x : K) = (p : ℚ)^z ∨ Algebra.norm ℚ (x : K) = -(p : ℚ)^z :=
  rat (norm_mem_SUnits ℚ hx)

end P

/-- Generator of a (positive) prime power ideal. -/
def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

lemma FinPlace.exists_power_principal (v : FinPlace K) :
    ∃ a n, IsUniformizerPower v a n := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨a,ha⟩ := h v
  exact ⟨a,n,hn,ha⟩

namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha

omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl

omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero

lemma abv : v.abv a = (v.step ^ n)⁻¹ :=
  v.abv_of_span_eq_pow ha.2

lemma abv_lt : v.abv a < 1 := by
  rw [ha.abv]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step ha.1.ne')

lemma abv_ne {w : FinPlace K} (hw : w ≠ v) : w.abv a = 1 :=
  FinPlace.abv_of_span_eq_pow_ne ha.2 hw

lemma mem_SUnits (h : v.resPrime ∈ S) : Units.mk0 _ ha.coe_ne_zero ∈ SUnits K S :=
  fun _ hw => ha.abv_ne (fun e => hw (e.symm ▸ h))

lemma mem_PUnits {p : ℕ} [Fact p.Prime] (h : v.resPrime.val = p) :
    Units.mk0 _ ha.coe_ne_zero ∈ PUnits K p :=
  ha.mem_SUnits (Set.mem_singleton_iff.mpr (Subtype.ext h))

end IsUniformizerPower

end
end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction
section

/-!
# Reduction of independence to the local setting

Given linearly independent logarithms, change scale by positive
integers so the local quantitative estimate applies (also the
starting point for our measure bound). In particular this gives
nonvanishing; return to the original scale. This proves the first
assertion of `thm:main`.
-/

noncomputable section
namespace PadicComplex

lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- The local quantitative estimate applies after rescaling, for any finite
linearly independent list of algebraic logarithms. -/
theorem rescale_bound (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    ∃ m : Fin s → ℕ, (∀ i, 0 < m i) ∧
      ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ,
        A ≠ 0 → A.totalDegree ≤ d → (∀ k, ‖A.coeff k‖ ≤ H) →
        H ^ (-C) ≤ ‖aeval (fun i => (m i : ℂ_[p]) * log (a i)) A‖ := by
  have hp' := hp.out.pos
  have hr : 0 < ((p : ℝ)^4)⁻¹ := by positivity
  choose m hm z hz using fun i => exists_power_close (hne i) hr
  let b (i : Fin s) := a i ^ m i * (p : ℂ_[p]) ^ z i
  have bne (i) : b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hne i)) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne'))
  have bl (i) : log (b i) = m i * log (a i) :=
    (isLog p).balanced (hne i) (m i) (z i)
  have balg (i) : IsAlgebraic ℚ (b i) :=
    mem_algebraicClosure_iff.mp (mul_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (halg i)) _) (zpow_mem (natCast_mem _ _) _))
  have bindep (n : Fin s → ℤ) (hn : ∏ i, b i ^ n i = 1) : n = 0 := by
    have hen := congrArg log hn
    rw [log_prod (fun i _ => zpow_ne_zero (n i) (bne i)), log_one] at hen
    funext i
    have hi := Fintype.linearIndependent_iff.mp hli (fun i => (n i : ℚ) * m i)
    have hne' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    refine Int.cast_eq_zero.mp ((mul_eq_zero.mp (hi ?_ i)).resolve_right hne')
    simpa [log_zpow, bl, Algebra.smul_def, mul_assoc] using hen
  refine ⟨m, hm, fun d => ?_⟩
  obtain ⟨C, Cpos, hC⟩ := h p s hs b balg hz bindep (max 2 d) (le_max_left ..)
  rw [← show log ∘ b = _ from funext bl]
  exact ⟨C, Cpos, fun H hH A hA hd => hC H hH A hA (hd.trans (le_max_right ..))⟩

end

/-- Untwisting a diagonal change of scale. -/
private lemma unscale {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    (m : ι → K) (hm : ∀ i, m i ≠ 0) (x : ι → E)
    (h : AlgebraicIndependent K (fun i => m i • x i)) :
    AlgebraicIndependent K x := by
  let f := aeval (R := K) (fun i => C (m i) * X i)
  let g := aeval (R := K) (fun i => C (m i)⁻¹ * X i)
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext1 i
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have he : (aeval (fun i => m i • x i)).comp g = aeval x := by
    ext i
    simp only [g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C]
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have hg : Function.Injective g :=
    (show Function.LeftInverse f g from DFunLike.congr_fun hfg).injective
  unfold AlgebraicIndependent at *
  rw [← he]
  exact h.comp hg

private lemma bound_coeff {ι : Type*} (A : MvPolynomial ι ℤ) :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ k, ‖A.coeff k‖ ≤ H := by
  refine ⟨max 2 (∑ k ∈ A.support, ‖A.coeff k‖), le_max_left .., fun k => ?_⟩
  by_cases hk : A.coeff k = 0
  · rw [hk, norm_zero]
    exact le_max_of_le_left (by norm_num)
  exact le_max_of_le_right (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_support_iff.mpr hk))

section
variable {p : ℕ} [hp : Fact p.Prime]

-- Prioritize the rational scalar multiplication from the algebra structure
-- (vs an altertive definition via completion).
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

private lemma independence_fin (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  obtain ⟨m, hm, hbound⟩ := rescale_bound h hs a hne halg hli
  have hi : AlgebraicIndependent ℤ (fun i => (m i : ℂ_[p]) * log (a i)) := by
    rw [algebraicIndependent_iff]
    intro A hroot
    by_contra hA
    obtain ⟨C, _, hl⟩ := hbound A.totalDegree
    obtain ⟨H, hH, hcoeff⟩ := bound_coeff A
    have hb := hl H hH A hA le_rfl hcoeff
    rw [hroot, norm_zero] at hb
    exact (Real.rpow_pos_of_pos (by linarith : 0 < H) (-C)).not_ge hb
  have : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply AlgebraicIndependent.algebraicClosure
  apply unscale (fun i => (m i : ℚ)) (fun i => Nat.cast_ne_zero.mpr (hm i).ne')
  simpa only [Function.comp_apply, Algebra.smul_def, map_natCast] using hi.extendScalars ℚ
end

theorem Independence.assemblyStep : LocalLaw → Independence := by
  intro h p hp ι a hne halg hli
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  rcases isEmpty_or_nonempty t with hempty | hnon
  · exact algebraicIndependent_empty_type
  let e := Fintype.equivFin t
  have hi := independence_fin h Fintype.card_pos (fun i => a (e.symm i))
    (fun _ => hne _) (fun _ => halg _)
    (hli.comp _ (Subtype.val_injective.comp e.symm.injective))
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hi.comp _ e.injective

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin
section

/-!
# Gross–Kuz'min from specialization

* Group embeddings by their induced place over p; local norms are
  products over one such part.
* Specialize the norm logarithm to the group sum of the centered
  log absolute value. On generators of powers of primes, before
  centering this is diagonal.
* Every cofactor of the specialized matrix is nonzero: a relation on
  restricted columns holds on all rows by column sums, and is trivial
  by the diagonal shape up to centering terms.
* So the original cofactors are nonzero too. This gives full span in
  the sum-zero hyperplane.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField Arith PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

namespace NormLog

abbrev Fiber (v : PPlace F p) :=
  {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = v}

lemma sum_fiber (x : F) (v : PPlace F p) :
    algebraMap ℚ_[p] ℂ_[p] (normLog p x v) = ∑ σ : Fiber v, log (σ.val x) := by
  by_cases hx : x = 0
  · simp [hx, normLog, Padic.log_zero, log_zero]
  rw [normLog, ← log_algebraMap, Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp (v.extensionEquiv _),
    ← log_prod (fun (σ : Fiber v) _ => (map_ne_zero σ.val).mpr hx)]
  exact congrArg log (Finset.prod_congr rfl (fun σ _ => v.extension_apply _ σ.property _))

private lemma log_negation (x : ℂ_[p]) : log (-x) = log x := by
  have h : (-x)^2 = x^2 := by ring
  replace h := congrArg log h
  rw [log_pow, log_pow] at h
  exact mul_left_cancel₀ (by norm_num) h

lemma sum_eq_zero {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v, normLog p (x : F) v = 0 := by
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [map_zero, map_sum]
  simp_rw [sum_fiber]
  rw [Fintype.sum_fiberwise (PPlace.ofHom p) (fun σ : F →+* ℂ_[p] => log (σ x)),
    ← log_prod (fun (σ : F →+* ℂ_[p]) _ => (map_ne_zero σ).mpr x.ne_zero)]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : F)
  rw [← Equiv.prod_comp (RingHom.equivRatAlgHom F ℂ_[p])] at h
  change _ = ∏ σ : F →+* ℂ_[p], σ x at h
  rw [← h]
  obtain ⟨z, hz|hz⟩ := PUnits.norm_rat hx <;>
    simp only [hz, map_neg, map_zpow₀, map_natCast, log_negation, log_zpow, log_p, mul_zero]

lemma alg (σ : F →+* ℂ_[p]) (x : F) : IsAlgebraic ℚ (σ x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic

/-- normLog lifted to the ring of logarithms. -/
def elt (x : F) (v : PPlace F p) : logRing p ℚ :=
  ∑ σ : Fiber v, logElt (σ.val x) (alg σ.val x)

lemma val_elt (x : F) (v : PPlace F p) :
    (elt x v).val = algebraMap ℚ_[p] ℂ_[p] (normLog p x v) := by
  rw [elt, sum_fiber]
  exact map_sum (logRing p ℚ).val _ _

lemma sum_elt {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, elt (x : F) v = 0 := by
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  rw [map_zero, map_sum]
  simp_rw [Subalgebra.val_apply, val_elt]
  rw [← map_sum, sum_eq_zero hx, map_zero]

/-- Centered specialization of a whole column. -/
def column (x : F) (v : PPlace F p) : ℝ :=
  v.val.deg * (Real.log (v.val.abv x) -
    Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ x)‖ / Module.finrank ℚ F)

lemma sum_centered (x : F) (v : PPlace F p) :
    ∑ σ : Fiber v, logCentered (σ.val x) = column x v := by
  unfold column
  rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [logCentered, (PPlace.ofHom_eq_iff _ _).mp σ.property x]
  exact congrArg (_ - ·) (logMean_apply σ.val.toRatAlgHom x)

lemma specialize (hs : Specialization) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      φ (elt x v) = column x v := by
  obtain ⟨φ,hφ⟩ := specialize_centered hs (algebraicClosure ℚ ℂ_[p]).val.toRingHom
  refine ⟨φ, fun x hx v => ?_⟩
  rw [elt, map_sum, ← sum_centered]
  exact Finset.sum_congr rfl (fun σ _ =>
    hφ ⟨_, mem_algebraicClosure_iff.mpr (alg σ.val x)⟩
      (fun h => (map_ne_zero σ.val).mpr hx (congrArg Subtype.val h)) _)

lemma sum_column (hs : Specialization) {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, column (x : F) v = 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  simp_rw [← hφ _ x.ne_zero]
  rw [← map_sum, sum_elt hx, map_zero]

/-- A column for a generator of (a positive power of) the prime at w. -/
def Principal (x : F) (w : PPlace F p) : Prop :=
  ∃ (a : 𝓞 F) (n : ℕ), IsUniformizerPower w.val a n ∧ (a : F) = x

variable {x : F} {w : PPlace F p}

omit hp in
lemma Principal.ne_zero (h : Principal x w) : x ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.coe_ne_zero

lemma Principal.unit (h : Principal x w) :
    Units.mk0 _ h.ne_zero ∈ PUnits F p := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.mem_PUnits w.property

omit hp in
lemma Principal.abv (h : Principal x w) :
    Real.log (w.val.abv x) ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact (Real.log_neg (w.val.abv.pos ha.coe_ne_zero) ha.abv_lt).ne

omit hp in
lemma Principal.abv_ne (h : Principal x w) (v : PPlace F p) (hv : v ≠ w) :
    Real.log (v.val.abv x) = 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  rw [ha.abv_ne (fun h => hv (Subtype.ext h)), Real.log_one]

omit hp in
lemma exists_principal (w : PPlace F p) : ∃ x, Principal x w := by
  obtain ⟨a,n,ha⟩ := w.val.exists_power_principal
  exact ⟨_,a,n,ha,rfl⟩

private lemma eq_of_sum {I G : Type} [Fintype I] [AddCommGroup G]
    {a b : I → G} (h : ∑ i, a i = ∑ i, b i)
    (i₀ : I) (he : ∀ i, i ≠ i₀ → a i = b i) : a = b := by
  funext i
  by_cases hi : i = i₀
  · rw [← Finset.add_sum_erase _ a (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ b (Finset.mem_univ i₀),
        Finset.sum_congr rfl (fun j hj => he j (Finset.mem_erase.mp hj).1)] at h
    exact hi.symm ▸ add_right_cancel h
  · exact he i hi

variable {I : Type} [Fintype I] [DecidableEq I]

lemma det_column_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => column (a j) (r i).val).det ≠ 0 := by
  intro h
  obtain ⟨y,hy,hry⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hfull : (fun v : PPlace F p => ∑ j, column (a j) v * y j) = 0 := by
    refine eq_of_sum ?_ r₀ (fun v hv => ?_)
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : ∑ v : PPlace F p, column (a j) v = 0 :=
        sum_column (x := Units.mk0 _ (ha j).ne_zero) hs (ha j).unit
      rw [← Finset.sum_mul, hz, zero_mul]
    · have hi : ∑ j, column (a j) (r (r.symm ⟨v,hv⟩)).val * y j = 0 :=
        congrFun hry (r.symm ⟨v,hv⟩)
      rwa [Equiv.apply_symm_apply] at hi
  -- Undo the centering; the diagonal system has constant right hand side.
  let z := ∑ j, Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a j))‖ /
    Module.finrank ℚ F * y j
  have he (v : PPlace F p) : ∑ j, Real.log (v.val.abv (a j)) * y j = z := by
    have hv : ∑ j, column (a j) v * y j = 0 := congrFun hfull v
    simp only [column, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'))
  have hz : z = 0 := by
    rw [← he c₀]
    exact Finset.sum_eq_zero fun j _ => by rw [(ha j).abv_ne _ (c j).property.symm, zero_mul]
  apply hy
  funext j
  have hj := (he (c j).val).trans hz
  rw [Finset.sum_eq_single j] at hj
  · exact (mul_eq_zero.mp hj).resolve_left (ha j).abv
  · intro k _ hkj
    rw [(ha k).abv_ne _ (fun h => hkj (c.injective (Subtype.ext h.symm))), zero_mul]
  · simp

/-- Nonvanishing of any cofactor. -/
lemma det_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => normLog p (a j) (r i).val).det ≠ 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  let M := Matrix.of fun i j => elt (a j) (r i).val
  have hne : M.det ≠ 0 := by
    have he : φ.mapMatrix M = Matrix.of fun i j => column (a j) (r i).val :=
      Matrix.ext fun _ j => hφ _ (ha j).ne_zero _
    intro h
    apply det_column_ne hs a r₀ c₀ r c ha
    rw [← he, ← φ.map_det, h, map_zero]
  intro h
  apply hne
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  have he : (logRing p ℚ).val.mapMatrix M = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
      (Matrix.of fun i j => normLog p (a j) (r i).val) :=
    Matrix.ext fun _ _ => val_elt _ _
  rw [AlgHom.map_det, he, ← RingHom.map_det, h, map_zero, map_zero]

private def image (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :=
  Submodule.span ℚ_[p] (Set.range (fun u : (puncturedIntegers F p)ˣ => normLog p (u.val : F)))

private lemma sum_zero {y : PPlace F p → ℚ_[p]} (hy : y ∈ image F p) :
    ∑ v, y v = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    exact sum_eq_zero (x := (PUnits.equivUnits.symm u).val) (PUnits.equivUnits.symm u).property
  | zero => simp
  | add _ _ _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp only [Pi.smul_apply, ← Finset.smul_sum, hx, smul_zero]

private lemma mem_image (hs : Specialization) (y : PPlace F p → ℚ_[p])
    (hy : ∑ v, y v = 0) : y ∈ image F p := by
  let v₀ : PPlace F p := Classical.arbitrary _
  let J := {v // v ≠ v₀}
  choose a ha using fun j : J => exists_principal j.val
  let M := Matrix.of fun (i j : J) => normLog p (a j) i.val
  have hne : M.det ≠ 0 :=
    det_ne hs a v₀ v₀ (Equiv.refl _) (Equiv.refl _) ha
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)) (fun i : J => y i.val)
  have hm : ∑ j, z j • normLog p (a j) ∈ image F p :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨PUnits.equivUnits ⟨_, (ha j).unit⟩, rfl⟩)
  suffices y = ∑ j, z j • normLog p (a j) by rwa [this]
  refine eq_of_sum (hy.trans (sum_zero hm).symm) v₀ (fun v hv => ?_)
  have hi : ∑ j, normLog p (a j) v * z j = y v := congrFun hz ⟨v,hv⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hi]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end NormLog

theorem GrossKuzmin.assemblyStep : Specialization → GrossKuzmin :=
  fun hs _ _ _ _ _ x => ⟨NormLog.sum_zero, NormLog.mem_image hs x⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Leopoldt
section

/-! Leopoldt specification. -/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
-- Prefer group projections for the additive commutative monoid in Z-modules.
local instance (priority := 2000) fieldb299p0 : OAI.projectionType (@AddCommGroup.toAddCommMonoid) := @AddCommGroup.toAddCommMonoid
open NumberField PadicComplex

/-- `thm:reg`(i), Leopoldt for any fundamental units.

The convention on fundamental: units giving a basis of the unit group modulo torsion.
Mathlib's `NumberField.Units.fundSystem` constructs such a system by Dirichlet's theorem.
`Units.rank` is the number of infinite places minus one. -/
def Leopoldt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Leopoldt
section

/-!
# Leopoldt via specialization

Specialize to the centered archimedean log. On units the centering
term vanishes, so Dirichlet's theorem gives the desired rank.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open NumberField PadicComplex

variable {F : Type} [Field F] [NumberField F]
  {ι : Type}

private lemma arch_centered_unit (σ : F →ₐ[ℚ] ℂ) (u : (𝓞 F)ˣ) :
    logCentered (σ u) = Real.log ‖σ u‖ := by
  have hu : |Algebra.norm ℚ (u : F)| = 1 := isUnit_iff_norm.mp u.isUnit
  rw [logCentered, logMean_apply]
  rcases (abs_eq (by norm_num)).mp hu with he | he <;> simp [he]

/-- Compare ranks on families of units, using all embeddings. -/
private lemma rank_arch_le (hs : Specialization) (p : ℕ) [Fact p.Prime]
    [Fintype ι] (ε : ι → (𝓞 F)ˣ) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank ≤
    (Matrix.of fun (τ : F →ₐ[ℚ] ℂ_[p]) i => log (τ (ε i))).rank := by
  let j : qbar →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  let σbar (σ : F →ₐ[ℚ] ℂ) : F →+* qbar :=
    σ.toRingHom.codRestrict qbar (fun x =>
      mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom σ))
  let τ (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ_[p] :=
    (j.toRingHom.comp (σbar σ)).toRatAlgHom
  obtain ⟨φ, hφ⟩ := specialize_centered hs j.toRingHom
  have alg (σ) (i) : IsAlgebraic ℚ (τ σ (ε i)) :=
    (Algebra.IsAlgebraic.isAlgebraic _).algHom (τ σ)
  let M := Matrix.of fun σ i => logElt _ (alg σ i)
  have he : M.map φ.toRingHom = Matrix.of fun σ i => Real.log ‖σ (ε i)‖ := by
    ext σ i
    exact (hφ (σbar σ (ε i)) ((map_ne_zero _).mpr (Units.coe_ne_zero _))
      (alg σ i)).trans
      (arch_centered_unit σ (ε i))
  rw [← he]
  refine (M.rank_map_le_of_injective (logRing p ℚ).val.toRingHom φ.toRingHom
    Subtype.val_injective).trans ?_
  let N := Matrix.of fun (e : F →ₐ[ℚ] ℂ_[p]) i => log (e (ε i))
  have hm : M.map (logRing p ℚ).val.toRingHom = N.submatrix τ id := rfl
  rw [hm]
  exact N.rank_submatrix_le τ id

open NumberField.Units NumberField.Units.dirichletUnitTheorem

local instance (priority := 2000) fieldb301p0 : OAI.projectionType (@AddCommGroup.toAddCommMonoid) := @AddCommGroup.toAddCommMonoid

private lemma dirichlet_independent
    (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ torsion F)))
    (hB : ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) :
    LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i))) := by
  classical
  let b := B.map (logEmbeddingEquiv F)
  convert! (b.ofZLatticeBasis ℝ (unitLattice F)).linearIndependent
  rw [Module.Basis.ofZLatticeBasis_apply]
  unfold b
  rw [Module.Basis.map_apply, ← hB]
  exact (logEmbeddingEquiv_apply F _).symm

private lemma rank_of_dirichlet_independent [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (hli : LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i)))) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank = Fintype.card ι := by
  rw [Matrix.rank_eq_finrank_span_cols]
  symm
  refine linearIndependent_iff_card_eq_finrank_span.mp ?_
  let T : ((F →ₐ[ℚ] ℂ) → ℝ) →ₗ[ℝ] logSpace F :=
    { toFun := fun f w => w.val.mult * f w.val.embedding.toRatAlgHom
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  apply LinearIndependent.of_comp T
  refine (congrArg (fun x : ι → logSpace F => LinearIndependent ℝ x) ?_).mp hli
  funext i w
  change _ = w.val.mult * Real.log ‖w.val.embedding (ε i)‖
  rw [logEmbedding_component, InfinitePlace.norm_embedding_eq]

theorem Leopoldt.assemblyStep : Specialization → Leopoldt := by
  intro hs F _ _ p hp ι _ ε B hB
  have he := Module.finrank_eq_card_basis B
  have hcard : Units.rank F = Fintype.card ι := (finrank_modTorsion F).symm.trans he
  rw [hcard]
  exact le_antisymm (Matrix.rank_le_card_width _)
    ((rank_of_dirichlet_independent ε (dirichlet_independent ε B hB)).ge.trans
      (rank_arch_le hs p ε))

/-- Leopoldt in particular on the fundamental units chosen by mathlib. -/
lemma Leopoldt.fundSystem (h : Leopoldt) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (Units.fundSystem F i))).rank =
      Units.rank F :=
  h F p _ _ (basisModTorsion F) (fundSystem_mk F)

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Algebraic
section

/-! Specification: complement to the measure theorem. -/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

/-- `setup:algebraic`, uniformity in bounded-degree coefficients.

The hypothesis uses mathlib's multiplicative height in `K`. As usual, the
absolute multiplicative Weil height is the dth root of this height, where
d is the degree of K. -/
def AlgebraicMeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ,
      ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
        ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ_[p]),
          Module.finrank ℚ K ≤ D → ∀ A : MvPolynomial ι K, A ≠ 0 → A.totalDegree ≤ k →
          (∀ m, Height.mulHeight₁ (A.coeff m) ≤ H ^ Module.finrank ℚ K) →
            let v := eval₂ σ (log ∘ a) A
            v ≠ 0 ∧ -Real.logb 2 ‖v‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Measure
section

/-!
# Diophantine measures for logarithms

The `LocalLaw` input gives even power-law bounds for small-disc logarithms
of multiplicatively independent elements. By rescaling, the same holds on
any linearly independent family of logarithms. We deduce finite Diophantine
type on **all** logarithms of algebraic numbers.

This implies the weaker headline integer measure and its version with
algebraic coefficients. As in the latter's norm argument, this uses
arithmetic transfer (here shared with other papers).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial Arith

def LogsFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], FiniteDiophantineType (logs p)

section FiniteType

variable {p : ℕ} [hp : Fact p.Prime]

/-- A nonzero algebraic-number logarithm to avoid empty/dimension-zero edge cases
in applying the local law. -/
lemma exists_nonzero_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ z ∈ logs p, z ≠ 0 := by
  let n := 1 + p^2
  have hn : ‖(n : ℂ_[p])-1‖ = ((p : ℝ)⁻¹)^2 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_sub_cancel_left, norm_pow]
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h : ‖(n : ℂ_[p])-1‖ < expRadius p := by
    rw [hn]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius _)
    rw [sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨_, ⟨n, Nat.cast_ne_zero.mpr (by unfold n; omega), ?_, rfl⟩, ?_⟩
  · exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  · rw [← norm_pos_iff, norm_log h, hn]
    positivity

theorem LogsFiniteType.assemblyStep : LocalLaw → FiniteTransfer → LogsFiniteType := by
  intro h ft p hp ι _ x hx
  obtain ⟨z,hz,hne⟩ := exists_nonzero_log p
  let S := insert z (Set.range x)
  obtain ⟨b,hb,hspan,hlin⟩ := exists_linearIndependent ℚ S
  have := ((Set.finite_range x).insert z |>.subset hb).fintype
  have hbne : b.Nonempty := by
    by_contra! he
    have : z ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    simp [he, hne] at this
  have := hbne.coe_sort
  let e := (Fintype.equivFin b).symm
  have he (i) : (e i).val ∈ logs p := Set.insert_subset hz (Set.range_subset_iff.mpr hx) (hb (e i).property)
  choose a ane aalg ha using he
  have hi : LinearIndependent ℚ (log ∘ a) := by
    rw [show log ∘ a = _ from funext ha]
    exact hlin.comp _ e.injective
  obtain ⟨m,hm,hbound⟩ := rescale_bound h Fintype.card_pos a ane aalg hi
  let y i := (m i : ℂ_[p]) * log (a i)
  have hy : HasFiniteMeasure y := by
    apply (hasFiniteMeasure_iff_int _).mpr
    intro d
    obtain ⟨C,hC,hbnd⟩ := hbound d
    exact ⟨C,hC, fun H hH f hd hc hv =>
      hbnd H hH f (fun h => hv (by rw [h,map_zero])) hd hc⟩
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have heb (i) : (e i).val ∈ K := by
    have hm' : (m i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    rw [← ha, ← inv_mul_cancel_left₀ hm' (log (a i))]
    exact K.mul_mem (K.inv_mem (natCast_mem K _))
      (IntermediateField.subset_adjoin ℚ (Set.range y) (Set.mem_range_self i))
  have hsub : Submodule.span ℚ S ≤ K.toSubalgebra.toSubmodule := by
    rw [← hspan, Submodule.span_le]
    intro t ht
    simpa using heb (e.symm ⟨t, ht⟩)
  exact hy.fdt_adjoin _ _ (fun i => hsub (Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_range_self i))))

end FiniteType

open Filter in
private lemma weaken (C : ℝ) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 2 ≤ H ∧
      ∀ r : ℝ, H ^ (-C) ≤ r → -Real.logb 2 r ≤ (2 : ℝ) ^ (Real.logb 2 H ^ (1 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, (Real.isLittleO_log_id_atTop.const_mul_left
    (C / Real.log 2)).bound zero_lt_one] with H hH hlog
  refine ⟨hH, fun r hr => ?_⟩
  have hH0 : 0 < H := by linarith
  rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hH0]
  apply le_trans (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr))
  rw [Real.logb, Real.log_rpow hH0, neg_mul, neg_div, neg_neg, ← div_mul_eq_mul_div]
  rw [id_eq, Real.norm_of_nonneg hH0.le, one_mul] at hlog
  exact (le_abs_self _).trans hlog

theorem MeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer → MeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := ((hasFiniteMeasure_iff_int _).mp hm) k
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, fun H hH A hne hd hc => ?_⟩
  have hai : AlgebraicIndependent ℤ (log ∘ a) :=
    (hi p _ a ane aalg hlin).restrictScalars (FaithfulSMul.algebraMap_injective _ _)
  have hv := mt (algebraicIndependent_iff.mp hai A) hne
  exact ⟨hv, (h₀ H hH).2 _ (hb H (h₀ H hH).1 A hd hc hv)⟩

private lemma coeff_estimates
    {K L : Type} [Field K] [Field L] [NumberField K] [CharZero L] (σ : K →+* L) (x : K)
    {H : ℝ} (hH : 0 < H) (hx : Height.mulHeight₁ x ≤ H ^ Module.finrank ℚ K) (D : ℕ)
    (hd : Module.finrank ℚ K ≤ D) :
    (minpoly ℚ (σ x)).natDegree ≤ D ∧ Real.exp (height (σ x)) ≤ H := by
  constructor
  · rw [show minpoly ℚ (σ x) = _ from minpoly.algHom_eq σ.toRatAlgHom σ.injective x]
    exact (minpoly.natDegree_le x).trans hd
  · rw [height_map, height_eq, ← Real.le_log_iff_exp_le hH, Height.logHeight₁_eq_log_mulHeight₁,
      div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (Height.mulHeight₁_pos _) hx

theorem AlgebraicMeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer →
      AlgebraicMeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _ D
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := hm.individual k D
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, ?_⟩
  intro H hH K _ _ σ hD A hne hd hc
  let τ := σ.codRestrict (cpAlg p) (fun x => mem_algebraicClosure_iff.mpr
    (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic))
  have hval : aeval (log ∘ a) (map τ A) = eval₂ σ (log ∘ a) A :=
    eval₂_map τ _ (algebraMap (cpAlg p) ℂ_[p]) A
  have hv := mt (algebraicIndependent_iff.mp (hi p _ a ane aalg hlin) (map τ A))
    (fun h => hne (map_injective τ τ.injective (h.trans (map_zero _).symm)))
  obtain ⟨hH',hw⟩ := h₀ H hH
  rw [← hval]
  have hdeg : (map τ A).totalDegree ≤ A.totalDegree :=
    Finset.sup_mono (support_map_subset τ A)
  refine ⟨hv, hw _ (hb H hH' _ (hdeg.trans hd) (fun m => ?_) hv)⟩
  rw [coeff_map]
  exact coeff_estimates τ _ (by linarith) (hc m) D hD

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Relations
section

/-!
# Two consequences of universal specialization

* The ideal of relations in `thm:main`: specialize from the additive
  subgroup generated by the logarithms, to the quotient of the
  polynomial ring by the proposed ideal.
* Four exponentials. We'd have four logarithms a,b,c,d with ad = bc
  but each of (a,b) and (a,c) rationally independent. Specializing
  to the rationals, setting a but neither b nor c to zero, rules
  this out.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial
variable {p : ℕ} [Fact p.Prime]

private def comb {ι A : Type*} [Fintype ι] [CommRing A] (x : ι → A) : (ι → ℤ) →+ A where
  toFun n := ∑ i, (n i : A) * x i
  map_zero' := by simp
  map_add' := by simp [add_mul, Finset.sum_add_distrib]

private lemma comb_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] (x : ι → A)
    (i : ι) : comb x (Pi.single i 1) = x i := by
  simp [comb, Pi.single_apply]

private lemma relations (hs : Specialization) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} [Fintype ι] (L : ι → ℂ_[p]) (hL : ∀ i, L i ∈ logs p) :
    RingHom.ker (aeval (R := k) L) =
      Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0} := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  case refine_2 =>
    rintro _ ⟨n, rfl, hn⟩
    have : aeval (R := k) L (comb X n) = comb L n := by simp [comb]
    exact RingHom.mem_ker.mpr (this.trans hn)
  let I : Ideal (MvPolynomial ι k) := Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0}
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨φ, hφ⟩ := hs p k hk (comb L) (q.toLinearMap.toAddMonoidHom.comp (comb X))
    (fun n hn => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl, hn⟩))
  let y (i : ι) : logRing p k := ⟨L i, Algebra.subset_adjoin (hL i)⟩
  have hfac : q = φ.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    have := hφ (Pi.single i 1) (by rw [comb_single]; exact hL i)
    change φ _ = q (comb X _) at this
    simp only [comb_single] at this
    rw [AlgHom.comp_apply, aeval_X]
    exact this.symm
  have he : aeval (R := k) L = (logRing p k).val.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  rw [he]
  intro A hA
  have hzero : aeval y A = 0 := Subtype.ext (RingHom.mem_ker.mp hA)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q A = 0
  rw [hfac, AlgHom.comp_apply, hzero, map_zero]

theorem Relations.assemblyStep : Specialization → Relations := by
  intro hs p hp ι hι a hne halg
  rw [relations hs (cpAlg p) (fun x => mem_algebraicClosure_iff.mp x.property)
    (log ∘ a) (fun i => ⟨_, hne i, halg i, rfl⟩)]
  apply congrArg Ideal.span
  ext A
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have hne' (i) (_ : i ∈ Finset.univ) : a i ^ n i ≠ 0 := zpow_ne_zero _ (hne i)
  rw [← log_eq_zero (Finset.prod_ne_zero_iff.mpr hne'), log_prod hne']
  simp [comb, log_zpow]

/-- A rank-one rectangle of logs has rationally proportional entries
along one side (at a corner). -/
lemma four_logs (hs : Specialization) {a b c d : ℂ_[p]}
    (ha : a ∈ logs p) (hb : b ∈ logs p) (hc : c ∈ logs p) (hd : d ∈ logs p)
    (h : a*d = b*c) :
    b ∈ Submodule.span ℚ {a} ∨ c ∈ Submodule.span ℚ {a} := by
  let S := Submodule.span ℚ {a}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap (.id _) f.toAddMonoidHom
    (fun x hx => by rw [show x = 0 from hx, map_zero])
  have spec (x : ℂ_[p]) (hx : x ∈ logs p) :
      f x = φ ⟨x, Algebra.subset_adjoin hx⟩ :=
    (hφ x hx).symm
  have h' : f a * f d = f b * f c := by
    rw [spec _ ha, spec _ hb, spec _ hc, spec _ hd, ← map_mul, ← map_mul]
    exact congrArg φ (Subtype.ext h)
  rw [(hf a).mpr (Submodule.mem_span_singleton_self a), zero_mul, eq_comm,
    mul_eq_zero, hf, hf] at h'
  exact h'

theorem FourExponentials.assemblyStep : Specialization → FourExponentials := by
  intro hs p hp x y hx hy hsmall
  by_contra hn
  have hall (i j : Fin 2) : x i * y j ∈ logs p :=
    ⟨_, exp_ne_zero (hsmall i j), by_contra (fun h => hn ⟨i,j,h⟩), log_exp (hsmall i j)⟩
  have h := four_logs hs (hall 1 1) (hall 0 1) (hall 1 0) (hall 0 0) (by ring)
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton] at h
  rcases h with ⟨q,hq⟩ | ⟨q,hq⟩
  · refine (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1) ?_)
    simpa only [Algebra.smul_def, mul_assoc] using hq
  · refine (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1) ?_)
    rw [Algebra.smul_def] at hq ⊢
    rwa [mul_left_comm]

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Specialization
section

/-!
# Universal specialization

Proof à la Consequences §1: use independent logs to describe the log ring.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex

variable {p : ℕ} [Fact p.Prime]

-- Use rational action via the algebra structure.
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

/-- Independence over any coefficient field consisting of algebraic numbers. -/
lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective

private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]

private abbrev divByInt (A : Type*) [AddCommGroup A] [Module ℚ A] : DivisibleBy A ℤ where
  div a n := (n : ℚ)⁻¹ • a
  div_zero := by simp
  div_cancel {n} a hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
