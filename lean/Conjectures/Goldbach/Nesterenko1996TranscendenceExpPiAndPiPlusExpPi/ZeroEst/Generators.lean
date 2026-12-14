import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Order
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Chow Form Generators with Non-Vanishing `Dtilde` Derivative

For any admissible prime `𝔭 ⊂ ℂ[z][X₀, X₁, X₂, X₃]` of dimension `m ≤ 2` that is NOT
`Dtilde`-invariant, there exists a nonzero homogeneous `G ∈ 𝔭` of degree `chowDeg h𝔭 hdim`
with `polyZDeg G ≤ polyZDeg (chowForm h𝔭 hdim)` and `Dtilde G ∉ 𝔭`.

Part 1 constructs abstract derivation extensions:
1. `derivFrac`: unique quotient-rule extension of a `ℂ`-derivation from a domain `R` to `FractionRing R`.
2. `derivSimpleExt`: extension of a `ℂ`-derivation from a field `E` to any finite separable extension `L / E`.
3. `derivZ`, `derivR1`, `derivE1`: the `z d/dz` derivation (fixing `u_{j, k}`) on `ℂ[z]`, `R1`, `E1`.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section DerivationExtensions

/-- Quotient-rule extension of a `ℂ`-derivation from an integral domain `R` to `FractionRing R`. -/
noncomputable def derivFrac {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D : Derivation ℂ R R) : Derivation ℂ (FractionRing R) (FractionRing R) := by
  classical
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let M := nonZeroDivisors R
  let hraw : ∀ (a : R) (b : M), K := fun a b =>
    (ι (D a) * ι b - ι a * ι (D b)) / (ι b) ^ 2
  have hwd : ∀ (a₁ a₂ : R) (b₁ b₂ : M),
      IsLocalization.mk' K a₁ b₁ = IsLocalization.mk' K a₂ b₂ →
        hraw a₁ b₁ = hraw a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ heq
    have hb1 : ι b₁ ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero b₁.2 (hι_inj (h0.trans (map_zero _).symm))
    have hb2 : ι b₂ ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero b₂.2 (hι_inj (h0.trans (map_zero _).symm))
    have hmul : a₁ * b₂ = a₂ * b₁ := by
      rw [IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div, div_eq_div_iff hb1 hb2] at heq
      exact hι_inj (by simpa only [map_mul] using heq)
    have hD := congr_arg D hmul
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hD
    dsimp only [hraw]
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    have hmulK : ι a₁ * ι b₂ = ι a₂ * ι b₁ := by rw [← map_mul, ← map_mul, hmul]
    have hDK : ι a₁ * ι (D b₂) + ι b₂ * ι (D a₁) = ι a₂ * ι (D b₁) + ι b₁ * ι (D a₂) := by
      have := congr_arg ι hD
      simpa only [map_add, map_mul] using this
    linear_combination (ι b₁ * ι b₂) * hDK - (ι (D b₁) * ι b₂ + ι b₁ * ι (D b₂)) * hmulK
  let f : K → K := fun x =>
    let p := Classical.choose (IsLocalization.mk'_surjective M x)
    hraw p.1 p.2
  have hf_mk : ∀ (a : R) (b : M), f (IsLocalization.mk' K a b) = hraw a b := by
    intro a b
    dsimp only [f]
    exact hwd _ a _ b (Classical.choose_spec (IsLocalization.mk'_surjective M (IsLocalization.mk' K a b)))
  have hf_add : ∀ x y : K, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_add, hf_mk, hf_mk, hf_mk]
    dsimp only [hraw]
    have hb1 : ι b₁ ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b₁.2 (hι_inj (h0.trans (map_zero _).symm))
    have hb2 : ι b₂ ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b₂.2 (hι_inj (h0.trans (map_zero _).symm))
    have hD1 : D (a₁ * b₂.1 + a₂ * b₁.1) =
        a₁ * D b₂.1 + b₂.1 * D a₁ + (a₂ * D b₁.1 + b₁.1 * D a₂) := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
    have hD2 : D (b₁ * b₂).1 = b₁.1 * D b₂.1 + b₂.1 * D b₁.1 := by
      change D (b₁.1 * b₂.1) = _
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
    rw [hD1, hD2]
    simp only [Submonoid.coe_mul, map_add, map_mul]
    field_simp [hb1, hb2]
    ring
  have hf_mul : ∀ x y : K, f (x * y) = x * f y + y * f x := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_mul, hf_mk, hf_mk, hf_mk, IsFractionRing.mk'_eq_div,
      IsFractionRing.mk'_eq_div]
    dsimp only [hraw]
    have hb1 : ι b₁ ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b₁.2 (hι_inj (h0.trans (map_zero _).symm))
    have hb2 : ι b₂ ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b₂.2 (hι_inj (h0.trans (map_zero _).symm))
    have hD1 : D (a₁ * a₂) = a₁ * D a₂ + a₂ * D a₁ := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]
    have hD2 : D (b₁ * b₂).1 = b₁.1 * D b₂.1 + b₂.1 * D b₁.1 := by
      change D (b₁.1 * b₂.1) = _; rw [Derivation.leibniz]; simp only [smul_eq_mul]
    rw [hD1, hD2]
    simp only [Submonoid.coe_mul, map_add, map_mul]
    field_simp [hb1, hb2]
    ring
  have hf_one : f 1 = 0 := by
    have h1 : (1 : K) = IsLocalization.mk' K (1 : R) (1 : M) := by
      rw [IsLocalization.mk'_one, map_one]
    rw [h1, hf_mk]
    dsimp only [hraw]
    rw [Submonoid.coe_one, Derivation.map_one_eq_zero, map_zero, zero_mul, mul_zero, sub_self,
      zero_div]
  have hf_smul : ∀ (c : ℂ) (x : K), f (c • x) = c • f x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, hf_mul]
    have hc0 : f (algebraMap ℂ K c) = 0 := by
      have hc : algebraMap ℂ K c = IsLocalization.mk' K (algebraMap ℂ R c) (1 : M) := by
        rw [IsLocalization.mk'_one, ← IsScalarTower.algebraMap_apply ℂ R K]
      rw [hc, hf_mk]
      dsimp only [hraw]
      rw [Derivation.map_algebraMap, Submonoid.coe_one, Derivation.map_one_eq_zero,
        map_zero, zero_mul, mul_zero, sub_self, zero_div]
    rw [hc0, mul_zero, add_zero]
  exact
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul
      map_one_eq_zero' := hf_one
      leibniz' := fun x y => by
        change f (x * y) = x * f y + y * f x
        exact hf_mul x y }

lemma derivFrac_algebraMap {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (a : R) :
    derivFrac D (algebraMap R (FractionRing R) a) = algebraMap R (FractionRing R) (D a) := by
  classical
  have h1 : algebraMap R (FractionRing R) a =
      IsLocalization.mk' (FractionRing R) a (1 : nonZeroDivisors R) :=
    (IsLocalization.mk'_one (FractionRing R) a).symm
  -- Use `derivFrac` definition directly via `mk'_surjective`
  change (let p := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R)
    (algebraMap R (FractionRing R) a));
    (algebraMap R (FractionRing R) (D p.1) * algebraMap R (FractionRing R) p.2 -
      algebraMap R (FractionRing R) p.1 * algebraMap R (FractionRing R) (D p.2)) /
      (algebraMap R (FractionRing R) p.2) ^ 2) = algebraMap R (FractionRing R) (D a)
  set p := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R)
    (algebraMap R (FractionRing R) a))
  have hp : IsLocalization.mk' (FractionRing R) p.1 p.2 =
      IsLocalization.mk' (FractionRing R) a (1 : nonZeroDivisors R) :=
    (Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R)
      (algebraMap R (FractionRing R) a))).trans h1
  have hb : algebraMap R (FractionRing R) p.2 ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero p.2.2 (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  have hmul : p.1 = a * p.2 := by
    rw [IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div, Submonoid.coe_one, map_one,
      div_one, div_eq_iff hb] at hp
    exact IsFractionRing.injective R (FractionRing R) (by simpa only [map_mul] using hp)
  have hD := congr_arg D hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hDK : algebraMap R (FractionRing R) (D p.1) =
      algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (D p.2) +
        algebraMap R (FractionRing R) p.2 * algebraMap R (FractionRing R) (D a) := by
    simpa only [map_add, map_mul] using congr_arg (algebraMap R (FractionRing R)) hD
  have hmulK : algebraMap R (FractionRing R) p.1 =
      algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) p.2 := by
    simpa only [map_mul] using congr_arg (algebraMap R (FractionRing R)) hmul
  change (algebraMap R (FractionRing R) (D p.1) * algebraMap R (FractionRing R) p.2 -
      algebraMap R (FractionRing R) p.1 * algebraMap R (FractionRing R) (D p.2)) /
      (algebraMap R (FractionRing R) p.2) ^ 2 = algebraMap R (FractionRing R) (D a)
  rw [hDK, hmulK]
  field_simp [hb]
  ring

/-- Coefficient-wise application of a `ℂ`-derivation `D : Derivation ℂ E E` to `Polynomial E`. -/
noncomputable def dPoly {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (p : Polynomial E) : Polynomial E :=
  ∑ n ∈ p.support, Polynomial.monomial n (D (p.coeff n))

lemma dPoly_coeff {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (p : Polynomial E) (n : ℕ) : (dPoly D p).coeff n = D (p.coeff n) := by
  classical
  change (Polynomial.lcoeff E n) (dPoly D p) = _
  dsimp only [dPoly]
  rw [map_sum]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · intro m _ hne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact (hnot hn).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    · intro m hm
      have hne : m ≠ n := fun h => hn (h ▸ hm)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]

lemma dPoly_add {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (p q : Polynomial E) : dPoly D (p + q) = dPoly D p + dPoly D q := by
  ext n; rw [dPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_add, map_add, dPoly_coeff, dPoly_coeff]

lemma dPoly_C {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E) (a : E) :
    dPoly D (Polynomial.C a) = Polynomial.C (D a) := by
  ext n; rw [dPoly_coeff, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp

lemma dPoly_X {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E) :
    dPoly D Polynomial.X = 0 := by
  ext n; rw [dPoly_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]; split_ifs <;> simp

lemma dPoly_mul {E : Type*} [CommRing E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (p q : Polynomial E) : dPoly D (p * q) = dPoly D p * q + p * dPoly D q := by
  ext n
  rw [dPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dPoly_coeff, dPoly_coeff]
  ring

/-- Extend any `ℂ`-derivation `D` on a field `E` to a finite separable field extension `L / E`. -/
theorem exists_deriv_ext_separable {E L : Type*} [Field E] [Field L]
    [Algebra ℂ E] [Algebra ℂ L] [Algebra E L] [IsScalarTower ℂ E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (D : Derivation ℂ E E) :
    ∃ D_L : Derivation ℂ L L, ∀ a : E, D_L (algebraMap E L a) = algebraMap E L (D a) := by
  classical
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element E L
  let f : Polynomial E := minpoly E α
  have hf_int : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable E α
  have hf'_ne : Polynomial.aeval α (Polynomial.derivative f) ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hf_sep
    intro h0
    have hev := congr_arg (Polynomial.aeval α) hab
    rw [map_add, map_mul, map_mul, map_one, minpoly.aeval E α, h0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  -- Surjectivity of `Polynomial.aeval α : Polynomial E →ₐ[E] L`
  have hsurj : Function.Surjective (Polynomial.aeval α : Polynomial E →ₐ[E] L) := by
    have hadj : Algebra.adjoin E ({α} : Set L) = ⊤ := by
      have h1 : (IntermediateField.adjoin E ({α} : Set L)).toSubalgebra = Algebra.adjoin E ({α} : Set L) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hf_int.isAlgebraic
      rw [← h1, hα_top]
      rfl
    intro y
    have hy : y ∈ Algebra.adjoin E ({α} : Set L) := hadj ▸ (Algebra.mem_top : y ∈ (⊤ : Subalgebra E L))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  -- Define derivation `δ : Polynomial E → L` killing `minpoly E α`
  let dα : L := -(Polynomial.aeval α (dPoly D f)) / Polynomial.aeval α (Polynomial.derivative f)
  let δ : Polynomial E → L := fun p =>
    Polynomial.aeval α (dPoly D p) + Polynomial.aeval α (Polynomial.derivative p) * dα
  have hδ_f : δ f = 0 := by
    dsimp only [δ, dα]
    rw [mul_div_cancel₀ _ hf'_ne, add_neg_cancel]
  have hδ_add : ∀ p q, δ (p + q) = δ p + δ q := fun p q => by
    dsimp only [δ]; rw [dPoly_add, map_add, map_add, map_add]; ring
  have hδ_mul : ∀ p q, δ (p * q) = Polynomial.aeval α p * δ q + Polynomial.aeval α q * δ p := fun p q => by
    dsimp only [δ]
    rw [dPoly_mul, Polynomial.derivative_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    ring
  have hδ_wd : ∀ p q, Polynomial.aeval α p = Polynomial.aeval α q → δ p = δ q := by
    intro p q heq
    have hdvd : f ∣ p - q := minpoly.dvd E α (by rw [map_sub, heq, sub_self])
    obtain ⟨r, hr⟩ := hdvd
    have hsub : p = q + f * r := by linear_combination hr
    rw [hsub, hδ_add, hδ_mul, minpoly.aeval E α, hδ_f, zero_mul, mul_zero, add_zero, add_zero]
  let raw : L → L := fun y => δ (Classical.choose (hsurj y))
  have hraw_eq : ∀ p : Polynomial E, raw (Polynomial.aeval α p) = δ p := fun p =>
    hδ_wd _ p (Classical.choose_spec (hsurj (Polynomial.aeval α p)))
  have hraw_C : ∀ a : E, raw (algebraMap E L a) = algebraMap E L (D a) := fun a => by
    rw [← Polynomial.aeval_C α a, hraw_eq]
    dsimp only [δ]
    rw [dPoly_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero, Polynomial.aeval_C]
  refine ⟨{
    toFun := raw
    map_add' := fun x y => by
      obtain ⟨p, rfl⟩ := hsurj x; obtain ⟨q, rfl⟩ := hsurj y
      rw [← map_add, hraw_eq, hraw_eq, hraw_eq, hδ_add]
    map_smul' := fun c x => by
      obtain ⟨p, rfl⟩ := hsurj x
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ E L,
        ← Polynomial.aeval_C α (algebraMap ℂ E c), ← map_mul, hraw_eq, hraw_eq, hδ_mul]
      have hδC : δ (Polynomial.C (algebraMap ℂ E c)) = 0 := by
        dsimp only [δ]
        rw [dPoly_C, Derivation.map_algebraMap, map_zero, map_zero, Polynomial.derivative_C,
          map_zero, zero_mul, add_zero]
      rw [hδC, mul_zero, add_zero, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℂ E L]
      rfl
    map_one_eq_zero' := by
      change raw 1 = 0
      have h1 : (1 : L) = algebraMap E L 1 := (map_one _).symm
      rw [h1, hraw_C, Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun x y => by
      change raw (x * y) = x * raw y + y * raw x
      obtain ⟨p, rfl⟩ := hsurj x; obtain ⟨q, rfl⟩ := hsurj y
      rw [← map_mul, hraw_eq, hraw_eq, hraw_eq, hδ_mul]
  }, hraw_C⟩

/-- Opaque-type wrapper around `exists_deriv_ext_separable` (avoids `Localization` typeclass loops). -/
private lemma exists_deriv_ext_of_ringHom {E L : Type*} [Field E] [Field L]
    [Algebra ℂ E] [Algebra ℂ L] (φ : E →+* L)
    (hφC : ∀ c : ℂ, φ (algebraMap ℂ E c) = algebraMap ℂ L c)
    (hfin : letI : Algebra E L := φ.toAlgebra; FiniteDimensional E L)
    (hsep : letI : Algebra E L := φ.toAlgebra; Algebra.IsSeparable E L)
    (D : Derivation ℂ E E) :
    ∃ D_L : Derivation ℂ L L, ∀ a : E, D_L (φ a) = φ (D a) := by
  let _ : Algebra E L := φ.toAlgebra
  let _ : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq fun c => (hφC c).symm
  exact exists_deriv_ext_separable D

end DerivationExtensions

section ZDerivAndChainRule

/-- The `z d/dz` derivation on `Polynomial ℂ`. -/
noncomputable def derivZ : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) where
  toFun p := Polynomial.X * Polynomial.derivative p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' c p := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add]
    ring
  map_one_eq_zero' := by
    change Polynomial.X * Polynomial.derivative 1 = 0
    rw [Polynomial.derivative_one, mul_zero]
  leibniz' p q := by
    change Polynomial.X * Polynomial.derivative (p * q) =
      p * (Polynomial.X * Polynomial.derivative q) + q * (Polynomial.X * Polynomial.derivative p)
    rw [Polynomial.derivative_mul]
    ring

lemma derivZ_X : derivZ Polynomial.X = Polynomial.X := by
  change Polynomial.X * Polynomial.derivative Polynomial.X = Polynomial.X
  rw [Polynomial.derivative_X, mul_one]

lemma derivZ_C (a : ℂ) : derivZ (Polynomial.C a) = 0 := by
  change Polynomial.X * Polynomial.derivative (Polynomial.C a) = 0
  rw [Polynomial.derivative_C, mul_zero]

/-- On constant polynomials `C p ∈ ℂ[z][X₀, X₁, X₂, X₃]`, `Dtilde (C p) = X 0 * C (derivZ p)`. -/
lemma Dtilde_C (p : Polynomial ℂ) :
    Dtilde (MvPolynomial.C p) = MvPolynomial.X 0 * MvPolynomial.C (derivZ p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, mul_add, h₁, h₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hCa : Dtilde (MvPolynomial.C (Polynomial.C a)) = 0 := by
      change Dtilde (algebraMap ℂ _ a) = 0
      exact Derivation.map_algebraMap Dtilde a
    rw [hCa, derivZ_C, mul_zero, add_zero, mul_zero, add_zero, map_mul]
    have hpow : ∀ k : ℕ, Dtilde (MvPolynomial.C Polynomial.X ^ k) =
        MvPolynomial.X 0 * MvPolynomial.C (derivZ (Polynomial.X ^ k)) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, map_zero, mul_zero]
      | succ k ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, Dtilde_C_X,
          pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivZ_X,
          map_add, map_mul, map_mul, MvPolynomial.C_pow]
        ring
    rw [hpow n]
    ring

/-- Coefficientwise application of a `ℂ`-derivation `D` on `R` to `MvPolynomial σ R`. -/
noncomputable def derivMvCoeff {σ R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) : Derivation ℂ (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun f := ∑ e ∈ f.support, MvPolynomial.monomial e (D (f.coeff e))
  map_add' f g := by
    classical
    ext e
    have hcoeff : ∀ (h : MvPolynomial σ R),
        (∑ u ∈ h.support, MvPolynomial.monomial u (D (h.coeff u))).coeff e = D (h.coeff e) := by
      intro h
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ h.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hc => (hc rfl).elim]
        · intro u _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
        · intro hnot; exact (hnot he).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro u hu
          have hne : u ≠ e := fun hc => he (hc ▸ hu)
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
    rw [hcoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add, hcoeff, hcoeff]
  map_smul' c f := by
    classical
    ext e
    have hcoeff : ∀ (h : MvPolynomial σ R),
        (∑ u ∈ h.support, MvPolynomial.monomial u (D (h.coeff u))).coeff e = D (h.coeff e) := by
      intro h
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ h.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hc => (hc rfl).elim]
        · intro u _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
        · intro hnot; exact (hnot he).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro u hu
          have hne : u ≠ e := fun hc => he (hc ▸ hu)
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
    rw [hcoeff, MvPolynomial.coeff_smul, RingHom.id_apply, MvPolynomial.coeff_smul,
      D.map_smul, hcoeff]
  map_one_eq_zero' := by
    classical
    ext e
    change (∑ u ∈ (1 : MvPolynomial σ R).support, MvPolynomial.monomial u (D ((1 : MvPolynomial σ R).coeff u))).coeff e =
      (0 : MvPolynomial σ R).coeff e
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rw [MvPolynomial.coeff_one]
      split_ifs
      · exact Derivation.map_one_eq_zero D
      · exact map_zero D
    · rfl
  leibniz' f g := by
    classical
    ext e
    have hcoeff : ∀ (h : MvPolynomial σ R) (w : σ →₀ ℕ),
        (∑ u ∈ h.support, MvPolynomial.monomial u (D (h.coeff u))).coeff w = D (h.coeff w) := by
      intro h w
      rw [MvPolynomial.coeff_sum]
      by_cases hw : w ∈ h.support
      · rw [Finset.sum_eq_single w]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hc => (hc rfl).elim]
        · intro u _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
        · intro hnot; exact (hnot hw).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hw, map_zero]
        · intro u hu
          have hne : u ≠ w := fun hc => hw (hc ▸ hu)
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
    change (∑ u ∈ (f * g).support, MvPolynomial.monomial u (D ((f * g).coeff u))).coeff e =
      (f * (∑ u ∈ g.support, MvPolynomial.monomial u (D (g.coeff u))) +
        g * (∑ u ∈ f.support, MvPolynomial.monomial u (D (f.coeff u)))).coeff e
    rw [mul_comm g (∑ u ∈ f.support, MvPolynomial.monomial u (D (f.coeff u))),
      hcoeff, MvPolynomial.coeff_mul, map_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcoeff, hcoeff]
    ring

lemma derivMvCoeff_coeff {σ R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (f : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (derivMvCoeff D f).coeff e = D (f.coeff e) := by
  classical
  change (∑ u ∈ f.support, MvPolynomial.monomial u (D (f.coeff u))).coeff e = _
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hc => (hc rfl).elim]
    · intro u _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he, map_zero]
    · intro u hu
      have hne : u ≠ e := fun hc => he (hc ▸ hu)
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun hc => (hne hc).elim]

lemma derivMvCoeff_C {σ R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (a : R) :
    derivMvCoeff (σ := σ) D (MvPolynomial.C a) = MvPolynomial.C (D a) := by
  classical
  ext e
  rw [derivMvCoeff_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

lemma derivMvCoeff_X {σ R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (i : σ) :
    derivMvCoeff (σ := σ) D (MvPolynomial.X i) = 0 := by
  classical
  ext e
  rw [derivMvCoeff_coeff, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs
  · exact Derivation.map_one_eq_zero D
  · exact map_zero D

/-- Chain rule for a `ℂ`-derivation `D_A` on `A` applied to `eval₂ φ x H` for any finite `σ`. -/
lemma deriv_eval₂_mvPoly {σ R A : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (D_R : Derivation ℂ R R) (D_A : Derivation ℂ A A)
    (φ : R →+* A) (hφ : ∀ r, D_A (φ r) = φ (D_R r))
    (x : σ → A) (H : MvPolynomial σ R) :
    D_A (MvPolynomial.eval₂ φ x H) =
      MvPolynomial.eval₂ φ x (derivMvCoeff D_R H) +
        ∑ i : σ, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i H) * D_A (x i) := by
  induction H using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.eval₂_C, hφ, derivMvCoeff_C, MvPolynomial.eval₂_C]
    simp
  | add H₁ H₂ h₁ h₂ =>
    rw [MvPolynomial.eval₂_add, map_add, h₁, h₂, map_add, MvPolynomial.eval₂_add]
    simp_rw [map_add, MvPolynomial.eval₂_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X H j ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivMvCoeff_X, mul_zero, zero_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have hsum : ∑ i : σ, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i (H * MvPolynomial.X j)) * D_A (x i) =
        MvPolynomial.eval₂ φ x H * D_A (x j) +
          x j * ∑ i : σ, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i H) * D_A (x i) := by
      have hterm : ∀ i : σ,
          MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i (H * MvPolynomial.X j)) * D_A (x i) =
            (if i = j then MvPolynomial.eval₂ φ x H * D_A (x j) else 0) +
              x j * (MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i H) * D_A (x i)) := fun i => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X]
        by_cases hij : i = j
        · subst hij; simp only [Pi.single_eq_same, MvPolynomial.eval₂_one, ↓reduceIte]; ring
        · have hne : j ≠ i := Ne.symm hij
          simp only [Pi.single_eq_of_ne hne, MvPolynomial.eval₂_zero, hij, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [hsum]
    ring

/-- Chain rule for `Dtilde` evaluated at `x : Fin 4 → A` with `x 0 = 1`. -/
lemma eval₂_Dtilde_eq {A : Type*} [CommRing A]
    (φ : Polynomial ℂ →+* A) (x : Fin 4 → A) (hx0 : x 0 = 1)
    (H : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    MvPolynomial.eval₂ φ x (Dtilde H) =
      MvPolynomial.eval₂ φ x (derivMvCoeff derivZ H) +
        ∑ k : Fin 4, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv k H) *
          MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X k)) := by
  induction H using MvPolynomial.induction_on with
  | C p =>
    rw [Dtilde_C, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hx0, one_mul,
      MvPolynomial.eval₂_C, derivMvCoeff_C, MvPolynomial.eval₂_C]
    simp
  | add H₁ H₂ h₁ h₂ =>
    rw [map_add, MvPolynomial.eval₂_add, h₁, h₂, map_add, MvPolynomial.eval₂_add]
    simp_rw [map_add, MvPolynomial.eval₂_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X H j ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivMvCoeff_X, mul_zero, zero_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have hsum : ∑ k : Fin 4, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv k (H * MvPolynomial.X j)) *
          MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X k)) =
        MvPolynomial.eval₂ φ x H * MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X j)) +
          x j * ∑ k : Fin 4, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv k H) *
            MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X k)) := by
      have hterm : ∀ k : Fin 4,
          MvPolynomial.eval₂ φ x (MvPolynomial.pderiv k (H * MvPolynomial.X j)) *
            MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X k)) =
            (if k = j then MvPolynomial.eval₂ φ x H * MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X j))
              else 0) +
              x j * (MvPolynomial.eval₂ φ x (MvPolynomial.pderiv k H) *
                MvPolynomial.eval₂ φ x (Dtilde (MvPolynomial.X k))) := fun k => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X]
        by_cases hkj : k = j
        · subst hkj; simp only [Pi.single_eq_same, MvPolynomial.eval₂_one, ↓reduceIte]; ring
        · have hne : j ≠ k := Ne.symm hkj
          simp only [Pi.single_eq_of_ne hne, MvPolynomial.eval₂_zero, hkj, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [hsum]
    ring

end ZDerivAndChainRule

section ChowFullSkew

/-- The 6 skew entries `a ∧ b` whose skew-matrix action is `(a · x) b - (b · x) a`. -/
def wedgeSkew {A : Type*} [CommRing A] (a b : Fin 4 → A) : Fin 6 → A
  | 0 => a 1 * b 0 - a 0 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 3 * b 0 - a 0 * b 3
  | 3 => a 2 * b 1 - a 1 * b 2
  | 4 => a 3 * b 1 - a 1 * b 3
  | 5 => a 3 * b 2 - a 2 * b 3

lemma skewVec_wedgeSkew {A : Type*} [CommRing A] (a b x : Fin 4 → A) (k : Fin 4) :
    skewVec (wedgeSkew a b) x k = (∑ j : Fin 4, a j * x j) * b k - (∑ j : Fin 4, b j * x j) * a k := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  match k with
  | 0 => dsimp only [skewVec, wedgeSkew]; ring
  | 1 => dsimp only [skewVec, wedgeSkew]; ring
  | 2 => dsimp only [skewVec, wedgeSkew]; ring
  | 3 => dsimp only [skewVec, wedgeSkew]; ring

/-- Substitute `u^{(j)} = S^{(j)} X` into all `m + 1` rows of a polynomial in `R1 (Polynomial ℂ) (m + 1)`,
yielding a polynomial in `Fin (m + 1) × Fin 6` over `ℂ[z][X₀, X₁, X₂, X₃]`. -/
noncomputable def substFullSkew (m : ℕ) :
    R1 (Polynomial ℂ) (m + 1) →+*
      MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ)) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p : Fin (m + 1) × Fin 4 =>
    skewVec (fun r : Fin 6 => MvPolynomial.X (p.1, r))
      (fun k : Fin 4 => MvPolynomial.C (MvPolynomial.X k)) p.2

private lemma substFullSkew_X (m : ℕ) (j : Fin (m + 1)) (k : Fin 4) :
    substFullSkew m (MvPolynomial.X (j, k)) =
      skewVec (fun r : Fin 6 => (MvPolynomial.X (j, r) :
          MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))))
        (fun i : Fin 4 => MvPolynomial.C (MvPolynomial.X i)) k :=
  MvPolynomial.eval₂Hom_X' _ _ (j, k)

private lemma polyZDeg_add_le {σ K : Type*} [CommSemiring K]
    (f g : MvPolynomial σ (Polynomial K)) :
    polyZDeg (f + g) ≤ max (polyZDeg f) (polyZDeg g) := by
  rw [polyZDeg_le_iff]
  intro e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le_max (coeff_natDegree_le_polyZDeg f e) (coeff_natDegree_le_polyZDeg g e))

/-- Every `s`-coefficient of `substFullSkew m F` is homogeneous of degree `(m + 1) * d` when `F` is
weighted-homogeneous of degree `d` in every row `j : Fin (m + 1)`. -/
lemma substFullSkew_coeff_isHomogeneous {m d : ℕ} {F : R1 (Polynomial ℂ) (m + 1)}
    (hF : ∀ j : Fin (m + 1), F.IsWeightedHomogeneous (rowWeight j) d)
    (e : (Fin (m + 1) × Fin 6) →₀ ℕ) :
    ((substFullSkew m F).coeff e).IsHomogeneous ((m + 1) * d) := by
  classical
  -- Show any product of `N` entries of `skewVec s X` has all `s`-coeffs homogeneous of degree `N` in `X`!
  have hskew_hom : ∀ (j : Fin (m + 1)) (k : Fin 4) (u : (Fin (m + 1) × Fin 6) →₀ ℕ),
      ((substFullSkew m (MvPolynomial.X (j, k))).coeff u).IsHomogeneous 1 := by
    intro j k u
    rw [substFullSkew_X]
    have hterm : ∀ (r : Fin 6) (i : Fin 4),
        ((MvPolynomial.X (j, r) * MvPolynomial.C (MvPolynomial.X i) :
          MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))).coeff u).IsHomogeneous 1 := by
      intro r i
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs
      · rw [mul_one]; exact MvPolynomial.isHomogeneous_X _ i
      · rw [mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    fin_cases k <;> dsimp only [skewVec]
    · exact ((hterm 0 1).add (hterm 1 2)).add (hterm 2 3)
    · have h0 := (hterm 0 0).neg
      exact (h0.add (hterm 3 2)).add (hterm 4 3)
    · exact ((hterm 1 0).neg.sub (hterm 3 1)).add (hterm 5 3)
    · exact ((hterm 2 0).neg.sub (hterm 4 1)).sub (hterm 5 2)
  have hmul_hom : ∀ {P Q : MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))}
      {d₁ d₂ : ℕ},
      (∀ u, (P.coeff u).IsHomogeneous d₁) → (∀ u, (Q.coeff u).IsHomogeneous d₂) →
      ∀ u, ((P * Q).coeff u).IsHomogeneous (d₁ + d₂) := by
    intro P Q d₁ d₂ hP hQ u
    rw [MvPolynomial.coeff_mul]
    exact (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) (d₁ + d₂)).sum_mem fun ab _ =>
      (hP ab.1).mul (hQ ab.2)
  have hpow_hom : ∀ {P : MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))}
      {d₁ : ℕ} (n : ℕ),
      (∀ u, (P.coeff u).IsHomogeneous d₁) → ∀ u, ((P ^ n).coeff u).IsHomogeneous (n * d₁) := by
    intro P d₁ n hP
    induction n with
    | zero =>
      intro u; rw [pow_zero, zero_mul, MvPolynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | succ n ih =>
      intro u; rw [pow_succ, show (n + 1) * d₁ = n * d₁ + d₁ from by ring]
      exact hmul_hom ih hP u
  -- Now sum over monomials `w ∈ F.support`!
  rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) ((m + 1) * d)).sum_mem fun w hw => ?_
  have hw_deg : ∑ p ∈ w.support, w p = (m + 1) * d := by
    have hrow : ∀ j : Fin (m + 1), ∑ p ∈ w.support, w p * rowWeight j p = d := fun j => by
      have h1 := hF j (Finsupp.mem_support_iff.mp hw)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    calc ∑ p ∈ w.support, w p
        = ∑ p ∈ w.support, w p * ∑ j : Fin (m + 1), rowWeight j p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have h1 : ∑ j : Fin (m + 1), rowWeight j p = 1 := by
              rw [Finset.sum_eq_single p.1]
              · simp [rowWeight]
              · intro j _ hne; simp [rowWeight, hne.symm]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            rw [h1, mul_one]
      _ = ∑ j : Fin (m + 1), ∑ p ∈ w.support, w p * rowWeight j p := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _j : Fin (m + 1), d := Finset.sum_congr rfl fun j _ => hrow j
      _ = (m + 1) * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : substFullSkew m (MvPolynomial.C (F.coeff w)) = MvPolynomial.C (MvPolynomial.C (F.coeff w)) :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [hC, MvPolynomial.coeff_C_mul]
  have hprod : ∀ t : Finset (Fin (m + 1) × Fin 4), ∀ u,
      ((∏ p ∈ t, substFullSkew m (MvPolynomial.X p ^ w p)).coeff u).IsHomogeneous (∑ p ∈ t, w p) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro u; rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | @insert p t hpt ih =>
      intro u; rw [Finset.prod_insert hpt, Finset.sum_insert hpt, map_pow]
      have hp : ∀ v, ((substFullSkew m (MvPolynomial.X p) ^ w p).coeff v).IsHomogeneous (w p) := by
        simpa using hpow_hom (w p) (hskew_hom p.1 p.2)
      exact hmul_hom hp ih u
  have hC_hom : (MvPolynomial.C (F.coeff w) : MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 4) (F.coeff w)
  have hres := hC_hom.mul (hprod w.support e)
  rwa [zero_add, hw_deg] at hres

/-- Every `s`-coefficient of `substFullSkew m F` has `polyZDeg ≤ polyZDeg F`. -/
lemma substFullSkew_coeff_polyZDeg_le {m : ℕ} (F : R1 (Polynomial ℂ) (m + 1))
    (e : (Fin (m + 1) × Fin 6) →₀ ℕ) :
    polyZDeg ((substFullSkew m F).coeff e) ≤ polyZDeg F := by
  classical
  -- Every entry of `skewVec s X` has `polyZDeg = 0` on all its `s`-coefficients!
  have hdeg0_mul : ∀ {P Q : MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))},
      (∀ u, polyZDeg (P.coeff u) = 0) → (∀ u, polyZDeg (Q.coeff u) = 0) →
      ∀ u, polyZDeg ((P * Q).coeff u) = 0 := by
    intro P Q hP hQ u
    rw [MvPolynomial.coeff_mul]
    have hsum : ∀ s : Finset (((Fin (m + 1) × Fin 6) →₀ ℕ) × ((Fin (m + 1) × Fin 6) →₀ ℕ)),
        polyZDeg (∑ ab ∈ s, P.coeff ab.1 * Q.coeff ab.2) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [polyZDeg]
      | @insert ab s hab ih =>
        rw [Finset.sum_insert hab]
        have hadd := polyZDeg_add_le (P.coeff ab.1 * Q.coeff ab.2) (∑ xy ∈ s, P.coeff xy.1 * Q.coeff xy.2)
        have hmul_le : polyZDeg (P.coeff ab.1 * Q.coeff ab.2) ≤ 0 := by
          by_cases h1 : P.coeff ab.1 = 0
          · simp [h1, polyZDeg]
          · by_cases h2 : Q.coeff ab.2 = 0
            · simp [h2, polyZDeg]
            · rw [polyZDeg_mul h1 h2, hP ab.1, hQ ab.2]
        omega
    exact hsum _
  have hskew0 : ∀ (p : Fin (m + 1) × Fin 4) (u : (Fin (m + 1) × Fin 6) →₀ ℕ),
      polyZDeg ((substFullSkew m (MvPolynomial.X p)).coeff u) = 0 := by
    intro ⟨j, k⟩ u
    rw [substFullSkew_X]
    have hterm : ∀ (r : Fin 6) (i : Fin 4),
        polyZDeg ((MvPolynomial.X (j, r) * MvPolynomial.C (MvPolynomial.X i) :
          MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))).coeff u) = 0 := by
      intro r i
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs
      · rw [mul_one, polyZDeg]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ => ?_)
        rw [MvPolynomial.coeff_X]; split_ifs <;> simp
      · simp [polyZDeg]
    have hadd0 : ∀ {a b : MvPolynomial (Fin 4) (Polynomial ℂ)},
        polyZDeg a = 0 → polyZDeg b = 0 → polyZDeg (a + b) = 0 := fun {a b} ha hb => by
      have := polyZDeg_add_le a b; omega
    have hneg0 : ∀ {a : MvPolynomial (Fin 4) (Polynomial ℂ)},
        polyZDeg a = 0 → polyZDeg (-a) = 0 := fun {a} ha => by
      rw [polyZDeg] at ha ⊢
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ => ?_)
      rw [MvPolynomial.coeff_neg, Polynomial.natDegree_neg]
      by_cases hv : v ∈ a.support
      · exact le_trans (Finset.le_sup (f := fun w => (a.coeff w).natDegree) hv) (le_of_eq ha)
      · rw [Finsupp.notMem_support_iff.mp hv, Polynomial.natDegree_zero]
    have hsub0 : ∀ {a b : MvPolynomial (Fin 4) (Polynomial ℂ)},
        polyZDeg a = 0 → polyZDeg b = 0 → polyZDeg (a - b) = 0 := fun ha hb => by
      rw [sub_eq_add_neg]; exact hadd0 ha (hneg0 hb)
    fin_cases k <;> dsimp only [skewVec]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact hadd0 (hadd0 (hterm 0 1) (hterm 1 2)) (hterm 2 3)
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_neg]
      exact hadd0 (hadd0 (hneg0 (hterm 0 0)) (hterm 3 2)) (hterm 4 3)
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg]
      exact hadd0 (hsub0 (hneg0 (hterm 1 0)) (hterm 3 1)) (hterm 5 3)
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg]
      exact hsub0 (hsub0 (hneg0 (hterm 2 0)) (hterm 4 1)) (hterm 5 2)
  have hpow0 : ∀ (p : Fin (m + 1) × Fin 4) (n : ℕ) (u),
      polyZDeg ((substFullSkew m (MvPolynomial.X p ^ n)).coeff u) = 0 := by
    intro p n
    induction n with
    | zero =>
      intro u; rw [pow_zero, map_one, MvPolynomial.coeff_one]
      split_ifs
      · rw [show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
          polyZDeg_C, Polynomial.natDegree_one]
      · simp [polyZDeg]
    | succ n ih =>
      intro u; rw [pow_succ, map_mul]; exact hdeg0_mul ih (hskew0 p) u
  have hprod0 : ∀ (w : (Fin (m + 1) × Fin 4) →₀ ℕ) (t : Finset (Fin (m + 1) × Fin 4)) (u),
      polyZDeg ((∏ p ∈ t, substFullSkew m (MvPolynomial.X p ^ w p)).coeff u) = 0 := by
    intro w t
    induction t using Finset.induction_on with
    | empty =>
      intro u; rw [Finset.prod_empty, MvPolynomial.coeff_one]
      split_ifs
      · rw [show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
          polyZDeg_C, Polynomial.natDegree_one]
      · simp [polyZDeg]
    | @insert p t hpt ih =>
      intro u; rw [Finset.prod_insert hpt]; exact hdeg0_mul (hpow0 p (w p)) ih u
  -- Sum over `w ∈ F.support`
  conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hsum_le : ∀ s : Finset ((Fin (m + 1) × Fin 4) →₀ ℕ), (∀ w ∈ s, w ∈ F.support) →
      polyZDeg (∑ w ∈ s, (substFullSkew m (MvPolynomial.monomial w (F.coeff w))).coeff e) ≤ polyZDeg F := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [polyZDeg]
    | @insert w s hws ih =>
      rw [Finset.sum_insert hws]
      refine le_trans (polyZDeg_add_le _ _) (max_le ?_ (ih fun v hv => hs v (Finset.mem_insert_of_mem hv)))
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hC : substFullSkew m (MvPolynomial.C (F.coeff w)) = MvPolynomial.C (MvPolynomial.C (F.coeff w)) :=
        MvPolynomial.eval₂Hom_C _ _ _
      rw [hC, MvPolynomial.coeff_C_mul]
      by_cases hp0 : (∏ p ∈ w.support, substFullSkew m (MvPolynomial.X p ^ w p)).coeff e = 0
      · rw [hp0, mul_zero]; simp [polyZDeg]
      · have hCw_ne : (MvPolynomial.C (F.coeff w) : MvPolynomial (Fin 4) (Polynomial ℂ)) ≠ 0 :=
          fun h0 => Finsupp.mem_support_iff.mp (hs w (Finset.mem_insert_self w s))
            (MvPolynomial.C_eq_zero.mp h0)
        rw [polyZDeg_mul hCw_ne hp0, polyZDeg_C, hprod0 w w.support e, add_zero, polyZDeg]
        exact Finset.le_sup (f := fun v => (F.coeff v).natDegree) (hs w (Finset.mem_insert_self w s))
  exact hsum_le F.support fun w hw => hw

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Every `s`-coefficient of `substFullSkew m (chowForm h𝔭 hdim)` lies in `𝔭`! -/
lemma substFullSkew_chowForm_coeff_mem
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (e : (Fin (m + 1) × Fin 6) →₀ ℕ) :
    (substFullSkew m (chowForm h𝔭 hdim)).coeff e ∈ 𝔭 := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  -- Map `MvPolynomial (Fin 4) (Polynomial ℂ) →+* FuncField 𝔭` via `xiProj 𝔭`
  let evXi : MvPolynomial (Fin 4) (Polynomial ℂ) →+* FuncField 𝔭 :=
    MvPolynomial.eval₂Hom (algebraMap (Polynomial ℂ) (FuncField 𝔭)) (xiProj 𝔭)
  -- Show `(MvPolynomial.map evXi) (substFullSkew m (chowForm h𝔭 hdim)) = 0` via `phiChow`!
  let liftPhi : MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) →+*
      MvPolynomial (Fin (m + 1) × Fin 6) (FuncField 𝔭) :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun p : Fin (m + 1) × Fin 3 =>
      skewVec (fun r : Fin 6 => MvPolynomial.X (p.1, r))
        (fun k : Fin 4 => MvPolynomial.C (xiProj 𝔭 k)) p.2.succ
  have hcomp : (MvPolynomial.map evXi).comp (substFullSkew m) =
      liftPhi.comp (phiChow 𝔭 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [substFullSkew, liftPhi, evXi]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
        phiChow, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) (FuncField 𝔭)
          (MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭)),
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
    · rintro ⟨j, r⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substFullSkew_X]
      have hskew_ev : (MvPolynomial.map evXi)
          (skewVec (fun q : Fin 6 => (MvPolynomial.X (j, q) :
              MvPolynomial (Fin (m + 1) × Fin 6) (MvPolynomial (Fin 4) (Polynomial ℂ))))
            (fun k : Fin 4 => MvPolynomial.C (MvPolynomial.X k)) r) =
          skewVec (fun q : Fin 6 => MvPolynomial.X (j, q))
            (fun k : Fin 4 => MvPolynomial.C (xiProj 𝔭 k)) r := by
        have hX_map : ∀ q : Fin 6, (MvPolynomial.map evXi)
            (MvPolynomial.X (R := MvPolynomial (Fin 4) (Polynomial ℂ)) (j, q)) =
              MvPolynomial.X (j, q) :=
          fun q => MvPolynomial.map_X evXi (j, q)
        have hC_map : ∀ k : Fin 4, (MvPolynomial.map evXi)
            (MvPolynomial.C (σ := Fin (m + 1) × Fin 6) (MvPolynomial.X k)) =
              MvPolynomial.C (xiProj 𝔭 k) := fun k => by
          rw [MvPolynomial.map_C]
          exact congr_arg MvPolynomial.C (MvPolynomial.eval₂Hom_X' _ _ k)
        match r with
        | 0 => dsimp only [skewVec]; simp only [map_add, map_mul, hX_map, hC_map]
        | 1 => dsimp only [skewVec]; simp only [map_add, map_neg, map_mul, hX_map, hC_map]
        | 2 => dsimp only [skewVec]; simp only [map_add, map_sub, map_neg, map_mul, hX_map, hC_map]
        | 3 => dsimp only [skewVec]; simp only [map_sub, map_neg, map_mul, hX_map, hC_map]
      rw [hskew_ev]
      refine Fin.cases ?_ (fun i => ?_) r
      · rw [phiChow, MvPolynomial.aeval_X, Fin.cases_zero, linForm, map_neg, map_sum]
        have hdot := skewVec_dot_self (fun q : Fin 6 => (MvPolynomial.X (j, q) :
          MvPolynomial (Fin (m + 1) × Fin 6) (FuncField 𝔭)))
          (fun k : Fin 4 => MvPolynomial.C (xiProj 𝔭 k))
        rw [Fin.sum_univ_succ, show xiProj 𝔭 0 = 1 from rfl, map_one, mul_one] at hdot
        have hsum_eq : ∑ i : Fin 3, liftPhi (MvPolynomial.X (j, i) * MvPolynomial.C (xiAff 𝔭 i)) =
            ∑ i : Fin 3, skewVec (fun q : Fin 6 => MvPolynomial.X (j, q))
              (fun k : Fin 4 => MvPolynomial.C (xiProj 𝔭 k)) i.succ * MvPolynomial.C (xiProj 𝔭 i.succ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [liftPhi]
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
          rfl
        rw [hsum_eq]
        linear_combination hdot
      · rw [phiChow, MvPolynomial.aeval_X, Fin.cases_succ]
        dsimp only [liftPhi]
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  have hzero : (MvPolynomial.map evXi) (substFullSkew m (chowForm h𝔭 hdim)) = 0 := by
    have h1 := RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      (phiChow_eq_zero_iff_dvd h𝔭 hdim (chowForm h𝔭 hdim)).mpr dvd_rfl, map_zero] at h1
    exact h1
  have hce := congr_arg (fun p : MvPolynomial (Fin (m + 1) × Fin 6) (FuncField 𝔭) => p.coeff e) hzero
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hce
  -- `evXi G = 0` for homogeneous `G` implies `G ∈ 𝔭`!
  have hG_hom := substFullSkew_coeff_isHomogeneous (chowForm_isWeightedHomogeneous h𝔭 hdim) e
  exact (eval₂_xiProj_eq_zero_iff h𝔭 hG_hom).mp hce

end ChowFullSkew

section ChowGenProof

/-- `Dtilde` increases homogeneous degree by `1`: if `G` is homogeneous of degree `d`, then
`Dtilde G` is homogeneous of degree `d + 1`. -/
lemma Dtilde_isHomogeneous {d : ℕ} {G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hG : G.IsHomogeneous d) : (Dtilde G).IsHomogeneous (d + 1) := by
  classical
  have hX_hom : ∀ k : Fin 4, (Dtilde (MvPolynomial.X k)).IsHomogeneous 2 := fun k => by
    have hX0 := MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)
    have hX1 := MvPolynomial.isHomogeneous_X (Polynomial ℂ) (1 : Fin 4)
    have hX2 := MvPolynomial.isHomogeneous_X (Polynomial ℂ) (2 : Fin 4)
    have hX3 := MvPolynomial.isHomogeneous_X (Polynomial ℂ) (3 : Fin 4)
    match k with
    | 0 => rw [Dtilde_X0]; exact MvPolynomial.isHomogeneous_zero _ _ _
    | 1 =>
      rw [Dtilde_X1]
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (1 : Fin 4) ^ 2).IsHomogeneous 2 := by
        simpa using hX1.pow 2
      have h2 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) * MvPolynomial.X 2).IsHomogeneous 2 :=
        hX0.mul hX2
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (Polynomial.C (1 / 12 : ℂ))).mul (h1.sub h2)
    | 2 =>
      rw [Dtilde_X2]
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (1 : Fin 4) * MvPolynomial.X 2).IsHomogeneous 2 :=
        hX1.mul hX2
      have h2 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) * MvPolynomial.X 3).IsHomogeneous 2 :=
        hX0.mul hX3
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (Polynomial.C (1 / 3 : ℂ))).mul (h1.sub h2)
    | 3 =>
      rw [Dtilde_X3]
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (1 : Fin 4) * MvPolynomial.X 3).IsHomogeneous 2 :=
        hX1.mul hX3
      have h2 : (MvPolynomial.X (R := Polynomial ℂ) (2 : Fin 4) ^ 2).IsHomogeneous 2 := by
        simpa using hX2.pow 2
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (Polynomial.C (1 / 2 : ℂ))).mul (h1.sub h2)
  have hpow_hom : ∀ (k : Fin 4) (n : ℕ), (Dtilde (MvPolynomial.X k ^ n)).IsHomogeneous (n + 1) := by
    intro k n
    induction n with
    | zero => rw [pow_zero, Derivation.map_one_eq_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) k ^ n).IsHomogeneous n := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) k).pow n
      have h2 := h1.mul (hX_hom k)
      have h3 := (MvPolynomial.isHomogeneous_X (Polynomial ℂ) k).mul ih
      rw [show 1 + (n + 1) = n + 2 from by omega] at h3
      exact h2.add h3
  have hprod_hom : ∀ (w : Fin 4 →₀ ℕ) (t : Finset (Fin 4)),
      (Dtilde (∏ k ∈ t, MvPolynomial.X k ^ w k)).IsHomogeneous ((∑ k ∈ t, w k) + 1) := by
    intro w t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Derivation.map_one_eq_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    | @insert k t hkt ih =>
      rw [Finset.prod_insert hkt, Finset.sum_insert hkt, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hp1 : (MvPolynomial.X (R := Polynomial ℂ) k ^ w k).IsHomogeneous (w k) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) k).pow (w k)
      have hp2 : (∏ i ∈ t, MvPolynomial.X (R := Polynomial ℂ) i ^ w i).IsHomogeneous (∑ i ∈ t, w i) := by
        clear ih hkt
        induction t using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) (Polynomial ℂ)
        | @insert j s hjs ihs =>
          rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
          have hj : (MvPolynomial.X (R := Polynomial ℂ) j ^ w j).IsHomogeneous (w j) := by
            simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) j).pow (w j)
          exact hj.mul ihs
      have ha := hp1.mul ih
      have hb := hp2.mul (hpow_hom k (w k))
      rw [show w k + ((∑ i ∈ t, w i) + 1) = w k + (∑ i ∈ t, w i) + 1 from by omega] at ha
      rw [show (∑ i ∈ t, w i) + (w k + 1) = w k + (∑ i ∈ t, w i) + 1 from by omega] at hb
      exact ha.add hb
  rw [G.as_sum, map_sum]
  refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) (d + 1)).sum_mem fun w hw => ?_
  have hw_deg : ∑ k ∈ w.support, w k = d := by
    have h1 := hG (Finsupp.mem_support_iff.mp hw)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, Finsupp.prod, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Dtilde_C]
  have hp_hom : (∏ k ∈ w.support, MvPolynomial.X (R := Polynomial ℂ) k ^ w k).IsHomogeneous d := by
    have h := hprod_hom w w.support
    clear h
    rw [← hw_deg]
    induction w.support using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) (Polynomial ℂ)
    | @insert j s hjs ihs =>
      rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
      have hj : (MvPolynomial.X (R := Polynomial ℂ) j ^ w j).IsHomogeneous (w j) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) j).pow (w j)
      exact hj.mul ihs
  have h1 := (MvPolynomial.isHomogeneous_C (Fin 4) (G.coeff w)).mul (hprod_hom w w.support)
  rw [zero_add, hw_deg] at h1
  have hX0C : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) * MvPolynomial.C (derivZ (G.coeff w))).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).mul
      (MvPolynomial.isHomogeneous_C (Fin 4) (derivZ (G.coeff w)))
  have h2 := hp_hom.mul hX0C
  exact h1.add h2

/-- If a `ℂ`-derivation `D_L` on a `ℂ`-algebra `L` containing `FuncField 𝔭` via an injective ring
hom `ι` extends `derivZ` and matches `Dtilde (X k)` on `ι (xiProj 𝔭 k)`, then `𝔭` is
`Dtilde`-invariant. -/
private lemma dtilde_mem_of_deriv_eq
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))} (h𝔭 : AdmissiblePrime 𝔭)
    {L : Type*} [CommRing L] [Algebra ℂ L]
    (ι : FuncField 𝔭 →+* L) (hι : Function.Injective ι)
    (D_L : Derivation ℂ L L)
    (hD_z : ∀ p : Polynomial ℂ,
      D_L (ι (algebraMap (Polynomial ℂ) (FuncField 𝔭) p)) =
        ι (algebraMap (Polynomial ℂ) (FuncField 𝔭) (derivZ p)))
    (hD_xi : ∀ k : Fin 4,
      D_L (ι (xiProj 𝔭 k)) =
        MvPolynomial.eval₂ (ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)))
          (fun j => ι (xiProj 𝔭 j)) (Dtilde (MvPolynomial.X k))) :
    ∀ H ∈ 𝔭, Dtilde H ∈ 𝔭 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  intro H hH
  rw [← MvPolynomial.sum_homogeneousComponent H, map_sum]
  refine 𝔭.sum_mem fun d _ => ?_
  set G := MvPolynomial.homogeneousComponent d H
  have hG_mem : G ∈ 𝔭 := h𝔭.isHomog H hH d
  have hG_hom : G.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d H
  have hDG_hom : (Dtilde G).IsHomogeneous (d + 1) := Dtilde_isHomogeneous hG_hom
  refine (eval₂_xiProj_eq_zero_iff h𝔭 hDG_hom).mp ?_
  have hzero : MvPolynomial.eval₂ (algebraMap (Polynomial ℂ) (FuncField 𝔭)) (xiProj 𝔭) G = 0 :=
    (eval₂_xiProj_eq_zero_iff h𝔭 hG_hom).mpr hG_mem
  have hzeroL : MvPolynomial.eval₂ (ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)))
      (fun j => ι (xiProj 𝔭 j)) G = 0 := by
    rw [← MvPolynomial.hom_eval₂, hzero, map_zero]
  have hD0 : D_L (MvPolynomial.eval₂ (ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)))
      (fun j => ι (xiProj 𝔭 j)) G) = 0 := by
    rw [hzeroL, map_zero]
  rw [deriv_eval₂_mvPoly derivZ D_L (ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)))
    (fun p => hD_z p) (fun j => ι (xiProj 𝔭 j)) G] at hD0
  have hξ0 : ι (xiProj 𝔭 0) = 1 := by rw [show xiProj 𝔭 0 = 1 from rfl, map_one]
  have hDG_L : MvPolynomial.eval₂ (ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)))
      (fun j => ι (xiProj 𝔭 j)) (Dtilde G) = 0 := by
    rw [eval₂_Dtilde_eq _ _ hξ0 G]
    simp_rw [← hD_xi]
    exact hD0
  rw [← MvPolynomial.hom_eval₂] at hDG_L
  exact hι (hDG_L.trans (map_zero ι).symm)

/-- Chain rule for applying `Dtilde` coefficientwise to `substFullSkew m F` and evaluating at `(ξ, S)`. -/
private lemma eval_derivMvCoeff_Dtilde_substFullSkew {m : ℕ} {A : Type*} [CommRing A]
    (φ : Polynomial ℂ →+* A) (ξ : Fin 4 → A) (hξ0 : ξ 0 = 1) (S : Fin (m + 1) → Fin 6 → A)
    (F : R1 (Polynomial ℂ) (m + 1)) :
    let evX : MvPolynomial (Fin 4) (Polynomial ℂ) →+* A := MvPolynomial.eval₂Hom φ ξ
    let w : Fin 4 → A := fun k => evX (Dtilde (MvPolynomial.X k))
    let u : Fin (m + 1) × Fin 4 → A := fun p => skewVec (S p.1) ξ p.2
    MvPolynomial.eval₂ evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
        (derivMvCoeff Dtilde (substFullSkew m F)) =
      MvPolynomial.eval₂ φ u (derivMvCoeff derivZ F) +
        ∑ p : Fin (m + 1) × Fin 4,
          MvPolynomial.eval₂ φ u (MvPolynomial.pderiv p F) * skewVec (S p.1) w p.2 := by
  classical
  intro evX w u
  have hev_subst : ∀ G : R1 (Polynomial ℂ) (m + 1),
      MvPolynomial.eval₂ evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2) (substFullSkew m G) =
        MvPolynomial.eval₂ φ u G := by
    intro G
    change ((MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)).comp
      (substFullSkew m)) G = MvPolynomial.eval₂Hom φ u G
    refine RingHom.congr_fun ?_ G
    apply MvPolynomial.ringHom_ext
    · intro p
      dsimp only [substFullSkew, evX]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    · rintro ⟨j, k⟩
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', substFullSkew_X]
      have h1 : ∀ r : Fin 6, MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
          (MvPolynomial.X (j, r)) = S j r := fun r => MvPolynomial.eval₂Hom_X' _ _ _
      have h2 : ∀ i : Fin 4, MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
          (MvPolynomial.C (MvPolynomial.X i)) = ξ i := fun i => by
        rw [MvPolynomial.eval₂Hom_C]; exact MvPolynomial.eval₂Hom_X' _ _ _
      match k with
      | 0 => dsimp only [u, skewVec]; simp only [map_add, map_mul, h1, h2]
      | 1 => dsimp only [u, skewVec]; simp only [map_add, map_neg, map_mul, h1, h2]
      | 2 => dsimp only [u, skewVec]; simp only [map_add, map_sub, map_neg, map_mul, h1, h2]
      | 3 => dsimp only [u, skewVec]; simp only [map_sub, map_neg, map_mul, h1, h2]
  have hev_deriv_X : ∀ p : Fin (m + 1) × Fin 4,
      MvPolynomial.eval₂ evX (fun q : Fin (m + 1) × Fin 6 => S q.1 q.2)
        (derivMvCoeff Dtilde (substFullSkew m (MvPolynomial.X p))) = skewVec (S p.1) w p.2 := by
    rintro ⟨j, k⟩
    rw [substFullSkew_X]
    have hterm : ∀ (r : Fin 6) (i : Fin 4),
        MvPolynomial.eval₂ evX (fun q : Fin (m + 1) × Fin 6 => S q.1 q.2)
          (derivMvCoeff Dtilde (MvPolynomial.X (j, r) * MvPolynomial.C (MvPolynomial.X i))) =
            S j r * w i := fun r i => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivMvCoeff_X, derivMvCoeff_C,
        mul_zero, add_zero, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
    fin_cases k <;> dsimp only [skewVec] <;>
      simp only [map_add, map_sub, map_neg, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
        MvPolynomial.eval₂_neg, hterm]
  induction F using MvPolynomial.induction_on with
  | C p =>
    have hC : substFullSkew m (MvPolynomial.C p) = MvPolynomial.C (MvPolynomial.C p) :=
      MvPolynomial.eval₂Hom_C _ _ p
    rw [hC, derivMvCoeff_C, Dtilde_C, MvPolynomial.eval₂_C, map_mul,
      show evX (MvPolynomial.X 0) = 1 from by rw [MvPolynomial.eval₂Hom_X', hξ0],
      one_mul, show evX (MvPolynomial.C (derivZ p)) = φ (derivZ p) from MvPolynomial.eval₂Hom_C _ _ _,
      derivMvCoeff_C, MvPolynomial.eval₂_C]
    simp
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, MvPolynomial.eval₂_add, h₁, h₂, map_add, MvPolynomial.eval₂_add]
    simp_rw [map_add, MvPolynomial.eval₂_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X F q ih =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hev_subst F, hev_subst (MvPolynomial.X q),
      hev_deriv_X q, ih, MvPolynomial.eval₂_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivMvCoeff_X, mul_zero, zero_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have hsum : ∑ p : Fin (m + 1) × Fin 4,
          MvPolynomial.eval₂ φ u (MvPolynomial.pderiv p (F * MvPolynomial.X q)) * skewVec (S p.1) w p.2 =
        MvPolynomial.eval₂ φ u F * skewVec (S q.1) w q.2 +
          u q * ∑ p : Fin (m + 1) × Fin 4,
            MvPolynomial.eval₂ φ u (MvPolynomial.pderiv p F) * skewVec (S p.1) w p.2 := by
      have hterm : ∀ p : Fin (m + 1) × Fin 4,
          MvPolynomial.eval₂ φ u (MvPolynomial.pderiv p (F * MvPolynomial.X q)) * skewVec (S p.1) w p.2 =
            (if p = q then MvPolynomial.eval₂ φ u F * skewVec (S q.1) w q.2 else 0) +
              u q * (MvPolynomial.eval₂ φ u (MvPolynomial.pderiv p F) * skewVec (S p.1) w p.2) := fun p => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        by_cases hpq : p = q
        · subst hpq; simp only [Pi.single_eq_same, MvPolynomial.eval₂_one, ↓reduceIte]; ring
        · have hne : q ≠ p := Ne.symm hpq
          simp only [Pi.single_eq_of_ne hne, MvPolynomial.eval₂_zero, hpq, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ q]
      simp
    rw [hsum]
    ring

/-- Extracting the `X r` (`r = 0, 1, 2`) coefficient of `(S a) · b` in `MvPolynomial (Fin 6) Ω`. -/
private lemma coeff_single_skewVec_dot {Ω : Type*} [CommRing Ω] (a b : Fin 4 → Ω) (i : Fin 3) :
    (∑ k : Fin 4,
      skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) Ω))
        (fun j => MvPolynomial.C (a j)) k * MvPolynomial.C (b k)).coeff
        (Finsupp.single (Fin.castLE (by omega : 3 ≤ 6) i) 1) =
      a i.succ * b 0 - a 0 * b i.succ := by
  have hexp : ∑ k : Fin 4,
      skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) Ω))
        (fun j => MvPolynomial.C (a j)) k * MvPolynomial.C (b k) =
      MvPolynomial.X 0 * MvPolynomial.C (a 1 * b 0 - a 0 * b 1) +
      MvPolynomial.X 1 * MvPolynomial.C (a 2 * b 0 - a 0 * b 2) +
      MvPolynomial.X 2 * MvPolynomial.C (a 3 * b 0 - a 0 * b 3) +
      MvPolynomial.X 3 * MvPolynomial.C (a 2 * b 1 - a 1 * b 2) +
      MvPolynomial.X 4 * MvPolynomial.C (a 3 * b 1 - a 1 * b 3) +
      MvPolynomial.X 5 * MvPolynomial.C (a 3 * b 2 - a 2 * b 3) := by
    rw [Fin.sum_univ_four]
    dsimp only [skewVec]
    simp only [map_sub, map_mul]
    ring
  rw [hexp]
  have hc : ∀ (r t : Fin 6) (c : Ω),
      (MvPolynomial.X r * MvPolynomial.C c : MvPolynomial (Fin 6) Ω).coeff (Finsupp.single t 1) =
        if r = t then c else 0 := fun r t c => by
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hiff : Finsupp.single r 1 = Finsupp.single t 1 ↔ r = t := by
      constructor
      · intro h
        have h1 := DFunLike.congr_fun h r
        simp only [Finsupp.single_eq_same] at h1
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at h1
        exact one_ne_zero h1
      · rintro rfl; rfl
    by_cases h : r = t
    · simp [h]
    · simp [h, mt hiff.mp h]
  match i with
  | 0 => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, Fin.castLE]; norm_num
  | 1 => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, Fin.castLE]; norm_num
  | 2 => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, Fin.castLE]; norm_num

/-- If a linear splitting `P = C c * ∏_σ (∑_k X_k β_σ(k))` (`c ≠ 0`, `β` injective, `β σ 0 = 1`)
has zero directional derivative at `u = S β_{σ₀}` in direction `S v` (`v 0 = 0`), then `v = 0`! -/
private lemma eq_zero_of_pderiv_splitProd_dot_skew_eq_zero
    {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : Ω} (hc : c ≠ 0) {β : ι → Fin 4 → Ω}
    (hβ0 : ∀ σ, β σ 0 = 1) (hβ_inj : Function.Injective β)
    (σ₀ : ι) {v : Fin 4 → Ω} (hv0 : v 0 = 0)
    (hzero : ∑ k : Fin 4,
      MvPolynomial.eval₂ MvPolynomial.C
        (skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) Ω))
          (fun j => MvPolynomial.C (β σ₀ j)))
        (MvPolynomial.pderiv k
          (MvPolynomial.C c * ∏ σ : ι, ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.C (β σ j))) *
        skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) Ω))
          (fun j => MvPolynomial.C (v j)) k = 0) :
    ∀ k : Fin 4, v k = 0 := by
  let s : Fin 6 → MvPolynomial (Fin 6) Ω := MvPolynomial.X
  let u0 : Fin 4 → MvPolynomial (Fin 6) Ω := skewVec s (fun j => MvPolynomial.C (β σ₀ j))
  let dv : Fin 4 → MvPolynomial (Fin 6) Ω := skewVec s (fun j => MvPolynomial.C (v j))
  let ev : MvPolynomial (Fin 4) Ω →+* MvPolynomial (Fin 6) Ω := MvPolynomial.eval₂Hom MvPolynomial.C u0
  let δ : MvPolynomial (Fin 4) Ω → MvPolynomial (Fin 6) Ω := fun Q =>
    ∑ k : Fin 4, ev (MvPolynomial.pderiv k Q) * dv k
  have hδ_mul : ∀ Q₁ Q₂, δ (Q₁ * Q₂) = ev Q₁ * δ Q₂ + ev Q₂ * δ Q₁ := fun Q₁ Q₂ => by
    dsimp only [δ]
    simp_rw [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  let L : ι → MvPolynomial (Fin 4) Ω := fun σ => ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.C (β σ j)
  have hP_split : MvPolynomial.C c * ∏ σ : ι, L σ =
      (MvPolynomial.C c * ∏ σ ∈ Finset.univ.erase σ₀, L σ) * L σ₀ := by
    rw [← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ σ₀)]
    ring
  have hev_L : ∀ σ : ι, ev (L σ) = ∑ j : Fin 4, u0 j * MvPolynomial.C (β σ j) := fun σ => by
    dsimp only [ev, L]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
  have hev_L0 : ev (L σ₀) = 0 := by
    rw [hev_L σ₀]
    exact skewVec_dot_self s (fun j => MvPolynomial.C (β σ₀ j))
  have hδ_L0 : δ (L σ₀) = ∑ k : Fin 4, dv k * MvPolynomial.C (β σ₀ k) := by
    dsimp only [δ, L]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : MvPolynomial.pderiv k (∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.C (β σ₀ j)) =
        MvPolynomial.C (β σ₀ k) := by
      rw [map_sum]
      have hterm : ∀ j : Fin 4,
          MvPolynomial.pderiv k (MvPolynomial.X j * MvPolynomial.C (β σ₀ j)) =
            if j = k then MvPolynomial.C (β σ₀ k) else 0 := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, zero_add,
          MvPolynomial.pderiv_X]
        by_cases hjk : j = k
        · subst hjk; simp [Pi.single_eq_same]
        · simp [hjk]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp
    rw [hp, MvPolynomial.eval₂Hom_C, mul_comm]
  have hprod_zero :
      MvPolynomial.C c * (∏ σ ∈ Finset.univ.erase σ₀, ev (L σ)) * δ (L σ₀) = 0 := by
    have h0 : δ (MvPolynomial.C c * ∏ σ : ι, L σ) = 0 := hzero
    rw [hP_split, hδ_mul, hev_L0, zero_mul, add_zero, map_mul, MvPolynomial.eval₂Hom_C,
      map_prod] at h0
    exact h0
  have hfac_ne : MvPolynomial.C c * ∏ σ ∈ Finset.univ.erase σ₀, ev (L σ) ≠ 0 := by
    refine mul_ne_zero (fun h0 => hc (MvPolynomial.C_eq_zero.mp h0)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun σ hσ => ?_
    have hne_σ : σ ≠ σ₀ := Finset.ne_of_mem_erase hσ
    have hβ_ne : β σ ≠ β σ₀ := fun h => hne_σ (hβ_inj h)
    have hex_i : ∃ i : Fin 3, β σ i.succ ≠ β σ₀ i.succ := by
      by_contra hall; push Not at hall
      apply hβ_ne; ext k
      refine Fin.cases ?_ (fun i => hall i) k
      rw [hβ0 σ, hβ0 σ₀]
    obtain ⟨i, hi⟩ := hex_i
    intro h0
    have hcoef := congr_arg
      (fun p : MvPolynomial (Fin 6) Ω => p.coeff (Finsupp.single (Fin.castLE (by omega : 3 ≤ 6) i) 1)) h0
    rw [hev_L σ, coeff_single_skewVec_dot (β σ₀) (β σ) i, hβ0 σ, hβ0 σ₀, mul_one, one_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoef
    exact hi (sub_eq_zero.mp hcoef).symm
  have hδ0 : δ (L σ₀) = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hfac_ne
  intro k
  refine Fin.cases hv0 (fun i => ?_) k
  have hcoef := congr_arg
    (fun p : MvPolynomial (Fin 6) Ω => p.coeff (Finsupp.single (Fin.castLE (by omega : 3 ≤ 6) i) 1)) hδ0
  rw [hδ_L0, coeff_single_skewVec_dot v (β σ₀) i, hβ0 σ₀, hv0, mul_one, zero_mul, sub_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoef
  exact hcoef

/-- `pderiv k` on the last row commutes with `evalRowsLtOmega`. -/
private lemma pderiv_evalRowsLtOmega_last {m : ℕ} (k : Fin 4)
    (F : R1 (Polynomial ℂ) (m + 1)) :
    MvPolynomial.pderiv k (evalRowsLtOmega (Polynomial ℂ) m F) =
      evalRowsLtOmega (Polynomial ℂ) m (MvPolynomial.pderiv (Fin.last m, k) F) := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    rw [evalRowsLtOmega_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X F p ih =>
    rcases p with ⟨j, r⟩
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, ih]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [evalRowsLtOmega_X_last, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      by_cases hkr : r = k
      · subst hkr
        simp [Pi.single_eq_same]
      · have hne : (Fin.last m, r) ≠ (Fin.last m, k) := fun h => hkr (Prod.mk.inj h).2
        rw [Pi.single_eq_of_ne hkr, Pi.single_eq_of_ne hne, map_zero]
    · rw [evalRowsLtOmega_X_castSucc, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
      have hne : (j'.castSucc, r) ≠ (Fin.last m, k) := fun h =>
        (Fin.castSucc_ne_last j') (Prod.mk.inj h).1
      rw [Pi.single_eq_of_ne hne, map_zero]

/-- `MvPolynomial.pderiv p` viewed as a `ℂ`-derivation on `R1 (Polynomial ℂ) m`. -/
private noncomputable def pderivC {m : ℕ} (p : Fin m × Fin 4) :
    Derivation ℂ (R1 (Polynomial ℂ) m) (R1 (Polynomial ℂ) m) where
  toFun f := MvPolynomial.pderiv p f
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply,
      IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (R1 (Polynomial ℂ) m),
      MvPolynomial.algebraMap_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvPolynomial.pderiv_C, mul_zero, add_zero]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' f g := Derivation.leibniz _ f g

/-- Opaque helper for `skewVec` under `MvPolynomial.C`. -/
private lemma skewVec_C {σ R : Type*} [CommRing R] (s : Fin 6 → R) (v : Fin 4 → R) (k : Fin 4) :
    skewVec (fun r => (MvPolynomial.C (s r) : MvPolynomial σ R))
      (fun i => MvPolynomial.C (v i)) k = MvPolynomial.C (skewVec s v k) := by
  match k with
  | 0 => dsimp only [skewVec]; simp only [map_add, map_mul]
  | 1 => dsimp only [skewVec]; simp only [map_add, map_neg, map_mul]
  | 2 => dsimp only [skewVec]; simp only [map_add, map_sub, map_neg, map_mul]
  | 3 => dsimp only [skewVec]; simp only [map_sub, map_neg, map_mul]

/-- Opaque helper for `skewVec` under `MvPolynomial.map`. -/
private lemma skewVec_mvMap {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Fin 6 → MvPolynomial σ R) (v : Fin 4 → MvPolynomial σ R) (k : Fin 4) :
    MvPolynomial.map f (skewVec s v k) =
      skewVec (fun r => MvPolynomial.map f (s r))
        (fun i => MvPolynomial.map f (v i)) k := by
  match k with
  | 0 => dsimp only [skewVec]; simp only [map_add, map_mul]
  | 1 => dsimp only [skewVec]; simp only [map_add, map_neg, map_mul]
  | 2 => dsimp only [skewVec]; simp only [map_add, map_sub, map_neg, map_mul]
  | 3 => dsimp only [skewVec]; simp only [map_sub, map_neg, map_mul]

/-- Evaluating a finite sum of derivations at an element. -/
private lemma deriv_finset_sum_apply {R A ι : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (t : Finset ι) (f : ι → Derivation R A A) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2000000 in
/-- Main Chow-generator theorem: for any admissible prime `𝔭 ⊂ ℂ[z][X₀, X₁, X₂, X₃]` of dimension
`m` that is NOT `Dtilde`-invariant, there exists a nonzero homogeneous `G ∈ 𝔭` of degree
`(m + 1) * chowDeg h𝔭 hdim` with `polyZDeg G ≤ polyZDeg (chowForm h𝔭 hdim)` and `Dtilde G ∉ 𝔭`. -/
theorem exists_chowGen_Dtilde_not_mem
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (hnotinv : ¬ ∀ H ∈ 𝔭, Dtilde H ∈ 𝔭) :
    ∃ G : MvPolynomial (Fin 4) (Polynomial ℂ),
      G ∈ 𝔭 ∧ G ≠ 0 ∧ G.IsHomogeneous ((m + 1) * chowDeg h𝔭 hdim) ∧
      polyZDeg G ≤ polyZDeg (chowForm h𝔭 hdim) ∧ Dtilde G ∉ 𝔭 := by
  classical
  by_contra hno
  push Not at hno
  -- Every `s`-coefficient `G_e` of `substFullSkew m (chowForm h𝔭 hdim)` has `Dtilde G_e ∈ 𝔭`!
  have hall_D : ∀ e : (Fin (m + 1) × Fin 6) →₀ ℕ,
      Dtilde ((substFullSkew m (chowForm h𝔭 hdim)).coeff e) ∈ 𝔭 := fun e => by
    set G := (substFullSkew m (chowForm h𝔭 hdim)).coeff e
    by_cases hG0 : G = 0
    · rw [hG0, map_zero]; exact 𝔭.zero_mem
    · exact hno G (substFullSkew_chowForm_coeff_mem h𝔭 hdim e) hG0
        (substFullSkew_coeff_isHomogeneous (chowForm_isWeightedHomogeneous h𝔭 hdim) e)
        (substFullSkew_coeff_polyZDeg_le (chowForm h𝔭 hdim) e)
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have hfin : letI : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have hsep : letI : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      Algebra.IsSeparable (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  have hemb_C : ∀ c : ℂ, embE1 h𝔭 hdim (algebraMap ℂ (E1 (Polynomial ℂ) m) c) =
      algebraMap ℂ (L1 𝔭 m) c := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m),
      IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (R1 (Polynomial ℂ) m),
      MvPolynomial.algebraMap_eq, embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply ℂ (S1 𝔭 m) (L1 𝔭 m),
      IsScalarTower.algebraMap_apply ℂ (FuncField 𝔭) (S1 𝔭 m),
      IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (FuncField 𝔭),
      MvPolynomial.algebraMap_eq]
    rfl
  -- Lift `z d/dz` and `∂/∂u_{j, 0}` from `E1` to `L1 𝔭 m` via `exists_deriv_ext_of_ringHom`
  obtain ⟨D_z, hD_z⟩ := exists_deriv_ext_of_ringHom (embE1 h𝔭 hdim) hemb_C hfin hsep
    (derivFrac (derivMvCoeff derivZ))
  have hD_u_ex : ∀ j : Fin m, ∃ D_j : Derivation ℂ (L1 𝔭 m) (L1 𝔭 m),
      ∀ a : E1 (Polynomial ℂ) m,
        D_j (embE1 h𝔭 hdim a) =
          embE1 h𝔭 hdim (derivFrac (pderivC (j, (0 : Fin 4))) a) :=
    fun j => exists_deriv_ext_of_ringHom (embE1 h𝔭 hdim) hemb_C hfin hsep
      (derivFrac (pderivC (j, (0 : Fin 4))))
  let D_u : Fin m → Derivation ℂ (L1 𝔭 m) (L1 𝔭 m) := fun j => Classical.choose (hD_u_ex j)
  have hD_u : ∀ (j : Fin m) (a : E1 (Polynomial ℂ) m),
      D_u j (embE1 h𝔭 hdim a) =
        embE1 h𝔭 hdim (derivFrac (pderivC (j, (0 : Fin 4))) a) :=
    fun j => Classical.choose_spec (hD_u_ex j)
  -- Set up `ι : FuncField 𝔭 ↪ L1 𝔭 m`, `φ_zL`, `ξL`, `wL`, `uL`, `e0`
  let ι : FuncField 𝔭 →+* L1 𝔭 m := algebraMap (FuncField 𝔭) (L1 𝔭 m)
  have hι_inj : Function.Injective ι := by
    change Function.Injective (algebraMap (FuncField 𝔭) (L1 𝔭 m))
    rw [IsScalarTower.algebraMap_eq (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
    exact (IsFractionRing.injective (S1 𝔭 m) (L1 𝔭 m)).comp
      (MvPolynomial.C_injective (Fin m × Fin 3) (FuncField 𝔭))
  let φ_zL : Polynomial ℂ →+* L1 𝔭 m := ι.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭))
  have hφ_zL_eq : ∀ p : Polynomial ℂ,
      φ_zL p = algebraMap (E1 (Polynomial ℂ) m) (L1 𝔭 m)
        (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.C p)) := fun p => by
    change ι (algebraMap (Polynomial ℂ) (FuncField 𝔭) p) =
      embE1 h𝔭 hdim (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.C p))
    rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
    rfl
  let ξL : Fin 4 → L1 𝔭 m := fun k => ι (xiProj 𝔭 k)
  have hξL0 : ξL 0 = 1 := by dsimp only [ξL]; rw [show xiProj 𝔭 0 = 1 from rfl, map_one]
  let wL : Fin 4 → L1 𝔭 m := fun k => MvPolynomial.eval₂ φ_zL ξL (Dtilde (MvPolynomial.X k))
  have hwL0 : wL 0 = 0 := by dsimp only [wL]; rw [Dtilde_X0, MvPolynomial.eval₂_zero]
  let uL : Fin m → Fin 4 → L1 𝔭 m := fun j k =>
    algebraMap (E1 (Polynomial ℂ) m) (L1 𝔭 m)
      (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.X (j, k)))
  have huL_dot : ∀ j : Fin m, ∑ k : Fin 4, uL j k * ξL k = 0 := fun j => by
    rw [Fin.sum_univ_succ, hξL0, mul_one]
    have h0 : uL j 0 = -(∑ i : Fin 3, uL j i.succ * ξL i.succ) := by
      change embE1 h𝔭 hdim (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.X (j, 0))) = _
      rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_X, Fin.cases_zero, linForm,
        map_neg, map_sum]
      refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_mul]
      refine congr_arg₂ (· * ·) ?_ rfl
      change _ = embE1 h𝔭 hdim
        (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.X (j, i.succ)))
      rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_X, Fin.cases_succ]
    rw [h0, neg_add_cancel]
  let e0 : Fin 4 → L1 𝔭 m := fun k => if k = 0 then 1 else 0
  -- Combined derivation `D_L1` on `L1 𝔭 m` matching `derivZ` on `ℂ[z]` and `S^{(j)} w` on rows `j < m`!
  let D_L1 : Derivation ℂ (L1 𝔭 m) (L1 𝔭 m) :=
    D_z + ∑ j : Fin m, (-(∑ k : Fin 4, uL j k * wL k)) • D_u j
  have hDL1_z : ∀ p : Polynomial ℂ, D_L1 (φ_zL p) = φ_zL (derivZ p) := fun p => by
    rw [hφ_zL_eq p, hφ_zL_eq (derivZ p)]
    change D_z (embE1 h𝔭 hdim _) + (∑ j : Fin m, (-(∑ k : Fin 4, uL j k * wL k)) • D_u j)
      (embE1 h𝔭 hdim _) = embE1 h𝔭 hdim _
    rw [hD_z, derivFrac_algebraMap, derivMvCoeff_C, deriv_finset_sum_apply]
    have hsum0 : ∑ j : Fin m, ((-(∑ k : Fin 4, uL j k * wL k)) • D_u j)
        (embE1 h𝔭 hdim
          (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.C p))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_apply, hD_u, derivFrac_algebraMap]
      change _ * embE1 h𝔭 hdim (algebraMap _ _ (MvPolynomial.pderiv (j, 0) (MvPolynomial.C p))) = 0
      rw [MvPolynomial.pderiv_C, map_zero, map_zero, mul_zero]
    rw [hsum0, add_zero]
  have hDL1_u : ∀ (j : Fin m) (k : Fin 4),
      D_L1 (uL j k) = skewVec (wedgeSkew e0 (uL j)) wL k := fun j k => by
    have hskew : skewVec (wedgeSkew e0 (uL j)) wL k =
        if k = 0 then -(∑ r : Fin 4, uL j r * wL r) else 0 := by
      rw [skewVec_wedgeSkew]
      have he0w : ∑ r : Fin 4, e0 r * wL r = 0 := by
        rw [Fin.sum_univ_four]; simp [e0, hwL0]
      rw [he0w, zero_mul, zero_sub]
      by_cases hk : k = 0
      · subst hk; simp [e0]
      · simp [e0, hk]
    rw [hskew]
    change D_z (embE1 h𝔭 hdim _) + (∑ j' : Fin m, (-(∑ r : Fin 4, uL j' r * wL r)) • D_u j')
      (embE1 h𝔭 hdim _) = _
    rw [hD_z, derivFrac_algebraMap, derivMvCoeff_X, map_zero, map_zero,
      zero_add, deriv_finset_sum_apply]
    have hterm : ∀ j' : Fin m,
        ((-(∑ r : Fin 4, uL j' r * wL r)) • D_u j')
          (embE1 h𝔭 hdim
            (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.X (j, k)))) =
          if j' = j ∧ k = 0 then -(∑ r : Fin 4, uL j r * wL r) else 0 := fun j' => by
      rw [smul_apply, hD_u, derivFrac_algebraMap]
      change _ * embE1 h𝔭 hdim (algebraMap _ _ (MvPolynomial.pderiv (j', 0) (MvPolynomial.X (j, k)))) = _
      rw [MvPolynomial.pderiv_X]
      by_cases hcond : j' = j ∧ k = 0
      · rcases hcond with ⟨rfl, rfl⟩
        simp [Pi.single_eq_same]
      · have hne : (j, k) ≠ (j', (0 : Fin 4)) := fun h =>
          hcond ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2⟩
        simp [Pi.single_eq_of_ne hne, hcond]
    simp_rw [hterm]
    by_cases hk : k = 0
    · subst hk
      simp only [and_true, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp
    · simp [hk]
  -- Move to `A := MvPolynomial (Fin 6) (L1 𝔭 m)` with row `m` = generic `S^{(m)}`
  let A := MvPolynomial (Fin 6) (L1 𝔭 m)
  let D_A : Derivation ℂ A A := derivMvCoeff D_L1
  let φ_A : Polynomial ℂ →+* A := MvPolynomial.C.comp φ_zL
  let ξA : Fin 4 → A := fun k => MvPolynomial.C (ξL k)
  let wA : Fin 4 → A := fun k => MvPolynomial.C (wL k)
  let S : Fin (m + 1) → Fin 6 → A :=
    Fin.lastCases MvPolynomial.X (fun j r => MvPolynomial.C (wedgeSkew e0 (uL j) r))
  let uA : Fin (m + 1) × Fin 4 → A := fun p => skewVec (S p.1) ξA p.2
  have huA_cast : ∀ (j : Fin m) (k : Fin 4), uA (j.castSucc, k) = MvPolynomial.C (uL j k) := fun j k => by
    dsimp only [uA, S, ξA]
    rw [Fin.lastCases_castSucc, skewVec_C, skewVec_wedgeSkew]
    have he0ξ : ∑ r : Fin 4, e0 r * ξL r = 1 := by
      rw [Fin.sum_univ_four]; simp [e0, hξL0]
    rw [he0ξ, huL_dot j, one_mul, zero_mul, sub_zero]
  have huA_last : ∀ k : Fin 4, uA (Fin.last m, k) = skewVec MvPolynomial.X ξA k := fun k => by
    dsimp only [uA, S]; rw [Fin.lastCases_last]
  -- Both `eval₂ φ_A uA F_𝔭` and `eval₂ evX S (derivMvCoeff Dtilde (substFullSkew m F_𝔭))` vanish!
  let evX : MvPolynomial (Fin 4) (Polynomial ℂ) →+* A := MvPolynomial.eval₂Hom φ_A ξA
  have hevX_mem : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)},
      H.IsHomogeneous d → H ∈ 𝔭 → evX H = 0 := fun {_ H} hHd hH => by
    dsimp only [evX, φ_A, ξA]
    rw [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.hom_eval₂ H φ_zL MvPolynomial.C ξL,
      ← MvPolynomial.hom_eval₂ H (algebraMap (Polynomial ℂ) (FuncField 𝔭)) ι (xiProj 𝔭),
      (eval₂_xiProj_eq_zero_iff h𝔭 hHd).mpr hH, map_zero, map_zero]
  have hev_F0 : MvPolynomial.eval₂ φ_A uA (chowForm h𝔭 hdim) = 0 := by
    have hsubst : MvPolynomial.eval₂ evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
        (substFullSkew m (chowForm h𝔭 hdim)) = MvPolynomial.eval₂ φ_A uA (chowForm h𝔭 hdim) := by
      change ((MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)).comp
        (substFullSkew m)) (chowForm h𝔭 hdim) = MvPolynomial.eval₂Hom φ_A uA (chowForm h𝔭 hdim)
      refine RingHom.congr_fun ?_ (chowForm h𝔭 hdim)
      apply MvPolynomial.ringHom_ext
      · intro p; dsimp only [substFullSkew, evX]
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      · rintro ⟨j, k⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', substFullSkew_X]
        have h1 : ∀ r : Fin 6, MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
            (MvPolynomial.X (j, r)) = S j r := fun r => MvPolynomial.eval₂Hom_X' _ _ _
        have h2 : ∀ i : Fin 4, MvPolynomial.eval₂Hom evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
            (MvPolynomial.C (MvPolynomial.X i)) = ξA i := fun i => by
          rw [MvPolynomial.eval₂Hom_C]; exact MvPolynomial.eval₂Hom_X' _ _ _
        match k with
        | 0 => dsimp only [uA, skewVec]; simp only [map_add, map_mul, h1, h2]
        | 1 => dsimp only [uA, skewVec]; simp only [map_add, map_neg, map_mul, h1, h2]
        | 2 => dsimp only [uA, skewVec]; simp only [map_add, map_sub, map_neg, map_mul, h1, h2]
        | 3 => dsimp only [uA, skewVec]; simp only [map_sub, map_neg, map_mul, h1, h2]
    rw [← hsubst, MvPolynomial.eval₂_eq']
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hevX_mem (substFullSkew_coeff_isHomogeneous (chowForm_isWeightedHomogeneous h𝔭 hdim) e)
      (substFullSkew_chowForm_coeff_mem h𝔭 hdim e), zero_mul]
  have hDF0 : MvPolynomial.eval₂ evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
      (derivMvCoeff Dtilde (substFullSkew m (chowForm h𝔭 hdim))) = 0 := by
    rw [MvPolynomial.eval₂_eq']
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [derivMvCoeff_coeff,
      hevX_mem (Dtilde_isHomogeneous (substFullSkew_coeff_isHomogeneous (chowForm_isWeightedHomogeneous h𝔭 hdim) e))
        (hall_D e), zero_mul]
  -- Subtract `D_A (eval₂ φ_A uA F_𝔭) = 0` from `hDF0`!
  have hDA_F0 : D_A (MvPolynomial.eval₂ φ_A uA (chowForm h𝔭 hdim)) = 0 := by rw [hev_F0, map_zero]
  rw [deriv_eval₂_mvPoly derivZ D_A φ_A
    (fun p => by dsimp only [D_A, φ_A]; rw [RingHom.comp_apply, derivMvCoeff_C, hDL1_z]; rfl)
    uA (chowForm h𝔭 hdim)] at hDA_F0
  have hDtilde_exp := eval_derivMvCoeff_Dtilde_substFullSkew φ_A ξA
    (by dsimp only [ξA]; rw [hξL0, map_one]) S (chowForm h𝔭 hdim)
  dsimp only at hDtilde_exp
  change MvPolynomial.eval₂ evX (fun p : Fin (m + 1) × Fin 6 => S p.1 p.2)
      (derivMvCoeff Dtilde (substFullSkew m (chowForm h𝔭 hdim))) =
    MvPolynomial.eval₂ φ_A uA (derivMvCoeff derivZ (chowForm h𝔭 hdim)) +
      ∑ p : Fin (m + 1) × Fin 4,
        MvPolynomial.eval₂ φ_A uA (MvPolynomial.pderiv p (chowForm h𝔭 hdim)) *
          skewVec (S p.1) (fun k => evX (Dtilde (MvPolynomial.X k))) p.2 at hDtilde_exp
  rw [hDF0] at hDtilde_exp
  -- Note `evX (Dtilde (X k)) = wA k`
  have hwA_eq : ∀ k : Fin 4, evX (Dtilde (MvPolynomial.X k)) = wA k := fun k => by
    dsimp only [evX, φ_A, ξA, wA, wL]
    rw [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.hom_eval₂ _ φ_zL MvPolynomial.C ξL]
  let vL : Fin 4 → L1 𝔭 m := fun k => wL k - D_L1 (ξL k)
  have hvL0 : vL 0 = 0 := by dsimp only [vL]; rw [hwL0, hξL0, Derivation.map_one_eq_zero, sub_self]
  have hrow_diff : ∀ p : Fin (m + 1) × Fin 4,
      skewVec (S p.1) (fun k => evX (Dtilde (MvPolynomial.X k))) p.2 - D_A (uA p) =
        Fin.lastCases (skewVec MvPolynomial.X (fun i => MvPolynomial.C (vL i)) p.2)
          (fun _ => 0) p.1 := by
    rintro ⟨j, k⟩
    simp_rw [hwA_eq]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.lastCases_last, huA_last]
      dsimp only [S]
      rw [Fin.lastCases_last]
      have hD_skew : D_A (skewVec MvPolynomial.X ξA k) =
          skewVec MvPolynomial.X (fun i => MvPolynomial.C (D_L1 (ξL i))) k := by
        have hterm : ∀ (r : Fin 6) (i : Fin 4),
            D_A (MvPolynomial.X r * MvPolynomial.C (ξL i)) =
              MvPolynomial.X r * MvPolynomial.C (D_L1 (ξL i)) := fun r i => by
          dsimp only [D_A]
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivMvCoeff_X, derivMvCoeff_C,
            mul_zero, add_zero]
        fin_cases k <;> dsimp only [skewVec, ξA] <;>
          simp only [map_add, map_sub, map_neg, hterm]
      rw [hD_skew]
      fin_cases k <;> dsimp only [skewVec, wA, vL] <;> simp only [MvPolynomial.C_sub] <;> ring
    · rw [Fin.lastCases_castSucc, huA_cast]
      dsimp only [D_A, S, wA]
      rw [Fin.lastCases_castSucc, derivMvCoeff_C, hDL1_u j' k, skewVec_C, sub_self]
  have hlast_sum : ∑ k : Fin 4,
      MvPolynomial.eval₂ φ_A uA (MvPolynomial.pderiv (Fin.last m, k) (chowForm h𝔭 hdim)) *
        skewVec MvPolynomial.X (fun i => MvPolynomial.C (vL i)) k = 0 := by
    have hsub : ∑ p : Fin (m + 1) × Fin 4,
        MvPolynomial.eval₂ φ_A uA (MvPolynomial.pderiv p (chowForm h𝔭 hdim)) *
          (skewVec (S p.1) (fun k => evX (Dtilde (MvPolynomial.X k))) p.2 - D_A (uA p)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 := congr_arg₂ (· - ·) hDtilde_exp.symm hDA_F0
      simp only [sub_self] at h1
      rw [← h1]
      ring
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hsub
    have hlt0 : ∑ j : Fin m, ∑ k : Fin 4,
        MvPolynomial.eval₂ φ_A uA (MvPolynomial.pderiv (j.castSucc, k) (chowForm h𝔭 hdim)) *
          (skewVec (S j.castSucc) (fun i => evX (Dtilde (MvPolynomial.X i))) k -
            D_A (uA (j.castSucc, k))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [hrow_diff (j.castSucc, k), Fin.lastCases_castSucc, mul_zero]
    rw [hlt0, zero_add] at hsub
    simpa only [hrow_diff (Fin.last m, _), Fin.lastCases_last] using hsub
  -- Map via `σ₀ : L1 𝔭 m →ₐ[E1] Omega` and apply `chowForm_splits` + `eq_zero_of_pderiv_splitProd_dot_skew_eq_zero`!
  have : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := hfin
  let σ₀ : L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m := IsAlgClosed.lift
  have hmap_eval : ∀ G : R1 (Polynomial ℂ) (m + 1),
      MvPolynomial.map σ₀.toRingHom (MvPolynomial.eval₂ φ_A uA G) =
        MvPolynomial.eval₂ MvPolynomial.C
          (skewVec MvPolynomial.X (fun i => MvPolynomial.C (betaPoint h𝔭 hdim σ₀ i)))
          (evalRowsLtOmega (Polynomial ℂ) m G) := by
    intro G
    change ((MvPolynomial.map σ₀.toRingHom).comp (MvPolynomial.eval₂Hom φ_A uA)) G =
      ((MvPolynomial.eval₂Hom MvPolynomial.C
        (skewVec MvPolynomial.X (fun i => MvPolynomial.C (betaPoint h𝔭 hdim σ₀ i)))).comp
          (evalRowsLtOmega (Polynomial ℂ) m).toRingHom) G
    refine RingHom.congr_fun ?_ G
    apply MvPolynomial.ringHom_ext
    · intro p
      change MvPolynomial.map σ₀.toRingHom (MvPolynomial.eval₂ φ_A uA (MvPolynomial.C p)) =
        MvPolynomial.eval₂ MvPolynomial.C _ (evalRowsLtOmega (Polynomial ℂ) m (MvPolynomial.C p))
      rw [evalRowsLtOmega_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      dsimp only [φ_A]
      rw [RingHom.comp_apply, MvPolynomial.map_C, hφ_zL_eq p]
      change MvPolynomial.C (σ₀ (algebraMap (E1 (Polynomial ℂ) m) (L1 𝔭 m)
        (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.C p)))) = _
      rw [σ₀.commutes,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m),
        IsScalarTower.algebraMap_apply (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m)]
      rfl
    · rintro ⟨j, k⟩
      change MvPolynomial.map σ₀.toRingHom (MvPolynomial.eval₂ φ_A uA (MvPolynomial.X (j, k))) =
        MvPolynomial.eval₂ MvPolynomial.C _ (evalRowsLtOmega (Polynomial ℂ) m (MvPolynomial.X (j, k)))
      rw [MvPolynomial.eval₂_X]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [evalRowsLtOmega_X_last, MvPolynomial.eval₂_X, huA_last, skewVec_mvMap]
        have hX : ∀ r : Fin 6, MvPolynomial.map σ₀.toRingHom (MvPolynomial.X r) = MvPolynomial.X r :=
          fun r => MvPolynomial.map_X _ r
        have hC : ∀ i : Fin 4, MvPolynomial.map σ₀.toRingHom (ξA i) =
            MvPolynomial.C (betaPoint h𝔭 hdim σ₀ i) := fun i => by
          dsimp only [ξA, ξL, ι]
          rw [MvPolynomial.map_C]
          refine congr_arg MvPolynomial.C ?_
          refine Fin.cases ?_ (fun r => rfl) i
          rw [show xiProj 𝔭 0 = 1 from rfl, map_one, map_one]; rfl
        simp_rw [hX, hC]
      · rw [evalRowsLtOmega_X_castSucc, MvPolynomial.eval₂_C, huA_cast, MvPolynomial.map_C]
        dsimp only [uL]
        change MvPolynomial.C (σ₀ (algebraMap (E1 (Polynomial ℂ) m) (L1 𝔭 m)
          (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (MvPolynomial.X (j', k))))) = _
        rw [σ₀.commutes,
          IsScalarTower.algebraMap_apply (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m)]
  have hmap_zero := congr_arg (MvPolynomial.map σ₀.toRingHom) hlast_sum
  rw [map_zero, map_sum] at hmap_zero
  have hΩ_zero : ∑ k : Fin 4,
      MvPolynomial.eval₂ MvPolynomial.C
        (skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) (Omega (Polynomial ℂ) m)))
          (fun j => MvPolynomial.C (betaPoint h𝔭 hdim σ₀ j)))
        (MvPolynomial.pderiv k
          (MvPolynomial.C (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) (chowLead h𝔭 hdim)) *
            ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m),
              ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.C (betaPoint h𝔭 hdim σ j))) *
        skewVec (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) (Omega (Polynomial ℂ) m)))
          (fun j => MvPolynomial.C (σ₀ (vL j))) k = 0 := by
    rw [← splitProd, ← chowForm_splits h𝔭 hdim]
    rw [← hmap_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, pderiv_evalRowsLtOmega_last, ← hmap_eval, skewVec_mvMap]
    refine congr_arg (_ * ·) ?_
    have hX : ∀ r : Fin 6, MvPolynomial.map σ₀.toRingHom (MvPolynomial.X r) = MvPolynomial.X r :=
      fun r => MvPolynomial.map_X _ r
    have hC : ∀ i : Fin 4, MvPolynomial.map σ₀.toRingHom (MvPolynomial.C (σ := Fin 6) (vL i)) =
        MvPolynomial.C (σ₀ (vL i)) := fun i => MvPolynomial.map_C σ₀.toRingHom (vL i)
    simp_rw [hX, hC]
  have hc_ne : algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) (chowLead h𝔭 hdim) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m)]
    intro h0
    have h1 := (algebraMap (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m)).injective
      (h0.trans (map_zero _).symm)
    exact chowLead_ne_zero h𝔭 hdim
      (IsFractionRing.injective (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m)
        (h1.trans (map_zero _).symm))
  have hβ_inj : Function.Injective (betaPoint h𝔭 hdim) := fun σ₁ σ₂ h =>
    betaPoint_injective h𝔭 hdim (funext fun i => congr_fun h i.succ)
  have hv_σ : ∀ k : Fin 4, σ₀ (vL k) = 0 :=
    eq_zero_of_pderiv_splitProd_dot_skew_eq_zero hc_ne (fun _ => rfl) hβ_inj σ₀
      (by rw [hvL0, map_zero]) hΩ_zero
  have hv0 : ∀ k : Fin 4, vL k = 0 := fun k => σ₀.injective ((hv_σ k).trans (map_zero _).symm)
  have hinv : ∀ H ∈ 𝔭, Dtilde H ∈ 𝔭 :=
    dtilde_mem_of_deriv_eq h𝔭 ι hι_inj D_L1 hDL1_z fun k =>
      (sub_eq_zero.mp (hv0 k)).symm
  exact hnotinv hinv

end ChowGenProof

end Nesterenko1996.ZeroEst
