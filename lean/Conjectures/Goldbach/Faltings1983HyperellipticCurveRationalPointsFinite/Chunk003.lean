import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk002

-- FaltInfinity
section
open Polynomial
namespace DotFaltingsInfinity
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ]
theorem aeval_valuation_eq_pow_natDegree (v : Valuation F Γ)
    (hK : ∀ a : K, a ≠ 0 → v (algebraMap K F a) = 1) {x : F}
    (hx : 1 < v x) {p : K[X]} (hp : p ≠ 0) :
    v (aeval x p) = v x ^ p.natDegree := by
  classical
  let n := p.natDegree
  let f : ℕ → F := fun i => algebraMap K F (p.coeff i) * x ^ i
  have hf : ∀ i ∈ p.support, v (f i) = v x ^ i := by
    intro i hi
    dsimp [f]
    rw [v.map_mul, hK _ (Polynomial.mem_support_iff.mp hi), v.map_pow, one_mul]
  have hn : n ∈ p.support := Polynomial.mem_support_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hvx : 0 < v x := zero_lt_one.trans hx
  have hrest : v (∑ i ∈ p.support.erase n, f i) < v x ^ n := by
    refine v.map_sum_lt' (pow_pos hvx _) ?_
    intro i hi
    rw [hf i (Finset.mem_of_mem_erase hi)]
    apply (pow_right_strictMono₀ hx)
    exact lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi)
  have hsum : aeval x p = ∑ i ∈ p.support, f i := by
    nth_rewrite 1 [p.as_sum_support_C_mul_X_pow]
    simp [f]
  rw [hsum, ← Finset.sum_erase_add _ _ hn, ← hf n hn]
  rw [← hf n hn] at hrest
  exact v.map_add_eq_of_lt_right hrest
theorem ratFunc_valuation_eq_zpow_intDegree (v : Valuation F Γ)
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (hK : ∀ a : K, a ≠ 0 → v (algebraMap K F a) = 1)
    (hx : 1 < v (algebraMap (RatFunc K) F RatFunc.X)) {p : RatFunc K} (hp : p ≠ 0) :
    v (algebraMap (RatFunc K) F p) =
      (v (algebraMap (RatFunc K) F RatFunc.X)) ^ p.intDegree := by
  let x := algebraMap (RatFunc K) F RatFunc.X
  have ha (P : K[X]) : aeval x P =
      algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) P) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K (RatFunc K) F) RatFunc.X P
  have hmain (P : K[X]) (hP : P ≠ 0) :
      v (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) P)) =
        v x ^ P.natDegree := by
    rw [← ha]
    exact aeval_valuation_eq_pow_natDegree v hK hx hP
  conv_lhs =>
    rw [← RatFunc.num_div_denom p, map_div₀, v.map_div,
      hmain _ (RatFunc.num_ne_zero hp), hmain _ (RatFunc.denom_ne_zero p)]
  change v x ^ p.num.natDegree / v x ^ p.denom.natDegree =
    v x ^ ((p.num.natDegree : ℤ) - p.denom.natDegree)
  rw [zpow_natCast_sub_natCast₀ (ne_of_gt (zero_lt_one.trans hx))]
end DotFaltingsInfinity
end

-- FaltInfinityNormalForm
section
namespace DotFaltingsInfinity
variable {K F Γ : Type*} [Field K] [Field F] [Algebra (RatFunc K) F]
  [LinearOrderedCommGroupWithZero Γ]
theorem normalized_square_of_normal_form (v : Valuation F Γ) {t : Γ} (ht : 1 < t)
    (hRat : ∀ a : RatFunc K, a ≠ 0 → v (algebraMap (RatFunc K) F a) = t ^ a.intDegree)
    {y : F} {d : ℤ} (hd : Odd d) (hy : v y ^ (2 : ℕ) = t ^ d)
    {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    v (algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) ^ (2 : ℕ) =
      max (t ^ (2 * a.intDegree)) (t ^ (d + 2 * b.intDegree)) := by
  have ha2 : v (algebraMap (RatFunc K) F a) ^ (2 : ℕ) = t ^ (2 * a.intDegree) := by
    rw [hRat a ha, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hb2 : v (algebraMap (RatFunc K) F b * y) ^ (2 : ℕ) = t ^ (d + 2 * b.intDegree) := by
    rw [v.map_mul, mul_pow, hy, hRat b hb, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (ne_of_gt (zero_lt_one.trans ht))]
    congr 1; ring
  have hne : v (algebraMap (RatFunc K) F a) ≠
      v (algebraMap (RatFunc K) F b * y) := by
    intro hh
    have he := (zpow_right_strictMono₀ ht).injective (ha2.symm.trans ((congrArg (fun u : Γ => u ^ (2 : ℕ)) hh).trans hb2))
    obtain ⟨u, rfl⟩ := hd
    omega
  rw [v.map_add_of_distinct_val hne, max_pow_of_nonneg zero_le zero_le, ha2, hb2]
theorem normal_form_infinity_integral_iff (v : Valuation F Γ)
    {t : Γ} (ht : 1 < t)
    (hRat : ∀ a : RatFunc K, a ≠ 0 → v (algebraMap (RatFunc K) F a) = t ^ a.intDegree)
    {y : F} {d : ℤ} (hd : Odd d) (hy : v y ^ (2 : ℕ) = t ^ d)
    (a b : RatFunc K) :
    v (algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) ≤ 1 ↔
      (a = 0 ∨ 2 * a.intDegree ≤ 0) ∧ (b = 0 ∨ d + 2 * b.intDegree ≤ 0) := by
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp
    · have hb2 : v (algebraMap (RatFunc K) F b * y) ^ (2 : ℕ) = t ^ (d + 2 * b.intDegree) := by
        rw [v.map_mul, mul_pow, hy, hRat b hb, ← zpow_natCast, ← zpow_mul,
          ← zpow_add₀ (ne_of_gt (zero_lt_one.trans ht))]
        congr 1; ring
      simp only [map_zero, zero_add, hb2, hb, false_or, true_or, true_and, zpow_le_one_iff_right₀ ht]
  · by_cases hb : b = 0
    · subst b
      have ha2 : v (algebraMap (RatFunc K) F a) ^ (2 : ℕ) = t ^ (2 * a.intDegree) := by
        rw [hRat a ha, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      simp [ha, ha2, zpow_le_one_iff_right₀ ht]
    · rw [normalized_square_of_normal_form v ht hRat hd hy ha hb, max_le_iff]
      simp [ha, hb, zpow_le_one_iff_right₀ ht]
end DotFaltingsInfinity
end

-- FaltTrimGenus
section
namespace DotFaltingsInfinity
variable {K F Γ Δ : Type*} [Field K] [Field F] [Algebra K F]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
theorem valuationSubring_eq_of_pole
    (v : Valuation F Γ) (w : Valuation F Δ)
    (hvK : ∀ a : K, a ≠ 0 → v (algebraMap K F a) = 1)
    (hwK : ∀ a : K, a ≠ 0 → w (algebraMap K F a) = 1)
    (hvx : 1 < v (algebraMap (RatFunc K) F RatFunc.X))
    (hwx : 1 < w (algebraMap (RatFunc K) F RatFunc.X))
    {d : ℤ} (hd : Odd d) {r : RatFunc K} (hr : r ≠ 0) (hrd : r.intDegree = d)
    (y : F) (hy : y ^ (2 : ℕ) = algebraMap (RatFunc K) F r)
    (hNF : ∀ z : F, ∃ a b : RatFunc K,
      z = algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) :
    v.valuationSubring = w.valuationSubring := by
  have hvRat := fun a ha => ratFunc_valuation_eq_zpow_intDegree v hvK hvx (p := a) ha
  have hwRat := fun a ha => ratFunc_valuation_eq_zpow_intDegree w hwK hwx (p := a) ha
  have hvy :
      v y ^ (2 : ℕ) = v (algebraMap (RatFunc K) F RatFunc.X) ^ d := by
    rw [← v.map_pow, hy, hvRat r hr, hrd]
  have hwy :
      w y ^ (2 : ℕ) = w (algebraMap (RatFunc K) F RatFunc.X) ^ d := by
    rw [← w.map_pow, hy, hwRat r hr, hrd]
  ext z
  obtain ⟨a, b, rfl⟩ := hNF z
  change v (algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) ≤ 1 ↔
    w (algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) ≤ 1
  rw [normal_form_infinity_integral_iff v hvx hvRat hd hvy,
    normal_form_infinity_integral_iff w hwx hwRat hd hwy]
theorem valuationSubring_eq_of_pole_of_contains_constants
    (V W : ValuationSubring F)
    (hVK : ∀ a : K, algebraMap K F a ∈ V)
    (hWK : ∀ a : K, algebraMap K F a ∈ W)
    (hVx : algebraMap (RatFunc K) F RatFunc.X ∉ V)
    (hWx : algebraMap (RatFunc K) F RatFunc.X ∉ W)
    {d : ℤ} (hd : Odd d) {r : RatFunc K} (hr : r ≠ 0) (hrd : r.intDegree = d)
    (y : F) (hy : y ^ (2 : ℕ) = algebraMap (RatFunc K) F r)
    (hNF : ∀ z : F, ∃ a b : RatFunc K,
      z = algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y) :
    V = W := by
  have hconst (R : ValuationSubring F) (hRK : ∀ a : K, algebraMap K F a ∈ R)
      (a : K) (ha : a ≠ 0) : R.valuation (algebraMap K F a) = 1 := by
    have h1 := (R.valuation_le_one_iff _).mpr (hRK a)
    have h2 := (R.valuation_le_one_iff _).mpr (hRK a⁻¹)
    refine le_antisymm h1 ?_
    calc
      1 = R.valuation (algebraMap K F a * algebraMap K F a⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
      _ = R.valuation (algebraMap K F a) * R.valuation (algebraMap K F a⁻¹) := by
        rw [map_mul]
      _ ≤ R.valuation (algebraMap K F a) * 1 := by gcongr
      _ = _ := mul_one _
  have hVx' : 1 < V.valuation (algebraMap (RatFunc K) F RatFunc.X) :=
    lt_of_not_ge (fun h => hVx ((V.valuation_le_one_iff _).mp h))
  have hWx' : 1 < W.valuation (algebraMap (RatFunc K) F RatFunc.X) :=
    lt_of_not_ge (fun h => hWx ((W.valuation_le_one_iff _).mp h))
  have h := valuationSubring_eq_of_pole V.valuation W.valuation (hconst V hVK)
    (hconst W hWK) hVx' hWx' hd hr hrd y hy hNF
  ext z
  rw [← V.valuation_le_one_iff, ← W.valuation_le_one_iff]
  exact SetLike.ext_iff.mp h z
end DotFaltingsInfinity
end

-- FaltModel
section
open Polynomial
noncomputable section
namespace FaltModel
variable {K : Type*} [Field K]
def radicand (d : ℕ) (c : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (X ^ d + C c)
theorem intDegree_radicand (d : ℕ) (c : K) :
    (radicand d c).intDegree = (d : ℤ) := by
  rw [radicand, RatFunc.intDegree_polynomial, natDegree_X_pow_add_C]
theorem radicand_ne_zero {d : ℕ} (hd : 0 < d) (c : K) :
    radicand d c ≠ 0 := by
  intro h
  have hd' := intDegree_radicand d c
  rw [h, RatFunc.intDegree_zero] at hd'
  omega
theorem square_ne_radicand {d : ℕ} (hd : Odd d) (c : K) (z : RatFunc K) :
    z ^ 2 ≠ radicand d c := by
  intro hz
  have hd0 : 0 < d := by
    obtain ⟨a, ha⟩ := hd
    omega
  have hzero : z ≠ 0 := by
    intro h
    apply radicand_ne_zero hd0 c
    rw [← hz, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have he := congrArg RatFunc.intDegree hz
  rw [pow_two, RatFunc.intDegree_mul hzero hzero, intDegree_radicand] at he
  obtain ⟨a, ha⟩ := hd
  omega
def modelPolynomial (d : ℕ) (c : K) : (RatFunc K)[X] :=
  X ^ 2 - C (radicand d c)
theorem irreducible_modelPolynomial {d : ℕ} (hd : Odd d) (c : K) :
    Irreducible (modelPolynomial d c) := by
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two (square_ne_radicand hd c)
abbrev Model (d : ℕ) (c : K) := AdjoinRoot (modelPolynomial d c)
instance modelIrreducible (d : ℕ) [hd : Fact (Odd d)] (c : K) :
    Fact (Irreducible (modelPolynomial d c)) :=
  ⟨irreducible_modelPolynomial hd.out c⟩
theorem model_field (d : ℕ) [Fact (Odd d)] (c : K) :
    IsField (Model d c) :=
  AdjoinRoot.isField_iff_irreducible.mpr (irreducible_modelPolynomial Fact.out c)
instance modelFinite (d : ℕ) [Fact (Odd d)] (c : K) :
    Module.Finite (RatFunc K) (Model d c) :=
  (monic_X_pow_sub_C (radicand d c) (by decide : (2 : ℕ) ≠ 0)).finite_adjoinRoot
theorem model_functionField (d : ℕ) [Fact (Odd d)] (c : K) :
    FiniteDimensional (RatFunc K) (Model d c) :=
  inferInstance
theorem model_root_sq (d : ℕ) (c : K) :
    (AdjoinRoot.root (modelPolynomial d c)) ^ 2 =
      algebraMap (RatFunc K) (Model d c) (radicand d c) :=
  root_X_pow_sub_C_pow 2 (radicand d c)
end FaltModel
end
end

-- FaltDxNonzero
section
open Polynomial TensorProduct
open scoped nonZeroDivisors
namespace DotFaltingsGenus
variable {K : Type*} [Field K] [CharZero K]
theorem generic_Dx_ne_zero (d : ℕ) [Fact (Odd d)] (c : K) :
    KaehlerDifferential.D K (FaltModel.Model d c)
      (algebraMap (RatFunc K) (FaltModel.Model d c) RatFunc.X) ≠ 0 := by
  let P := K[X]
  let S := RatFunc K
  let T := FaltModel.Model d c
  let _ : Algebra.FormallyEtale P S :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := S) P⁰
  let _ : Algebra.FormallyEtale S T := Algebra.FormallyEtale.of_isSeparable S T
  let _ : Algebra.FormallyEtale P T := Algebra.FormallyEtale.comp P S T
  have hx : algebraMap P T (X : P) = algebraMap S T (RatFunc.X : S) := by
    rw [IsScalarTower.algebraMap_apply P S T, RatFunc.algebraMap_X]
  rw [← hx]
  intro hz
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P T
  have h : (1 : T) ⊗ₜ[P] KaehlerDifferential.D K P (X : P) = 0 := by
    rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, hz, map_zero]
  let L := AlgebraTensorModule.congr (LinearEquiv.refl T T)
    (KaehlerDifferential.polynomialEquiv K)
  have h' : (1 : T) ⊗ₜ[P] (1 : P) = 0 := by
    have hh := congrArg L h
    change L ((1 : T) ⊗ₜ[P] KaehlerDifferential.D K P (X : P)) = L 0 at hh
    dsimp only [L] at hh
    rw [AlgebraTensorModule.congr_tmul, map_zero, LinearEquiv.refl_apply,
      KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X] at hh
    exact hh
  have h'' := congrArg (AlgebraTensorModule.rid P T T) h'
  simp at h''
omit [CharZero K] in
theorem model_x_transcendental (d : ℕ) [Fact (Odd d)] (c : K) :
    Transcendental K (algebraMap (RatFunc K) (FaltModel.Model d c) RatFunc.X) :=
  (transcendental_algebraMap_iff
    (algebraMap (RatFunc K) (FaltModel.Model d c)).injective).mpr RatFunc.transcendental_X
omit [CharZero K] in
theorem model_x_not_scalar (d : ℕ) [Fact (Odd d)] (c a : K) :
    algebraMap (RatFunc K) (FaltModel.Model d c) RatFunc.X ≠
      algebraMap K (FaltModel.Model d c) a := by
  intro h
  have ht := model_x_transcendental d c
  rw [h] at ht
  exact ht (isIntegral_algebraMap (R := K) (A := FaltModel.Model d c) (x := a)).isAlgebraic
end DotFaltingsGenus
end

-- FaltGenusPlaceDraft
section
open Polynomial
namespace DotFaltGenusPlace
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
theorem exists_pole_valuation_subring (z : F) (hz : Transcendental K z) :
    ∃ V : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ V) ∧ z ∉ V := by
  let e : K[X] →+* F := (aeval z⁻¹).toRingHom
  have he : Function.Injective e := by
    intro A B hAB
    by_contra hn
    apply (show ¬IsAlgebraic K z⁻¹ from fun h => hz (IsAlgebraic.inv_iff.mp h))
    refine ⟨A-B,sub_ne_zero.mpr hn,?_⟩
    change e (A-B) = 0
    rw [map_sub,hAB,sub_self]
  let E : K[X] ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => he (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
  let ev : e.range →+* K := (evalRingHom 0).comp E.symm.toRingHom
  let I := RingHom.ker ev
  obtain ⟨V,hV,hI⟩ := Ideal.image_subset_nonunits_valuationSubring I (RingHom.ker_ne_top ev)
  have hu : (E (X : K[X])) ∈ I := by
    change evalRingHom 0 (E.symm (E X)) = 0
    simp
  have hn : z⁻¹ ∈ V.nonunits := by
    apply hI
    exact ⟨E X,hu,aeval_X z⁻¹⟩
  refine ⟨V,?_,?_⟩
  · intro c
    apply hV
    exact ⟨C c, aeval_C z⁻¹ c⟩
  · have hz0 : z ≠ 0 := hz.ne_zero
    have hbad : z⁻¹ = 0 ∨ (z⁻¹)⁻¹ ∉ V := V.mem_nonunits_iff_or.mp hn
    rw [inv_inv] at hbad
    exact hbad.resolve_left (inv_ne_zero hz0)
end DotFaltGenusPlace
end

-- FaltGenusInfinityModelDraft
section
open Polynomial
namespace DotFaltGenusInfinity
variable {K : Type*} [Field K]
theorem modelPolynomial_monic (d : ℕ) (c : K) : (FaltModel.modelPolynomial d c).Monic :=
  monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
theorem modelPolynomial_degree (d : ℕ) (c : K) :
    (FaltModel.modelPolynomial d c).natDegree = 2 := by
  rw [FaltModel.modelPolynomial, natDegree_X_pow_sub_C]
noncomputable def modelBasis (d : ℕ) (c : K) :
    Module.Basis (Fin 2) (RatFunc K) (FaltModel.Model d c) :=
  (AdjoinRoot.powerBasis' (modelPolynomial_monic d c)).basis.reindex
    (finCongr (modelPolynomial_degree d c))
theorem modelBasis_apply (d : ℕ) (c : K) (i : Fin 2) :
    modelBasis d c i = (AdjoinRoot.root (FaltModel.modelPolynomial d c)) ^ (i : ℕ) := by
  rw [modelBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
theorem model_normal_form (d : ℕ) (c : K) (z : FaltModel.Model d c) :
    ∃ a b : RatFunc K, z = algebraMap (RatFunc K) (FaltModel.Model d c) a +
      algebraMap (RatFunc K) (FaltModel.Model d c) b *
        AdjoinRoot.root (FaltModel.modelPolynomial d c) := by
  let B := modelBasis d c
  refine ⟨B.repr z 0, B.repr z 1, ?_⟩
  simpa only [Fin.sum_univ_two, B, modelBasis_apply, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, Algebra.smul_def, mul_one] using (B.sum_repr z).symm
noncomputable def modelConj (d : ℕ) (c : K) :
    FaltModel.Model d c →ₐ[RatFunc K] FaltModel.Model d c :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (-AdjoinRoot.root (FaltModel.modelPolynomial d c)) (by
      change ((X : (RatFunc K)[X])^2 - C (FaltModel.radicand d c)).eval₂
        (algebraMap _ _) (-AdjoinRoot.root (FaltModel.modelPolynomial d c)) = 0
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      rw [neg_sq, FaltModel.model_root_sq, sub_self])
@[simp]
theorem modelConj_root (d : ℕ) (c : K) :
    modelConj d c (AdjoinRoot.root (FaltModel.modelPolynomial d c)) =
      -AdjoinRoot.root (FaltModel.modelPolynomial d c) := by
  rw [modelConj, AdjoinRoot.liftAlgHom_root]
theorem unique_model_infinity (d : ℕ) [Fact (Odd d)] (c : K) :
    let F := FaltModel.Model d c
    let x : F := algebraMap (RatFunc K) F RatFunc.X
    ∃ V : ValuationSubring F,
      (∀ a : K, algebraMap K F a ∈ V) ∧ x ∉ V ∧
      ∀ W : ValuationSubring F, (∀ a : K, algebraMap K F a ∈ W) → x ∉ W → W = V := by
  dsimp only
  let F := FaltModel.Model d c
  let x : F := algebraMap (RatFunc K) F RatFunc.X
  obtain ⟨V,hVK,hVx⟩ := DotFaltGenusPlace.exists_pole_valuation_subring x
    (DotFaltingsGenus.model_x_transcendental d c)
  refine ⟨V,hVK,hVx,fun W hWK hWx => ?_⟩
  have hd : Odd (d : ℤ) := by
    obtain ⟨m,hm⟩ := (Fact.out : Odd d)
    refine ⟨(m : ℤ),?_⟩
    exact_mod_cast hm
  have hd0 : 0 < d := by obtain ⟨m,hm⟩ := (Fact.out : Odd d); omega
  exact DotFaltingsInfinity.valuationSubring_eq_of_pole_of_contains_constants
    W V hWK hVK hWx hVx hd (FaltModel.radicand_ne_zero hd0 c)
    (FaltModel.intDegree_radicand d c) _ (FaltModel.model_root_sq d c) (model_normal_form d c)
section RegularOffInfinity
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F]
    [IsScalarTower K K[X] F]
theorem integral_of_regular_off (heinj : Function.Injective (algebraMap K[X] F))
    (V : ValuationSubring F)
    (hVx : algebraMap K[X] F X ∉ V) (z : F)
    (hz : ∀ W : ValuationSubring F, (∀ a : K, algebraMap K F a ∈ W) → W ≠ V → z ∈ W) :
    IsIntegral K[X] z := by
  let e := algebraMap K[X] F
  let R := e.range
  have hr : z ∈ (integralClosure R F).toSubring := by
    rw [← Subring.closure_eq R, ← iInf_valuationSubring_superset]
    refine Subring.mem_iInf.mpr ?_
    intro W
    have hx : e X ∈ W.1 := W.2 (RingHom.mem_range_self e X)
    have hKW (a : K) : algebraMap K F a ∈ W.1 := by
      rw [IsScalarTower.algebraMap_apply K K[X] F]
      exact W.2 (RingHom.mem_range_self e (algebraMap K K[X] a))
    exact hz W.1 hKW (fun h => hVx (h ▸ hx))
  let E : K[X] ≃+* R := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => heinj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  have hcomp : (algebraMap K[X] F).comp E.symm.toRingHom = (RingHom.id F).comp (algebraMap R F) := by
    ext r
    exact congrArg Subtype.val (E.apply_symm_apply r)
  exact IsIntegral.map_of_comp_eq E.symm.toRingHom (RingHom.id F) hcomp hr
end RegularOffInfinity
end DotFaltGenusInfinity
end

-- FaltDenominator
section
noncomputable section
open Polynomial
namespace DotFaltPolynomial
variable {K : Type*} [Field K]
theorem ratFunc_polynomial_of_sq_mul_squarefree (P q : K[X]) (hP : Squarefree P)
    (r : RatFunc K)
    (h : r ^ 2 * algebraMap K[X] (RatFunc K) P = algebraMap K[X] (RatFunc K) q) :
    r = algebraMap K[X] (RatFunc K) r.num := by
  let ι := algebraMap K[X] (RatFunc K)
  have hden : ι r.denom ≠ 0 := fun hg =>
    r.denom_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (hg.trans (map_zero ι).symm))
  have hcleared : r.num * r.num * P = r.denom * r.denom * q := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    change ι _ = ι _
    simp only [map_mul]
    change r ^ 2 * ι P = ι q at h
    have hnum : ι r.num = r * ι r.denom :=
      (div_eq_iff hden).mp (RatFunc.num_div_denom r)
    rw [hnum, ← h]
    ring
  have hD : r.denom * r.denom ∣ P * (r.num * r.num) := by
    refine ⟨q, ?_⟩
    exact (mul_comm P (r.num * r.num)).trans hcleared
  have hD' : r.denom ∣ r.num * r.num :=
    hP.dvd_of_squarefree_of_mul_dvd_mul_right hD
  have hcop := r.isCoprime_num_denom.symm
  have hdvd : r.denom ∣ r.num := hcop.dvd_of_dvd_mul_left hD'
  have hu : IsUnit r.denom := hcop.isUnit_of_dvd hdvd
  have hd1 : r.denom = 1 := (RatFunc.monic_denom r).eq_one_of_isUnit hu
  simpa only [hd1, map_one, div_one] using (RatFunc.num_div_denom r).symm
section IntegralCoordinates
variable {F : Type*} [Field F] [CharZero F]
variable [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
theorem coefficients_polynomial_of_integral_pair [CharZero K] (P : K[X]) (hP : Squarefree P)
    (a b : RatFunc K) (y : F) (hy : y ^ 2 = algebraMap K[X] F P)
    (hp : IsIntegral K[X] (algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * y))
    (hm : IsIntegral K[X] (algebraMap (RatFunc K) F a - algebraMap (RatFunc K) F b * y)) :
    (∃ ap : K[X], algebraMap K[X] (RatFunc K) ap = a) ∧
      (∃ bp : K[X], algebraMap K[X] (RatFunc K) bp = b) := by
  let ι := algebraMap K[X] (RatFunc K)
  let j := algebraMap (RatFunc K) F
  have hunit : algebraMap K[X] F (C ((2 : K)⁻¹)) * (2 : F) = 1 := by
    have ht : algebraMap K[X] F (C (2 : K)) = 2 := by rw [Polynomial.C_ofNat, map_ofNat]
    rw [← ht, ← map_mul, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0),
      map_one, map_one]
  have ha : IsIntegral K[X] (j a) := by
    apply IsIntegral.of_mul_unit hunit
    have hh : (j a + j b * y) + (j a - j b * y) = j a * 2 := by ring
    rw [← hh]
    exact hp.add hm
  have hb : IsIntegral K[X] (j b * y) := by
    apply IsIntegral.of_mul_unit hunit
    have hh : (j a + j b * y) - (j a - j b * y) = (j b * y) * 2 := by ring
    rw [← hh]
    exact hp.sub hm
  have hc : IsIntegral K[X] (j (b ^ 2 * ι P)) := by
    have hcomp : j (ι P) = algebraMap K[X] F P :=
      (IsScalarTower.algebraMap_apply K[X] (RatFunc K) F P).symm
    rw [map_mul, map_pow, hcomp, ← hy, ← mul_pow]
    exact hb.pow 2
  have haa : IsIntegral K[X] a := (isIntegral_algebraMap_iff (B := F)).mp ha
  have hbb : IsIntegral K[X] (b ^ 2 * ι P) :=
    (isIntegral_algebraMap_iff (B := F)).mp hc
  obtain ⟨ap, hap⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral haa
  obtain ⟨bp, hbp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hbb
  exact ⟨⟨ap, hap⟩, ⟨b.num, (ratFunc_polynomial_of_sq_mul_squarefree P bp hP b hbp.symm).symm⟩⟩
end IntegralCoordinates
end DotFaltPolynomial
end
end

-- FaltPolynomial
section
noncomputable section
open Polynomial
namespace DotFaltPolynomial
variable {K : Type*} [Field K] [CharZero K]
theorem affine_separable (d : ℕ) (c : K) (hd : 0 < d) (hc : c ≠ 0) :
    (X ^ d + C c).Separable := by
  have hn : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simpa only [C_neg, sub_neg_eq_add] using
    Polynomial.separable_X_pow_sub_C (n := d) (-c) hn (neg_ne_zero.mpr hc)
theorem affine_squarefree (d : ℕ) (c : K) (hd : 0 < d) (hc : c ≠ 0) :
    Squarefree (X ^ d + C c) :=
  (affine_separable d c hd hc).squarefree
omit [CharZero K] in
theorem affine_monic (d : ℕ) (c : K) (hd : 0 < d) :
    (X ^ d + C c).Monic :=
  Polynomial.monic_X_pow_add_C c (Nat.ne_of_gt hd)
omit [CharZero K] in
theorem affine_degree (d : ℕ) (c : K) :
    (X ^ d + C c).natDegree = d :=
  Polynomial.natDegree_X_pow_add_C
set_option maxHeartbeats 1000000 in
theorem infinity_separable (d : ℕ) (c : K) (hd : 0 < d) (hc : c ≠ 0) :
    (X * (1 + C c * X ^ d)).Separable := by
  have hC : IsUnit (C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hcop : IsCoprime (C c) (X ^ d + C c⁻¹) :=
    by
    simpa only [mul_one] using
      (isCoprime_mul_unit_left_left hC 1 (X ^ d + C c⁻¹)).mpr isCoprime_one_left
  have hscaled : (C c * (X ^ d + C c⁻¹)).Separable :=
    ((Polynomial.separable_C c).mpr (isUnit_iff_ne_zero.mpr hc)).mul
      (affine_separable d c⁻¹ hd (inv_ne_zero hc)) hcop
  have hrewrite : C c * (X ^ d + C c⁻¹) = 1 + C c * X ^ d := by
    rw [mul_add, ← map_mul, mul_inv_cancel₀ hc, map_one, add_comm]
  rw [hrewrite] at hscaled
  apply (Polynomial.separable_X : (X : K[X]).Separable).mul hscaled
  have h0 : IsCoprime (X : K[X]) 1 := isCoprime_one_right
  have hs : d = d - 1 + 1 := by omega
  have hh := h0.add_mul_right_right (C c * (X : K[X]) ^ (d - 1))
  rw [mul_assoc, ← pow_succ, ← hs] at hh
  exact hh
theorem infinity_squarefree (d : ℕ) (c : K) (hd : 0 < d) (hc : c ≠ 0) :
    Squarefree (X * (1 + C c * X ^ d)) :=
  (infinity_separable d c hd hc).squarefree
end DotFaltPolynomial
end
end

-- FaltGenusRegularCoordinatesDraft
section
open Polynomial
namespace DotFaltGenusInfinity
variable {K : Type*} [Field K] [CharZero K]
theorem polynomial_coordinates_regular_off (d : ℕ) [Fact (Odd d)] (c : K) (hc : c ≠ 0) :
    let F := FaltModel.Model d c
    let x : F := algebraMap (RatFunc K) F RatFunc.X
    let y : F := AdjoinRoot.root (FaltModel.modelPolynomial d c)
    ∀ (V : ValuationSubring F), x ∉ V → ∀ z : F,
      (∀ W : ValuationSubring F, (∀ a : K, algebraMap K F a ∈ W) → W ≠ V → z ∈ W) →
      ∃ A B : K[X], z = algebraMap K[X] F A + algebraMap K[X] F B * y := by
  dsimp only
  intro V hV z hreg
  let F := FaltModel.Model d c
  let i : RatFunc K →+* F := algebraMap _ _
  let y : F := AdjoinRoot.root (FaltModel.modelPolynomial d c)
  let σ := modelConj d c
  have hx : algebraMap K[X] F X = i RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, RatFunc.algebraMap_X]
  have hV' : algebraMap K[X] F X ∉ V := fun h => hV (hx ▸ h)
  have hi : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F]
    exact (algebraMap (RatFunc K) F).injective.comp
      (IsFractionRing.injective K[X] (RatFunc K))
  have hInt : IsIntegral K[X] z := integral_of_regular_off hi V hV' z hreg
  have hcomp : (algebraMap K[X] F).comp (RingHom.id K[X]) =
      σ.toRingHom.comp (algebraMap K[X] F) := by
    apply RingHom.ext
    intro a
    change algebraMap K[X] F a = σ (algebraMap K[X] F a)
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, σ.commutes]
  have hConj : IsIntegral K[X] (σ z) :=
    IsIntegral.map_of_comp_eq (RingHom.id K[X]) σ.toRingHom hcomp hInt
  obtain ⟨a,b,hz⟩ := model_normal_form d c z
  have hInt' : IsIntegral K[X] (i a + i b*y) := hz ▸ hInt
  have hConj' : IsIntegral K[X] (i a - i b*y) := by
    rw [hz] at hConj
    simpa only [map_add,map_mul,AlgHom.commutes,σ,modelConj_root,mul_neg,sub_eq_add_neg] using hConj
  let P : K[X] := X^d + C c
  have hy : y^2 = algebraMap K[X] F P := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact FaltModel.model_root_sq d c
  have hd0 : 0 < d := by obtain ⟨m,hm⟩ := (Fact.out : Odd d); omega
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := DotFaltPolynomial.coefficients_polynomial_of_integral_pair P
    (DotFaltPolynomial.affine_squarefree d c hd0 hc) a b y hy hInt' hConj'
  refine ⟨A,B,?_⟩
  rw [hz,IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,hA,hB]
end DotFaltGenusInfinity
end

-- FaltGenusFinitePlaceDraft
section
open scoped nonZeroDivisors
namespace DotFaltGenusSpanning
variable {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F]
theorem valuation_eq_affine_localization (V : ValuationSubring F) (hVtop : V ≠ ⊤)
    (hAV : ∀ a : A, algebraMap A F a ∈ V) :
    let f : A →+* V := (algebraMap A F).codRestrict V.toSubring hAV
    let p := (IsLocalRing.maximalIdeal V).comap f
    p ≠ ⊥ ∧ p.IsMaximal ∧
      ∀ z : F, z ∈ V ↔ ∃ a b : A, b ∉ p ∧ z = algebraMap A F a * (algebraMap A F b)⁻¹ := by
  dsimp only
  let f : A →+* V := (algebraMap A F).codRestrict V.toSubring hAV
  let p := (IsLocalRing.maximalIdeal V).comap f
  haveI : p.IsPrime := (IsLocalRing.maximalIdeal V).comap_isPrime f
  have hinv {b : A} (hb : b ∉ p) : (algebraMap A F b)⁻¹ ∈ V := by
    by_contra hb'
    apply hb
    change f b ∈ IsLocalRing.maximalIdeal V
    exact V.coe_mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hb'))
  have hp : p ≠ ⊥ := by
    intro hp
    apply hVtop
    apply top_unique
    intro z _
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A z
    have hb' : b ∉ p := by
      rw [hp,Ideal.mem_bot]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hb
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (hAV a) (hinv hb')
  have hpmax : p.IsMaximal := Ideal.IsPrime.isMaximal (inferInstance : p.IsPrime) hp
  let L := Localization.subalgebra.ofField F p.primeCompl p.primeCompl_le_nonZeroDivisors
  haveI : IsLocalization.AtPrime L p := inferInstanceAs (IsLocalization p.primeCompl L)
  haveI : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp L
  let U : ValuationSubring F := ValuationSubring.ofSubring L.toSubring (fun z => by
    rcases ValuationRing.isInteger_or_isInteger L z with ⟨a,ha⟩ | ⟨a,ha⟩
    · left
      change (a : F) = z at ha
      exact ha ▸ a.property
    · right
      change (a : F) = z⁻¹ at ha
      exact ha ▸ a.property)
  have hmem (z : F) : z ∈ U ↔ ∃ a b : A, b ∉ p ∧
      z = algebraMap A F a * (algebraMap A F b)⁻¹ := by
    change z ∈ L ↔ _
    change (∃ (a b : A) (_ : b ∈ p.primeCompl), z = algebraMap A F a *
      (algebraMap A F b)⁻¹) ↔ _
    simp only [exists_prop, Ideal.mem_primeCompl_iff]
  have hUV : U ≤ V := by
    intro z hz
    obtain ⟨a,b,hb,rfl⟩ := (hmem z).1 hz
    exact V.toSubring.mul_mem (hAV a) (hinv hb)
  haveI : Ring.KrullDimLE 1 ↥U := by
    change Ring.KrullDimLE 1 ↥L
    infer_instance
  have hUV' : U = V := ValuationSubring.eq_of_le_of_ne_top (A := U) (B := V) hUV hVtop
  refine ⟨hp,hpmax,fun z => ?_⟩
  change z ∈ V ↔ ∃ a b : A, b ∉ p ∧ z = algebraMap A F a * (algebraMap A F b)⁻¹
  rw [← hUV']
  exact hmem z
end DotFaltGenusSpanning
end

-- FaltGenusAffineDedekindDraft
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltGenusSpanning
variable {K : Type*} [Field K] [CharZero K]
noncomputable section
abbrev AffineIntegralRing (d : ℕ) (c : K) :=
  integralClosure K[X] (FaltModel.Model d c)
theorem model_affine_dedekind (d : ℕ) [Fact (Odd d)] (c : K) :
    IsDedekindDomain (AffineIntegralRing d c) := by
  let F := FaltModel.Model d c
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact integralClosure.isDedekindDomain K[X] (RatFunc K) F
theorem model_affine_localization (d : ℕ) [Fact (Odd d)] (c : K) :
    IsLocalization (Algebra.algebraMapSubmonoid (AffineIntegralRing d c) K[X]⁰)
      (FaltModel.Model d c) := by
  let F := FaltModel.Model d c
  exact IsIntegralClosure.isLocalization K[X] (RatFunc K) F (AffineIntegralRing d c)
theorem integral_element_mem_finite_valuation {F : Type*} [Field F] [Algebra K[X] F]
    (V : ValuationSubring F) (hV : ∀ f : K[X], algebraMap K[X] F f ∈ V)
    {z : F} (hz : IsIntegral K[X] z) : z ∈ V := by
  letI : Algebra K[X] V := ((algebraMap K[X] F).codRestrict V.toSubring hV).toAlgebra
  haveI : IsScalarTower K[X] V F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ⟨r,hr⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := V)).mp
    (IsIntegral.tower_top (A := V) hz)
  exact hr ▸ r.property
end
end DotFaltGenusSpanning
end

-- FaltGenusActualFinitePlaceDraft
section
open Polynomial
namespace DotFaltGenusSpanning
variable {K : Type*} [Field K] [CharZero K]
theorem actual_finite_place (d : ℕ) [Fact (Odd d)] (c : K) :
    let F := FaltModel.Model d c
    let A := AffineIntegralRing d c
    ∀ (V : ValuationSubring F), V ≠ ⊤ →
      (∀ a : K, algebraMap K F a ∈ V) →
      (algebraMap (RatFunc K) F RatFunc.X) ∈ V →
    ∃ p : Ideal A, p ≠ ⊥ ∧ p.IsMaximal ∧
      (∀ b : A, b ∈ p ↔ algebraMap A F b ∈ V.nonunits) ∧
      ∀ z : F, z ∈ V ↔ ∃ a b : A, b ∉ p ∧ z = algebraMap A F a * (algebraMap A F b)⁻¹ := by
  dsimp only
  intro V hTop hK hx
  let F := FaltModel.Model d c
  let A := AffineIntegralRing d c
  let x : F := algebraMap (RatFunc K) F RatFunc.X
  letI : Algebra K V := ((algebraMap K F).codRestrict V.toSubring hK).toAlgebra
  let e : K[X] →ₐ[K] V := aeval (⟨x,hx⟩ : V)
  have he : V.subtype.comp e.toRingHom = algebraMap K[X] F := by
    apply Polynomial.ringHom_ext
    · intro k
      change (e (C k) : F) = algebraMap K[X] F (C k)
      rw [show e (C k) = algebraMap K V k from aeval_C _ k]
      exact (IsScalarTower.algebraMap_apply K K[X] F k).symm
    · change (e X : F) = algebraMap K[X] F X
      rw [show e X = (⟨x,hx⟩ : V) from aeval_X _]
      change x = algebraMap K[X] F X
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,RatFunc.algebraMap_X]
  have hBase (r : K[X]) : algebraMap K[X] F r ∈ V := by
    rw [← he]
    exact (e r).property
  have hA (r : A) : algebraMap A F r ∈ V :=
    integral_element_mem_finite_valuation V hBase r.property
  letI : IsDedekindDomain A := model_affine_dedekind d c
  letI : IsFractionRing A F :=
    integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  let f : A →+* V := (algebraMap A F).codRestrict V.toSubring hA
  let p := (IsLocalRing.maximalIdeal V).comap f
  have hp' : p ≠ ⊥ ∧ p.IsMaximal ∧
      ∀ z : F, z ∈ V ↔ ∃ a b : A, b ∉ p ∧ z = algebraMap A F a * (algebraMap A F b)⁻¹ :=
    valuation_eq_affine_localization V hTop hA
  refine ⟨p,hp'.1,hp'.2.1,?_,hp'.2.2⟩
  intro b
  exact (V.coe_mem_nonunits_iff (a := f b)).symm
end DotFaltGenusSpanning
end

-- FaltAffineAlgebra
section
open Polynomial
namespace DotFaltAffine
def Points (d : ℕ) (c : ℚ) :=
  {p : ℚ × ℚ // p.2 ^ 2 = p.1 ^ d + c}
noncomputable def equation (d : ℕ) (c : ℚ) : ℚ[X][X] :=
  X ^ 2 - C ((X : ℚ[X]) ^ d + C c)
noncomputable abbrev Coord (d : ℕ) (c : ℚ) := AdjoinRoot (equation d c)
noncomputable def coordX (d : ℕ) (c : ℚ) : Coord d c :=
  AdjoinRoot.of (equation d c) X
noncomputable def coordY (d : ℕ) (c : ℚ) : Coord d c :=
  AdjoinRoot.root (equation d c)
noncomputable def constants (d : ℕ) (c : ℚ) : ℚ →+* Coord d c :=
  (AdjoinRoot.of (equation d c)).comp C
noncomputable def evalPt {d : ℕ} {c : ℚ} (p : Points d c) : Coord d c →+* ℚ :=
  AdjoinRoot.lift (evalRingHom p.val.1) p.val.2 (by
    simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_evalRingHom,
      eval_add, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact p.property)
theorem evalPt_x {d : ℕ} {c : ℚ} (p : Points d c) :
    evalPt p (coordX d c) = p.val.1 := by
  simp only [evalPt, coordX, AdjoinRoot.lift_of, coe_evalRingHom, eval_X]
theorem evalPt_y {d : ℕ} {c : ℚ} (p : Points d c) :
    evalPt p (coordY d c) = p.val.2 := by
  simp only [evalPt, coordY, AdjoinRoot.lift_root]
theorem evalPt_comp_constants {d : ℕ} {c : ℚ} (p : Points d c) :
    (evalPt p).comp (constants d c) = RingHom.id ℚ := by
  ext r
  simp only [RingHom.comp_apply, constants, evalPt, AdjoinRoot.lift_of,
    coe_evalRingHom, eval_C, RingHom.id_apply]
theorem evalPt_injective {d : ℕ} {c : ℚ} :
    Function.Injective (evalPt (d := d) (c := c)) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext
    (by simpa only [evalPt_x] using DFunLike.congr_fun h (coordX d c))
    (by simpa only [evalPt_y] using DFunLike.congr_fun h (coordY d c))
end DotFaltAffine
end

-- FaltGenusAffineIntegralEquivDraft
section
open Polynomial
namespace DotFaltAffineIntegral
open DotFaltGenusInfinity DotFaltGenusSpanning DotFaltAffine
noncomputable section
variable (d : ℕ) [Fact (Odd d)] (c : ℚ)
abbrev F := FaltModel.Model d c
abbrev A := AffineIntegralRing d c
abbrev yy : F d c := AdjoinRoot.root (FaltModel.modelPolynomial d c)
theorem root_integral : IsIntegral ℚ[X] (yy d c) := by
  let P : ℚ[X] := X^d + C c
  refine ⟨(X : ℚ[X][X])^2-C P,monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0),?_⟩
  change ((X : ℚ[X][X])^2-C P).eval₂ (algebraMap ℚ[X] (F d c)) (yy d c) = 0
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,
    IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (F d c)]
  exact FaltModel.model_root_sq d c
def yA : A d c := ⟨yy d c,root_integral d c⟩
theorem yA_sq : yA d c ^ 2 = algebraMap ℚ[X] (A d c) (X^d+C c) := by
  apply Subtype.ext
  change (yy d c)^2 = algebraMap ℚ[X] (F d c) (X^d+C c)
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (F d c)]
  exact FaltModel.model_root_sq d c
def coordToIntegral : Coord d c →+* A d c :=
  AdjoinRoot.lift (algebraMap ℚ[X] (A d c)) (yA d c) (by
    change ((X : ℚ[X][X])^2 - C (X^d+C c)).eval₂
      (algebraMap ℚ[X] (A d c)) (yA d c) = 0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    exact yA_sq d c)
@[simp] theorem coordToIntegral_coeff (f : ℚ[X]) :
    coordToIntegral d c (AdjoinRoot.of (equation d c) f) = algebraMap ℚ[X] (A d c) f :=
  AdjoinRoot.lift_of _
@[simp] theorem coordToIntegral_y :
    coordToIntegral d c (coordY d c) = yA d c := by
  rw [coordToIntegral,coordY,AdjoinRoot.lift_root]
theorem coord_normal_form (z : Coord d c) : ∃ a b : ℚ[X],
    z = AdjoinRoot.of (equation d c) a +
      AdjoinRoot.of (equation d c) b * coordY d c := by
  have hm : (equation d c).Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hdeg : (equation d c).natDegree = 2 := by rw [equation,natDegree_X_pow_sub_C]
  let B := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdeg)
  have hB (k : Fin 2) : B k = (coordY d c)^(k : ℕ) := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    rfl
  refine ⟨B.repr z 0,B.repr z 1,?_⟩
  simpa only [Fin.sum_univ_two,hB,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Algebra.smul_def,AdjoinRoot.algebraMap_eq,mul_one]
    using (B.sum_repr z).symm
theorem model_coefficients_zero (a b : RatFunc ℚ)
    (h : algebraMap (RatFunc ℚ) (F d c) a +
      algebraMap (RatFunc ℚ) (F d c) b * yy d c = 0) : a = 0 ∧ b = 0 := by
  let B := modelBasis d c
  have h0 : B 0 = 1 := by
    simpa only [B,Fin.val_zero,pow_zero] using modelBasis_apply d c (0 : Fin 2)
  have h1 : B 1 = yy d c := by
    simpa only [B,Fin.val_one,pow_one] using modelBasis_apply d c (1 : Fin 2)
  have he : a • B 0 + b • B 1 = 0 := by
    rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one]
    exact h
  have he' := congrArg B.repr he
  simp only [map_add,map_smul,map_zero,Module.Basis.repr_self] at he'
  constructor
  · have hz := congrArg (fun f : Fin 2 →₀ RatFunc ℚ => f 0) he'
    simpa using hz
  · have hz := congrArg (fun f : Fin 2 →₀ RatFunc ℚ => f 1) he'
    simpa using hz
theorem coordToIntegral_injective : Function.Injective (coordToIntegral d c) := by
  apply (injective_iff_map_eq_zero (coordToIntegral d c)).mpr
  intro z hz
  obtain ⟨a,b,h⟩ := coord_normal_form d c z
  rw [h,map_add,map_mul,coordToIntegral_coeff,coordToIntegral_coeff,coordToIntegral_y] at hz
  have he := congrArg (fun r : A d c => (r : F d c)) hz
  change algebraMap ℚ[X] (F d c) a + algebraMap ℚ[X] (F d c) b * yy d c = 0 at he
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (F d c),
    IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (F d c)] at he
  obtain ⟨ha,hb⟩ := model_coefficients_zero d c _ _ he
  have hza : a = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    (by simpa only [map_zero] using ha)
  have hzb : b = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    (by simpa only [map_zero] using hb)
  rw [h,hza,hzb,map_zero,zero_mul,zero_add]
theorem coordToIntegral_surjective (hc : c ≠ 0) : Function.Surjective (coordToIntegral d c) := by
  intro z
  let F₀ := F d c
  let i : RatFunc ℚ →+* F₀ := algebraMap _ _
  let σ := modelConj d c
  let y := yy d c
  have hcomp : (algebraMap ℚ[X] F₀).comp (RingHom.id ℚ[X]) =
      σ.toRingHom.comp (algebraMap ℚ[X] F₀) := by
    apply RingHom.ext
    intro a
    change algebraMap ℚ[X] F₀ a = σ (algebraMap ℚ[X] F₀ a)
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) F₀,σ.commutes]
  have hConj : IsIntegral ℚ[X] (σ (z : F₀)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℚ[X]) σ.toRingHom hcomp z.property
  obtain ⟨a,b,hz⟩ := model_normal_form d c (z : F₀)
  have hInt' : IsIntegral ℚ[X] (i a+i b*y) := hz ▸ z.property
  have hConj' : IsIntegral ℚ[X] (i a-i b*y) := by
    rw [hz] at hConj
    simpa only [map_add,map_mul,AlgHom.commutes,σ,modelConj_root,mul_neg,sub_eq_add_neg] using hConj
  let P : ℚ[X] := X^d+C c
  have hy : y^2 = algebraMap ℚ[X] F₀ P := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) F₀]
    exact FaltModel.model_root_sq d c
  have hd0 : 0 < d := by obtain ⟨m,hm⟩ := (Fact.out : Odd d); omega
  haveI : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap ℚ F₀).injective
  obtain ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := DotFaltPolynomial.coefficients_polynomial_of_integral_pair P
    (DotFaltPolynomial.affine_squarefree d c hd0 hc) a b y hy hInt' hConj'
  refine ⟨AdjoinRoot.of (equation d c) B+AdjoinRoot.of (equation d c) C*coordY d c,?_⟩
  rw [map_add,map_mul,coordToIntegral_coeff,coordToIntegral_coeff,coordToIntegral_y]
  apply Subtype.ext
  change algebraMap ℚ[X] F₀ B+algebraMap ℚ[X] F₀ C*y = (z : F₀)
  rw [hz,IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) F₀,
    IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) F₀,hB,hC]
def coordIntegralEquiv (hc : c ≠ 0) : Coord d c ≃+* A d c :=
  RingEquiv.ofBijective (coordToIntegral d c)
    ⟨coordToIntegral_injective d c,coordToIntegral_surjective d c hc⟩
end
end DotFaltAffineIntegral
end

-- FaltAffineIntegralIdealFrameDraft
section
open Polynomial DotFaltActualInfinityJet
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
abbrev CurveAffineIntegers := DotFaltAffineIntegral.A (2*g+1) c
abbrev CurveReducedPairs := Quad ((X : ℚ[X])^(2*g+1)+C c)
def quadraticAffineIntegralEquiv (hc : c ≠ 0) :
    CurveReducedPairs g c ≃+* CurveAffineIntegers g c :=
  (reducedAffineEquiv g c).trans (DotFaltAffineIntegral.coordIntegralEquiv (2*g+1) c hc)
theorem quadraticAffineIntegralEquiv_pair (hc : c ≠ 0) (a b : ℚ[X]) :
    quadraticAffineIntegralEquiv g c hc (⟨a,b⟩ : CurveReducedPairs g c) =
      algebraMap ℚ[X] (CurveAffineIntegers g c) a +
        algebraMap ℚ[X] (CurveAffineIntegers g c) b * DotFaltAffineIntegral.yA (2*g+1) c := by
  change (DotFaltAffineIntegral.coordIntegralEquiv (2*g+1) c hc)
    (reducedToAffine g c ⟨a,b⟩) = _
  rw [reducedToAffine_pair]
  change DotFaltAffineIntegral.coordIntegralEquiv (2*g+1) c hc
    (AdjoinRoot.of (DotFaltAffine.equation (2*g+1) c) a +
      AdjoinRoot.of (DotFaltAffine.equation (2*g+1) c) b *
      DotFaltAffine.coordY (2*g+1) c) = _
  rw [map_add,map_mul]
  change DotFaltAffineIntegral.coordToIntegral (2*g+1) c
      (AdjoinRoot.of (X^2-C (DotFaltOverlap.affine g c)) a) +
    DotFaltAffineIntegral.coordToIntegral (2*g+1) c
      (AdjoinRoot.of (X^2-C (DotFaltOverlap.affine g c)) b) *
    DotFaltAffineIntegral.coordToIntegral (2*g+1) c (DotFaltAffine.coordY (2*g+1) c) = _
  have ha := DotFaltAffineIntegral.coordToIntegral_coeff (2*g+1) c a
  have hb := DotFaltAffineIntegral.coordToIntegral_coeff (2*g+1) c b
  have hy := DotFaltAffineIntegral.coordToIntegral_y (2*g+1) c
  exact congrArg₂ (fun x y : CurveAffineIntegers g c => x+y) ha
    (congrArg₂ (fun x y : CurveAffineIntegers g c => x*y) hb hy)
theorem affine_integral_ideal_primitive_frame (hc : c ≠ 0)
    (I : Ideal (CurveAffineIntegers g c)) (hI : I ≠ ⊥) :
    ∃ w u v : ℚ[X], w ≠ 0 ∧ u ≠ 0 ∧ u ∣ ((X^(2*g+1)+C c)-v^2) ∧
      ∀ a b : ℚ[X],
        (algebraMap ℚ[X] (CurveAffineIntegers g c) a +
          algebraMap ℚ[X] (CurveAffineIntegers g c) b * DotFaltAffineIntegral.yA (2*g+1) c) ∈ I ↔
          ∃ r s : ℚ[X], a=w*(r*u+s*v) ∧ b=w*s := by
  let e := quadraticAffineIntegralEquiv g c hc
  let I' : Ideal (CurveReducedPairs g c) := I.comap e.toRingHom
  letI : IsDedekindDomain (CurveAffineIntegers g c) :=
    DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
  letI : IsDomain (CurveReducedPairs g c) := e.isDomain_iff.mpr inferInstance
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hI' : ∃ a ∈ I', a ≠ 0 := by
    refine ⟨e.symm z,?_,?_⟩
    · change e (e.symm z) ∈ I
      simpa only [RingEquiv.apply_symm_apply] using hz
    · intro h
      apply hz0
      have he := congrArg e h
      simpa only [RingEquiv.apply_symm_apply,map_zero] using he
  obtain ⟨w,u,v,hw,hu,hc',hm⟩ :=
    quadratic_ideal_primitive_frame (X^(2*g+1)+C c) I' hI'
  refine ⟨w,u,v,hw,hu,hc',?_⟩
  intro a b
  rw [← quadraticAffineIntegralEquiv_pair g c hc a b]
  exact hm a b
end
end DotFaltMumford
end

-- FaltAffineIdealClassPrimitiveDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
theorem frame_factor_ideal {R B : Type*} [CommRing R] [CommRing B]
    (i : R →+* B) (y : B) (I : Ideal B)
    (hcoord : ∀ z : B, ∃ a b : R, z = i a+i b*y)
    (w u v : R)
    (hframe : ∀ a b : R, i a+i b*y ∈ I ↔
      ∃ r s : R, a=w*(r*u+s*v) ∧ b=w*s) :
    I = Ideal.span {i w} * Ideal.span {i u,i v+y} := by
  have hU : i w*i u ∈ I := by
    have h := (hframe (w*u) 0).mpr ⟨1,0,by ring,by ring⟩
    simpa only [map_mul,map_zero,zero_mul,add_zero] using h
  have hV : i w*(i v+y) ∈ I := by
    have h := (hframe (w*v) w).mpr ⟨0,1,by ring,by ring⟩
    simpa only [map_mul,mul_add] using h
  apply le_antisymm
  · intro z hz
    obtain ⟨a,b,hz'⟩ := hcoord z
    rw [hz'] at hz
    obtain ⟨r,s,ha,hb⟩ := (hframe a b).mp hz
    have hS : i r*i u+i s*(i v+y) ∈ (Ideal.span {i u,i v+y} : Ideal B) :=
      Ideal.mem_span_pair.mpr ⟨i r,i s,rfl⟩
    refine Ideal.mem_span_singleton_mul.mpr ⟨_,hS,?_⟩
    rw [hz',ha,hb,map_mul,map_add,map_mul,map_mul,map_mul]
    ring
  · intro z hz
    obtain ⟨q,hq,hz'⟩ := Ideal.mem_span_singleton_mul.mp hz
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hq
    rw [← hz', ← hab, show i w*(a*i u+b*(i v+y)) = a*(i w*i u)+b*(i w*(i v+y)) by ring]
    exact I.add_mem (I.mul_mem_left a hU) (I.mul_mem_left b hV)
theorem opposite_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y a b d : B) (hq : y^2-z^2=p*q)
    (hbez : a*p+b*q+d*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B)*Ideal.span {p,y-z} = Ideal.span {p} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*p,p*(y-z),(y+z)*p,(y+z)*(y-z)}
  change J = Ideal.span ({p} : Set B)
  have hlast : (y+z)*(y-z)=p*q := by linear_combination hq
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    apply Ideal.mem_span_singleton.mpr
    rcases ht with h|h|h|h
    · exact ⟨p,h⟩
    · exact ⟨y-z,h⟩
    · exact ⟨y+z,h.trans (mul_comm _ _)⟩
    · exact ⟨q,h.trans hlast⟩
  · apply Ideal.span_le.mpr
    intro t ht
    have ht' := Set.mem_singleton_iff.mp ht
    subst t
    have hp : p*p ∈ J := Ideal.subset_span (by simp)
    have hl : p*(y-z) ∈ J := Ideal.subset_span (by simp)
    have hr : (y+z)*p ∈ J := Ideal.subset_span (by simp)
    have hq' : (y+z)*(y-z) ∈ J := Ideal.subset_span (by simp)
    rw [hlast] at hq'
    have hd : p*(2*z) ∈ J := by
      rw [show p*(2*z)=(y+z)*p-p*(y-z) by ring]
      exact J.sub_mem hr hl
    have hcomb := J.add_mem (J.add_mem (J.mul_mem_left a hp) (J.mul_mem_left b hq'))
      (J.mul_mem_left d hd)
    have he : a*(p*p)+b*(p*q)+d*(p*(2*z))=p := by
      calc
        _ = p*(a*p+b*q+d*(2*z)) := by ring
        _ = _ := by rw [hbez,mul_one]
    exact he ▸ hcomb
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance affineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
def primitiveAffineIdeal (u v : ℚ[X]) : Ideal (CurveAffineIntegers g c) :=
  Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) u,
    algebraMap ℚ[X] (CurveAffineIntegers g c) v+DotFaltAffineIntegral.yA (2*g+1) c}
theorem classGroup_has_primitive_affine_representative
    (hc : c ≠ 0) (γ : ClassGroup (CurveAffineIntegers g c)) :
    ∃ u v : ℚ[X], u ≠ 0 ∧ u ∣ ((X^(2*g+1)+C c)-v^2) ∧
      ∃ hJ : primitiveAffineIdeal g c u v ∈ (Ideal (CurveAffineIntegers g c))⁰,
        ClassGroup.mk0 ⟨primitiveAffineIdeal g c u v,hJ⟩ = γ := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective γ
  have hI0 : (I : Ideal (CurveAffineIntegers g c)) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp I.property
  let e := quadraticAffineIntegralEquiv g c hc
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have he (a b : ℚ[X]) : e ⟨a,b⟩ = i a+i b*y := quadraticAffineIntegralEquiv_pair g c hc a b
  have hi : Function.Injective i := by
    intro a b h
    apply congrArg QuadraticAlgebra.re (e.injective (show e ⟨a,0⟩=e ⟨b,0⟩ from ?_))
    simpa only [he,map_zero,zero_mul,add_zero] using h
  have hcoord (z : CurveAffineIntegers g c) : ∃ a b : ℚ[X], z=i a+i b*y := by
    obtain ⟨q,hq⟩ := e.surjective z
    exact ⟨q.re,q.im,hq.symm.trans (he q.re q.im)⟩
  obtain ⟨w,u,v,hw,hu,hd,hframe⟩ := affine_integral_ideal_primitive_frame g c hc I hI0
  let J := primitiveAffineIdeal g c u v
  have heq : (I : Ideal (CurveAffineIntegers g c)) = Ideal.span {i w} * J :=
    frame_factor_ideal i y I hcoord w u v hframe
  have hu0 : i u ≠ 0 := fun h => hu (hi (h.trans (map_zero i).symm))
  have hw0 : i w ≠ 0 := fun h => hw (hi (h.trans (map_zero i).symm))
  have hJ0 : J ≠ 0 := by
    intro hz
    have hm : i u ∈ J := by
      change i u ∈ (Ideal.span ({i u,i v+y} : Set (CurveAffineIntegers g c)) : Ideal (CurveAffineIntegers g c))
      apply Ideal.subset_span
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    rw [hz] at hm
    exact hu0 (Ideal.mem_bot.mp hm)
  let hJ : J ∈ (Ideal (CurveAffineIntegers g c))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hJ0
  refine ⟨u,v,hu,hd,hJ,?_⟩
  have hclass : ClassGroup.mk0 ⟨J,hJ⟩ = ClassGroup.mk0 I := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨i w,1,hw0,one_ne_zero,?_⟩
    simpa only [Ideal.span_singleton_one, ← Ideal.one_eq_top,one_mul] using heq.symm
  exact hclass.trans hI
theorem squarefree_mumford_bezout {R : Type*} [EuclideanDomain R]
    (f u q z : R) (hf : Squarefree f) (h : f-z^2=u*q)
    (h2 : IsUnit (2:R)) :
    ∃ a b d : R, a*u+b*q+d*(2*z)=1 := by
  let G := EuclideanDomain.gcd u q
  let H := EuclideanDomain.gcd G z
  have hG : G=u*EuclideanDomain.gcdA u q+q*EuclideanDomain.gcdB u q :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hH : H=G*EuclideanDomain.gcdA G z+z*EuclideanDomain.gcdB G z :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hu : IsUnit H := squarefree_complement_common_unit f u z q H hf h
    ((EuclideanDomain.gcd_dvd_left G z).trans (EuclideanDomain.gcd_dvd_left u q))
    ((EuclideanDomain.gcd_dvd_left G z).trans (EuclideanDomain.gcd_dvd_right u q))
    (EuclideanDomain.gcd_dvd_right G z)
  let e := hu.unit
  let t := h2.unit
  have he : (e : R)=H := hu.unit_spec
  have ht : (t : R)=2 := h2.unit_spec
  have he' : (↑e⁻¹ : R)*H=1 := by rw [← he,Units.inv_mul]
  have ht' : (↑t⁻¹ : R)*2=1 := by rw [← ht,Units.inv_mul]
  refine ⟨(↑e⁻¹ : R)*EuclideanDomain.gcdA u q*EuclideanDomain.gcdA G z,
    (↑e⁻¹ : R)*EuclideanDomain.gcdB u q*EuclideanDomain.gcdA G z,
    (↑e⁻¹ : R)*EuclideanDomain.gcdB G z*(↑t⁻¹ : R),?_⟩
  calc
    _ = (↑e⁻¹ : R)*((u*EuclideanDomain.gcdA u q+q*EuclideanDomain.gcdB u q)*
        EuclideanDomain.gcdA G z+z*EuclideanDomain.gcdB G z*((↑t⁻¹ :R)*2)) := by ring
    _ = (↑e⁻¹ : R)*H := by rw [← hG,ht',mul_one,hH]
    _ = 1 := he'
theorem primitiveAffineIdeal_opposite_mul
    (u v q : ℚ[X]) (hf : Squarefree ((X : ℚ[X])^(2*g+1)+C c))
    (h : (X^(2*g+1)+C c)-v^2=u*q) :
    primitiveAffineIdeal g c u v * primitiveAffineIdeal g c u (-v) =
      Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) u} := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have htwo : IsUnit (2:ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr two_ne_zero : IsUnit (2:ℚ)).map
      (Polynomial.C : ℚ →+* ℚ[X])
  obtain ⟨a,b,d,hbez⟩ := squarefree_mumford_bezout _ u q v hf h htwo
  have hbez' : i a*i u+i b*i q+i d*(2*i v)=1 := by
    simpa only [map_add,map_mul,map_ofNat,map_one] using congrArg i hbez
  have hq : y^2-(i v)^2=i u*i q := by
    have hy : y^2=i (X^(2*g+1)+C c) := DotFaltAffineIntegral.yA_sq (2*g+1) c
    rw [hy]
    simpa only [map_sub,map_pow,map_mul] using congrArg i h
  change Ideal.span ({i u,i v+y} : Set (CurveAffineIntegers g c)) *
      Ideal.span {i u,i (-v)+y} = Ideal.span {i u}
  rw [map_neg,add_comm (i v) y,add_comm (-(i v)) y,← sub_eq_add_neg]
  exact opposite_mumford_product_of_bezout (i u) (i q) (i v) y (i a) (i b) (i d) hq hbez'
end
end DotFaltMumford
end

-- FaltMumfordSharedSupportDraft
section
open Polynomial
namespace DotFaltMumford
theorem same_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y r a b e : B) (hq : y^2-z^2=(p*q)*r)
    (hbez : a*p+b*q+e*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B) * Ideal.span {q,y+z} =
      Ideal.span {p*q,y+z} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*q,p*(y+z),(y+z)*q,(y+z)*(y+z)}
  let I : Ideal B := Ideal.span {p*q,y+z}
  change J = I
  have hsq : (y+z)*(y+z) = (p*q)*r + (2*z)*(y+z) := by
    linear_combination hq
  have hP : p*q ∈ I := Ideal.subset_span (by simp)
  have hY : y+z ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with h|h|h|h
    · exact h ▸ hP
    · exact h ▸ I.mul_mem_left p hY
    · exact h ▸ I.mul_mem_right q hY
    · exact h ▸ I.mul_mem_left (y+z) hY
  · have hJp : p*q ∈ J := Ideal.subset_span (by simp)
    have hJl : p*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hJr : q*(y+z) ∈ J := by
      rw [mul_comm]
      exact Ideal.subset_span (by simp)
    have hJs : (y+z)*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hJe : (2*z)*(y+z) ∈ J := by
      rw [show (2*z)*(y+z) = (y+z)*(y+z)-(p*q)*r by rw [hsq,add_sub_cancel_left]]
      exact J.sub_mem hJs (J.mul_mem_right r hJp)
    have hComb := J.add_mem (J.add_mem (J.mul_mem_left a hJl) (J.mul_mem_left b hJr))
      (J.mul_mem_left e hJe)
    have hEq : a*(p*(y+z))+b*(q*(y+z))+e*((2*z)*(y+z))=y+z := by
      calc
        _ = (a*p+b*q+e*(2*z))*(y+z) := by ring
        _ = _ := by rw [hbez,one_mul]
    apply Ideal.span_le.mpr
    intro t ht
    rcases (Set.mem_insert_iff.mp ht) with h|h
    · exact h ▸ hJp
    · exact (Set.mem_singleton_iff.mp h) ▸ (hEq ▸ hComb)
theorem mumford_span_congr_of_dvd {B : Type*} [CommRing B]
    (p y z w : B) (h : p ∣ z-w) :
    Ideal.span ({p,y+z} : Set B) = Ideal.span {p,y+w} := by
  obtain ⟨a,ha⟩ := h
  let I : Ideal B := Ideal.span {p,y+z}
  let J : Ideal B := Ideal.span {p,y+w}
  change I = J
  have hpI : p ∈ I := Ideal.subset_span (by simp)
  have hpJ : p ∈ J := Ideal.subset_span (by simp)
  have hYI : y+z ∈ I := Ideal.subset_span (by simp)
  have hYJ : y+w ∈ J := Ideal.subset_span (by simp)
  have hIJ : y+z ∈ J := by
    rw [show y+z = (y+w)+p*a by linear_combination ha]
    exact J.add_mem hYJ (J.mul_mem_right a hpJ)
  have hJI : y+w ∈ I := by
    rw [show y+w = (y+z)-p*a by linear_combination -ha]
    exact I.sub_mem hYI (I.mul_mem_right a hpI)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h|h
    · exact h ▸ hpJ
    · exact h ▸ hIJ
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h|h
    · exact h ▸ hpI
    · exact h ▸ hJI
theorem ordinate_sign_of_common_prime {R : Type*} [CommRing R] [IsDomain R]
    {p f v w : R} (hp : Prime p) (hv : p ∣ f-v^2) (hw : p ∣ f-w^2) :
    p ∣ v-w ∨ p ∣ v+w := by
  apply hp.dvd_mul.mp
  rw [show (v-w)*(v+w) = (f-w^2)-(f-v^2) by ring]
  exact dvd_sub hw hv
end DotFaltMumford
end
