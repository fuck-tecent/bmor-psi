import Mathlib

namespace ParshinGSFS

open Polynomial

noncomputable section

/-- Integer polynomials inside `ℚ(X)`. -/
def zι : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

lemma zι_apply (p : ℤ[X]) :
    zι p = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := rfl

lemma zι_injective : Function.Injective zι :=
  (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)))

lemma zι_X : zι X = RatFunc.X := by
  simp [zι_apply, RatFunc.algebraMap_X]

lemma zι_C (b : ℤ) : zι (C b) = (b : RatFunc ℚ) := by
  simp

lemma alg_C (a : ℚ) : algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [RatFunc.algebraMap_C]
  simp

lemma zι_surj (z : RatFunc ℚ) : ∃ x y : ℤ[X], z = zι x / zι y := by
  obtain ⟨b1, hb1, e1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.num
  obtain ⟨b2, hb2, e2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.denom
  set P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.num
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.denom
  have hb1' : (b1 : RatFunc ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hb1
  have hb2' : (b2 : RatFunc ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hb2
  have h1 : zι P = (b1 : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) z.num := by
    rw [zι_apply]
    have : P.map (Int.castRingHom ℚ) = b1 • z.num := e1
    rw [this, map_zsmul, zsmul_eq_mul]
  have h2 : zι Q = (b2 : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) z.denom := by
    rw [zι_apply]
    have : Q.map (Int.castRingHom ℚ) = b2 • z.denom := e2
    rw [this, map_zsmul, zsmul_eq_mul]
  have hd : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 z.denom_ne_zero
  refine ⟨P * C b2, Q * C b1, ?_⟩
  rw [map_mul, map_mul, h1, h2, zι_C, zι_C]
  conv_lhs => rw [← RatFunc.num_div_denom z]
  field_simp

theorem zι_isFractionRing : letI := zι.toAlgebra; IsFractionRing ℤ[X] (RatFunc ℚ) := by
  let := zι.toAlgebra
  have : FaithfulSMul ℤ[X] (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr zι_injective
  exact IsFractionRing.of_field ℤ[X] (RatFunc ℚ) zι_surj

lemma eval₂_X_eq (r : ℚ[X]) :
    eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X r = algebraMap ℚ[X] (RatFunc ℚ) r := by
  have := hom_eval₂ r C (algebraMap ℚ[X] (RatFunc ℚ)) X
  rw [eval₂_C_X, RatFunc.algebraMap_X] at this
  rw [this]
  congr 1
  ext a
  simp

lemma eval_inv_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹ p ≠ 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  letI : Invertible (RatFunc.X⁻¹ : RatFunc ℚ) := invertibleOfNonzero (inv_ne_zero hX)
  have h := eval₂_reflect_mul_pow (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X⁻¹) p.natDegree p le_rfl
  rw [invOf_eq_inv, inv_inv, eval₂_X_eq] at h
  rw [← h]
  refine mul_ne_zero ?_ (pow_ne_zero _ (inv_ne_zero hX))
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))]
  exact fun h0 => hp (by simpa using h0)

/-- The involution `X ↦ X⁻¹` of `ℚ(X)`. -/
def σ : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom (eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹)
    (fun _ hp => Submonoid.mem_comap.2
      (mem_nonZeroDivisors_of_ne_zero (eval_inv_ne_zero (nonZeroDivisors.ne_zero hp))))

lemma σ_alg (p : ℚ[X]) :
    σ (algebraMap ℚ[X] (RatFunc ℚ) p) = eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹ p := by
  simp [σ]

lemma σ_X : σ RatFunc.X = RatFunc.X⁻¹ := by
  have := σ_alg X
  rw [eval₂_X, RatFunc.algebraMap_X] at this
  exact this

lemma σ_C (a : ℚ) : σ (algebraMap ℚ (RatFunc ℚ) a) = algebraMap ℚ (RatFunc ℚ) a := by
  have := σ_alg (C a)
  rw [eval₂_C, alg_C] at this
  exact this

lemma σσ (f : RatFunc ℚ) : σ (σ f) = f := by
  have : σ.comp σ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [alg_C, σ_C, σ_C]
    · simp only [RingHom.comp_apply, RingHom.id_apply, RatFunc.algebraMap_X]
      rw [σ_X, map_inv₀, σ_X, inv_inv]
  exact congrArg (fun g => g f) this

lemma σ_zι_X : σ (zι X) = RatFunc.X⁻¹ := by rw [zι_X, σ_X]

open Classical in
/-- The valuation at infinity. -/
def vInf : Valuation (RatFunc ℚ) (WithZero (Multiplicative ℤ)) := RatFunc.inftyValuation ℚ

lemma vInf_σzι_le (b : ℤ[X]) : vInf (σ (zι b)) ≤ 1 := by
  have hmem : ∀ b : ℤ[X], σ (zι b) ∈ vInf.integer := by
    intro b
    induction b using Polynomial.induction_on with
    | C a =>
      rw [zι_C, map_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact Subring.add_mem _ hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine Subring.mul_mem _ h ?_
      rw [σ_zι_X]
      show vInf RatFunc.X⁻¹ ≤ 1
      classical
      have h1 := RatFunc.inftyValuation.X_inv ℚ
      rw [one_div] at h1
      have h2 : vInf RatFunc.X⁻¹ = WithZero.exp (-1 : ℤ) := by
        unfold vInf
        convert h1
      rw [h2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      norm_num
  exact hmem b

lemma vInf_zι {p : ℤ[X]} (hp : p ≠ 0) : vInf (zι p) = WithZero.exp (p.natDegree : ℤ) := by
  classical
  have hp' : p.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).2 hp
  unfold vInf
  rw [zι_apply]
  convert RatFunc.inftyValuation.polynomial ℚ hp' using 2
  · convert RatFunc.inftyValuation_apply ℚ
  · rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]

/-- Finite dimensionality survives twisting the structure map by `σ`. -/
lemma fin_comp {K : Type} [Field K] (φ : RatFunc ℚ →+* K)
    (hfin : letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K) :
    letI := (φ.comp σ).toAlgebra; FiniteDimensional (RatFunc ℚ) K := by
  have h1 : ∃ (n : ℕ) (s : Fin n → K), ∀ x : K, ∃ c : Fin n → RatFunc ℚ,
      x = ∑ i, φ (c i) * s i := by
    letI := φ.toAlgebra
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := RatFunc ℚ) (M := K)
    refine ⟨n, s, fun x => ?_⟩
    have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    exact ⟨c, hc.symm⟩
  obtain ⟨n, s, hs⟩ := h1
  letI := (φ.comp σ).toAlgebra
  rw [FiniteDimensional, Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range s, Set.finite_range s, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc⟩ := hs x
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i => σ (c i), ?_⟩
  show ∑ i, (φ.comp σ) (σ (c i)) * s i = x
  simp [σσ, hc]

/-- The integral closure of `ℤ[t]` is a finitely generated `ℤ[t]`-module. -/
theorem gens {K : Type} [Field K] (φ : RatFunc ℚ →+* K)
    (hfin : letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K) :
    ∃ (n : ℕ) (g : Fin n → K), ∀ x : K,
      (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)).IsIntegralElem x →
      ∃ a : Fin n → ℤ[X], x = ∑ i, eval₂ (Int.castRingHom K) (φ RatFunc.X) (a i) * g i := by
  letI : Algebra (RatFunc ℚ) K := φ.toAlgebra
  letI : Algebra ℤ[X] (RatFunc ℚ) := zι.toAlgebra
  letI : Algebra ℤ[X] K := (φ.comp zι).toAlgebra
  haveI : IsScalarTower ℤ[X] (RatFunc ℚ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing ℤ[X] (RatFunc ℚ) := zι_isFractionRing
  have hcomp : φ.comp zι = eval₂RingHom (Int.castRingHom K) (φ RatFunc.X) :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [zι_X])
  haveI := IsIntegralClosure.finite ℤ[X] (RatFunc ℚ) K (integralClosure ℤ[X] K)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ[X]) (M := integralClosure ℤ[X] K)
  refine ⟨n, fun i => (s i : K), fun x hx => ?_⟩
  have hx' : IsIntegral ℤ[X] x := by
    rw [IsIntegral, show algebraMap ℤ[X] K = φ.comp zι from rfl, hcomp]
    exact hx
  have hmem : (⟨x, hx'⟩ : integralClosure ℤ[X] K) ∈ Submodule.span ℤ[X] (Set.range s) :=
    hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  change _ = x at this
  rw [← this, show ((∑ i, c i • s i : integralClosure ℤ[X] K) : K) =
      ∑ i, ((c i • s i : integralClosure ℤ[X] K) : K) from
    map_sum (integralClosure ℤ[X] K).val _ _]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ((c i • s i : integralClosure ℤ[X] K) : K) = _
  rw [Subalgebra.coe_smul, Algebra.smul_def, show algebraMap ℤ[X] K = φ.comp zι from rfl, hcomp]
  rfl

/-- Every element has an integral `ℤ[t]`-multiple. -/
theorem exists_int_mult {K : Type} [Field K] (φ : RatFunc ℚ →+* K)
    (hfin : letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K) (y : K) :
    ∃ a : ℤ[X], a ≠ 0 ∧ (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)).IsIntegralElem
      (eval₂ (Int.castRingHom K) (φ RatFunc.X) a * y) := by
  letI : Algebra (RatFunc ℚ) K := φ.toAlgebra
  letI : Algebra ℤ[X] (RatFunc ℚ) := zι.toAlgebra
  letI : Algebra ℤ[X] K := (φ.comp zι).toAlgebra
  haveI : IsScalarTower ℤ[X] (RatFunc ℚ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing ℤ[X] (RatFunc ℚ) := zι_isFractionRing
  have hcomp : φ.comp zι = eval₂RingHom (Int.castRingHom K) (φ RatFunc.X) :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [zι_X])
  obtain ⟨a, ha, h⟩ := exists_integral_multiples ℤ[X] (RatFunc ℚ) (L := K) {y}
  refine ⟨a, ha, ?_⟩
  have h' := h y (Finset.mem_singleton_self y)
  rw [IsIntegral, show algebraMap ℤ[X] K = φ.comp zι from rfl, hcomp, Algebra.smul_def,
    show algebraMap ℤ[X] K = φ.comp zι from rfl, hcomp] at h'
  exact h'

lemma comp_zι {K : Type} [Field K] (φ : RatFunc ℚ →+* K) :
    φ.comp zι = eval₂RingHom (Int.castRingHom K) (φ RatFunc.X) :=
  Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [zι_X])

lemma comp_σ_zι {K : Type} [Field K] (φ : RatFunc ℚ →+* K) :
    (φ.comp σ).comp zι = eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)⁻¹ :=
  Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [σ_zι_X])

lemma isIntegralElem_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x y : S}
    (hx : f.IsIntegralElem x) (hy : f.IsIntegralElem y) : f.IsIntegralElem (x * y) := by
  letI := f.toAlgebra
  exact IsIntegral.mul hx hy

/-- **L6.** A `ℤ`-submodule of `K` whose elements become integral over `ℤ[t]` after multiplying
by a fixed `q ≠ 0`, and integral over `ℤ[t⁻¹]` after multiplying by a fixed `r ≠ 0`,
is finitely generated. Here `t = φ X` and `K` is finite over `ℚ(t)`. -/
theorem fg_of_integral {K : Type} [Field K] (φ : RatFunc ℚ →+* K)
    (hfin : letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K)
    (M : Submodule ℤ K) (q r : K) (hq : q ≠ 0) (hr : r ≠ 0)
    (h0 : ∀ x ∈ M, (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)).IsIntegralElem (q * x))
    (hi : ∀ x ∈ M, (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)⁻¹).IsIntegralElem (r * x)) :
    M.FG := by
  classical
  have hfin' := fin_comp φ hfin
  have hX' : (φ.comp σ) RatFunc.X = (φ RatFunc.X)⁻¹ := by simp [σ_X]
  obtain ⟨u, hu, hu'⟩ := exists_int_mult φ hfin q⁻¹
  obtain ⟨w, hw, hw'⟩ := exists_int_mult (φ.comp σ) hfin' r⁻¹
  obtain ⟨n, g, hg⟩ := gens φ hfin
  obtain ⟨n', g', hg'⟩ := gens (φ.comp σ) hfin'
  simp only [hX'] at hw' hg'
  have hf0 : ∀ c : ℤ[X], eval₂ (Int.castRingHom K) (φ RatFunc.X) c = φ (zι c) := fun c => by
    show _ = (φ.comp zι) c
    rw [comp_zι]; rfl
  have hfi : ∀ c : ℤ[X], eval₂ (Int.castRingHom K) (φ RatFunc.X)⁻¹ c = φ (σ (zι c)) := fun c => by
    show _ = ((φ.comp σ).comp zι) c
    rw [comp_σ_zι]; rfl
  have hux : ∀ x ∈ M, (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)).IsIntegralElem
      (eval₂ (Int.castRingHom K) (φ RatFunc.X) u * x) := fun x hx => by
    have := isIntegralElem_mul _ hu' (h0 x hx)
    rwa [mul_assoc, inv_mul_cancel_left₀ hq] at this
  have hwx : ∀ x ∈ M, (eval₂RingHom (Int.castRingHom K) (φ RatFunc.X)⁻¹).IsIntegralElem
      (eval₂ (Int.castRingHom K) (φ RatFunc.X)⁻¹ w * x) := fun x hx => by
    have := isIntegralElem_mul _ hw' (hi x hx)
    rwa [mul_assoc, inv_mul_cancel_left₀ hr] at this
  letI : Algebra (RatFunc ℚ) K := φ.toAlgebra
  haveI : FiniteDimensional (RatFunc ℚ) K := hfin
  set d := Module.finrank (RatFunc ℚ) K
  let e := Module.finBasis (RatFunc ℚ) K
  have hrepr : ∀ (c : RatFunc ℚ) (y : K) (j : Fin d), e.repr (φ c * y) j = c * e.repr y j := by
    intro c y j
    rw [show φ c * y = c • y from rfl, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrepr_sum : ∀ {m : ℕ} (c : Fin m → RatFunc ℚ) (y : Fin m → K) (j : Fin d),
      e.repr (∑ i, φ (c i) * y i) j = ∑ i, c i * e.repr (y i) j := by
    intro m c y j
    rw [map_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl (fun i _ => hrepr _ _ _)
  let P : Fin n × Fin d → RatFunc ℚ := fun ij => e.repr (g ij.1) ij.2
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℤ[X], s ≠ 0 ∧ ∀ ij, ∃ y, zι y = zι s * P ij := by
    letI : Algebra ℤ[X] (RatFunc ℚ) := zι.toAlgebra
    haveI : IsFractionRing ℤ[X] (RatFunc ℚ) := zι_isFractionRing
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ[X]) Finset.univ P
    refine ⟨b, nonZeroDivisors.ne_zero b.2, fun ij => ?_⟩
    obtain ⟨y, hy⟩ := hb ij (Finset.mem_univ _)
    exact ⟨y, by rw [Algebra.smul_def] at hy; exact hy⟩
  choose ys hys using hs
  simp only [P] at hys
  have hsu : zι (s * u) ≠ 0 :=
    (map_ne_zero_iff _ zι_injective).2 (mul_ne_zero hs0 hu)
  have hw0 : vInf (σ (zι w)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ σ.injective, map_ne_zero_iff _ zι_injective]
    exact hw
  let G : WithZero (Multiplicative ℤ) := Finset.univ.sup (fun ij : Fin n' × Fin d => vInf (e.repr (g' ij.1) ij.2))
  set Λ := vInf (zι (s * u)) * (G * (vInf (σ (zι w)))⁻¹) with hΛdef
  obtain ⟨D, hD⟩ : ∃ D : ℕ, Λ ≤ WithZero.exp (D : ℤ) := by
    by_cases hΛ : Λ = 0
    · exact ⟨0, by rw [hΛ]; exact zero_le⟩
    · refine ⟨(Λ.log).toNat, ?_⟩
      conv_lhs => rw [← WithZero.exp_log hΛ]
      rw [WithZero.exp_le_exp]
      exact Int.self_le_toNat _
  refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range
    (fun jk : Fin d × Fin (D + 1) => φ (zι (X ^ (jk.2 : ℕ)) / zι (s * u)) * e jk.1))) ?_
  intro x hx
  have key : ∀ j, ∃ p : ℤ[X], p.natDegree ≤ D ∧ e.repr x j = zι p / zι (s * u) := by
    intro j
    obtain ⟨a, ha⟩ := hg _ (hux x hx)
    obtain ⟨b, hb⟩ := hg' _ (hwx x hx)
    simp only [hf0] at ha
    simp only [hfi] at hb
    have ha' := congrArg (fun y => e.repr y j) ha
    have hb' := congrArg (fun y => e.repr y j) hb
    simp only [hrepr, hrepr_sum] at ha' hb'
    refine ⟨∑ i, a i * ys (i, j), ?_, ?_⟩
    · by_cases hp0 : ∑ i, a i * ys (i, j) = 0
      · rw [hp0, natDegree_zero]; exact Nat.zero_le _
      have heq : zι (∑ i, a i * ys (i, j)) = zι (s * u) * e.repr x j := by
        rw [map_sum, map_mul, mul_assoc, ha', Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, hys (i, j)]
        ring
      have hvc : vInf (e.repr x j) ≤ G * (vInf (σ (zι w)))⁻¹ := by
        rw [le_mul_inv_iff₀ (zero_lt_iff.2 hw0), mul_comm, ← map_mul, hb']
        refine Valuation.map_sum_le _ (fun i _ => ?_)
        rw [map_mul]
        calc vInf (σ (zι (b i))) * vInf (e.repr (g' i) j) ≤ 1 * G :=
              mul_le_mul' (vInf_σzι_le _) (Finset.le_sup
                (f := fun ij : Fin n' × Fin d => vInf (e.repr (g' ij.1) ij.2))
                (Finset.mem_univ (i, j)))
          _ = G := one_mul G
      have hv : vInf (zι (∑ i, a i * ys (i, j))) ≤ WithZero.exp (D : ℤ) := by
        rw [heq, map_mul]
        exact le_trans (mul_le_mul_right hvc _) hD
      rw [vInf_zι hp0, WithZero.exp_le_exp] at hv
      exact_mod_cast hv
    · have heq : zι (∑ i, a i * ys (i, j)) = zι (s * u) * e.repr x j := by
        rw [map_sum, map_mul, mul_assoc, ha', Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, hys (i, j)]
        ring
      rw [heq]
      field_simp
  choose p hpD hp using key
  have hx_eq : x = ∑ j, φ (e.repr x j) * e j := (e.sum_repr x).symm
  rw [hx_eq]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [hp j, as_sum_range' (p j) (D + 1) (by have := hpD j; omega), map_sum, Finset.sum_div,
    map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ (fun k hk => ?_)
  have hmon : zι (monomial k ((p j).coeff k)) / zι (s * u) =
      ((p j).coeff k : ℤ) • (zι (X ^ k) / zι (s * u)) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, zι_C, zsmul_eq_mul, mul_div_assoc]
  rw [hmon, map_zsmul, smul_mul_assoc]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(j, ⟨k, Finset.mem_range.1 hk⟩), rfl⟩)

/-- Being in every valuation subring containing `t` means being integral over `ℤ[t]`. -/
lemma isIntegralElem_of_valuation {K : Type} [Field K] (t x : K)
    (h : ∀ R : ValuationSubring K, t ∈ R → x ∈ R) :
    (eval₂RingHom (Int.castRingHom K) t).IsIntegralElem x := by
  have hx : x ∈ (integralClosure (Subring.closure ({t} : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset]
    simp only [Subring.mem_iInf]
    intro V
    exact h V.1 (V.2 (Set.mem_singleton t))
  obtain ⟨p, hpm, hp⟩ := (show IsIntegral (Subring.closure ({t} : Set K)) x from hx)
  set f := eval₂RingHom (Int.castRingHom K) t
  have hS : Subring.closure ({t} : Set K) ≤ f.range := by
    rw [Subring.closure_le, Set.singleton_subset_iff]
    exact ⟨X, by simp [f]⟩
  set p' := p.map (Subring.closure ({t} : Set K)).subtype
  have hlift : p' ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact hS (p.coeff k).2
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hpm.map _)
  refine ⟨Q, hQm, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact hp

/-- **L6, valuative form.** -/
theorem fg_of_valuation {K : Type} [Field K] (φ : RatFunc ℚ →+* K)
    (hfin : letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K)
    (M : Submodule ℤ K) (q r : K) (hq : q ≠ 0) (hr : r ≠ 0)
    (h0 : ∀ x ∈ M, ∀ R : ValuationSubring K, φ RatFunc.X ∈ R → q * x ∈ R)
    (hi : ∀ x ∈ M, ∀ R : ValuationSubring K, (φ RatFunc.X)⁻¹ ∈ R → r * x ∈ R) :
    M.FG :=
  fg_of_integral φ hfin M q r hq hr
    (fun x hx => isIntegralElem_of_valuation _ _ (h0 x hx))
    (fun x hx => isIntegralElem_of_valuation _ _ (hi x hx))

end

end ParshinGSFS
