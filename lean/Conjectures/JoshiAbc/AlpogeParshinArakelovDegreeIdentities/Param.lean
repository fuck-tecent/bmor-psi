import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs

/-!
P1 : the embeddings of a one-variable function field over a fixed `σ : E → ℂ` are the points of a
plane curve `F(t, y) = 0` (with `y` a primitive element over `E(t)`), smooth there, and every
element of the field is a holomorphic function of `(t, y)` whose derivative along the curve is
given by the Kaehler differential.
-/

open Polynomial
open scoped nonZeroDivisors

theorem paramMapNeZero {F α β : Type*} [DivisionRing α] [Semiring β] [Nontrivial β] [FunLike F α β]
    [MonoidWithZeroHomClass F α β] (f : F) {a : α} : f a ≠ 0 ↔ a ≠ 0 :=
  map_ne_zero f

namespace ArakDeg

noncomputable section

namespace ParamAux

section Coord

variable {E K : Type} [Field E] [Field K] [Algebra E K]

/-- the set of elements whose differential is a multiple of `D t` contains `E(t)` -/
theorem coord_D_mem_span_of_mem (t : K) {x : K} (hx : x ∈ IntermediateField.adjoin E {t}) :
    KaehlerDifferential.D E K x ∈ K ∙ KaehlerDifferential.D E K t := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.mem_span_singleton_self _
  | algebraMap x => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h1 =>
    rw [Derivation.leibniz_inv]
    exact Submodule.smul_mem _ _ h1
  | mul x y _ _ h1 h2 =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)

theorem coord_span_of_algebraic [CharZero E] (t : K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) K) (ω : KaehlerDifferential E K) :
    ω ∈ K ∙ KaehlerDifferential.D E K t := by
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : Algebra.IsSeparable F K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_isSeparable F K
  have h0 : KaehlerDifferential.map E F K K ω = 0 := Subsingleton.elim _ _
  obtain ⟨u, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map E F K ω).mp h0
  clear h0
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul k w =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ _ ?_
    have hw : w ∈ Submodule.span F (Set.range (KaehlerDifferential.D E F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, rfl⟩ := hw
      rw [KaehlerDifferential.map_D]
      exact coord_D_mem_span_of_mem t y.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a w _ hw =>
      rw [LinearMap.map_smul]
      exact Submodule.smul_of_tower_mem _ a hw

/-- in a function field of transcendence degree one, `K` is finite over `E(t)` for every
transcendental `t` -/
theorem coord_finite (hK : PluriRank.FFHyp E K) (t : K) (ht : Transcendental E t) :
    FiniteDimensional (IntermediateField.adjoin E {t}) K := by
  obtain ⟨t0, ht0, -, hfin⟩ := hK.sep
  have alg0 : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range fun _ : Unit => t0)) K := by
    rw [Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin E {t0}) (IntermediateField.adjoin E {t0}) K
  have hb0 : IsTranscendenceBasis E (fun _ : Unit => t0) :=
    (algebraicIndependent_unique_type_iff.mpr ht0).isTranscendenceBasis_iff_isAlgebraic.mpr alg0
  have htr := hb0.cardinalMk_eq_trdeg
  have hb : IsTranscendenceBasis E (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      htr.symm.le
  have alg := hb.isAlgebraic_field
  rw [Set.range_const] at alg
  set F := IntermediateField.adjoin E {t}
  have hint : IsIntegral F t0 := (alg.isAlgebraic t0).isIntegral
  have hF1 : FiniteDimensional F (IntermediateField.adjoin F {t0}) :=
    IntermediateField.adjoin.finiteDimensional hint
  set L := IntermediateField.adjoin F {t0}
  have hle : IntermediateField.adjoin E {t0} ≤ L.restrictScalars E := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin F {t0} (Set.mem_singleton t0)
  let : Algebra (IntermediateField.adjoin E {t0}) L :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin E {t0}) L K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite L K := Module.Finite.of_restrictScalars_finite (IntermediateField.adjoin E {t0}) L K
  exact Module.Finite.trans L K

end Coord

section Cx

variable {E : Type} [Field E] (σ : E →+* ℂ)

/-- complex evaluation of a two-variable polynomial (outer variable `Y`, inner variable `T`) -/
def evC (Q : (Polynomial E)[X]) (z : ℂ × ℂ) : ℂ := Q.eval₂ (Polynomial.eval₂RingHom σ z.1) z.2

/-- the derivative in the inner variable `T` -/
def dT (Q : (Polynomial E)[X]) : (Polynomial E)[X] := Q.sum (fun n a => monomial n (derivative a))

theorem dT_add (p q : (Polynomial E)[X]) : dT (p + q) = dT p + dT q :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])

theorem dT_monomial (n : ℕ) (a : Polynomial E) : dT (monomial n a) = monomial n (derivative a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem evC_add (p q : (Polynomial E)[X]) (z : ℂ × ℂ) :
    evC σ (p + q) z = evC σ p z + evC σ q z := eval₂_add _ _

theorem evC_monomial (n : ℕ) (a : Polynomial E) (z : ℂ × ℂ) :
    evC σ (monomial n a) z = (a.map σ).eval z.1 * z.2 ^ n := by
  simp [evC, eval_map]

theorem evC_hasFDerivAt (Q : (Polynomial E)[X]) (z : ℂ × ℂ) :
    HasFDerivAt (evC σ Q) (evC σ (dT Q) z • ContinuousLinearMap.fst ℂ ℂ ℂ +
      evC σ (derivative Q) z • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : evC σ (p + q) = fun w => evC σ p w + evC σ q w := funext fun w => evC_add σ p q w
    rw [h, dT_add, evC_add, derivative_add, evC_add]
    convert hp.add hq using 1
    ext <;> simp
  | monomial n a =>
    have h : evC σ (monomial n a) = fun w => (a.map σ).eval w.1 * w.2 ^ n :=
      funext fun w => evC_monomial σ n a w
    rw [h, dT_monomial, evC_monomial, derivative_monomial, evC_monomial]
    have hA : HasFDerivAt (fun w : ℂ × ℂ => (a.map σ).eval w.1)
        ((a.map σ).derivative.eval z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
      ((a.map σ).hasDerivAt z.1).comp_hasFDerivAt z (hasFDerivAt_fst)
    have hB : HasFDerivAt (fun w : ℂ × ℂ => w.2 ^ n)
        (((n : ℂ) * z.2 ^ (n - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
      (hasDerivAt_pow n z.2).comp_hasFDerivAt z (hasFDerivAt_snd)
    convert hA.mul hB using 1
    ext <;> simp [derivative_map] <;> ring

theorem evC_contDiff (Q : (Polynomial E)[X]) : ContDiff ℂ 1 (evC σ Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : evC σ (p + q) = fun w => evC σ p w + evC σ q w := funext fun w => evC_add σ p q w
    rw [h]
    exact hp.add hq
  | monomial n a =>
    have h : evC σ (monomial n a) = fun w => (a.map σ).eval w.1 * w.2 ^ n :=
      funext fun w => evC_monomial σ n a w
    rw [h]
    have h1 : ContDiff ℂ 1 (fun T : ℂ => (a.map σ).eval T) := by
      simpa using contDiff_aeval (𝕜 := ℂ) (a.map σ) 1
    exact (h1.comp contDiff_fst).mul (contDiff_snd.pow n)

theorem fderiv_apply_10 {f : ℂ × ℂ → ℂ} {a b : ℂ} {z : ℂ × ℂ}
    (h : HasFDerivAt f (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) z) :
    fderiv ℂ f z (1, 0) = a := by
  rw [h.fderiv]; simp

theorem fderiv_apply_01 {f : ℂ × ℂ → ℂ} {a b : ℂ} {z : ℂ × ℂ}
    (h : HasFDerivAt f (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) z) :
    fderiv ℂ f z (0, 1) = b := by
  rw [h.fderiv]; simp

end Cx

section Alg

variable {E K : Type} [Field E] [Field K] [Algebra E K]

/-- evaluation of a two-variable polynomial at `(t, y)` in `K` -/
def evK (t y : K) (Q : (Polynomial E)[X]) : K := Q.eval₂ (aeval t).toRingHom y

theorem evK_add (t y : K) (p q : (Polynomial E)[X]) : evK t y (p + q) = evK t y p + evK t y q :=
  eval₂_add _ _

theorem evK_D (t y : K) (Q : (Polynomial E)[X]) : KaehlerDifferential.D E K (evK t y Q) =
    evK t y (dT Q) • KaehlerDifferential.D E K t +
      evK t y (derivative Q) • KaehlerDifferential.D E K y := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evK_add, map_add, hp, hq, dT_add, derivative_add, evK_add, evK_add]
    module
  | monomial n a =>
    simp only [evK, eval₂_monomial, dT_monomial, derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, map_mul,
      map_natCast]
    module

theorem tau_comp (σ : E →+* ℂ) (t : K) (τ : K →+* ℂ) (hτ : τ.comp (algebraMap E K) = σ) :
    τ.comp (aeval t).toRingHom = eval₂RingHom σ (τ t) := by
  subst hτ
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

theorem tau_evK (σ : E →+* ℂ) (t y : K) (τ : K →+* ℂ) (hτ : τ.comp (algebraMap E K) = σ)
    (Q : (Polynomial E)[X]) : τ (evK t y Q) = evC σ Q (τ t, τ y) := by
  rw [evK, Polynomial.hom_eval₂, tau_comp σ t τ hτ]
  rfl

theorem tau_aeval (σ : E →+* ℂ) (t : K) (τ : K →+* ℂ) (hτ : τ.comp (algebraMap E K) = σ)
    (b : Polynomial E) : τ (aeval t b) = (b.map σ).eval (τ t) := by
  have := congrArg (fun f => f b) (tau_comp σ t τ hτ)
  simpa [eval_map] using this

end Alg

section Fld

variable {E K : Type} [Field E] [Field K] [Algebra E K]

/-- the polynomial ring `E[X]` mapped to `E(t)` by `X ↦ t` -/
def φL (t : K) : Polynomial E →+* IntermediateField.adjoin E {t} :=
  (aeval (IntermediateField.AdjoinSimple.gen E t)).toRingHom

theorem coe_φL (t : K) (r : Polynomial E) :
    ((φL t r : IntermediateField.adjoin E {t}) : K) = aeval t r := by
  show algebraMap (IntermediateField.adjoin E {t}) K
    (aeval (IntermediateField.AdjoinSimple.gen E t) r) = _
  rw [← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem algebraMap_comp_φL (t : K) :
    (algebraMap (IntermediateField.adjoin E {t}) K).comp (φL t) = (aeval t).toRingHom :=
  RingHom.ext fun r => coe_φL t r

theorem frac (t : K) (c : IntermediateField.adjoin E {t}) :
    ∃ r s : Polynomial E, φL t s ≠ 0 ∧ c = φL t r / φL t s := by
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff E c.1).mp c.2
  by_cases hs : aeval t s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    apply Subtype.ext
    rw [h, hs, div_zero]
    simp
  · refine ⟨r, s, fun h0 => hs ?_, Subtype.ext ?_⟩
    · rw [← coe_φL, h0]; rfl
    · rw [h, IntermediateField.coe_div, coe_φL, coe_φL]

theorem rep (t : K) (q : (IntermediateField.adjoin E {t})[X]) :
    ∃ (A : (Polynomial E)[X]) (B : Polynomial E), φL t B ≠ 0 ∧ A.map (φL t) = C (φL t B) * q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A1, B1, h1, e1⟩ := hp
    obtain ⟨A2, B2, h2, e2⟩ := hq
    refine ⟨C B2 * A1 + C B1 * A2, B1 * B2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, e1, e2, map_mul, C_mul]
    ring
  | monomial n c =>
    obtain ⟨r, s, hs, rfl⟩ := frac t c
    refine ⟨monomial n r, s, hs, ?_⟩
    rw [Polynomial.map_monomial, C_mul_monomial, mul_div_cancel₀ _ hs]

theorem evK_eq (t y : K) (Q : (Polynomial E)[X]) : evK t y Q = aeval y (Q.map (φL t)) := by
  rw [evK, aeval_def, eval₂_map, algebraMap_comp_φL]

theorem lift_key {L' : Type} [Field L'] (φ : Polynomial E →+* L')
    (hφ : (Polynomial E)⁰ ≤ L'⁰.comap φ) (r : Polynomial E) :
    RatFunc.liftRingHom φ hφ (algebraMap _ _ r) = φ r := by
  have := RatFunc.liftRingHom_apply_div φ hφ r 1
  rwa [map_one, div_one, map_one, div_one] at this

theorem lift_exists (t : K) (ht : Transcendental E t) (σ : E →+* ℂ) (T : ℂ)
    (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0) :
    ∃ τ0 : IntermediateField.adjoin E {t} →+* ℂ, ∀ r, τ0 (φL t r) = eval₂ σ T r := by
  have hinj : Function.Injective (φL (E := E) t) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hne
    exact ht ⟨r, hne, by rw [← coe_φL, hr]; rfl⟩
  have hinjT : Function.Injective (eval₂RingHom σ T) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hne
    exact hT r hne (by rw [eval_map]; exact hr)
  let e := RatFunc.liftRingHom (φL t) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  let ψ := RatFunc.liftRingHom (eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinjT)
  have he : Function.Bijective e := by
    refine ⟨e.injective, fun c => ?_⟩
    obtain ⟨r, s, hs, rfl⟩ := frac t c
    exact ⟨algebraMap _ _ r / algebraMap _ _ s, RatFunc.liftRingHom_apply_div _ _ _ _⟩
  let eL := RingEquiv.ofBijective e he
  refine ⟨ψ.comp eL.symm.toRingHom, fun r => ?_⟩
  have h1 : eL.symm (φL t r) = algebraMap _ (RatFunc E) r := by
    rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply]
    exact (lift_key _ _ r).symm
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1, lift_key]
  rfl

theorem ext_exists {L' : Type} [Field L'] [Algebra L' K] (y : K) (hint : IsIntegral L' y)
    (hy : IntermediateField.adjoin L' {y} = ⊤) (τ0 : L' →+* ℂ) (Y : ℂ)
    (hY : eval₂ τ0 Y (minpoly L' y) = 0) :
    ∃ τ : K →+* ℂ, (∀ c, τ (algebraMap L' K c) = τ0 c) ∧ τ y = Y := by
  let : Algebra L' ℂ := τ0.toAlgebra
  have hmem : Y ∈ (minpoly L' y).aroots ℂ := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hint, by rw [aeval_def]; exact hY⟩
  let ψ := (IntermediateField.algHomAdjoinIntegralEquiv L' hint).symm ⟨Y, hmem⟩
  let f : K →ₐ[L'] ℂ := ψ.comp ((IntermediateField.equivOfEq hy).symm.toAlgHom.comp
    IntermediateField.topEquiv.symm.toAlgHom)
  refine ⟨f.toRingHom, fun c => f.commutes c, ?_⟩
  exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen L' hint ⟨Y, hmem⟩

end Fld


end ParamAux

open ParamAux in
/-- P1 : the embeddings over `σ` are the points of a plane curve `F(t, y) = 0`, smooth there,
every function of the field is a holomorphic function `R` near those points, and `dx/dt`
is the derivative of `R` along the curve. -/
theorem param {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] (hK : PluriRank.FFHyp E K)
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t) :
    ∃ (y : K) (F : ℂ × ℂ → ℂ), ContDiff ℂ 1 F ∧
      (∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
        F (τ t, τ y) = 0 ∧ fderiv ℂ F (τ t, τ y) (0, 1) ≠ 0) ∧
      (∀ T Y : ℂ, Gen σ T → F (T, Y) = 0 →
        ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = T ∧ τ y = Y) ∧
      (∀ τ τ' : K →+* ℂ, τ.comp (algebraMap E K) = σ → τ'.comp (algebraMap E K) = σ →
        τ t = τ' t → τ y = τ' y → τ = τ') ∧
      ∀ x v : K, KaehlerDifferential.D E K x = v • KaehlerDifferential.D E K t →
        ∃ (R : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)), IsOpen W ∧ ContDiffOn ℂ 1 R W ∧
          ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
            (τ t, τ y) ∈ W ∧ τ x = R (τ t, τ y) ∧
            fderiv ℂ R (τ t, τ y) (1, 0) - fderiv ℂ R (τ t, τ y) (0, 1) *
              fderiv ℂ F (τ t, τ y) (1, 0) / fderiv ℂ F (τ t, τ y) (0, 1) = τ v := by
  classical
  have hfin : FiniteDimensional (IntermediateField.adjoin E {t}) K := coord_finite hK t ht
  have : CharZero (IntermediateField.adjoin E {t}) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin E {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin E {t}) K
  have hint : IsIntegral (IntermediateField.adjoin E {t}) y := IsIntegral.of_finite _ y
  have hDt : KaehlerDifferential.D E K t ≠ 0 := by
    have hspan := coord_span_of_algebraic t
      (Algebra.IsAlgebraic.of_finite (IntermediateField.adjoin E {t}) K)
    intro h0
    obtain ⟨t0, -, hD0, -⟩ := hK.sep
    have := hspan (KaehlerDifferential.D E K t0)
    rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    exact hD0 this
  obtain ⟨P, c, hc, hPc⟩ := rep t (minpoly (IntermediateField.adjoin E {t}) y)
  have hP0 : evK t y P = 0 := by
    rw [evK_eq, hPc, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have hPY : evK t y (derivative P) ≠ 0 := by
    rw [evK_eq, ← derivative_map, hPc, derivative_C_mul, map_mul, aeval_C]
    exact mul_ne_zero ((paramMapNeZero _).mpr hc)
      ((Algebra.IsSeparable.isSeparable _ y).aeval_derivative_ne_zero (minpoly.aeval _ y))
  have hgen : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
      ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval (τ t) ≠ 0 := by
    intro τ hτ g hg
    rw [← tau_aeval σ t τ hτ]
    exact (paramMapNeZero τ).mpr (fun h => ht ⟨g, hg, h⟩)
  have hrepx : ∀ x : K, ∃ (A : (Polynomial E)[X]) (B : Polynomial E), aeval t B ≠ 0 ∧
      evK t y A = aeval t B * x := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin (IntermediateField.adjoin E {t}) {y}).toSubalgebra := by
      rw [hy]; simp
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx
    obtain ⟨A, B, hB, hAB⟩ := rep t q
    refine ⟨A, B, ?_, ?_⟩
    · rw [← coe_φL]
      exact fun h => hB (Subtype.ext h)
    · rw [evK_eq, hAB, map_mul, aeval_C]
      rw [show algebraMap (IntermediateField.adjoin E {t}) K (φL t B) = aeval t B from coe_φL t B]
  refine ⟨y, evC σ P, evC_contDiff σ P, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨by rw [← tau_evK σ t y τ hτ, hP0, map_zero], ?_⟩
    rw [fderiv_apply_01 (evC_hasFDerivAt σ P _), ← tau_evK σ t y τ hτ]
    exact (paramMapNeZero τ).mpr hPY
  · intro T Y hT hF
    obtain ⟨τ0, hτ0⟩ := lift_exists t ht σ T hT
    have hcomp : τ0.comp (φL t) = eval₂RingHom σ T := RingHom.ext hτ0
    have hY : eval₂ τ0 Y (minpoly (IntermediateField.adjoin E {t}) y) = 0 := by
      have h1 : evC σ P (T, Y) = τ0 (φL t c) * eval₂ τ0 Y (minpoly _ y) := by
        rw [evC, ← hcomp, ← eval₂_map, hPc, eval₂_mul, eval₂_C]
      rw [hF] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left ((paramMapNeZero τ0).mpr hc)
    obtain ⟨τ, hτL, hτy⟩ := ext_exists y hint hy τ0 Y hY
    refine ⟨τ, ?_, ?_, hτy⟩
    · ext a
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply E (IntermediateField.adjoin E {t}) K,
        hτL]
      have h2 := hτ0 (C a)
      rw [eval₂_C] at h2
      rw [← h2]
      congr 1
      simp [φL]
    · have h2 := hτ0 X
      rw [eval₂_X] at h2
      rw [← h2, ← hτL]
      congr 1
      exact ((coe_φL t X).trans (aeval_X t)).symm
  · intro τ τ' hτ hτ' ht' hy'
    ext x
    obtain ⟨A, B, hB, hAB⟩ := hrepx x
    have e1 := congrArg τ hAB
    have e2 := congrArg τ' hAB
    rw [tau_evK σ t y τ hτ, map_mul, tau_aeval σ t τ hτ] at e1
    rw [tau_evK σ t y τ' hτ', map_mul, tau_aeval σ t τ' hτ', ← ht', ← hy'] at e2
    have hb : (B.map σ).eval (τ t) ≠ 0 := hgen τ hτ B (fun h => hB (by rw [h, map_zero]))
    exact mul_left_cancel₀ hb (e1.symm.trans e2)
  · intro x v hv
    obtain ⟨A, B, hB, hAB⟩ := hrepx x
    have hK1 : aeval t B * v = evK t y (dT A) - x * aeval t (derivative B) -
        evK t y (derivative A) * evK t y (dT P) / evK t y (derivative P) := by
      have hD1 := evK_D t y A
      rw [hAB, Derivation.leibniz, hv, Derivation.map_aeval] at hD1
      have hD2 := evK_D t y P
      rw [hP0, map_zero] at hD2
      have hDy : KaehlerDifferential.D E K y = -(evK t y (dT P) / evK t y (derivative P)) •
          KaehlerDifferential.D E K t := by
        have h4 : KaehlerDifferential.D E K y = (evK t y (derivative P))⁻¹ •
            (evK t y (derivative P) • KaehlerDifferential.D E K y) := by
          rw [smul_smul, inv_mul_cancel₀ hPY, one_smul]
        rw [h4, eq_neg_of_add_eq_zero_right hD2.symm]
        module
      rw [hDy] at hD1
      have h3 : (aeval t B * v - (evK t y (dT A) - x * aeval t (derivative B) -
          evK t y (derivative A) * evK t y (dT P) / evK t y (derivative P))) •
            KaehlerDifferential.D E K t = 0 := by
        linear_combination (norm := module) hD1
      exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hDt)
    have hBc : ContDiff ℂ 1 (fun z : ℂ × ℂ => (B.map σ).eval z.1) := by
      have h1 : ContDiff ℂ 1 (fun T : ℂ => (B.map σ).eval T) := by
        simpa using contDiff_aeval (𝕜 := ℂ) (B.map σ) 1
      exact h1.comp contDiff_fst
    refine ⟨fun z => evC σ A z * ((B.map σ).eval z.1)⁻¹, {z | (B.map σ).eval z.1 ≠ 0},
      isOpen_ne_fun hBc.continuous continuous_const,
      (evC_contDiff σ A).contDiffOn.mul (hBc.contDiffOn.inv fun z hz => hz), ?_⟩
    intro τ hτ
    have hb : (B.map σ).eval (τ t) ≠ 0 := hgen τ hτ B (fun h => hB (by rw [h, map_zero]))
    refine ⟨hb, ?_, ?_⟩
    · show τ x = evC σ A (τ t, τ y) * ((B.map σ).eval (τ t))⁻¹
      rw [← tau_evK σ t y τ hτ, hAB, map_mul, tau_aeval σ t τ hτ]
      field_simp
    · have hB1 : HasFDerivAt (fun z : ℂ × ℂ => (B.map σ).eval z.1)
          ((B.map σ).derivative.eval (τ t) • ContinuousLinearMap.fst ℂ ℂ ℂ) (τ t, τ y) :=
        HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (τ t, τ y) ((B.map σ).hasDerivAt (τ t))
          hasFDerivAt_fst
      have hg : HasFDerivAt (fun z : ℂ × ℂ => ((B.map σ).eval z.1)⁻¹)
          ((-(((B.map σ).eval (τ t)) ^ 2)⁻¹) •
            ((B.map σ).derivative.eval (τ t) • ContinuousLinearMap.fst ℂ ℂ ℂ)) (τ t, τ y) :=
        HasDerivAt.comp_hasFDerivAt (f := fun z : ℂ × ℂ => (B.map σ).eval z.1) (τ t, τ y)
          (hasDerivAt_inv hb) hB1
      have hR : HasFDerivAt (fun z : ℂ × ℂ => evC σ A z * ((B.map σ).eval z.1)⁻¹) _ (τ t, τ y) :=
        (evC_hasFDerivAt σ A (τ t, τ y)).mul hg
      rw [hR.fderiv, fderiv_apply_10 (evC_hasFDerivAt σ P _),
        fderiv_apply_01 (evC_hasFDerivAt σ P _)]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero,
        zero_add]
      rw [derivative_map, ← tau_aeval σ t τ hτ, ← tau_aeval σ t τ hτ, ← tau_evK σ t y τ hτ,
        ← tau_evK σ t y τ hτ, ← tau_evK σ t y τ hτ, ← tau_evK σ t y τ hτ, ← tau_evK σ t y τ hτ,
        hAB]
      have hb' : τ (aeval t B) ≠ 0 := (paramMapNeZero τ).mpr hB
      have hPY' : τ (evK t y (derivative P)) ≠ 0 := (paramMapNeZero τ).mpr hPY
      have hK2 := congrArg τ hK1
      simp only [map_sub, map_mul, map_div₀] at hK2 ⊢
      have hv' : τ v = (τ (evK t y (dT A)) - τ x * τ (aeval t (derivative B)) -
          τ (evK t y (derivative A)) * τ (evK t y (dT P)) / τ (evK t y (derivative P))) /
            τ (aeval t B) := by
        rw [eq_div_iff hb', mul_comm]
        exact hK2
      rw [hv']
      field_simp
      ring

end

end ArakDeg
