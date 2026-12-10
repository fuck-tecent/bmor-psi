import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Points

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped ENNReal

namespace ArakDeg

noncomputable section

theorem countable_nf (E : Type) [Field E] [NumberField E] : Countable E :=
  Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm

theorem nzsd {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
    [Module (NumberField.RingOfIntegers E) V] [IsScalarTower (NumberField.RingOfIntegers E) E V]
    (M : Submodule (NumberField.RingOfIntegers E) V) :
    NoZeroSMulDivisors (NumberField.RingOfIntegers E) M := by
  refine ⟨fun {r x} h => ?_⟩
  have h' : (algebraMap (NumberField.RingOfIntegers E) E r) • (x : V) = 0 := by
    rw [algebraMap_smul]; exact congrArg Subtype.val h
  rcases smul_eq_zero.1 h' with h1 | h1
  · left
    exact (FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers E) E)
      (by rw [h1, map_zero])
  · right; exact Subtype.ext h1

theorem s_linIndep {E K V : Type} [Field E] [NumberField E] [Field K] [Algebra E K]
    [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower E K V]
    [Module (NumberField.RingOfIntegers E) V] [IsScalarTower (NumberField.RingOfIntegers E) E V]
    (M : Submodule (NumberField.RingOfIntegers E) V) {n : ℕ} (ξ : Fin n → M)
    (hξ : LinearIndependent (NumberField.RingOfIntegers E) ξ) (s : Fin n → K) (w : V)
    (h : ∀ j, ((ξ j : M) : V) = s j • w) : LinearIndependent E s := by
  have h1 : LinearIndependent (NumberField.RingOfIntegers E) (fun j => ((ξ j : M) : V)) :=
    hξ.map' M.subtype (Submodule.ker_subtype M)
  have h2 : LinearIndependent E (fun j => ((ξ j : M) : V)) :=
    (LinearIndependent.iff_fractionRing (NumberField.RingOfIntegers E) E).1 h1
  let L : K →ₗ[E] V := (LinearMap.toSpanSingleton K V w).restrictScalars E
  have h3 : (fun j => ((ξ j : M) : V)) = L ∘ s := by
    funext j; rw [h j]; rfl
  rw [h3] at h2
  exact LinearIndependent.of_comp L h2

/-- Fatou: fibre integrals of `lin` are sequentially lower semicontinuous in the coefficients -/
theorem lin_lsc {E K : Type} [Field E] [Field K] [Algebra E K] (μ : Measure ℂ) (σ : E →+* ℂ) (t : K)
    {n : ℕ} (s : Fin n → K) (p : ℝ) (hp : 0 ≤ p)
    (hmeas : ∀ c : Fin n → ℂ, Measurable (fun T : ℂ => ∑' τ : {τ : K →+* ℂ //
      τ.comp (algebraMap E K) = σ ∧ τ t = T}, lin c s p τ.1))
    (c : Fin n → ℂ) (cs : ℕ → Fin n → ℂ) (hcs : Filter.Tendsto cs Filter.atTop (nhds c)) :
    ∫⁻ T, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}, lin c s p τ.1 ∂μ ≤
      Filter.liminf (fun j => ∫⁻ T, ∑' τ : {τ : K →+* ℂ //
        τ.comp (algebraMap E K) = σ ∧ τ t = T}, lin (cs j) s p τ.1 ∂μ) Filter.atTop := by
  refine le_trans (lintegral_mono fun T => ?_) (lintegral_liminf_le fun j => hmeas (cs j))
  have hl : LowerSemicontinuous (fun c' : Fin n → ℂ => ∑' τ : {τ : K →+* ℂ //
      τ.comp (algebraMap E K) = σ ∧ τ t = T}, lin c' s p τ.1) := by
    refine lowerSemicontinuous_tsum fun τ => Continuous.lowerSemicontinuous ?_
    unfold lin
    exact (ENNReal.continuous_rpow_const).comp (continuous_enorm.comp (by fun_prop))
  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((hcs.eventually (hl c y hy)).mono fun j hj => hj.le)

theorem lin_smul {K : Type} [Field K] {n : ℕ} (l : ℂ) (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ)
    (hp : 0 ≤ p) (τ : K →+* ℂ) : lin (l • c) s p τ = ‖l‖ₑ ^ p * lin c s p τ := by
  unfold lin
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, ← enorm_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc]

theorem Igen_smul {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K) {n : ℕ}
    (l : ℂ) (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ) (hp : 0 ≤ p) :
    Igen σ t (lin (l • c) s p) = ‖l‖ₑ ^ p * Igen σ t (lin c s p) := by
  unfold Igen
  simp only [lin_smul l c s p hp, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp enorm_ne_top)

theorem lin_le {K : Type} [Field K] {n : ℕ} (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ) (hp' : 0 < p)
    (τ : K →+* ℂ) :
    lin c s p τ ≤ (n : ℝ≥0∞) ^ p * ∑ j, ‖c j‖ₑ ^ p * ‖τ (s j)‖ₑ ^ p := by
  have hp := hp'.le
  unfold lin
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, enorm_zero, Nat.cast_zero, mul_zero]
    rw [ENNReal.zero_rpow_of_pos hp']
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  set a : Fin n → ℝ≥0∞ := fun j => ‖c j‖ₑ * ‖τ (s j)‖ₑ
  obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
  have h1 : ‖∑ j, c j * τ (s j)‖ₑ ≤ (n : ℝ≥0∞) * a j0 := by
    calc ‖∑ j, c j * τ (s j)‖ₑ ≤ ∑ j, ‖c j * τ (s j)‖ₑ := eNorm_sum_le _ _
      _ = ∑ j, a j := by simp [a, enorm_mul]
      _ ≤ ∑ _j : Fin n, a j0 := Finset.sum_le_sum fun j _ => hj0 ▸ Finset.le_sup (f := a) (Finset.mem_univ j)
      _ = (n : ℝ≥0∞) * a j0 := by simp
  calc ‖∑ j, c j * τ (s j)‖ₑ ^ p ≤ ((n : ℝ≥0∞) * a j0) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = (n : ℝ≥0∞) ^ p * a j0 ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (n : ℝ≥0∞) ^ p * ∑ j, ‖c j‖ₑ ^ p * ‖τ (s j)‖ₑ ^ p := by
        gcongr
        rw [show a j0 ^ p = ‖c j0‖ₑ ^ p * ‖τ (s j0)‖ₑ ^ p from ENNReal.mul_rpow_of_nonneg _ _ hp]
        exact Finset.single_le_sum (f := fun j => ‖c j‖ₑ ^ p * ‖τ (s j)‖ₑ ^ p)
          (fun _ _ => zero_le) (Finset.mem_univ j0)

theorem Igen_lin_fin {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K) {n : ℕ}
    (s : Fin n → K) (p : ℝ) (hp' : 0 < p)
    (hmeas : ∀ j, Measurable (fun T : ℂ => ∑' τ : {τ : K →+* ℂ //
      τ.comp (algebraMap E K) = σ ∧ τ t = T}, ‖τ.1 (s j)‖ₑ ^ p))
    (hfin : ∀ j, Igen σ t (fun τ => ‖τ (s j)‖ₑ ^ p) < ⊤) (c : Fin n → ℂ) :
    Igen σ t (lin c s p) < ⊤ := by
  have hp := hp'.le
  unfold Igen at hfin ⊢
  calc ∫⁻ T, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}, lin c s p τ.1
      ≤ ∫⁻ T, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
          (n : ℝ≥0∞) ^ p * ∑ j, ‖c j‖ₑ ^ p * ‖τ.1 (s j)‖ₑ ^ p :=
        lintegral_mono fun T => ENNReal.tsum_le_tsum fun τ => lin_le c s p hp' τ.1
    _ = ∫⁻ T, (n : ℝ≥0∞) ^ p * ∑ j, ‖c j‖ₑ ^ p * ∑' τ : {τ : K →+* ℂ //
          τ.comp (algebraMap E K) = σ ∧ τ t = T}, ‖τ.1 (s j)‖ₑ ^ p := by
        congr 1; funext T
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        simp only [ENNReal.tsum_mul_left]
    _ = (n : ℝ≥0∞) ^ p * ∑ j, ‖c j‖ₑ ^ p * ∫⁻ T, ∑' τ : {τ : K →+* ℂ //
          τ.comp (algebraMap E K) = σ ∧ τ t = T}, ‖τ.1 (s j)‖ₑ ^ p := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hmeas j).const_mul _),
          lintegral_finsetSum _ fun j _ => (hmeas j).const_mul _]
        simp only [lintegral_const_mul _ (hmeas _)]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.natCast_ne_top n)) ?_
        exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hp enorm_ne_top) (hfin j)

theorem ae_gen {E : Type} [Field E] [NumberField E] (σ : E →+* ℂ) :
    ∀ᵐ T : ℂ, Gen σ T := by
  have := countable_nf E
  haveI : Countable σ.fieldRange := by
    have : Function.Surjective (fun e : E => (⟨σ e, e, rfl⟩ : σ.fieldRange)) := by
      rintro ⟨x, e, rfl⟩; exact ⟨e, rfl⟩
    exact this.countable
  have hc := Algebraic.countable σ.fieldRange ℂ
  rw [ae_iff]
  apply measure_mono_null _ (hc.measure_zero volume)
  intro T hT
  simp only [Gen, not_forall] at hT
  obtain ⟨g, hg, hT⟩ := hT
  simp only [not_not] at hT
  refine ⟨g.map σ.rangeRestrictField, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hg
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hT using 1
    rw [Polynomial.eval_map]
    rfl

theorem integ_eq {E : Type} [Field E] [NumberField E] (C : Scheme.{0}) [IsIntegral C]
    (q : C ⟶ Spec (.of E)) (σ : E →+* ℂ) (t : C.functionField) (a : NNReal) (m : ℕ) {n : ℕ}
    (s : Fin n → C.functionField) (c : Fin n → ℂ) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField →
    MeasureTheory.lintegral (a • MeasureTheory.volume) (fun T => ∑' p : {p : (Spec (.of ℂ) ⟶ C) × (Fin n → ℂ) //
      p.1 ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p.1 t T ∧ ∀ j, HV p.1 (s j) (p.2 j)},
        ‖∑ j, c j * p.1.2 j‖ₑ ^ (2 / m : ℝ)) = a * Igen σ t (lin c s (2 / m)) := by
  intro halg
  letI : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  rw [lintegral_smul_measure, Igen, ENNReal.smul_def, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_gen σ] with T hT
  obtain ⟨e, he⟩ := points_generic C q σ t halg T hT
  let Φ : {p : (Spec (.of ℂ) ⟶ C) × (Fin n → ℂ) //
      p.1 ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p.1 t T ∧ ∀ j, HV p.1 (s j) (p.2 j)} ≃
      {τ : C.functionField →+* ℂ // τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T} :=
    { toFun := fun x => e ⟨x.1.1, x.2.1, x.2.2.1⟩
      invFun := fun τ => ⟨((e.symm τ).1, fun j => τ.1 (s j)), (e.symm τ).2.1, (e.symm τ).2.2,
        fun j => (he _ _ _).2 (by simp)⟩
      left_inv := by
        rintro ⟨⟨p, v⟩, h1, h2, h3⟩
        have hv : ∀ j, (e ⟨p, h1, h2⟩).1 (s j) = v j := fun j => (he ⟨p, h1, h2⟩ _ _).1 (h3 j)
        simp only [Equiv.symm_apply_apply]
        congr 2
        funext j; exact hv j
      right_inv := by
        intro τ
        simp }
  rw [← Equiv.tsum_eq Φ]
  congr 1
  funext x
  simp only [lin]
  congr 3
  funext j
  rw [((he ⟨x.1.1, x.2.1, x.2.2.1⟩ _ _).1 (x.2.2.2 j)).symm]
  rfl

theorem mass_eq {E : Type} [Field E] [NumberField E] (C : Scheme.{0}) [IsIntegral C]
    (q : C ⟶ Spec (.of E)) (σ : E →+* ℂ) (t : C.functionField) (m : ℕ) (s : C.functionField) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField →
    MeasureTheory.lintegral MeasureTheory.volume (fun T => ∑' p : {p : (Spec (.of ℂ) ⟶ C) × ℂ //
      p.1 ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p.1 t T ∧ HV p.1 s p.2},
        ‖p.1.2‖ₑ ^ (2 / m : ℝ)) = Igen σ t (fun τ => ‖τ s‖ₑ ^ (2 / m : ℝ)) := by
  intro halg
  letI : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  rw [Igen]
  apply lintegral_congr_ae
  filter_upwards [ae_gen σ] with T hT
  obtain ⟨e, he⟩ := points_generic C q σ t halg T hT
  let Φ : {p : (Spec (.of ℂ) ⟶ C) × ℂ //
      p.1 ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p.1 t T ∧ HV p.1 s p.2} ≃
      {τ : C.functionField →+* ℂ // τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T} :=
    { toFun := fun x => e ⟨x.1.1, x.2.1, x.2.2.1⟩
      invFun := fun τ => ⟨((e.symm τ).1, τ.1 s), (e.symm τ).2.1, (e.symm τ).2.2,
        (he _ _ _).2 (by simp)⟩
      left_inv := by
        rintro ⟨⟨p, v⟩, h1, h2, h3⟩
        have hv : (e ⟨p, h1, h2⟩).1 s = v := (he ⟨p, h1, h2⟩ _ _).1 h3
        simp only [Equiv.symm_apply_apply]
        congr 2
      right_inv := by
        intro τ
        simp }
  rw [← Equiv.tsum_eq Φ]
  congr 1
  funext x
  rw [((he ⟨x.1.1, x.2.1, x.2.2.1⟩ _ _).1 x.2.2.2).symm]
  rfl

end

end ArakDeg
