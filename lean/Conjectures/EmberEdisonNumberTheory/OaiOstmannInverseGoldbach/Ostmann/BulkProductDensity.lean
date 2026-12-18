import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Mathlib.MeasureTheory.Integral.Pi

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GiantDensitySum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical

theorem double_integral_finset_sum {A : Type*} (S : Finset A)
    (μ ν : Measure ℝ) (F : A → ℝ → ℝ → ℂ)
    (hinner : ∀ a ∈ S, ∀ x, Integrable (F a x) ν)
    (houter : ∀ a ∈ S, Integrable (fun x => ∫ y, F a x y ∂ν) μ) :
    (∫ x, ∫ y, ∑ a ∈ S, F a x y ∂ν ∂μ) =
      ∑ a ∈ S, ∫ x, ∫ y, F a x y ∂ν ∂μ := by
  have hin (x : ℝ) : (∫ y, ∑ a ∈ S, F a x y ∂ν) =
      ∑ a ∈ S, ∫ y, F a x y ∂ν :=
    integral_finsetSum S (fun a ha => hinner a ha x)
  simp_rw [hin]
  exact integral_finsetSum S houter

theorem bounded_density_pair_sum {A B : Type*} (S : Finset A) (T : Finset B)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H))
    (K : ℝ) (hK : ∀ x y, ‖H x y‖ ≤ K)
    (α : A → ℝ → ℂ) (β : B → ℝ → ℂ)
    (hα : ∀ a ∈ S, Measurable (α a)) (hβ : ∀ b ∈ T, Measurable (β b))
    (U V : ℝ) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hαU : ∀ a ∈ S, ∀ x, ‖α a x‖ ≤ U) (hβV : ∀ b ∈ T, ∀ x, ‖β b x‖ ≤ V)
    (c : A → B → ℂ) :
    (∑ a ∈ S, ∑ b ∈ T,
      ∫ x, ∫ y, c a b * H x y * α a x * β b y ∂ν ∂μ) =
      ∫ x, ∫ y, H x y * (∑ a ∈ S, ∑ b ∈ T, c a b * α a x * β b y) ∂ν ∂μ := by
  have hK0 : 0 ≤ K := (norm_nonneg (H 0 0)).trans (hK 0 0)
  let F := fun z : A × B => fun x y => c z.1 z.2 * H x y * α z.1 x * β z.2 y
  have hf (z : A × B) (hz : z ∈ S.product T) : Measurable (Function.uncurry (F z)) := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
    exact ((measurable_const.mul hH).mul ((hα z.1 ha).comp measurable_fst)).mul
      ((hβ z.2 hb).comp measurable_snd)
  have hn (z : A × B) (hz : z ∈ S.product T) (x y : ℝ) :
      ‖F z x y‖ ≤ ‖c z.1 z.2‖ * K * U * V := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
    dsimp only [F]
    simp only [norm_mul]
    apply mul_le_mul _ (hβV z.2 hb y) (norm_nonneg _) (mul_nonneg (by positivity) hU)
    apply mul_le_mul _ (hαU z.1 ha x) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (hK x y) (norm_nonneg _)
  have hp (z : A × B) (hz : z ∈ S.product T) :
      Integrable (Function.uncurry (F z)) (μ.prod ν) :=
    ⟨(hf z hz).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x => hn z hz x.1 x.2)⟩
  have hi (z : A × B) (hz : z ∈ S.product T) (x : ℝ) : Integrable (F z x) ν :=
    ⟨((hf z hz).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun y => hn z hz x y)⟩
  have hs := double_integral_finset_sum (S.product T) μ ν F hi (fun z hz => (hp z hz).integral_prod_left)
  simp only [Finset.product_eq_sprod, Finset.sum_product, F] at hs
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RestrictedGiantDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def restrictedPrimeGiantDensity (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) : ℝ → ℂ :=
  (Set.Ioc u v).indicator (fun x => (selectedPrimeLogDensity P Q q a x : ℂ))

theorem measurable_restrictedPrimeGiantDensity (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) : Measurable (restrictedPrimeGiantDensity P Q q a u v) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_selectedPrimeLogDensity P Q q a)).indicator
    measurableSet_Ioc

theorem restrictedPrimeGiantDensity_norm (P : PublishedProgressionInput) (Q q a : ℕ)
    (hq : 0 < q) (u v : ℝ) (hu : 1 ≤ u) (x : ℝ) :
    ‖restrictedPrimeGiantDensity P Q q a u v x‖ ≤ 2 := by
  by_cases hx : x ∈ Set.Ioc u v
  · simp only [restrictedPrimeGiantDensity, Set.indicator_of_mem hx,
      Complex.norm_real, Real.norm_eq_abs]
    exact primeLogDensity_abs_le_two _ _ _
      (by exact_mod_cast Nat.totient_pos.mpr hq) (pageCoefficient_abs_le_one _ _)
      (pageBeta_le_one _) (hu.trans hx.1.le)
  · simp only [restrictedPrimeGiantDensity, Set.indicator_of_notMem hx, norm_zero]
    norm_num

theorem primeGiantMeasure_restrict_integral (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) (hu : 0 ≤ u) (f : ℝ → ℂ) :
    (∫ x, f x ∂primeGiantMeasure P Q q a u v) =
      ∫ x in Set.Ioc u v, f x * restrictedPrimeGiantDensity P Q q a u v x := by
  rw [primeGiantMeasure_integral P Q q a u v hu]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [restrictedPrimeGiantDensity, Set.indicator_of_mem hx]

theorem primeGiantMeasure_pair_integral (P : PublishedProgressionInput) (Q q a b : ℕ)
    (u v r s : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (H : ℝ → ℝ → ℂ) :
    (∫ x, ∫ y, H x y ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        H x y * restrictedPrimeGiantDensity P Q q a u v x *
          restrictedPrimeGiantDensity P Q q b r s y := by
  rw [primeGiantMeasure_restrict_integral P Q q a u v hu]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only
  rw [primeGiantMeasure_restrict_integral P Q q b r s hr, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  ring

theorem primeGiantMeasure_residue_integral (P : PublishedProgressionInput) (Q q : ℕ)
    (hq : 0 < q) (A B : Finset ℕ) (u v r s : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H)) (K : ℝ)
    (hK : ∀ x y, ‖H x y‖ ≤ K) (c : ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B,
      ∫ x, ∫ y, c a b * H x y ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s, H x y *
        (∑ a ∈ A, ∑ b ∈ B, c a b * restrictedPrimeGiantDensity P Q q a u v x *
          restrictedPrimeGiantDensity P Q q b r s y) := by
  simp_rw [primeGiantMeasure_pair_integral P Q q _ _ u v r s (by linarith) (by linarith)]
  exact bounded_density_pair_sum A B (volume.restrict (Set.Ioc u v)) (volume.restrict (Set.Ioc r s))
    H hH K hK (fun a => restrictedPrimeGiantDensity P Q q a u v)
    (fun b => restrictedPrimeGiantDensity P Q q b r s)
    (fun a _ => measurable_restrictedPrimeGiantDensity P Q q a u v)
    (fun b _ => measurable_restrictedPrimeGiantDensity P Q q b r s)
    2 2 (by norm_num) (by norm_num)
    (fun a _ x => restrictedPrimeGiantDensity_norm P Q q a hq u v hu x)
    (fun b _ x => restrictedPrimeGiantDensity_norm P Q q b hq r s hr x) c

noncomputable def restrictedIntegerGiantDensity (q : ℕ) (J u v : ℝ) : ℝ → ℂ :=
  (Set.Ioc u v).indicator (fun x => (integerLogDensity q J x : ℂ))

theorem measurable_restrictedIntegerGiantDensity (q : ℕ) (J u v : ℝ) :
    Measurable (restrictedIntegerGiantDensity q J u v) :=
  (Complex.continuous_ofReal.comp (continuous_integerLogDensity q J)).measurable.indicator
    measurableSet_Ioc

theorem restrictedIntegerGiantDensity_norm (q : ℕ) (hq : 0 < q) (J u v x : ℝ) :
    ‖restrictedIntegerGiantDensity q J u v x‖ ≤ Real.exp (v - J) := by
  by_cases hx : x ∈ Set.Ioc u v
  · simp only [restrictedIntegerGiantDensity, Set.indicator_of_mem hx,
      Complex.norm_real, Real.norm_eq_abs]
    exact integerLogDensity_abs_le q hq J hx.2
  · simp only [restrictedIntegerGiantDensity, Set.indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

theorem integerGiantMeasure_restrict_integral (q : ℕ) (J u v : ℝ) (f : ℝ → ℂ) :
    (∫ x, f x ∂integerGiantMeasure q J u v) =
      ∫ x in Set.Ioc u v, f x * restrictedIntegerGiantDensity q J u v x := by
  rw [integerGiantMeasure_integral q J u v]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [restrictedIntegerGiantDensity, Set.indicator_of_mem hx]

theorem mixedGiantMeasure_pair_integral (P : PublishedProgressionInput) (Q q b : ℕ)
    (u v r s J : ℝ) (hr : 0 ≤ r) (H : ℝ → ℝ → ℂ) :
    (∫ x, ∫ y, H x y ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        H x y * restrictedIntegerGiantDensity q J u v x * restrictedPrimeGiantDensity P Q q b r s y := by
  rw [integerGiantMeasure_restrict_integral q J u v]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only
  rw [primeGiantMeasure_restrict_integral P Q q b r s hr, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  ring

theorem mixedGiantMeasure_residue_integral (P : PublishedProgressionInput) (Q q : ℕ)
    (hq : 0 < q) (A B : Finset ℕ) (u v r s J : ℝ) (hr : 1 ≤ r)
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H)) (K : ℝ)
    (hK : ∀ x y, ‖H x y‖ ≤ K) (c : ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B,
      ∫ x, ∫ y, c a b * H x y ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s, H x y *
        (∑ a ∈ A, ∑ b ∈ B, c a b * restrictedIntegerGiantDensity q J u v x *
          restrictedPrimeGiantDensity P Q q b r s y) := by
  simp_rw [mixedGiantMeasure_pair_integral P Q q _ u v r s J (by linarith)]
  exact bounded_density_pair_sum A B (volume.restrict (Set.Ioc u v)) (volume.restrict (Set.Ioc r s))
    H hH K hK (fun _ => restrictedIntegerGiantDensity q J u v)
    (fun b => restrictedPrimeGiantDensity P Q q b r s)
    (fun _ _ => measurable_restrictedIntegerGiantDensity q J u v)
    (fun b _ => measurable_restrictedPrimeGiantDensity P Q q b r s)
    (Real.exp (v - J)) 2 (by positivity) (by norm_num)
    (fun _ _ x => restrictedIntegerGiantDensity_norm q hq J u v x)
    (fun b _ x => restrictedPrimeGiantDensity_norm P Q q b hq r s hr x) c

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/BulkProductDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_pi_withDensity {J : Type*} [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ρ : J → ℝ → ℝ)
    (hi : ∀ j, Integrable (ρ j) (μ j)) (hpos : ∀ j x, 0 ≤ ρ j x) :
    Measure.pi (fun j => (μ j).withDensity (fun x => ENNReal.ofReal (ρ j x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ j, ρ j (x j))) := by
  let ν := fun j => (μ j).withDensity (fun x => ENNReal.ofReal (ρ j x))
  let _ : ∀ j, IsFiniteMeasure (ν j) := fun j =>
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (hi j).aestronglyMeasurable (Filter.Eventually.of_forall (hpos j))).mpr (hi j))
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hp : Integrable (fun x : J → ℝ => ∏ j, ρ j (x j))
      ((Measure.pi μ).restrict (Set.univ.pi s)) := by
    rw [Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun j => (hi j).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hp
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun j _ => hpos j (x j)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  have hn (j : J) : 0 ≤ ∫ x in s j, ρ j x ∂μ j :=
    integral_nonneg (hpos j)
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hn j)]
  apply Finset.prod_congr rfl
  intro j _
  rw [withDensity_apply _ (hs j),
    ← ofReal_integral_eq_lintegral_ofReal (hi j).restrict
      (Filter.Eventually.of_forall (hpos j))]

theorem bulk_integral_product_density {J : Type*} [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ρ : J → ℝ → ℝ) (hρ : ∀ j, Measurable (ρ j))
    (hi : ∀ j, Integrable (ρ j) (μ j)) (hpos : ∀ j x, 0 ≤ ρ j x)
    (f : (J → ℝ) → ℂ) :
    (∫ x, f x ∂Measure.pi (fun j => (μ j).withDensity (fun y => ENNReal.ofReal (ρ j y)))) =
      ∫ x, f x * ((∏ j, ρ j (x j) : ℝ) : ℂ) ∂Measure.pi μ := by
  rw [bulk_pi_withDensity μ ρ hi hpos]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hpos j (x j)),
      Complex.real_smul, mul_comm]

end Ostmann

end OAI

end
