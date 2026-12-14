import Mathlib

namespace GranAdapter
open MeasureTheory

lemma boundedSteps (X : ℝ) (hx : 0 < X) (A : ℕ → ℝ) (ab : ∀ n, 0 ≤ A n ∧ A n ≤ 1)
    (Z : ℝ → ℂ) (zc : ContinuousOn Z (Set.Icc X (2*X)))
    (D : ℝ) (zb : ∀ z : ℝ, ‖Z z‖ ≤ D) :
    IntervalIntegrable (fun z : ℝ => A ⌊z⌋₊) volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => (A ⌊z⌋₊)^2) volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖^2) volume X (2 * X) := by
  have m : Measurable (fun z : ℝ => A ⌊z⌋₊) :=
    (measurable_of_countable A).comp measurable_id.nat_floor
  have c (z : ℝ) : ‖A ⌊z⌋₊‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ab _).1]
    exact (ab _).2
  refine ⟨(intervalIntegrable_const (c := (1:ℝ))).mono_fun' m.aestronglyMeasurable
    (Filter.Eventually.of_forall c), ?_, ?_⟩
  · apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (m.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (c z) 2).trans (by norm_num)
  · have mc : Measurable (fun z : ℝ => (A ⌊z⌋₊ : ℂ)) := Complex.continuous_ofReal.measurable.comp m
    apply (intervalIntegrable_const (c := (1+D)^2)).mono_fun'
    · rw [Set.uIoc_of_le (by linarith : X ≤ 2*X)]
      have mz := (zc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        (μ:=volume) measurableSet_Ioc
      exact (mc.aestronglyMeasurable.sub mz).norm.pow 2
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_real]
      exact add_le_add (c z) (zb z)

end GranAdapter


namespace GranDiscrete

lemma avg_range {H : ℕ} {F : ℕ → ℝ} (hH : 10 ≤ H)
    (hF : ∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) (n : ℕ) :
    0 ≤ (1 / (H : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun i => F (n+i)) ∧
      (1 / (H : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun i => F (n+i)) ≤ 1 := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hF _).1)
  have u : (∑ i ∈ Finset.Icc 1 H, F (n+i)) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 H, (1:ℝ) := Finset.sum_le_sum fun i _ => (hF _).2
      _ = _ := by simp [Nat.card_Icc]
  exact le_trans (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1 / (H:ℝ)))
    (by rw [div_mul_cancel₀ _ hp.ne'])

end GranDiscrete


namespace GranAdapter

lemma normBound (X t : ℝ) (H : ℕ) (F : ℕ → ℝ) (hH : 10 ≤ H)
    (hX : (H : ℝ) ≤ X) (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    ∀ z : ℝ, ‖Z z‖ ≤ D := by
  intro D Z z
  have hp : 0 < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have xp : 0 < X := hp.trans_le hX
  have cc : max 1 ⌈X⌉₊ = ⌈X⌉₊ := max_eq_right (Nat.ceil_pos.mpr xp)
  let g (u : ℝ) := Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I)
  have bound : ‖intervalIntegral g z (z+H) MeasureTheory.volume‖ ≤ (H:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := z)
      (b := z+H) (C := 1) (fun u _ => (Complex.norm_exp_ofReal_mul_I _).le)
    rwa [add_sub_cancel_left,abs_of_pos hp,one_mul] at h
  unfold Z D
  rw [cc,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hp),
    abs_of_pos (one_div_pos.mpr xp)]
  refine le_trans (mul_le_of_le_one_left (by positivity) ?_) ?_
  · exact (mul_le_mul_of_nonneg_left bound (one_div_pos.mpr hp).le).trans
      (by rw [one_div,inv_mul_cancel₀ hp.ne'])
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr xp).le
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hF i).1,
    Complex.norm_exp_ofReal_mul_I,mul_one]

end GranAdapter


namespace GranAdapter

theorem continuousZ (X t : ℝ) (H : ℕ) (F : ℕ → ℝ) (_hH : 10 ≤ H) (_hX : (H : ℝ) ≤ X) :
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    ContinuousOn Z (Set.Icc X (2*X)) := by
  let f : ℝ → ℂ := fun u => Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I)
  have hf (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
    have hm : Measurable f := by unfold f;fun_prop
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    simp [f,Complex.norm_exp]
  have hp := intervalIntegral.continuous_primitive hf 0
  dsimp only
  apply Continuous.continuousOn
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  have eq : (fun z : ℝ => intervalIntegral f z (z + (H:ℝ)) MeasureTheory.volume) =
      (fun z : ℝ => intervalIntegral f 0 (z + (H:ℝ)) MeasureTheory.volume -
        intervalIntegral f 0 z MeasureTheory.volume) := by
    funext z
    exact (intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)).symm
  rw [eq]
  exact (hp.comp (continuous_id.add continuous_const)).sub hp

end GranAdapter



theorem Conjectures.Goldbach.GranvilleVarianceWindowAdapter : (by
  classical
  exact ∀ (X b t : ℝ) (H : ℕ) (F : ℕ → ℝ),
    10 ≤ H → (H : ℝ) ≤ X → 0 ≤ b →
    (∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) →
    let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    let C : ℝ → ℝ := fun z => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊) F
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), C z = A ⌊z⌋₊) →
    intervalIntegral (fun z : ℝ =>
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊)
        (fun n : ℕ => (F n : ℂ)) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b * X →
    IntervalIntegrable (fun z : ℝ => A ⌊z⌋₊) MeasureTheory.volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => (A ⌊z⌋₊) ^ 2) MeasureTheory.volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖ ^ 2)
      MeasureTheory.volume X (2 * X) ∧
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), ‖Z z‖ ≤ D) ∧
    (1 / X) * intervalIntegral (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b) := by
  intro X b t H F hH hX _ hF A D Z C hae hv
  have xp : 0 < X := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega) : (0:ℝ) < H) hX
  have za : ContinuousOn Z (Set.Icc X (2*X)) := GranAdapter.continuousZ X t H F hH hX
  have zb : ∀ z : ℝ, ‖Z z‖ ≤ D := GranAdapter.normBound X t H F hH hX hF
  obtain ⟨ha,hs,hz⟩ := GranAdapter.boundedSteps X xp A (GranDiscrete.avg_range hH hF) Z za D zb
  refine ⟨ha,hs,hz,Filter.Eventually.of_forall zb,?_⟩
  rw [one_div, inv_mul_le_iff₀ xp, mul_comm X b]
  refine le_trans (le_of_eq ?_) hv
  apply intervalIntegral.integral_congr_ae_restrict
  rw [Set.uIoc_of_le (by linarith : X ≤ 2*X),
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  filter_upwards [hae] with z hz
  rw [← hz]
  simp only [C, Complex.ofReal_mul, Complex.ofReal_sum]
