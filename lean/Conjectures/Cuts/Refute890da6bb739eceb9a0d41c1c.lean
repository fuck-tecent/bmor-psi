import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

/-!
Refutation of `Conjectures.Goldbach.MertensPerronContourAndHarmonicTelescoping`.

The second conjunct claims `|Y(α,t) - Y(α₁,t) - ∫ D_t K| ≤ C_H α₁ / t`.  By the Hadamard formula
(`ZetaHadamardVerticalDeriv`), `Y(α,t) - Y(α₁,t)` is a sum over *all* nontrivial zeros, while the counting
function `N(t+v) - N(t-v)` in `D_t` only sees zeros with positive ordinate.  The zeros below the real axis
contribute at least `f(2t) N(t) ≫ log t / t` (Riemann-von Mangoldt, `ZetaZeroCountExplicit`), while the
Gamma-factor mismatch is `O(1/t²)` (Stirling, `abs_log_norm_Gamma_sub_le`).  So the error is not `O(1/t)`.
RH (needed for the statement's hypothesis and for the Hadamard formula) is `riemannHypothesis` from `Main`.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace MPRefute

-- ===== from L23.lean =====


abbrev Z := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

noncomputable def m (ρ : Z) : ℝ := (analyticOrderNatAt riemannZeta ρ.1 : ℝ)

noncomputable def NZ (T : ℝ) : ℝ := tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ))

noncomputable def f2 (u : ℝ) : ℝ := (1 / 2) * Real.log ((1 + u ^ 2) / (1 / 4 + u ^ 2))

noncomputable def Kr (v : ℝ) : ℝ := (((1:ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) * v) / (((1 / 2 : ℝ) ^ 2 + v ^ 2) * ((1:ℝ) ^ 2 + v ^ 2))

noncomputable def Dt (t v : ℝ) : ℝ := NZ (t + v) - NZ (t - v) - (v / Real.pi) * Real.log (t / (2 * Real.pi))

noncomputable def gN (t v : ℝ) : ℝ := (NZ (t + v) - NZ (t - v)) * Kr v

lemma m_nonneg (ρ : Z) : 0 ≤ m ρ := by unfold m; positivity

lemma f2_nonneg (u : ℝ) : 0 ≤ f2 u := by
  unfold f2
  apply mul_nonneg (by norm_num)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]; nlinarith

lemma NZ_eq_tsumZ (T : ℝ) : NZ T = ∑' ρ : Z, (if 0 < ρ.1.im ∧ ρ.1.im ≤ T then m ρ else 0) := by
  unfold NZ
  let g : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} → Z :=
    fun ρ => ⟨ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2.2.2⟩
  have hg : Function.Injective g := by
    intro a b h; apply Subtype.ext; exact congrArg (fun x : Z => x.1) h
  have hsupp : Function.support (fun ρ : Z => if 0 < ρ.1.im ∧ ρ.1.im ≤ T then m ρ else 0) ⊆ Set.range g := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hρ
    obtain ⟨h, -⟩ := hρ
    exact ⟨⟨ρ.1, ρ.2.1, ρ.2.2.1, h.1, h.2, ρ.2.2.2⟩, rfl⟩
  rw [← hg.tsum_eq hsupp]
  congr 1
  funext ρ
  simp only [g, ρ.2.2.2.1, ρ.2.2.2.2.1, and_self, if_true, m, analyticOrderNatAt]

lemma finite_S (T : ℝ) : {ρ : Z | 0 < ρ.1.im ∧ ρ.1.im ≤ T}.Finite := by
  obtain ⟨Zf, hZ, -⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (max T 3) (le_max_right _ _)
  apply (Zf.finite_toSet.preimage Subtype.val_injective.injOn).subset
  intro ρ hρ
  simp only [Set.mem_preimage, Finset.mem_coe]
  exact (hZ ρ.1).mpr ⟨ρ.2.1, ρ.2.2.1, hρ.1, hρ.2.trans (le_max_left _ _), ρ.2.2.2⟩

noncomputable def SF (T : ℝ) : Finset Z := (finite_S T).toFinset

lemma mem_SF {T : ℝ} {ρ : Z} : ρ ∈ SF T ↔ 0 < ρ.1.im ∧ ρ.1.im ≤ T := by
  simp [SF]

lemma NZ_eq_sum {T T' : ℝ} (h : T ≤ T') :
    NZ T = ∑ ρ ∈ SF T', (if 0 < ρ.1.im ∧ ρ.1.im ≤ T then m ρ else 0) := by
  rw [NZ_eq_tsumZ]
  apply tsum_eq_sum
  intro ρ hρ
  rw [if_neg]
  intro hc; exact hρ (mem_SF.mpr ⟨hc.1, hc.2.trans h⟩)

lemma NZ_nonneg (T : ℝ) : 0 ≤ NZ T := by
  rw [NZ_eq_sum le_rfl]
  apply Finset.sum_nonneg; intro ρ _; split_ifs
  · exact m_nonneg ρ
  · exact le_rfl

lemma NZ_mono : Monotone NZ := by
  intro a b hab
  rw [NZ_eq_sum hab, NZ_eq_sum le_rfl]
  apply Finset.sum_le_sum
  intro ρ _
  by_cases h1 : 0 < ρ.1.im ∧ ρ.1.im ≤ a
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.trans hab⟩]
  · rw [if_neg h1]; split_ifs
    · exact m_nonneg ρ
    · exact le_rfl

lemma Kr_eq (v : ℝ) : Kr v = (3 / 4) * v / ((1 / 4 + v ^ 2) * (1 + v ^ 2)) := by
  unfold Kr; norm_num

lemma Kr_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Kr v := by rw [Kr_eq]; positivity

lemma Kr_le_one {v : ℝ} (hv : 0 ≤ v) : Kr v ≤ 1 := by
  rw [Kr_eq, div_le_one (by positivity)]
  nlinarith [sq_nonneg (v - 1 / 2), sq_nonneg v, mul_nonneg hv (sq_nonneg v)]

lemma Kr_cont : Continuous Kr := by
  have h : ∀ v : ℝ, ((1 / 2 : ℝ) ^ 2 + v ^ 2) * ((1:ℝ) ^ 2 + v ^ 2) ≠ 0 := fun v => by positivity
  unfold Kr
  fun_prop (disch := exact h _)

lemma f2_eq (v : ℝ) : f2 v = (1 / 2) * (Real.log (1 + v ^ 2) - Real.log (1 / 4 + v ^ 2)) := by
  unfold f2; rw [Real.log_div (by positivity) (by positivity)]

lemma hasDerivAt_f2 (v : ℝ) : HasDerivAt f2 (-Kr v) v := by
  have e : f2 = fun v => (1 / 2) * (Real.log (1 + v ^ 2) - Real.log (1 / 4 + v ^ 2)) := funext f2_eq
  rw [e]
  have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add 1
  have h2 : HasDerivAt (fun v : ℝ => 1 / 4 + v ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add (1 / 4)
  have p1 : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
  have p2 : (1 / 4 + v ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ((h1.log p1).sub (h2.log p2)).const_mul (1 / 2)
  convert h using 1
  rw [Kr_eq]
  field_simp
  ring

lemma integral_Kr {d V : ℝ} (hdV : d ≤ V) : ∫ v in d..V, Kr v = f2 d - f2 V := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -f2) (f' := Kr)
    (a := d) (b := V) (fun x _ => by simpa using (hasDerivAt_f2 x).neg) (Kr_cont.intervalIntegrable _ _)
  rw [h]; simp only [Pi.neg_apply]; ring

lemma diff_le (t V v : ℝ) (hv0 : 0 < v) (hvV : v ≤ V) :
    NZ (t + v) - NZ (t - v) ≤ ∑ ρ ∈ SF (t + V), m ρ * (Set.indicator (Ici |t - ρ.1.im|) (fun _ => (1:ℝ)) v) := by
  rw [NZ_eq_sum (show t + v ≤ t + V by linarith), NZ_eq_sum (show t - v ≤ t + V by linarith),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro ρ _
  have hm := m_nonneg ρ
  by_cases hA : 0 < ρ.1.im ∧ ρ.1.im ≤ t + v
  · by_cases hB : 0 < ρ.1.im ∧ ρ.1.im ≤ t - v
    · rw [if_pos hA, if_pos hB, sub_self]
      apply mul_nonneg hm; apply Set.indicator_nonneg; intro _ _; norm_num
    · rw [if_pos hA, if_neg hB, sub_zero]
      have hC : v ∈ Ici |t - ρ.1.im| := by
        simp only [Set.mem_Ici, abs_le]
        have : t - v < ρ.1.im := by
          by_contra hc; push_neg at hc; exact hB ⟨hA.1, hc⟩
        constructor <;> linarith [hA.2]
      rw [Set.indicator_of_mem hC, mul_one]
  · rw [if_neg hA]
    have : 0 ≤ m ρ * (Set.indicator (Ici |t - ρ.1.im|) (fun _ => (1:ℝ)) v) := by
      apply mul_nonneg hm; apply Set.indicator_nonneg; intro _ _; norm_num
    split_ifs <;> linarith

lemma gN_nonneg (t : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ gN t v := by
  unfold gN
  exact mul_nonneg (sub_nonneg.mpr (NZ_mono (by linarith))) (Kr_nonneg hv)

lemma gN_meas (t : ℝ) : Measurable (gN t) := by
  unfold gN
  have h1 : Measurable fun v : ℝ => NZ (t + v) := NZ_mono.measurable.comp (measurable_const_add t)
  have h2 : Measurable fun v : ℝ => NZ (t - v) := NZ_mono.measurable.comp (measurable_const_sub t)
  exact (h1.sub h2).mul Kr_cont.measurable

lemma gN_intOn (t V : ℝ) : IntegrableOn (gN t) (Ioc 0 V) := by
  refine Measure.integrableOn_of_bounded (M := NZ (t + V)) (by simp) (gN_meas t).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall (fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gN_nonneg t hv.1.le)]
  unfold gN
  have h1 : NZ (t + v) - NZ (t - v) ≤ NZ (t + V) := by
    have := NZ_nonneg (t - v); have := NZ_mono (show t + v ≤ t + V by linarith [hv.2]); linarith
  have h2 := Kr_le_one hv.1.le
  have h3 := Kr_nonneg hv.1.le
  have h4 : 0 ≤ NZ (t + v) - NZ (t - v) := sub_nonneg.mpr (NZ_mono (by linarith [hv.1]))
  nlinarith

lemma ind_int_le (V d : ℝ) (hd : 0 ≤ d) :
    ∫ v in Ioc 0 V, Set.indicator (Ici d) Kr v ≤ f2 d := by
  rw [setIntegral_indicator measurableSet_Ici]
  have hsub : Ioc 0 V ∩ Ici d ⊆ Icc d V := fun v hv => ⟨hv.2, hv.1.2⟩
  have hint : IntegrableOn Kr (Icc d V) := Kr_cont.integrableOn_Icc
  have hmono := setIntegral_mono_set (μ := volume) hint
    (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall (fun v hv => Kr_nonneg (hd.trans hv.1)))
    (Filter.Eventually.of_forall hsub)
  refine hmono.trans ?_
  by_cases hdV : d ≤ V
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hdV, integral_Kr hdV]
    linarith [f2_nonneg V]
  · rw [Icc_eq_empty hdV, Measure.restrict_empty, integral_zero_measure]
    exact f2_nonneg d

lemma gN_int_bound (t V : ℝ) (hV : 0 ≤ V)
    (hP : Summable (fun ρ : Z => if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0)) :
    ∫ v in (0:ℝ)..V, gN t v ≤ ∑' ρ : Z, (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
  rw [intervalIntegral.integral_of_le hV]
  set S := SF (t + V)
  have hRint : IntegrableOn (fun v => ∑ ρ ∈ S, m ρ * Set.indicator (Ici |t - ρ.1.im|) Kr v) (Ioc 0 V) := by
    refine integrable_finsetSum _ (fun ρ _ => ?_)
    refine Integrable.const_mul ?_ _
    exact (Kr_cont.integrableOn_Icc (a := 0) (b := V)).mono_set Ioc_subset_Icc_self |>.indicator measurableSet_Ici
  have hle : ∫ v in Ioc 0 V, gN t v ≤ ∫ v in Ioc 0 V, ∑ ρ ∈ S, m ρ * Set.indicator (Ici |t - ρ.1.im|) Kr v := by
    apply setIntegral_mono_on (gN_intOn t V) hRint measurableSet_Ioc
    intro v hv
    have hd := diff_le t V v hv.1 hv.2
    unfold gN
    have hk := Kr_nonneg hv.1.le
    calc (NZ (t + v) - NZ (t - v)) * Kr v
        ≤ (∑ ρ ∈ S, m ρ * (Set.indicator (Ici |t - ρ.1.im|) (fun _ => (1:ℝ)) v)) * Kr v :=
          mul_le_mul_of_nonneg_right hd hk
      _ = ∑ ρ ∈ S, m ρ * Set.indicator (Ici |t - ρ.1.im|) Kr v := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro ρ _
          by_cases hm : v ∈ Ici |t - ρ.1.im|
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]; ring
  refine hle.trans ?_
  rw [integral_finsetSum]
  · calc ∑ ρ ∈ S, ∫ v in Ioc 0 V, m ρ * Set.indicator (Ici |t - ρ.1.im|) Kr v
        = ∑ ρ ∈ S, m ρ * ∫ v in Ioc 0 V, Set.indicator (Ici |t - ρ.1.im|) Kr v := by
          apply Finset.sum_congr rfl; intro ρ _; rw [integral_const_mul]
      _ ≤ ∑ ρ ∈ S, (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [if_pos (mem_SF.mp hρ).1]
          apply mul_le_mul_of_nonneg_left _ (m_nonneg ρ)
          have := ind_int_le V |t - ρ.1.im| (abs_nonneg _)
          have e : f2 |t - ρ.1.im| = f2 (t - ρ.1.im) := by unfold f2; rw [sq_abs]
          rw [e] at this; exact this
      _ ≤ _ := by
          apply hP.sum_le_tsum
          intro ρ _; split_ifs
          · exact mul_nonneg (m_nonneg ρ) (f2_nonneg _)
          · exact le_rfl
  · intro ρ _
    refine Integrable.const_mul ?_ _
    exact (Kr_cont.integrableOn_Icc (a := 0) (b := V)).mono_set Ioc_subset_Icc_self |>.indicator measurableSet_Ici

lemma L3 (t : ℝ)
    (hP : Summable (fun ρ : Z => if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0)) :
    IntegrableOn (gN t) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), gN t v) ≤ ∑' ρ : Z, (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
  have hb : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hint : IntegrableOn (gN t) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun n : ℕ => (n : ℝ))
      (∑' ρ : Z, (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0)) 0
      (fun n : ℕ => gN_intOn t (n : ℝ)) hb ?_
    refine Filter.Eventually.of_forall (fun n => ?_)
    have e : ∫ v in (0:ℝ)..(n:ℝ), ‖gN t v‖ = ∫ v in (0:ℝ)..(n:ℝ), gN t v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hv
      simp only [Real.norm_eq_abs, abs_of_nonneg (gN_nonneg t hv.1)]
    rw [e]
    exact gN_int_bound t n (Nat.cast_nonneg n) hP
  refine ⟨hint, ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint hb)
    (Filter.Eventually.of_forall (fun n => gN_int_bound t n (Nat.cast_nonneg n) hP))

lemma integral_vKr : ∫ v in Ioi (0:ℝ), v * Kr v = Real.pi / 4 := by
  have e : ∀ v : ℝ, v * Kr v = (1 + v ^ 2)⁻¹ - (1 + (2 * v) ^ 2)⁻¹ := by
    intro v; rw [Kr_eq]; field_simp; ring
  simp_rw [e]
  have h1 : IntegrableOn (fun v : ℝ => (1 + v ^ 2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have h2 : IntegrableOn (fun v : ℝ => (1 + (2 * v) ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).integrableOn
  rw [integral_sub h1 h2, integral_Ioi_inv_one_add_sq,
    integral_comp_mul_left_Ioi (fun w => (1 + w ^ 2)⁻¹) 0 (by norm_num : (0:ℝ) < 2),
    mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  simp; ring

lemma L2 (t : ℝ) (hgi : IntegrableOn (gN t) (Ioi 0)) :
    (∫ v in Ioi (0:ℝ), Dt t v * Kr v) =
      (∫ v in Ioi (0:ℝ), gN t v) - (1 / 4) * Real.log (t / (2 * Real.pi)) := by
  have e : ∀ v, Dt t v * Kr v = gN t v - (Real.log (t / (2 * Real.pi)) / Real.pi) * (v * Kr v) := by
    intro v; unfold Dt gN; ring
  simp_rw [e]
  have hv : IntegrableOn (fun v => v * Kr v) (Ioi 0) := by
    have e2 : (fun v : ℝ => v * Kr v) = fun v => (1 + v ^ 2)⁻¹ - (1 + (2 * v) ^ 2)⁻¹ := by
      funext v; rw [Kr_eq]; field_simp; ring
    rw [e2]
    exact (integrable_inv_one_add_sq.integrableOn).sub
      (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).integrableOn
  rw [integral_sub hgi (hv.const_mul _), integral_const_mul, integral_vKr]
  field_simp


-- ===== from L4.lean =====


lemma f2_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : f2 v ≤ f2 u := by
  unfold f2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : u ^ 2 ≤ v ^ 2 := by nlinarith
  nlinarith

lemma iteratedDeriv_conj_conj (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n ((starRingEnd ℂ) ∘ f ∘ (starRingEnd ℂ)) =
      (starRingEnd ℂ) ∘ iteratedDeriv n f ∘ (starRingEnd ℂ) := by
  induction n with
  | zero => simp [iteratedDeriv_eq_iterate]
  | succ n ih =>
      rw [show n + 1 = n.succ by omega, iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_conj_conj]

lemma iteratedDeriv_riemannZeta_conj (n : ℕ) (s : ℂ) :
    iteratedDeriv n riemannZeta (conj s) = conj (iteratedDeriv n riemannZeta s) := by
  have hiter := iteratedDeriv_conj_conj riemannZeta n
  have e : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext s; simp [Function.comp_apply, riemannZeta_conj]
  rw [e] at hiter
  have h := congrFun hiter (conj s)
  simpa [Function.comp_apply] using h

lemma analyticAt_zeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  apply DifferentiableOn.analyticAt (s := {1}ᶜ) _ (isOpen_compl_singleton.mem_nhds hs)
  intro z hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma order_conj {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta (conj s) = analyticOrderAt riemannZeta s := by
  have hs' : conj s ≠ 1 := by
    intro h; apply hs; have := congrArg conj h; simpa using this
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_zeta hs'),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_zeta hs)]
  simp [iteratedDeriv_riemannZeta_conj]

/-- conjugation on the zero set -/
noncomputable def cZ : Z ≃ Z where
  toFun ρ := ⟨conj ρ.1, by simpa using ρ.2.1, by simpa using ρ.2.2.1, by
    rw [riemannZeta_conj, ρ.2.2.2, map_zero]⟩
  invFun ρ := ⟨conj ρ.1, by simpa using ρ.2.1, by simpa using ρ.2.2.1, by
    rw [riemannZeta_conj, ρ.2.2.2, map_zero]⟩
  left_inv ρ := by ext <;> simp
  right_inv ρ := by ext <;> simp

lemma m_cZ (ρ : Z) : m (cZ ρ) = m ρ := by
  unfold m analyticOrderNatAt
  have hs : ρ.1 ≠ 1 := by intro h; have := ρ.2.2.1; rw [h] at this; simp at this
  change (((analyticOrderAt riemannZeta (conj ρ.1)).toNat : ℕ) : ℝ) = _
  rw [order_conj hs]

lemma L4 (t : ℝ) (ht : 100 ≤ t) (hs : Summable (fun ρ : Z => m ρ * f2 (t - ρ.1.im))) :
    f2 (2 * t) * NZ t ≤ (∑' ρ : Z, m ρ * f2 (t - ρ.1.im)) -
      ∑' ρ : Z, (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
  have hm : ∀ ρ : Z, 0 ≤ m ρ := fun ρ => by unfold m; positivity
  have hsP : Summable (fun ρ : Z => if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · split_ifs
      · exact mul_nonneg (hm ρ) (f2_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (hm ρ) (f2_nonneg _)
  rw [← hs.tsum_sub hsP]
  -- lower bound pointwise
  set g : Z → ℝ := fun ρ => if -t ≤ ρ.1.im ∧ ρ.1.im < 0 then f2 (2 * t) * m ρ else 0 with hgdef
  have hle : ∀ ρ : Z, g ρ ≤ m ρ * f2 (t - ρ.1.im) - (if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
    intro ρ
    simp only [hgdef]
    split_ifs with h1 h2
    · linarith [h1.2]
    · have : f2 (t - ρ.1.im) ≥ f2 (2 * t) := f2_anti (by linarith [h1.2]) (by linarith [h1.1])
      nlinarith [hm ρ]
    · linarith [mul_nonneg (hm ρ) (f2_nonneg (t - ρ.1.im))]
    · simp
      exact mul_nonneg (hm ρ) (f2_nonneg _)
  have hg0 : ∀ ρ, 0 ≤ g ρ := by
    intro ρ; simp only [hgdef]; split_ifs
    · exact mul_nonneg (f2_nonneg _) (hm ρ)
    · exact le_rfl
  have hsg : Summable g := Summable.of_nonneg_of_le hg0 hle (hs.sub hsP)
  refine le_trans ?_ (hsg.tsum_le_tsum hle (hs.sub hsP))
  -- evaluate the tsum of g
  have hgg : g = fun ρ => f2 (2 * t) * (if -t ≤ ρ.1.im ∧ ρ.1.im < 0 then m ρ else 0) := by
    funext ρ; simp only [hgdef]; split_ifs <;> simp
  rw [hgg, tsum_mul_left, NZ_eq_tsumZ]
  apply le_of_eq
  congr 1
  rw [← cZ.tsum_eq]
  congr 1
  funext ρ
  have him : (cZ ρ).1.im = -ρ.1.im := by simp [cZ]
  rw [him, m_cZ]
  by_cases h : -t ≤ ρ.1.im ∧ ρ.1.im < 0
  · rw [if_pos h, if_pos ⟨by linarith [h.2], by linarith [h.1]⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩


-- ===== from L56.lean =====


noncomputable def RvM (t : ℝ) : ℝ := (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8 - (0.2 * Real.log t + 5)

lemma NZ_eq_finsum (T : ℝ) (Z : Finset ℂ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) :
    NZ T = ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
  unfold NZ
  let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} ≃ {x // x ∈ Z} :=
    Equiv.subtypeEquivRight (fun x => (hZ x).symm)
  rw [← e.symm.tsum_eq]
  change ∑' c : {x // x ∈ Z}, ((analyticOrderAt riemannZeta c.1).toNat : ℝ) = _
  rw [Finset.tsum_subtype Z (fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ))]
  push_cast
  rfl

lemma L5 (t : ℝ) (ht : 100 ≤ t) : RvM t ≤ NZ t ∧ 0 ≤ NZ t := by
  obtain ⟨Z, hZ, hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit t (by linarith)
  rw [NZ_eq_finsum t Z hZ]
  refine ⟨?_, by positivity⟩
  rw [abs_le] at hb
  unfold RvM
  linarith [hb.1]

lemma L6 (t : ℝ) (ht : 100 ≤ t) : 3 / (40 * t ^ 2) ≤ f2 (2 * t) := by
  unfold f2
  have hx : 0 < (1 + (2 * t) ^ 2) / (1 / 4 + (2 * t) ^ 2) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  have e : ((1 + (2 * t) ^ 2) / (1 / 4 + (2 * t) ^ 2))⁻¹ = (1 / 4 + (2 * t) ^ 2) / (1 + (2 * t) ^ 2) := by
    rw [inv_div]
  rw [e] at h
  have e2 : 1 - (1 / 4 + (2 * t) ^ 2) / (1 + (2 * t) ^ 2) = (3 / 4) / (1 + (2 * t) ^ 2) := by
    field_simp; ring
  rw [e2] at h
  have h3 : 3 / (40 * t ^ 2) ≤ (1 / 2) * ((3 / 4) / (1 + (2 * t) ^ 2)) := by
    rw [div_le_iff₀ (by positivity)]
    rw [show (1 / 2) * ((3 / 4) / (1 + (2 * t) ^ 2)) * (40 * t ^ 2) = 15 * t ^ 2 / (1 + 4 * t ^ 2) by ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma growth (C : ℝ) (hC : 0 < C) : ∃ t : ℝ, 100 ≤ t ∧ C * 1 / t <
    (3 / (40 * t ^ 2)) * RvM t - 20 / t ^ 2 := by
  set L : ℝ := 100 * (C + 1) + 3 with hL
  refine ⟨Real.exp L, ?_, ?_⟩
  · have : (100:ℝ) ≤ L + 1 := by rw [hL]; linarith
    have h1 := Real.add_one_le_exp L
    have h2 : (100 : ℝ) ≤ Real.exp L := by
      have := Real.add_one_le_exp (L - 1)
      have h3 : Real.exp (L - 1) * Real.exp 1 = Real.exp L := by rw [← Real.exp_add]; ring_nf
      have h4 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      nlinarith [Real.exp_pos (L - 1)]
    exact h2
  · set t := Real.exp L with ht
    have htpos : 0 < t := Real.exp_pos L
    have hlogt : Real.log t = L := Real.log_exp L
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 3 < Real.pi := Real.pi_gt_three
    have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hlog2pi : Real.log (2 * Real.pi) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlogarg : Real.log (t / (2 * Real.pi * Real.exp 1)) = L - Real.log (2 * Real.pi) - 1 := by
      rw [Real.log_div htpos.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos 1).ne',
        hlogt, Real.log_exp 1]; ring
    have hLt : L + 1 ≤ t := by rw [ht]; exact Real.add_one_le_exp L
    have hL100 : 100 ≤ L := by rw [hL]; linarith
    -- multiply through by t^2
    rw [show C * 1 / t = C * t / t ^ 2 by field_simp]
    rw [show (3 / (40 * t ^ 2)) * RvM t - 20 / t ^ 2 = ((3 / 40) * RvM t - 20) / t ^ 2 by field_simp]
    apply div_lt_div_of_pos_right _ (by positivity)
    unfold RvM
    rw [hlogarg, hlogt]
    have hA : L - Real.log (2 * Real.pi) - 1 ≥ L - 3 := by linarith
    have hB : (t / (2 * Real.pi)) * (L - Real.log (2 * Real.pi) - 1) ≥ (t / 6.3) * (L - 3) := by
      have h1 : t / 6.3 ≤ t / (2 * Real.pi) := by
        apply div_le_div_of_nonneg_left htpos.le (by positivity) (by linarith)
      have h2 : 0 ≤ L - 3 := by linarith
      calc (t / 6.3) * (L - 3) ≤ (t / (2 * Real.pi)) * (L - 3) := mul_le_mul_of_nonneg_right h1 h2
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
    have hC' : L - 3 = 100 * (C + 1) := by rw [hL]; ring
    rw [hC'] at hB
    have hY : 0 ≤ t * C := by positivity
    have hk : (t / 6.3) * (100 * (C + 1)) = (100 / 6.3) * (t * C) + (100 / 6.3) * t := by ring
    rw [hk] at hB
    have hct : C * t = t * C := by ring
    rw [hct]
    linarith


-- ===== from L7.lean =====


noncomputable def KK (s : ℂ) : ℂ := (s * (s - 1) / 2) * ((Real.pi : ℂ) ^ (-s / 2)) * Complex.Gamma (s / 2)

noncomputable def sl (a t : ℝ) : ℂ := ((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * Complex.I

lemma sl_half (a t : ℝ) : sl a t / 2 = (((1 / 2 + a) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [sl]; push_cast; ring

lemma log_norm_KK (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Real.log ‖KK (sl a t)‖ = Real.log ‖sl a t‖ + Real.log ‖sl a t - 1‖ - Real.log 2
      + (-(1 / 2 + a) / 2) * Real.log Real.pi + Real.log ‖Complex.Gamma (sl a t / 2)‖ := by
  have hs : sl a t ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; linarith
  have hs1 : sl a t - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; linarith
  have hG : Complex.Gamma (sl a t / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [sl_half]; simp; linarith
  have hpow : ‖(Real.pi : ℂ) ^ (-sl a t / 2)‖ = Real.pi ^ (-(1 / 2 + a) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp [sl]
  unfold KK
  rw [norm_mul, norm_mul, norm_div, norm_mul, hpow, Complex.norm_two]
  have h1 : 0 < ‖sl a t‖ := norm_pos_iff.mpr hs
  have h2 : 0 < ‖sl a t - 1‖ := norm_pos_iff.mpr hs1
  have h3 : 0 < ‖Complex.Gamma (sl a t / 2)‖ := norm_pos_iff.mpr hG
  have h4 : 0 < Real.pi ^ (-(1 / 2 + a) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  rw [Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) h4.ne',
    Real.log_div (by positivity) (by norm_num), Real.log_mul h1.ne' h2.ne',
    Real.log_rpow Real.pi_pos]

lemma L7 (t : ℝ) (ht : 100 ≤ t) :
    -20 / t ^ 2 ≤ Real.log ‖KK (sl (1 / 2) t)‖ - Real.log ‖KK (sl 1 t)‖ + (1 / 4) * Real.log (t / (2 * Real.pi)) := by
  have ht0 : 0 < t := by linarith
  rw [log_norm_KK _ _ (by norm_num) ht0, log_norm_KK _ _ (by norm_num) ht0, sl_half, sl_half]
  -- Gamma part via Stirling
  have hT : (50 : ℝ) ≤ t / 2 := by linarith
  have gA := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaModulus.abs_log_norm_Gamma_sub_le (a := (1 / 2 + 1 / 2) / 2) (by norm_num) (by norm_num) hT
  have gB := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaModulus.abs_log_norm_Gamma_sub_le (a := (1 / 2 + 1) / 2) (by norm_num) (by norm_num) hT
  rw [abs_le] at gA gB
  -- polynomial part
  have p1 : Real.log ‖sl (1 / 2) t‖ ≥ Real.log ‖sl 1 t - 1‖ := by
    apply Real.log_le_log
    · apply norm_pos_iff.mpr; intro h; have := congrArg Complex.im h; simp [sl] at this; linarith
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [sl, Complex.normSq_apply]; norm_num
  have p2 : Real.log ‖sl (1 / 2) t - 1‖ - Real.log ‖sl 1 t‖ ≥ -(9 / 8) / t ^ 2 := by
    have e1 : ‖sl (1 / 2) t - 1‖ ^ 2 = t ^ 2 := by
      rw [Complex.sq_norm]; simp [sl, Complex.normSq_apply]; norm_num; ring
    have e2 : ‖sl 1 t‖ ^ 2 = 9 / 4 + t ^ 2 := by
      rw [Complex.sq_norm]; simp [sl, Complex.normSq_apply]; norm_num; ring
    have n1 : 0 < ‖sl (1 / 2) t - 1‖ := by
      apply norm_pos_iff.mpr; intro h; have := congrArg Complex.im h; simp [sl] at this; linarith
    have n2 : 0 < ‖sl 1 t‖ := by
      apply norm_pos_iff.mpr; intro h; have := congrArg Complex.im h; simp [sl] at this; linarith
    have hl : Real.log ‖sl (1 / 2) t - 1‖ - Real.log ‖sl 1 t‖
        = (1 / 2) * Real.log (‖sl (1 / 2) t - 1‖ ^ 2 / ‖sl 1 t‖ ^ 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    rw [hl, e1, e2]
    have hx : 0 < t ^ 2 / (9 / 4 + t ^ 2) := by positivity
    have := Real.one_sub_inv_le_log_of_pos hx
    have h' : (t ^ 2 / (9 / 4 + t ^ 2))⁻¹ = 1 + (9 / 4) / t ^ 2 := by field_simp; ring
    rw [h'] at this
    have : -(9 / 8) / t ^ 2 = (1 / 2) * (1 - (1 + (9 / 4) / t ^ 2)) := by ring
    linarith
  have hlog2 : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div ht0.ne' (by norm_num)
  have hlogtp : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log 2 - Real.log Real.pi := by
    rw [Real.log_div ht0.ne' (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  have hq : 9 / (4 * (t / 2) ^ 2) = 9 / t ^ 2 := by field_simp; ring
  rw [hq] at gA gB
  have hsq : (0:ℝ) < t ^ 2 := by positivity
  have e20 : -20 / t ^ 2 = -(9 / 8) / t ^ 2 - 9 / t ^ 2 - 9 / t ^ 2 - (7 / 8) / t ^ 2 := by ring
  have hpos : 0 ≤ (7 / 8) / t ^ 2 := by positivity
  norm_num at gA gB ⊢
  rw [hlog2] at gA gB
  rw [hlogtp]
  nlinarith [gA, gB, p1, p2, hpos]


-- ===== from L1.lean =====


noncomputable def Yv (a t : ℝ) : ℝ := -Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖

noncomputable def F (η t : ℝ) (ρ : Z) : ℝ := m ρ * Real.log ((4 + (t - ρ.1.im) ^ 2) / (η ^ 2 + (t - ρ.1.im) ^ 2))

lemma KK_ne (a t : ℝ) (ha : 0 < a) (ht : t ≠ 0) : KK (sl a t) ≠ 0 := by
  have hs : sl a t ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; exact ht this
  have hs1 : sl a t - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; exact ht this
  have hG : Complex.Gamma (sl a t / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp [sl]; linarith
  unfold KK
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hs hs1) two_ne_zero) ?_) hG
  exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h; have := congrArg Complex.re h; simp [sl] at this; linarith)).mpr (by exact_mod_cast Real.pi_pos.ne')

lemma F_nonneg (η t : ℝ) (hη : 0 < η) (hη2 : η ≤ 2) (ρ : Z) : 0 ≤ F η t ρ := by
  unfold F m
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma F_one_le (t : ℝ) (ρ : Z) : F 1 t ρ ≤ F (1 / 2) t ρ := by
  unfold F
  apply mul_le_mul_of_nonneg_left _ (by unfold m; positivity)
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

lemma F_sub (t : ℝ) (ρ : Z) : F (1 / 2) t ρ - F 1 t ρ = 2 * (m ρ * f2 (t - ρ.1.im)) := by
  unfold F f2
  set u := t - ρ.1.im
  have h1 : (0:ℝ) < 4 + u ^ 2 := by positivity
  have h2 : (0:ℝ) < (1 / 2) ^ 2 + u ^ 2 := by positivity
  have h3 : (0:ℝ) < 1 ^ 2 + u ^ 2 := by positivity
  rw [Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' h3.ne', Real.log_div (by positivity) (by positivity)]
  norm_num
  ring

lemma L1_of_summable (t : ℝ) (ht : 100 ≤ t) (hs : Summable (F (1 / 2) t)) :
    Summable (fun ρ : Z => m ρ * f2 (t - ρ.1.im)) ∧
    Yv (1 / 2) t - Yv 1 t = (∑' ρ : Z, m ρ * f2 (t - ρ.1.im)) +
      (Real.log ‖KK (sl (1 / 2) t)‖ - Real.log ‖KK (sl 1 t)‖) := by
  have ht0 : t ≠ 0 := by linarith
  have hs1 : Summable (F 1 t) :=
    Summable.of_nonneg_of_le (F_nonneg 1 t (by norm_num) (by norm_num)) (F_one_le t) hs
  have hdiff : Summable (fun ρ : Z => m ρ * f2 (t - ρ.1.im)) := by
    have := (hs.sub hs1).mul_left (1 / 2)
    refine this.congr (fun ρ => ?_)
    show 1 / 2 * (F (1 / 2) t ρ - F 1 t ρ) = _
    rw [F_sub]; ring
  refine ⟨hdiff, ?_⟩
  obtain ⟨-, h2⟩ := Conjectures.NegMoments.ZetaHadamardVerticalDeriv riemannHypothesis
  have A := h2 (1 / 2) t (by norm_num) (by norm_num) ht0
  have B := h2 1 t (by norm_num) (by norm_num) ht0
  dsimp only at A B
  have eA : ∑' ρ : Z, (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
      Real.log ((4 + (t - ρ.1.im) ^ 2) / ((1 / 2) ^ 2 + (t - ρ.1.im) ^ 2)) = ∑' ρ : Z, F (1 / 2) t ρ := rfl
  have eB : ∑' ρ : Z, (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
      Real.log ((4 + (t - ρ.1.im) ^ 2) / (1 ^ 2 + (t - ρ.1.im) ^ 2)) = ∑' ρ : Z, F 1 t ρ := rfl
  rw [eA] at A
  rw [eB] at B
  have hK2 : KK ((5 / 2 : ℝ) + (t : ℂ) * Complex.I) ≠ 0 := by
    have : ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = sl 2 t := by simp [sl]; norm_num
    rw [this]; exact KK_ne 2 t (by norm_num) ht0
  have hKa := KK_ne (1 / 2) t (by norm_num) ht0
  have hKb := KK_ne 1 t (by norm_num) ht0
  change -Real.log ‖riemannZeta (sl (1 / 2) t)‖ = 1 / 2 * ∑' ρ : Z, F (1 / 2) t ρ
      - Real.log ‖KK ((5 / 2 : ℝ) + (t : ℂ) * Complex.I) / KK (sl (1 / 2) t)‖
      - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ at A
  change -Real.log ‖riemannZeta (sl 1 t)‖ = 1 / 2 * ∑' ρ : Z, F 1 t ρ
      - Real.log ‖KK ((5 / 2 : ℝ) + (t : ℂ) * Complex.I) / KK (sl 1 t)‖
      - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ at B
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hK2) (norm_ne_zero_iff.mpr hKa)] at A
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hK2) (norm_ne_zero_iff.mpr hKb)] at B
  have hsum : ∑' ρ : Z, m ρ * f2 (t - ρ.1.im) = (1 / 2) * (∑' ρ : Z, F (1 / 2) t ρ - ∑' ρ : Z, F 1 t ρ) := by
    rw [← hs.tsum_sub hs1, ← tsum_mul_left]
    congr 1; funext ρ; rw [F_sub]; ring
  rw [hsum]
  change -Real.log ‖riemannZeta (sl (1 / 2) t)‖ - -Real.log ‖riemannZeta (sl 1 t)‖ = _
  rw [A, B]
  ring


-- ===== from Summ.lean =====


lemma KK_ne' (a t : ℝ) (ha : 0 < 1 / 2 + a) (ht : t ≠ 0) : KK (sl a t) ≠ 0 := by
  have hs : sl a t ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; exact ht this
  have hs1 : sl a t - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [sl] at this; exact ht this
  have hG : Complex.Gamma (sl a t / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp [sl]; linarith
  unfold KK
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hs hs1) two_ne_zero) ?_) hG
  exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h; have := congrArg Complex.im h; simp [sl] at this; exact ht this)).mpr
      (by exact_mod_cast Real.pi_pos.ne')

lemma KK_continuousAt (s : ℂ) (hs : 0 < s.re) : ContinuousAt KK s := by
  unfold KK
  have hG : ContinuousAt (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    have hne : ∀ m : ℕ, s / 2 ≠ -m := by
      intro m h
      have := congrArg Complex.re h
      simp at this
      have : (0:ℝ) ≤ m := m.cast_nonneg
      linarith
    have h1 : ContinuousAt (fun s : ℂ => s / 2) s := by fun_prop
    exact ContinuousAt.comp_of_eq (g := Complex.Gamma) (f := fun s : ℂ => s / 2)
      (Complex.differentiableAt_Gamma _ hne).continuousAt h1 rfl
  have hP : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s := by
    have h1 : ContinuousAt (fun s : ℂ => -s / 2) s := by fun_prop
    have hb : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact ContinuousAt.comp_of_eq (g := fun z : ℂ => (Real.pi : ℂ) ^ z) (f := fun s : ℂ => -s / 2)
      (continuousAt_const_cpow hb) h1 rfl
  have hQ : ContinuousAt (fun s : ℂ => s * (s - 1) / 2) s := by fun_prop
  exact (hQ.mul hP).mul hG

/-- some zero above the axis exists (Riemann-von Mangoldt at `T = 2π e³`). -/
lemma exists_zero : ∃ ρ : Z, 0 < ρ.1.im := by
  set T : ℝ := 2 * Real.pi * Real.exp 3 with hT
  have he3 : (8:ℝ) ≤ Real.exp 3 := by
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hpi := Real.pi_gt_three
  have hT3 : 3 ≤ T := by rw [hT]; nlinarith
  obtain ⟨Zf, hZ, hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT3
  have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) = 2 := by
    rw [hT, show 2 * Real.pi * Real.exp 3 / (2 * Real.pi * Real.exp 1) = Real.exp 2 by
      rw [show (3:ℝ) = 2 + 1 by norm_num, Real.exp_add]; field_simp]
    exact Real.log_exp 2
  have hlogT : Real.log T ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by positivity), hT, show (5:ℝ) = 2 + 3 by norm_num, Real.exp_add]
    have : (7:ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    have hp : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
    nlinarith [Real.exp_pos 3]
  rw [hlog1, abs_le] at hb
  have hpos : (0:ℝ) < ((∑ ρ ∈ Zf, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
    have : T / (2 * Real.pi) = Real.exp 3 := by rw [hT]; field_simp
    rw [this] at hb
    linarith [hb.1]
  have hne : Zf.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hpos; simp at hpos
  obtain ⟨ρ, hρ⟩ := hne
  obtain ⟨h1, h2, h3, -, h5⟩ := (hZ ρ).mp hρ
  exact ⟨⟨ρ, h1, h2, h5⟩, h3⟩

lemma compare (t γ₀ η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (ρ : Z) :
    F (1 / 2) t ρ ≤ (20 * (1 + (t - γ₀) ^ 2)) * F η γ₀ ρ := by
  unfold F
  set u := t - ρ.1.im
  set w := γ₀ - ρ.1.im
  set d := t - γ₀
  have hm : 0 ≤ m ρ := by unfold m; positivity
  -- upper bound for the left log
  have hL : Real.log ((4 + u ^ 2) / ((1 / 2) ^ 2 + u ^ 2)) ≤ 15 / (1 + u ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (4 + u ^ 2) / ((1 / 2) ^ 2 + u ^ 2) by positivity)
    have e : (4 + u ^ 2) / ((1 / 2) ^ 2 + u ^ 2) - 1 = (15 / 4) / (1 / 4 + u ^ 2) := by
      field_simp; ring
    rw [e] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- lower bound for the right log
  have hR : 3 / (4 + w ^ 2) ≤ Real.log ((4 + w ^ 2) / (η ^ 2 + w ^ 2)) := by
    have hx : 0 < (4 + w ^ 2) / (η ^ 2 + w ^ 2) := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hx
    refine le_trans ?_ h
    rw [inv_div, show 1 - (η ^ 2 + w ^ 2) / (4 + w ^ 2) = (4 - η ^ 2) / (4 + w ^ 2) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hw : w = u - d := by simp only [w, u, d]; ring
  have hcmp : 15 / (1 + u ^ 2) ≤ 20 * (1 + d ^ 2) * (3 / (4 + w ^ 2)) := by
    rw [hw, div_le_iff₀ (by positivity)]
    have : 20 * (1 + d ^ 2) * (3 / (4 + (u - d) ^ 2)) * (1 + u ^ 2)
        = 60 * ((1 + d ^ 2) * (1 + u ^ 2)) / (4 + (u - d) ^ 2) := by ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u + d), sq_nonneg (u * d), sq_nonneg u, sq_nonneg d]
  calc m ρ * Real.log ((4 + u ^ 2) / ((1 / 2) ^ 2 + u ^ 2))
      ≤ m ρ * (20 * (1 + d ^ 2) * Real.log ((4 + w ^ 2) / (η ^ 2 + w ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hm
        exact hL.trans (hcmp.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    _ = 20 * (1 + d ^ 2) * (m ρ * Real.log ((4 + w ^ 2) / (η ^ 2 + w ^ 2))) := by ring

theorem summable_F (t : ℝ) : Summable (F (1 / 2) t) := by
  by_contra hns
  obtain ⟨ρ₀, hγ₀⟩ := exists_zero
  set γ₀ := ρ₀.1.im with hγdef
  have hγne : γ₀ ≠ 0 := hγ₀.ne'
  have hz : ∀ η : ℝ, 0 < η → η ≤ 1 → ∑' ρ : Z, F η γ₀ ρ = 0 := by
    intro η h1 h2
    apply tsum_eq_zero_of_not_summable
    intro hs
    apply hns
    refine Summable.of_nonneg_of_le (F_nonneg _ _ (by norm_num) (by norm_num)) (compare t γ₀ η h1 h2)
      (hs.mul_left _)
  obtain ⟨-, h2⟩ := Conjectures.NegMoments.ZetaHadamardVerticalDeriv riemannHypothesis
  have hY : ∀ η : ℝ, 0 < η → η ≤ 1 → -Real.log ‖riemannZeta (sl η γ₀)‖ =
      -Real.log ‖KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) / KK (sl η γ₀)‖
        - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I)‖ := by
    intro η h1 h1'
    have A := h2 η γ₀ h1 (by linarith) hγne
    dsimp only at A
    have e : ∑' ρ : Z, (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
        Real.log ((4 + (γ₀ - ρ.1.im) ^ 2) / (η ^ 2 + (γ₀ - ρ.1.im) ^ 2)) = ∑' ρ : Z, F η γ₀ ρ := rfl
    rw [e, hz η h1 h1'] at A
    change -Real.log ‖riemannZeta (sl η γ₀)‖ = 1 / 2 * 0
      - Real.log ‖KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) / KK (sl η γ₀)‖
      - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I)‖ at A
    rw [A]; ring
  -- the zero sits on the critical line
  have hre : ρ₀.1.re = 1 / 2 := by
    refine riemannHypothesis ρ₀.1 ρ₀.2.2.2 ?_ ?_
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have : (0:ℝ) ≤ n := n.cast_nonneg
      linarith [ρ₀.2.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [ρ₀.2.2.1]
  have hρ0 : sl 0 γ₀ = ρ₀.1 := by
    apply Complex.ext <;> simp [sl, hre, hγdef]
  have hcont : Continuous (fun η : ℝ => sl η γ₀) := by
    unfold sl; fun_prop
  -- left side tends to +∞
  have hzetaCont : ContinuousAt riemannZeta ρ₀.1 := by
    apply (differentiableAt_riemannZeta _).continuousAt
    intro h; have := congrArg Complex.re h; simp at this; linarith [ρ₀.2.2.1]
  have hnorm0 : Tendsto (fun η : ℝ => ‖riemannZeta (sl η γ₀)‖) (𝓝[>] 0) (𝓝 0) := by
    have h := (hzetaCont.comp_of_eq (hcont.continuousAt (x := (0:ℝ))) hρ0).tendsto
    have h' : Tendsto (fun η : ℝ => riemannZeta (sl η γ₀)) (𝓝 0) (𝓝 0) := by
      have e : (riemannZeta ∘ fun η : ℝ => sl η γ₀) 0 = 0 := by
        simp only [Function.comp_apply, hρ0]; exact ρ₀.2.2.2
      rw [e] at h; exact h
    exact (tendsto_norm_zero.comp h').mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < ‖riemannZeta (sl η γ₀)‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with η hη
    apply norm_pos_iff.mpr
    intro hz0
    have hr : (sl η γ₀).re = 1 / 2 + η := by simp [sl]
    have := riemannHypothesis (sl η γ₀) hz0 (by
        rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        rw [hr] at this; simp at this
        have : (0:ℝ) ≤ n := n.cast_nonneg
        linarith [hη.1]) (by
        intro h; have := congrArg Complex.re h; rw [hr] at this; simp at this; linarith [hη.2])
    rw [hr] at this; linarith [hη.1]
  have hL : Tendsto (fun η : ℝ => -Real.log ‖riemannZeta (sl η γ₀)‖) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun η : ℝ => ‖riemannZeta (sl η γ₀)‖) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hnorm0, hpos⟩
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  -- right side has a finite limit
  have hK0 : KK ρ₀.1 ≠ 0 := by rw [← hρ0]; exact KK_ne' 0 γ₀ (by norm_num) hγne
  have hKc : ContinuousAt KK ρ₀.1 := KK_continuousAt _ (by rw [hre]; norm_num)
  have hR : Tendsto (fun η : ℝ => -Real.log ‖KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) / KK (sl η γ₀)‖
      - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I)‖) (𝓝[>] 0)
      (𝓝 (-Real.log ‖KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) / KK ρ₀.1‖
      - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I)‖)) := by
    have hk : Tendsto (fun η : ℝ => KK (sl η γ₀)) (𝓝 0) (𝓝 (KK ρ₀.1)) := by
      have h := (hKc.comp_of_eq (hcont.continuousAt (x := (0:ℝ))) hρ0).tendsto
      have e : (KK ∘ fun η : ℝ => sl η γ₀) 0 = KK ρ₀.1 := by
        simp only [Function.comp_apply, hρ0]
      rw [e] at h; exact h
    have hK2 : KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) ≠ 0 := by
      have : ((5 / 2 : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I = sl 2 γ₀ := by simp [sl]; norm_num
      rw [this]; exact KK_ne' 2 γ₀ (by norm_num) hγne
    have hq := (tendsto_const_nhds (x := KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I))).div hk hK0
    have hn := hq.norm
    have hl := (Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero hK2 hK0))).tendsto.comp hn
    exact ((hl.neg).sub_const _).mono_left nhdsWithin_le_nhds
  have hEq : (fun η : ℝ => -Real.log ‖riemannZeta (sl η γ₀)‖) =ᶠ[𝓝[>] 0]
      (fun η : ℝ => -Real.log ‖KK ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I) / KK (sl η γ₀)‖
        - Real.log ‖riemannZeta ((5 / 2 : ℝ) + (γ₀ : ℂ) * Complex.I)‖) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hη
    exact hY η hη.1 hη.2.le
  exact not_tendsto_atTop_of_tendsto_nhds hR (hL.congr' hEq)


lemma key_lower (t : ℝ) (ht : 100 ≤ t) :
    (3 / (40 * t ^ 2)) * RvM t - 20 / t ^ 2 ≤
    Yv (1 / 2) t - Yv 1 t - ∫ v in Ioi (0:ℝ), Dt t v * Kr v := by
  obtain ⟨hs, h1⟩ := L1_of_summable t ht (summable_F t)
  have hsP : Summable (fun ρ : Z => if 0 < ρ.1.im then m ρ * f2 (t - ρ.1.im) else 0) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · split_ifs
      · exact mul_nonneg (m_nonneg ρ) (f2_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (m_nonneg ρ) (f2_nonneg _)
  obtain ⟨hgi, h3⟩ := L3 t hsP
  have h2 := L2 t hgi
  have h4 := L4 t ht hs
  obtain ⟨h5, h5'⟩ := L5 t ht
  have h6 := L6 t ht
  have h7 := L7 t ht
  have hpos : 0 ≤ 3 / (40 * t ^ 2) := by positivity
  have h8 : 3 / (40 * t ^ 2) * RvM t ≤ f2 (2 * t) * NZ t :=
    (mul_le_mul_of_nonneg_left h5 hpos).trans (mul_le_mul_of_nonneg_right h6 h5')
  have h9 : -20 / t ^ 2 = -(20 / t ^ 2) := by ring
  unfold gN at h3
  rw [h1, h2]
  unfold gN
  linarith

end MPRefute

theorem Conjectures.Cuts.Refute890da6bb739eceb9a0d41c1c : ¬ (by
  classical
  exact (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) → let N_zeta : ℝ → ℝ := fun T => tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)); let S_err : ℝ → ℝ := fun T => N_zeta T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)); let D_t : ℝ → ℝ → ℝ := fun t v => N_zeta (t + v) - N_zeta (t - v) - (v / Real.pi) * Real.log (t / (2 * Real.pi)); let Y_val : ℝ → ℝ → ℝ := fun a t => -Real.log ‖riemannZeta (((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖; let M_x : ℕ → ℝ := fun x => (Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.moebius n : ℤ)) : ℝ); (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x → |M_x x| ≤ C * Real.sqrt (x : ℝ) * Real.exp ((Real.log (x : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (Real.log (x : ℝ))) ^ ((5 : ℝ) / 2 + ε))) ∧ (∃ C_H : ℝ, 0 < C_H ∧ ∀ (α α₁ t : ℝ), 0 < α → α < α₁ → α₁ ≤ 1 → 10 ≤ t → (∫ v in Set.Ioi (0 : ℝ), ((α₁ ^ 2 - α ^ 2) * v) / ((α ^ 2 + v ^ 2) * (α₁ ^ 2 + v ^ 2))) = Real.log (α₁ / α) ∧ |Y_val α t - Y_val α₁ t - ∫ v in Set.Ioi (0 : ℝ), D_t t v * (((α₁ ^ 2 - α ^ 2) * v) / ((α ^ 2 + v ^ 2) * (α₁ ^ 2 + v ^ 2)))| ≤ C_H * α₁ / t) ∧ (∀ (δ C₀ : ℝ), 0 < δ → 0 < C₀ → (∀ t v : ℝ, 100 ≤ t → 0 < v → v ≤ 1 / Real.sqrt (Real.log t) → D_t t v ≤ C₀ * Real.log t / (Real.log (Real.log t)) ^ (2 + δ)) → ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x → |M_x x| ≤ C * Real.sqrt (x : ℝ) * Real.exp (C * Real.sqrt (Real.log (x : ℝ)) / (Real.log (Real.log (x : ℝ))) ^ (1 + δ / 3))) ∧ (∀ (κ C₀ : ℝ), 0 < κ → κ ≤ 1 → 0 < C₀ → (∀ t : ℝ, 100 ≤ t → |S_err t| ≤ C₀ * (Real.log t) ^ (1 - κ)) → ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x → |M_x x| ≤ C * Real.sqrt (x : ℝ) * Real.exp (C * (Real.log (x : ℝ)) ^ ((1 - κ) / (2 - κ)) * (Real.log (Real.log (x : ℝ))) ^ (1 / (2 - κ))))) := by
  intro h
  have hyp : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
    intro s h0 h1 hz
    refine riemannHypothesis s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      linarith [show (0:ℝ) ≤ n from n.cast_nonneg]
    · rintro rfl
      simp at h1
  obtain ⟨-, ⟨CH, hCH, hP2⟩, -⟩ := h hyp
  obtain ⟨t, ht, hlt⟩ := MPRefute.growth CH hCH
  have hb := (hP2 (1 / 2) 1 t (by norm_num) (by norm_num) le_rfl (by linarith)).2
  have hk := MPRefute.key_lower t ht
  have hb' : MPRefute.Yv (1 / 2) t - MPRefute.Yv 1 t - ∫ v in Ioi (0:ℝ), MPRefute.Dt t v * MPRefute.Kr v ≤ CH * 1 / t :=
    (le_abs_self _).trans hb
  linarith

