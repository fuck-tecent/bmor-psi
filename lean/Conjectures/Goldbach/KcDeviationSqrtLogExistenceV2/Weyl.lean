import Mathlib

/- Weyl estimates adapted from the Goldbach GRH Circle Toolkit.
   Copyright 2026 Crescent12138.
   The real coefficient extension is by ZhangYou0122. Apache 2.0. -/

section

open Filter Finset MeasureTheory AddCircle
open scoped Topology BigOperators

namespace KcSqrtLogWeyl

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def circleKernel (δ : ℝ) (t : AddCircle (1 : ℝ)) : ℝ :=
  1 / (δ + ‖t‖)

theorem circleKernel_pos {δ : ℝ} (hδ : 0 < δ) (t : AddCircle (1 : ℝ)) :
    0 < circleKernel δ t := by
  have := norm_nonneg t
  unfold circleKernel
  positivity

theorem addCircle_lift_half (t : AddCircle (1 : ℝ)) :
    ∃ y : ℝ, (y : AddCircle (1 : ℝ)) = t ∧ ‖t‖ = |y| ∧ |y| ≤ 1 / 2 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨z - round z, ?_, ?_, abs_sub_round z⟩
  · rw [AddCircle.coe_sub]
    have h0 : ((round z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round z, by simp⟩
    rw [h0, sub_zero]
  · simpa using (AddCircle.norm_eq (p := (1 : ℝ)) (x := z))

theorem fourier_one_sub_norm_ge (t : AddCircle (1 : ℝ)) :
    4 * ‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  obtain ⟨y, rfl, hn, hy⟩ := addCircle_lift_half t
  rw [hn, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) := by
    push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have he2 : 2 * Real.pi * y / 2 = Real.pi * y := by ring
  rw [he2, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.pi_pos
  have hsin := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith)
  have he3 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  rw [he3] at hsin
  have he4 : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * |y|)| := by
    rcases abs_cases y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [mul_neg, Real.sin_neg, abs_neg]
  rw [he4]
  linarith [le_abs_self (Real.sin (Real.pi * |y|))]

end KcSqrtLogWeyl

end

section

open MeasureTheory AddCircle Finset
open scoped BigOperators

namespace KcSqrtLogWeyl

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem circleKernel_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (circleKernel δ) := by
  unfold circleKernel
  refine continuous_const.div (continuous_const.add continuous_norm) fun t => ?_
  have := norm_nonneg t
  exact (by positivity : (0 : ℝ) < δ + ‖t‖).ne'

theorem addCircle_integrable_of_continuous {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def circleKernelMass (δ : ℝ) : ℝ :=
  ∫ t, circleKernel δ t ∂haarAddCircle

theorem circleKernelMass_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ circleKernelMass δ :=
  integral_nonneg fun t => (circleKernel_pos hδ t).le

theorem haarAddCircle_one_eq_volume :
    (haarAddCircle : Measure (AddCircle (1 : ℝ))) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [h]
  simp

theorem circleKernelMass_le {δ : ℝ} (hδ : 0 < δ) :
    circleKernelMass δ ≤ 2 * Real.log (1 + 1 / δ) := by
  unfold circleKernelMass
  rw [haarAddCircle_one_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) (circleKernel δ)]
  have hc : Continuous (fun x : ℝ => 1 / (δ + |x|)) :=
    continuous_const.div (continuous_const.add continuous_abs) fun x =>
      (by positivity : (0 : ℝ) < δ + |x|).ne'
  have e1 : (∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1), circleKernel δ (a : AddCircle (1 : ℝ))) =
      ∫ a in (-1 / 2 : ℝ)..(1 / 2), 1 / (δ + |a|) := by
    have hhalf : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have hh : ‖(a : AddCircle (1 : ℝ))‖ = |a| := by
      rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero]
      rw [abs_le, abs_one]
      constructor <;> linarith [ha.1, ha.2]
    simp only [circleKernel, hh]
  rw [e1]
  have e2 : (∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|)) = Real.log ((δ + 1 / 2) / δ) := by
    have hcongr : (∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|)) =
        ∫ a in (0 : ℝ)..(1 / 2), (fun y => 1 / y) (δ + a) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le (by norm_num)] at ha
      simp only [abs_of_nonneg ha.1]
    rw [hcongr, intervalIntegral.integral_comp_add_left (fun y => 1 / y) δ,
      integral_one_div_of_pos (by linarith) (by linarith)]
    simp
  have e3 : (∫ a in (-1 / 2 : ℝ)..0, 1 / (δ + |a|)) =
      ∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 / 2)
      (fun a : ℝ => 1 / (δ + |a|))
    simp only [abs_neg, neg_zero] at hneg
    rw [hneg]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), e3, e2]
  have hlog : Real.log ((δ + 1 / 2) / δ) ≤ Real.log (1 + 1 / δ) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδ]
    have hmul : (1 + 1 / δ) * δ = δ + 1 := by field_simp
    rw [hmul]
    linarith
  linarith

theorem separated_far_reciprocal_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1 : ℝ))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖)
    (hfar : ∀ i ∈ J, s / 2 ≤ ‖f i‖) :
    ∑ i ∈ J, 1 / ‖f i‖ ≤ 7 * circleKernelMass s / s := by
  classical
  let B := fun i => Metric.closedBall (f i) (s / 4)
  have hmeas (i : ι) : MeasurableSet (B i) := measurableSet_closedBall
  have hvol (i : ι) : haarAddCircle.real (B i) = s / 2 := by
    rw [haarAddCircle_one_eq_volume, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdisj : Set.PairwiseDisjoint (↑J : Set ι) B := by
    intro i hi j hj hij
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    have := hsep i hi j hj hij
    linarith
  have hi (i : ι) (hiJ : i ∈ J) :
      1 / ‖f i‖ ≤ (7 / s) * ∫ t in B i, circleKernel s t ∂haarAddCircle := by
    have hf := hfar i hiJ
    have hf0 : 0 < ‖f i‖ := by linarith
    have hlow : (s / 2) * (2 / (7 * ‖f i‖)) ≤ ∫ t in B i, circleKernel s t ∂haarAddCircle := by
      have hconst : ∫ _t in B i, (2 / (7 * ‖f i‖)) ∂haarAddCircle =
          (s / 2) * (2 / (7 * ‖f i‖)) := by
        rw [setIntegral_const, hvol, smul_eq_mul]
      rw [← hconst]
      apply setIntegral_mono_on (integrable_const _).integrableOn
        (addCircle_integrable_of_continuous (circleKernel_continuous hs)).integrableOn (hmeas i)
      intro t ht
      have ht' : ‖t - f i‖ ≤ s / 4 := by rw [← dist_eq_norm]; exact ht
      have h1 : ‖t‖ ≤ ‖f i‖ + s / 4 := by
        calc ‖t‖ = ‖f i + (t - f i)‖ := by congr 1; abel
          _ ≤ ‖f i‖ + ‖t - f i‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      unfold circleKernel
      have := norm_nonneg t
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc 1 / ‖f i‖ = (7 / s) * ((s / 2) * (2 / (7 * ‖f i‖))) := by field_simp
      _ ≤ _ := by gcongr
  calc ∑ i ∈ J, 1 / ‖f i‖
      ≤ ∑ i ∈ J, (7 / s) * ∫ t in B i, circleKernel s t ∂haarAddCircle := sum_le_sum hi
    _ = (7 / s) * ∑ i ∈ J, ∫ t in B i, circleKernel s t ∂haarAddCircle := by rw [mul_sum]
    _ = (7 / s) * ∫ t in ⋃ i ∈ J, B i, circleKernel s t ∂haarAddCircle := by
        rw [integral_biUnion_finset J (fun i _ => hmeas i) hdisj
          (fun i _ => (addCircle_integrable_of_continuous (circleKernel_continuous hs)).integrableOn)]
    _ ≤ (7 / s) * circleKernelMass s := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral
          (addCircle_integrable_of_continuous (circleKernel_continuous hs))
          (Filter.Eventually.of_forall fun t => (circleKernel_pos hs t).le)
    _ = _ := by ring

theorem separated_weighted_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1 : ℝ))
    (w : ι → ℝ) {s D : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖)
    (hD : 0 ≤ D) (hw : ∀ i ∈ J, w i ≤ D)
    (hw' : ∀ i ∈ J, s / 2 ≤ ‖f i‖ → w i ≤ 1 / ‖f i‖) :
    ∑ i ∈ J, w i ≤ D + 7 * circleKernelMass s / s := by
  classical
  rw [← sum_filter_add_sum_filter_not J (fun i => ‖f i‖ < s / 2)]
  apply add_le_add
  · have hc : (J.filter (fun i => ‖f i‖ < s / 2)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      by_contra hab
      simp only [mem_filter] at ha hb
      have h1 := hsep a ha.1 b hb.1 hab
      have h2 := norm_sub_le (f a) (f b)
      linarith [ha.2, hb.2]
    calc ∑ i ∈ J.filter (fun i => ‖f i‖ < s / 2), w i
        ≤ (J.filter (fun i => ‖f i‖ < s / 2)).card • D :=
          sum_le_card_nsmul _ _ _ (fun i hi => hw i (mem_filter.mp hi).1)
      _ ≤ 1 • D := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD
      _ = D := one_nsmul _
  · have hmem (i : ι) (hi : i ∈ J.filter (fun i => ¬ ‖f i‖ < s / 2)) :
        i ∈ J ∧ s / 2 ≤ ‖f i‖ := by
      simpa only [mem_filter, not_lt] using hi
    calc _ ≤ ∑ i ∈ J.filter (fun i => ¬ ‖f i‖ < s / 2), 1 / ‖f i‖ :=
          sum_le_sum (fun i hi => hw' i (hmem i hi).1 (hmem i hi).2)
      _ ≤ _ := separated_far_reciprocal_sum _ f hs hs1
          (fun i hi j hj => hsep i (hmem i hi).1 j (hmem j hj).1)
          (fun i hi => (hmem i hi).2)

theorem addCircle_rational_norm_ge (n : ℤ) (q : ℕ) (hq : 0 < q) (hnd : ¬ (q : ℤ) ∣ n) :
    1 / (q : ℝ) ≤ ‖(((n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [AddCircle.norm_eq]
  set k := round ((1 : ℝ)⁻¹ * ((n : ℝ) / (q : ℝ)))
  have he : (n : ℝ) / (q : ℝ) - (k : ℝ) * 1 = ((n - k * q : ℤ) : ℝ) / (q : ℝ) := by
    push_cast; field_simp
  rw [he, abs_div, abs_of_pos hq']
  apply div_le_div_of_nonneg_right _ hq'.le
  have hne : n - k * q ≠ 0 := by
    intro h0
    exact hnd ⟨k, by linarith⟩
  exact_mod_cast Int.one_le_abs hne

theorem addCircle_mul_dist_lower {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime a.natAbs q) (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (n : ℤ) (hn : n ≠ 0) (hnq : 2 * |n| ≤ q) :
    1 / (2 * (q : ℝ)) ≤ ‖(((n : ℝ) * x : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hnd : ¬ (q : ℤ) ∣ n * a := by
    intro hd
    have hc : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    have hd' := hc.dvd_of_dvd_mul_right hd
    have hp := abs_pos.mpr hn
    exact hn (Int.eq_zero_of_abs_lt_dvd hd' (by omega))
  have h1 := addCircle_rational_norm_ge (n * a) q hq hnd
  have he : (((n : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) =
      ((((n * a : ℤ) : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) +
        (((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring
  have h2 : ‖(((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / (2 * (q : ℝ)) := by
    have hle : ‖(((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        |(n : ℝ) * (x - (a : ℝ) / (q : ℝ))| := by
      rw [AddCircle.norm_eq]
      have := round_le ((1 : ℝ)⁻¹ * ((n : ℝ) * (x - (a : ℝ) / (q : ℝ)))) 0
      simpa using this
    refine hle.trans ?_
    rw [abs_mul]
    have hnr : |(n : ℝ)| ≤ (q : ℝ) / 2 := by
      have hZ : (2 * |n| : ℤ) ≤ q := hnq
      have hR : 2 * |(n : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hZ
      linarith
    calc |(n : ℝ)| * |x - (a : ℝ) / (q : ℝ)|
        ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  rw [he]
  have h3 := norm_sub_le_norm_add
    ((((n * a : ℤ) : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
    (((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))
  have hhalf : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by field_simp; norm_num
  linarith

theorem vinogradov_reciprocal_sum {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime a.natAbs q) (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖) ≤
      2 * (q : ℝ) + (2 / ((q : ℝ) * δ)) * ∑ s ∈ Icc 1 R, 1 / (s : ℝ) +
        (2 * (R : ℝ) + (q : ℝ)) * 14 * circleKernelMass (1 / (2 * (q : ℝ))) := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let h := (q + 1) / 2
  have hh : 0 < h := by dsimp [h]; omega
  have hhq : (q : ℝ) ≤ 2 * (h : ℝ) := by
    have : q ≤ 2 * h := by dsimp [h]; omega
    exact_mod_cast this
  have hσ0 : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
  have hσ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let D : ℕ → ℝ := fun s => if s = 0 then 2 * (q : ℝ) else 2 / ((q : ℝ) * δ) * (1 / (s : ℝ))
  have hD (s : ℕ) : 0 ≤ D s := by dsimp [D]; split_ifs <;> positivity
  have fib (s : ℕ) :
      ∑ m ∈ (Icc 1 R).filter (fun m => m / h = s),
          1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖) ≤
        D s + 7 * circleKernelMass (1 / (2 * (q : ℝ))) / (1 / (2 * (q : ℝ))) := by
    apply separated_weighted_sum _ (fun m : ℕ => m • (x : AddCircle (1 : ℝ))) _ hσ0 hσ1 _ (hD s)
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
      have hnn := norm_nonneg (m • (x : AddCircle (1 : ℝ)))
      dsimp only [D]
      split_ifs with hs
      · have hlt : m < h := by
          have := hm.2
          rw [hs, Nat.div_eq_zero_iff] at this
          omega
        have hl := addCircle_mul_dist_lower hq hcop hx (m : ℤ) (by omega)
          (by rw [abs_of_nonneg (by omega)]; dsimp [h] at hlt; omega)
        have he : ((((m : ℤ) : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) = m • (x : AddCircle (1 : ℝ)) := by
          rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; push_cast; rfl
        rw [he] at hl
        calc 1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖)
            ≤ 1 / (1 / (2 * (q : ℝ))) := by
              apply one_div_le_one_div_of_le hσ0
              have : 0 < (m : ℝ) * δ := by positivity
              linarith
          _ = _ := by field_simp
      · have hs' : 0 < s := Nat.pos_of_ne_zero hs
        have hsr : (0 : ℝ) < s := by exact_mod_cast hs'
        have hge : s * h ≤ m := by rw [← hm.2]; exact Nat.div_mul_le_self m h
        have hger : (s : ℝ) * (h : ℝ) ≤ m := by exact_mod_cast hge
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (q : ℝ) * (s : ℝ) ≤ 2 * (m : ℝ) := by nlinarith
        nlinarith
    · intro m hm hfar
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
      apply one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hfar)
      have : 0 < (m : ℝ) * δ := by positivity
      linarith
    · intro m hm n hn hmn
      simp only [mem_filter, mem_Icc] at hm hn
      have hm2 := hm.2
      have hn2 := hn.2
      have he : m • (x : AddCircle (1 : ℝ)) - n • (x : AddCircle (1 : ℝ)) =
          (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub,
          nsmul_eq_mul, nsmul_eq_mul]
        congr 1; push_cast; ring
      rw [he]
      apply addCircle_mul_dist_lower hq hcop hx
      · omega
      · have a1 := Nat.div_add_mod m h
        have a2 := Nat.div_add_mod n h
        have b1 := Nat.mod_lt m hh
        have b2 := Nat.mod_lt n hh
        rw [hm2] at a1
        rw [hn2] at a2
        have hz : (m : ℤ) - n = ((m % h : ℕ) : ℤ) - ((n % h : ℕ) : ℤ) := by
          have c1 : (m : ℤ) = (h * s : ℕ) + (m % h : ℕ) := by exact_mod_cast a1.symm
          have c2 : (n : ℤ) = (h * s : ℕ) + (n % h : ℕ) := by exact_mod_cast a2.symm
          rw [c1, c2]; ring
        rw [hz]
        have : |((m % h : ℕ) : ℤ) - ((n % h : ℕ) : ℤ)| ≤ h - 1 := by
          rw [abs_le]; constructor <;> omega
        have : 2 * (h : ℤ) ≤ q + 1 := by dsimp [h]; omega
        omega
  have hmaps : ∀ m ∈ Icc 1 R, m / h ∈ range (R / h + 1) := by
    intro m hm
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hm).2)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun s _ => fib s).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  apply add_le_add
  · rw [sum_range_succ']
    have hD0 : D 0 = 2 * (q : ℝ) := by simp [D]
    rw [hD0, add_comm]
    apply add_le_add le_rfl
    rw [mul_sum]
    have hRh : R / h ≤ R := Nat.div_le_self _ _
    calc ∑ s ∈ range (R / h), D (s + 1)
        ≤ ∑ s ∈ range R, D (s + 1) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hRh) (fun s _ _ => hD _)
      _ = ∑ s ∈ Icc 1 R, 2 / ((q : ℝ) * δ) * (1 / (s : ℝ)) := by
          rw [range_eq_Ico, sum_Ico_add' (fun s => D s) 0 R 1]
          have : Ico (0 + 1) (R + 1) = Icc 1 R := by ext; simp
          rw [this]
          apply sum_congr rfl
          intro s hs
          have : s ≠ 0 := by have := (mem_Icc.mp hs).1; omega
          simp [D, this]
  · have hLn := circleKernelMass_nonneg hσ0
    have he : 7 * circleKernelMass (1 / (2 * (q : ℝ))) / (1 / (2 * (q : ℝ))) =
        14 * (q : ℝ) * circleKernelMass (1 / (2 * (q : ℝ))) := by
      generalize circleKernelMass (1 / (2 * (q : ℝ))) = z
      field_simp; ring
    rw [he]
    have hc : ((R / h + 1 : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) + (q : ℝ) := by
      have h1 : ((R / h : ℕ) : ℝ) * (h : ℝ) ≤ R := by exact_mod_cast Nat.div_mul_le_self R h
      have h2 : (0 : ℝ) ≤ ((R / h : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith
    calc _ = (((R / h + 1 : ℕ) : ℝ) * (q : ℝ)) * (14 * circleKernelMass (1 / (2 * (q : ℝ)))) := by ring
      _ ≤ (2 * (R : ℝ) + (q : ℝ)) * (14 * circleKernelMass (1 / (2 * (q : ℝ)))) := by gcongr
      _ = _ := by ring

end KcSqrtLogWeyl

end

section

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace KcSqrtLogWeyl

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end KcSqrtLogWeyl

end

section

open Finset Real MeasureTheory
open scoped ComplexConjugate BigOperators ENNReal

namespace KcSqrtLogWeyl

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

end KcSqrtLogWeyl

end

section

open MeasureTheory AddCircle Finset ArithmeticFunction
open scoped BigOperators Classical

namespace KcSqrtLogWeyl

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def apGeomSum (q a M : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ j ∈ range M, (fourier ((q * j + a : ℕ) : ℤ) t : ℂ)

theorem fourier_nat_eq_fourier_one_nsmul (q : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier (q : ℤ) t : ℂ) = (fourier 1 (q • t) : ℂ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem fourier_ap_term (q a j : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier ((q * j + a : ℕ) : ℤ) t : ℂ) =
      (fourier (a : ℤ) t : ℂ) * (fourier 1 (q • t) : ℂ) ^ j := by
  have hpow : (fourier ((q * j : ℕ) : ℤ) t : ℂ) = (fourier (q : ℤ) t : ℂ) ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_add, fourier_add, ih, pow_succ]
  have hadd : (fourier ((q * j + a : ℕ) : ℤ) t : ℂ) =
      (fourier ((q * j : ℕ) : ℤ) t : ℂ) * (fourier (a : ℤ) t : ℂ) := by
    rw [Nat.cast_add, fourier_add]
  rw [hadd, hpow, fourier_nat_eq_fourier_one_nsmul, mul_comm]

theorem apGeomSum_norm_eq (q a M : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖apGeomSum q a M t‖ = ‖∑ j ∈ range M, (fourier 1 (q • t) : ℂ) ^ j‖ := by
  unfold apGeomSum
  simp_rw [fourier_ap_term q a _ t]
  rw [← Finset.mul_sum, norm_mul]
  have ha : ‖(fourier (a : ℤ) t : ℂ)‖ = 1 := by simp
  rw [ha, one_mul]

theorem apGeomSum_norm_le_kernel {q a M : ℕ} (hM : 1 ≤ M) (t : AddCircle (1 : ℝ)) :
    ‖apGeomSum q a M t‖ ≤ 2 * circleKernel (1 / (M : ℝ)) (q • t) := by
  rw [apGeomSum_norm_eq]
  set z : ℂ := (fourier 1 (q • t) : ℂ)
  set S : ℂ := ∑ j ∈ range M, z ^ j
  have hz : ‖z‖ = 1 := by simp [z]
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : ‖S‖ ≤ (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range M, ‖z ^ j‖ = 1 := fun j _ => by rw [norm_pow, hz, one_pow]
    rw [sum_congr rfl hterm]
    simp
  have hmul : S * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have hzM : ‖z ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  have hgap : 4 * ‖q • t‖ ≤ ‖z - 1‖ := fourier_one_sub_norm_ge (q • t)
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hzM
  have h2 : ‖q • t‖ * ‖S‖ ≤ 1 := by
    have h4 : 4 * ‖q • t‖ * ‖S‖ ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hgap (norm_nonneg S)
      linarith
    have hnn : 0 ≤ ‖q • t‖ * ‖S‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have h1' : ‖S‖ * (1 / (M : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hMR]
    linarith
  unfold circleKernel
  have ht := norm_nonneg (q • t)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith

end KcSqrtLogWeyl

end

section

open Finset Real MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators Classical

namespace KcSqrtLogWeyl

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def fwdDiff (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

theorem fwdDiff_eval (h : ℤ) (P : Polynomial ℤ) (x : ℤ) :
    (fwdDiff h P).eval x = P.eval (x + h) - P.eval x := by
  unfold fwdDiff
  simp [Polynomial.eval_comp]

private theorem poly_finset_sum_comp {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

private theorem coeff_X_add_C_pow_weyl (e : ℤ) (i k : ℕ) :
    ((Polynomial.X + Polynomial.C e) ^ i).coeff k =
      if k ≤ i then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ range (i + 1),
      (Polynomial.X ^ j * Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ)).coeff k =
        if j = k then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
    intro j _
    have hC : Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ) =
        Polynomial.C (e ^ (i - j) * (i.choose j : ℤ)) := by
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C, ← Polynomial.C_mul]
    rw [mul_assoc, hC, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp [hjk, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hki : k ≤ i
  · have hmem : k ∈ range (i + 1) := mem_range.mpr (by omega)
    simp [hki, hmem]
  · have hnot : k ∉ range (i + 1) := by
      simp only [mem_range]
      omega
    simp [hki, hnot]

private theorem coeff_comp_X_add_C_eq (P : Polynomial ℤ) (h : ℤ) (m : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C h)).coeff m =
      ∑ i ∈ range (P.natDegree + 1),
        P.coeff i * (if m ≤ i then h ^ (i - m) * (i.choose m : ℤ) else 0) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [poly_finset_sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow_weyl]

theorem fwdDiff_natDegree_and_leadingCoeff {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    {h : ℤ} (hh : h ≠ 0) :
    (fwdDiff h P).natDegree = P.natDegree - 1 ∧
      (fwdDiff h P).leadingCoeff = (P.natDegree : ℤ) * h * P.leadingCoeff := by
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  set d := P.natDegree
  have hlc : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hcoeff_hi : ∀ m : ℕ, d ≤ m → (fwdDiff h P).coeff m = 0 := by
    intro m hm
    unfold fwdDiff
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_eq]
    by_cases hmd : m = d
    · subst hmd
      have hterm : ∀ i ∈ range (d + 1),
          P.coeff i * (if d ≤ i then h ^ (i - d) * (i.choose d : ℤ) else 0) =
            if i = d then P.coeff d else 0 := by
        intro i hi
        have hilt : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        by_cases hid : i = d
        · subst hid
          simp
        · have hnot : ¬ d ≤ i := by omega
          simp [hid, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    · have hmgt : d < m := by omega
      have hsum0 : ∑ i ∈ range (d + 1),
          P.coeff i * (if m ≤ i then h ^ (i - m) * (i.choose m : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hnot : ¬ m ≤ i := by omega
        simp [hnot]
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt hmgt, sub_self]
  have hcoeff_top : (fwdDiff h P).coeff (d - 1) = (d : ℤ) * h * P.leadingCoeff := by
    unfold fwdDiff
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_eq]
    have hsplit : range (d + 1) = insert d (insert (d - 1) (range (d - 1))) := by
      ext i
      simp only [mem_range, mem_insert]
      omega
    have hnot1 : d ∉ insert (d - 1) (range (d - 1)) := by
      simp only [mem_insert, mem_range]
      omega
    have hnot2 : d - 1 ∉ range (d - 1) := by
      simp only [mem_range]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hrest : ∑ i ∈ range (d - 1),
        P.coeff i * (if d - 1 ≤ i then h ^ (i - (d - 1)) * (i.choose (d - 1) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < d - 1 := mem_range.mp hi
      have hnot : ¬ d - 1 ≤ i := by omega
      simp [hnot]
    rw [hrest, add_zero]
    have hd1 : d - 1 ≤ d := Nat.sub_le d 1
    have hdsub : d - (d - 1) = 1 := by omega
    have hchoose : d.choose (d - 1) = d := by
      rw [← Nat.choose_symm hd1, hdsub, Nat.choose_one_right]
    simp only [hd1, le_refl, ↓reduceIte, hdsub, pow_one, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one, hchoose]
    change P.leadingCoeff * (h * (d : ℤ)) + P.coeff (d - 1) - P.coeff (d - 1) =
      (d : ℤ) * h * P.leadingCoeff
    ring
  have htop_ne : (fwdDiff h P).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact mul_ne_zero (mul_ne_zero hdZ hh) hlc
  have hdeg_le : (fwdDiff h P).natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hcoeff_hi m (by omega)
  have hdeg_ge : d - 1 ≤ (fwdDiff h P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero htop_ne
  have hdeg_eq : (fwdDiff h P).natDegree = d - 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

noncomputable def iterFwdDiff : {j : ℕ} → (Fin j → ℤ) → Polynomial ℤ → Polynomial ℤ
  | 0, _, P => P
  | _ + 1, hs, P => fwdDiff (hs 0) (iterFwdDiff (Fin.tail hs) P)

theorem iterFwdDiff_zero (hs : Fin 0 → ℤ) (P : Polynomial ℤ) :
    iterFwdDiff hs P = P := rfl

theorem iterFwdDiff_succ {j : ℕ} (hs : Fin (j + 1) → ℤ) (P : Polynomial ℤ) :
    iterFwdDiff hs P = fwdDiff (hs 0) (iterFwdDiff (Fin.tail hs) P) := rfl

theorem iterFwdDiff_natDegree_and_leadingCoeff {j : ℕ} (hs : Fin j → ℤ) (P : Polynomial ℤ)
    (hj : j ≤ P.natDegree) (hnez : ∀ i : Fin j, hs i ≠ 0) :
    (iterFwdDiff hs P).natDegree = P.natDegree - j ∧
      (iterFwdDiff hs P).leadingCoeff =
        ((P.natDegree.descFactorial j : ℕ) : ℤ) * (∏ i : Fin j, hs i) * P.leadingCoeff := by
  induction j with
  | zero =>
    simp [iterFwdDiff]
  | succ j ih =>
    have htail := ih (Fin.tail hs) (by omega) (fun i => hnez i.succ)
    have hdeg1 : 1 ≤ (iterFwdDiff (Fin.tail hs) P).natDegree := by
      rw [htail.1]
      omega
    have hstep := fwdDiff_natDegree_and_leadingCoeff hdeg1 (hnez 0)
    rw [iterFwdDiff_succ]
    refine ⟨?_, ?_⟩
    · rw [hstep.1, htail.1]
      omega
    · rw [hstep.2, htail.1, htail.2, Fin.prod_univ_succ, Nat.descFactorial_succ]
      simp only [Fin.tail]
      push_cast
      ring

private theorem descFactorial_pred_eq_factorial {k : ℕ} (hk : 1 ≤ k) :
    k.descFactorial (k - 1) = k.factorial := by
  have h := Nat.descFactorial_succ k (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - (k - 1) = 1 := by omega
  rw [h1, h2, one_mul, Nat.descFactorial_self] at h
  exact h.symm

theorem iterFwdDiff_linear_eval {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    (hs : Fin (P.natDegree - 1) → ℤ) (hnez : ∀ i, hs i ≠ 0) (x : ℤ) :
    (iterFwdDiff hs P).eval x =
      ((P.natDegree.factorial : ℤ) * (∏ i, hs i) * P.leadingCoeff) * x +
        (iterFwdDiff hs P).coeff 0 := by
  set Q := iterFwdDiff hs P
  have hQ := iterFwdDiff_natDegree_and_leadingCoeff hs P (Nat.sub_le _ _) hnez
  have hQdeg : Q.natDegree = 1 := by
    change (iterFwdDiff hs P).natDegree = 1
    rw [hQ.1]
    omega
  have hQlc : Q.leadingCoeff = (P.natDegree.factorial : ℤ) * (∏ i, hs i) * P.leadingCoeff := by
    change (iterFwdDiff hs P).leadingCoeff = _
    rw [hQ.2, descFactorial_pred_eq_factorial hdeg]
  have hQeq : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q, hQdeg]
    simp [Finset.sum_range_succ]
  have hQ1 : Q.coeff 1 = Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQdeg]
  have hev := congrArg (Polynomial.eval x) hQeq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
  rw [hev, hQ1, hQlc]
  ring

def weylLo (a : ℤ) : {j : ℕ} → (Fin j → ℤ) → ℤ
  | 0, _ => a
  | _ + 1, hs => max (weylLo a (Fin.tail hs)) (weylLo a (Fin.tail hs) - hs 0)

def weylHi (b : ℤ) : {j : ℕ} → (Fin j → ℤ) → ℤ
  | 0, _ => b
  | _ + 1, hs => min (weylHi b (Fin.tail hs)) (weylHi b (Fin.tail hs) - hs 0)

def weylInterval (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) : Finset ℤ :=
  Icc (weylLo a hs) (weylHi b hs)

def shiftBox (L j : ℕ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset (fun _ : Fin j => Ioo (-(L : ℤ)) (L : ℤ))

noncomputable def weylSum (P : Polynomial ℤ) (lo hi : ℤ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc lo hi, phase (((P.eval n : ℤ) : ℝ) * α)

theorem weylLo_ge (a : ℤ) {j : ℕ} (hs : Fin j → ℤ) : a ≤ weylLo a hs := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    unfold weylLo
    exact (ih (Fin.tail hs)).trans (le_max_left _ _)

theorem weylHi_le (b : ℤ) {j : ℕ} (hs : Fin j → ℤ) : weylHi b hs ≤ b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    unfold weylHi
    exact (min_le_left _ _).trans (ih (Fin.tail hs))

theorem weylInterval_subset_base (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) :
    weylInterval a b hs ⊆ Icc a b :=
  Icc_subset_Icc (weylLo_ge a hs) (weylHi_le b hs)

theorem weylInterval_card_le (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) :
    (weylInterval a b hs).card ≤ (Icc a b).card :=
  card_le_card (weylInterval_subset_base a b hs)

theorem shiftBox_card_le {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    (shiftBox L j).card ≤ (2 * L) ^ j := by
  unfold shiftBox
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left ?_ j
  rw [Int.card_Ioo]
  omega

theorem weyl_sq_eq_sum_diff {lo hi : ℤ} {L : ℕ} (hcard : (Icc lo hi).card ≤ L)
    (f : ℤ → ℤ) (α : ℝ) :
    ((‖∑ n ∈ Icc lo hi, phase ((f n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Ioo (-(L : ℤ)) (L : ℤ),
        ∑ n ∈ Icc (max lo (lo - h)) (min hi (hi - h)),
          phase (((f (n + h) - f n : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ mn ∈ Icc lo hi ×ˢ Icc lo hi, mn.1 - mn.2 ∈ Ioo (-(L : ℤ)) (L : ℤ) := by
    intro ⟨m, n⟩ hmn
    simp only [mem_product, mem_Icc, mem_Ioo] at hmn ⊢
    have hhi : lo ≤ hi := hmn.1.1.trans hmn.1.2
    have hspan : hi - lo < (L : ℤ) := by
      have hc := hcard
      rw [Int.card_Icc] at hc
      omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_bij (fun mn _ => mn.2) ?_ ?_ ?_ ?_
  · intro ⟨m, n⟩ hmn
    simp only [mem_filter, mem_product, mem_Icc] at hmn ⊢
    omega
  · intro ⟨m₁, n₁⟩ h₁ ⟨m₂, n₂⟩ h₂ hEq
    dsimp only at hEq
    simp only [mem_filter] at h₁ h₂
    exact Prod.ext (by omega) hEq
  · intro n hn
    simp only [mem_Icc, max_le_iff, le_min_iff] at hn
    refine ⟨(n + h, n), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨hn.1.1, hn.2.1⟩⟩, by ring⟩
  · intro ⟨m, n⟩ hmn
    simp only [mem_filter] at hmn
    have hm : m = n + h := by omega
    rw [hm, ← phase_neg, ← phase_add]
    congr 1
    push_cast
    ring

theorem weyl_differencing_signed {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    (P : Polynomial ℤ) (α : ℝ) :
    ∀ j : ℕ, 1 ≤ j →
      ‖weylSum P a b α‖ ^ (2 ^ j) ≤
        ((2 * L : ℕ) : ℝ) ^ (2 ^ j - j - 1) *
          (∑ hs ∈ shiftBox L j, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α).re := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · 
      have hsq := weyl_sq_eq_sum_diff hcard (fun n => P.eval n) α
      have hbij :
          (∑ hs ∈ shiftBox L 1, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α) =
            ∑ h ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ∑ n ∈ Icc (max a (a - h)) (min b (b - h)),
                phase (((P.eval (n + h) - P.eval n : ℤ) : ℝ) * α) := by
        refine Finset.sum_bij (fun hs _ => hs 0) ?_ ?_ ?_ ?_
        · intro hs hhs
          exact Fintype.mem_piFinset.mp hhs 0
        · intro h₁ _ h₂ _ hEq
          ext i
          fin_cases i
          exact hEq
        · intro h hh
          refine ⟨fun _ => h, Fintype.mem_piFinset.mpr fun _ => hh, rfl⟩
        · intro hs _
          unfold weylSum weylLo weylHi
          simp only [iterFwdDiff_succ, iterFwdDiff_zero, fwdDiff_eval]
          rfl
      rw [hbij, ← hsq]
      unfold weylSum
      rw [Complex.ofReal_re]
      simp
    · 
      have hIH := ih hmpos
      have hL2pos : (0 : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by positivity
      have hre_le :
          (∑ hs ∈ shiftBox L m, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α).re ≤
            ∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ := by
        rw [Complex.re_sum]
        exact Finset.sum_le_sum fun hs _ => Complex.re_le_norm _
      have hstep1 :
          ‖weylSum P a b α‖ ^ (2 ^ m) ≤
            ((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1) *
              ∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ :=
        hIH.trans (mul_le_mul_of_nonneg_left hre_le (pow_nonneg hL2pos _))
      have hsq1 :
          ‖weylSum P a b α‖ ^ (2 ^ (m + 1)) ≤
            (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ^ 2 := by
        have hpow : ‖weylSum P a b α‖ ^ (2 ^ (m + 1)) = (‖weylSum P a b α‖ ^ (2 ^ m)) ^ 2 := by
          rw [← pow_mul, pow_succ]
        rw [hpow, ← mul_pow]
        exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hstep1 2
      have hcs :
          (∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ^ 2 ≤
            ((shiftBox L m).card : ℝ) *
              ∑ hs ∈ shiftBox L m,
                ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := shiftBox L m)
          (f := fun hs => ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖))
      have hcard_box : ((shiftBox L m).card : ℝ) ≤ ((2 * L : ℕ) : ℝ) ^ m := by
        exact_mod_cast shiftBox_card_le hL m
      have hsum_sq_eq :
          (∑ hs ∈ shiftBox L m,
              ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) =
            (∑ hs' ∈ shiftBox L (m + 1),
              weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α).re := by
        have hC :
            ((∑ hs ∈ shiftBox L m,
                ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 : ℝ) : ℂ) =
              ∑ hs' ∈ shiftBox L (m + 1),
                weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α := by
          rw [Complex.ofReal_sum]
          have hinner : ∀ hs ∈ shiftBox L m,
              ((‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 : ℝ) : ℂ) =
                ∑ h₀ ∈ Ioo (-(L : ℤ)) (L : ℤ),
                  weylSum (fwdDiff h₀ (iterFwdDiff hs P))
                    (max (weylLo a hs) (weylLo a hs - h₀))
                    (min (weylHi b hs) (weylHi b hs - h₀)) α := by
            intro hs _
            have hc' : (Icc (weylLo a hs) (weylHi b hs)).card ≤ L :=
              (weylInterval_card_le a b hs).trans hcard
            have hsq := weyl_sq_eq_sum_diff hc' (fun n => (iterFwdDiff hs P).eval n) α
            rw [weylSum]
            rw [hsq]
            refine Finset.sum_congr rfl fun h₀ _ => ?_
            unfold weylSum
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [fwdDiff_eval]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
          · intro ⟨hs, h₀⟩ hp
            simp only [mem_product] at hp
            rw [shiftBox, Fintype.mem_piFinset]
            intro i
            refine Fin.cases ?_ ?_ i
            · simpa using hp.2
            · intro k
              simpa using Fintype.mem_piFinset.mp hp.1 k
          · intro ⟨hs₁, h₁⟩ _ ⟨hs₂, h₂⟩ _ hEq
            have hhead : h₁ = h₂ := by
              have := congrFun hEq 0
              simpa using this
            have htail : hs₁ = hs₂ := by
              ext k
              have := congrFun hEq k.succ
              simpa using this
            exact Prod.ext htail hhead
          · intro hs' hhs'
            refine ⟨(Fin.tail hs', hs' 0), ?_, Fin.cons_self_tail hs'⟩
            rw [mem_product]
            exact ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs' k.succ,
              Fintype.mem_piFinset.mp hhs' 0⟩
          · intro ⟨hs, h₀⟩ _
            simp only [weylLo, weylHi, iterFwdDiff_succ, Fin.cons_zero, Fin.tail_cons]
        have hre := congrArg Complex.re hC
        rw [Complex.ofReal_re] at hre
        exact hre
      have hexp : 2 * (2 ^ m - m - 1) + m = 2 ^ (m + 1) - (m + 1) - 1 := by
        have h2m : m + 1 ≤ 2 ^ m := by
          clear * - hmpos
          induction m with
          | zero => omega
          | succ t iht =>
            rcases Nat.eq_zero_or_pos t with rfl | ht
            · decide
            · have := iht ht
              rw [pow_succ]
              omega
        rw [pow_succ]
        omega
      have hpowEq :
          (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 * ((2 * L : ℕ) : ℝ) ^ m =
            ((2 * L : ℕ) : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) := by
        rw [← pow_mul, mul_comm (2 ^ m - m - 1) 2, ← pow_add, hexp]
      have hsum_nn :
          0 ≤ ∑ hs ∈ shiftBox L m,
            ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖weylSum P a b α‖ ^ (2 ^ (m + 1))
          ≤ (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (((shiftBox L m).card : ℝ) *
                ∑ hs ∈ shiftBox L m,
                  ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) :=
            hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
        _ ≤ (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (((2 * L : ℕ) : ℝ) ^ m *
                ∑ hs ∈ shiftBox L m,
                  ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_box hsum_nn) (sq_nonneg _)
        _ = ((2 * L : ℕ) : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) *
              (∑ hs' ∈ shiftBox L (m + 1),
                weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α).re := by
            rw [← mul_assoc, hpowEq, hsum_sq_eq]

theorem weyl_differencing_norm {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    (P : Polynomial ℤ) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ‖weylSum P a b α‖ ^ (2 ^ j) ≤
      ((2 * L : ℕ) : ℝ) ^ (2 ^ j - j - 1) *
        ∑ hs ∈ shiftBox L j, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ := by
  have h := weyl_differencing_signed hL hcard P α j hj
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Complex.re_sum]
  exact Finset.sum_le_sum fun hs _ => Complex.re_le_norm _

private theorem phase_int_eq_fourier (k : ℤ) (α : ℝ) :
    phase ((k : ℝ) * α) = (fourier k (α : AddCircle (1 : ℝ)) : ℂ) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

theorem linear_expSum_Icc_norm_le {lo hi : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc lo hi).card ≤ L)
    (s c₀ : ℤ) (α : ℝ) :
    ‖∑ n ∈ Icc lo hi, phase (((s * n + c₀ : ℤ) : ℝ) * α)‖ ≤
      2 / (1 / (L : ℝ) + ‖s.natAbs • (α : AddCircle (1 : ℝ))‖) := by
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdenL : 0 < 1 / (L : ℝ) + ‖s.natAbs • (α : AddCircle (1 : ℝ))‖ := by
    have := norm_nonneg (s.natAbs • (α : AddCircle (1 : ℝ)))
    positivity
  set M := (Icc lo hi).card
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hemp : Icc lo hi = ∅ := Finset.card_eq_zero.mp hM0
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · have hlo_hi : lo ≤ hi := by
      by_contra hlt
      have hemp : Icc lo hi = ∅ := Finset.Icc_eq_empty hlt
      dsimp only [M] at hMpos
      rw [hemp, card_empty] at hMpos
      omega
    have hMeq : (M : ℤ) = hi + 1 - lo := by
      dsimp only [M]
      rw [Int.card_Icc]
      omega
    have hreindex :
        (∑ n ∈ Icc lo hi, phase (((s * n + c₀ : ℤ) : ℝ) * α)) =
          phase (((s * lo + c₀ : ℤ) : ℝ) * α) *
            ∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => (n - lo).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_Icc, mem_range] at hn ⊢
        omega
      · intro n₁ h₁ n₂ h₂ hEq
        simp only [mem_Icc] at h₁ h₂
        omega
      · intro j hj
        simp only [mem_range] at hj
        refine ⟨lo + (j : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [mem_Icc] at hn
        rw [← phase_add]
        congr 1
        have hnat : (((n - lo).toNat : ℕ) : ℤ) = n - lo := by omega
        have hZ : (s * n + c₀ : ℤ) = (s * lo + c₀) + s * ((n - lo).toNat : ℤ) := by
          rw [hnat]; ring
        rw [hZ]
        push_cast
        ring
    have hnorm_ap :
        ‖∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α)‖ =
          ‖apGeomSum s.natAbs 0 M (α : AddCircle (1 : ℝ))‖ := by
      have hgeom :
          apGeomSum s.natAbs 0 M (α : AddCircle (1 : ℝ)) =
            ∑ j ∈ range M, phase ((((s.natAbs : ℤ) * (j : ℤ) : ℤ) : ℝ) * α) := by
        unfold apGeomSum
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_zero, ← phase_int_eq_fourier]
        congr 1
      rw [hgeom]
      rcases Int.natAbs_eq s with hspos | hsneg
      · conv_lhs => rw [hspos]
      · have hconj :
            (∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α)) =
              conj (∑ j ∈ range M, phase ((((s.natAbs : ℤ) * (j : ℤ) : ℤ) : ℝ) * α)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← phase_neg]
          congr 1
          conv_lhs => rw [hsneg]
          push_cast
          ring
        rw [hconj, Complex.norm_conj]
    rw [hreindex, norm_mul, norm_phase, one_mul, hnorm_ap]
    have hkern := apGeomSum_norm_le_kernel (q := s.natAbs) (a := 0) (M := M) hMpos
      (α : AddCircle (1 : ℝ))
    refine hkern.trans ?_
    unfold circleKernel
    rw [mul_one_div]
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
    have hinv : 1 / (L : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMR hML
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdenL (by linarith)

theorem shiftBox_prod_zero_card_le {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ((shiftBox L j).filter (fun hs => ∏ i : Fin j, hs i = 0)).card ≤
      j * (2 * L) ^ (j - 1) := by
  induction j with
  | zero =>
    simp
  | succ m ih =>
    have hsub :
        (shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin (m + 1), hs i = 0) ⊆
          ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)) ∪
          ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)) := by
      intro hs hhs
      simp only [mem_filter, mem_union, Fin.prod_univ_succ, mul_eq_zero] at hhs ⊢
      rcases hhs.2 with h0 | ht
      · exact Or.inl ⟨hhs.1, h0⟩
      · exact Or.inr ⟨hhs.1, ht⟩
    have h1 : ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card ≤ (2 * L) ^ m := by
      have hinj :
          ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card ≤ (shiftBox L m).card := by
        apply Finset.card_le_card_of_injOn (fun hs => Fin.tail hs)
        · intro hs hhs
          simp only [Finset.mem_coe, mem_filter] at hhs
          exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1 k.succ
        · intro a ha b hb hEq
          simp only [Finset.mem_coe, mem_filter] at ha hb
          ext i
          refine Fin.cases ?_ ?_ i
          · exact ha.2.trans hb.2.symm
          · intro k
            exact congrFun hEq k
      exact hinj.trans (shiftBox_card_le hL m)
    have h2 :
        ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card ≤
          m * (2 * L) ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hemp :
            (shiftBox L 1).filter (fun hs => ∏ i : Fin 0, Fin.tail hs i = 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro hs hhs
          simp only [mem_filter] at hhs
          exact one_ne_zero hhs.2
        rw [hemp, card_empty]
        exact Nat.zero_le _
      · have hinj :
            ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card ≤
              (Ioo (-(L : ℤ)) (L : ℤ) ×ˢ
                (shiftBox L m).filter (fun ht => ∏ i : Fin m, ht i = 0)).card := by
          apply Finset.card_le_card_of_injOn (fun hs => (hs 0, Fin.tail hs))
          · intro hs hhs
            simp only [Finset.mem_coe, mem_filter, mem_product] at hhs ⊢
            exact ⟨Fintype.mem_piFinset.mp hhs.1 0,
              Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1 k.succ, hhs.2⟩
          · intro a _ b _ hEq
            have h0 := congrArg Prod.fst hEq
            have ht := congrArg Prod.snd hEq
            ext i
            refine Fin.cases h0 (fun k => congrFun ht k) i
        have hIoo : (Ioo (-(L : ℤ)) (L : ℤ)).card ≤ 2 * L := by
          rw [Int.card_Ioo]
          omega
        calc ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card
            ≤ (Ioo (-(L : ℤ)) (L : ℤ)).card *
                ((shiftBox L m).filter (fun ht => ∏ i : Fin m, ht i = 0)).card :=
              hinj.trans_eq (card_product _ _)
          _ ≤ (2 * L) * (m * (2 * L) ^ (m - 1)) := Nat.mul_le_mul hIoo ih
          _ = m * (2 * L) ^ m := by
              have hp : (2 * L) * (2 * L) ^ (m - 1) = (2 * L) ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel hmpos]
              calc (2 * L) * (m * (2 * L) ^ (m - 1))
                  = m * ((2 * L) * (2 * L) ^ (m - 1)) := by ring
                _ = m * (2 * L) ^ m := by rw [hp]
    calc ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin (m + 1), hs i = 0)).card
        ≤ ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card +
            ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (2 * L) ^ m + m * (2 * L) ^ m := Nat.add_le_add h1 h2
      _ = (m + 1) * (2 * L) ^ m := by ring

theorem shiftBox_prod_natAbs_eq_card_le (L : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m →
      ((shiftBox L j).filter (fun hs => (∏ i : Fin j, hs i).natAbs = m)).card ≤
        2 ^ j * m.divisors.card ^ (j - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ r ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · 
      have hle :
          ((shiftBox L 1).filter (fun hs => (∏ i : Fin 1, hs i).natAbs = m)).card ≤
            ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card := by
        apply Finset.card_le_card_of_injOn (fun hs => hs 0)
        · intro hs hhs
          simp only [Finset.mem_coe, mem_filter, Fin.prod_univ_one] at hhs
          rw [Finset.mem_coe, mem_insert, mem_singleton]
          dsimp only
          rcases Int.natAbs_eq (hs 0) with hpos | hneg
          · left; omega
          · right; omega
        · intro a _ b _ hEq
          ext i; fin_cases i; exact hEq
      exact hle.trans (by
        have h2 : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 := card_insert_le _ _
        simpa using h2)
    · 
      set S := (shiftBox L (r + 1)).filter (fun hs => (∏ i : Fin (r + 1), hs i).natAbs = m)
      set Dset : Finset ℤ := m.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})
      have hDcard : Dset.card ≤ 2 * m.divisors.card := by
        calc Dset.card
            ≤ ∑ d ∈ m.divisors, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card := card_biUnion_le
          _ ≤ ∑ _d ∈ m.divisors, 2 := Finset.sum_le_sum fun d _ => card_insert_le _ _
          _ = 2 * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hmaps : ∀ hs ∈ S, hs 0 ∈ Dset := by
        intro hs hhs
        simp only [S, mem_filter, Fin.prod_univ_succ, Int.natAbs_mul] at hhs
        rw [Finset.mem_biUnion]
        refine ⟨(hs 0).natAbs, Nat.mem_divisors.mpr ⟨⟨_, hhs.2.symm⟩, by omega⟩, ?_⟩
        rw [mem_insert, mem_singleton]
        rcases Int.natAbs_eq (hs 0) with hpos | hneg
        · left; exact hpos
        · right; exact hneg
      rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := Dset)
        (f := fun hs : Fin (r + 1) → ℤ => hs 0) hmaps]
      calc ∑ h₀ ∈ Dset, (S.filter (fun hs => hs 0 = h₀)).card
          ≤ ∑ _h₀ ∈ Dset, 2 ^ r * m.divisors.card ^ (r - 1) := by
            refine Finset.sum_le_sum fun h₀ hh₀ => ?_
            obtain ⟨d, hd, hhd⟩ := Finset.mem_biUnion.mp hh₀
            have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
            have hh0_abs : h₀.natAbs = d := by
              rw [mem_insert, mem_singleton] at hhd
              rcases hhd with rfl | rfl <;> simp
            set m' := m / d
            have hdm' : d * m' = m := Nat.mul_div_cancel' hd_dvd
            have hm'pos : 1 ≤ m' := Nat.pos_of_mul_pos_left (a := d) (by rw [hdm']; omega)
            have hinj :
                (S.filter (fun hs => hs 0 = h₀)).card ≤
                  ((shiftBox L r).filter (fun ht => (∏ i : Fin r, ht i).natAbs = m')).card := by
              apply Finset.card_le_card_of_injOn (fun hs => Fin.tail hs)
              · intro hs hhs
                simp only [Finset.mem_coe, S, mem_filter, Fin.prod_univ_succ,
                  Int.natAbs_mul] at hhs ⊢
                refine ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1.1 k.succ, ?_⟩
                rw [hhs.2, hh0_abs] at hhs
                exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hhs.1.2.trans hdm'.symm)
              · intro a ha b hb hEq
                simp only [Finset.mem_coe, mem_filter] at ha hb
                ext i
                refine Fin.cases (ha.2.trans hb.2.symm) (fun k => congrFun hEq k) i
            have hdiv_le : m'.divisors.card ≤ m.divisors.card :=
              card_le_card (Nat.divisors_subset_of_dvd (by omega) ⟨d, by rw [mul_comm, hdm']⟩)
            exact hinj.trans ((ih hrpos m' hm'pos).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdiv_le _)))
        _ = Dset.card * (2 ^ r * m.divisors.card ^ (r - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * m.divisors.card) * (2 ^ r * m.divisors.card ^ (r - 1)) :=
            Nat.mul_le_mul_right _ hDcard
        _ = 2 ^ (r + 1) * m.divisors.card ^ r := by
            have hp : m.divisors.card * m.divisors.card ^ (r - 1) = m.divisors.card ^ r := by
              rw [← pow_succ', Nat.sub_add_cancel hrpos]
            calc (2 * m.divisors.card) * (2 ^ r * m.divisors.card ^ (r - 1))
                = (2 * 2 ^ r) * (m.divisors.card * m.divisors.card ^ (r - 1)) := by ring
              _ = 2 ^ (r + 1) * m.divisors.card ^ r := by rw [← pow_succ', hp]

theorem harmonic_sum_le_one_add_log {R : ℕ} (hR : 1 ≤ R) :
    (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) ≤ 1 + Real.log (R : ℝ) := by
  induction R with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hm1R.ne']
          ring
        linarith
      linarith [ih hmpos]

set_option maxHeartbeats 4000000 in
theorem weyl_minor_arc_pow_bound (P : Polynomial ℤ) (hk : 2 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (T : ℕ) (hT : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (P.natDegree - 1) → m.divisors.card ≤ T) :
    let k := P.natDegree
    let CP := P.leadingCoeff.natAbs * k.factorial
    let R := CP * L ^ (k - 1)
    ‖weylSum P a b α‖ ^ (2 ^ (k - 1)) ≤
      ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) *
        (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ)))) := by
  intro k CP R
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hk; omega
  have hlc_pos : 1 ≤ P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  have hCP_pos : 1 ≤ CP := Nat.mul_pos hlc_pos (Nat.factorial_pos k)
  have hR_pos : 1 ≤ R := Nat.mul_pos hCP_pos (Nat.pow_pos hL)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hCPR : (0 : ℝ) < (CP : ℝ) := by exact_mod_cast hCP_pos
  have hRR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hweyl := weyl_differencing_norm hL hcard P α (j := k - 1) (by omega)
  have hexp_eq : 2 ^ (k - 1) - (k - 1) - 1 = 2 ^ (k - 1) - k := by omega
  rw [hexp_eq] at hweyl
  refine hweyl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  
  set B0 := (shiftBox L (k - 1)).filter (fun hs => ∏ i : Fin (k - 1), hs i = 0)
  set Bne := (shiftBox L (k - 1)).filter (fun hs => ∏ i : Fin (k - 1), hs i ≠ 0)
  have hsplit :
      (∑ hs ∈ shiftBox L (k - 1), ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) =
        (∑ hs ∈ B0, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) +
          (∑ hs ∈ Bne, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) := by
    simpa [B0, Bne] using (Finset.sum_filter_add_sum_filter_not (shiftBox L (k - 1))
      (fun hs => ∏ i : Fin (k - 1), hs i = 0)
      (fun hs => ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖)).symm
  rw [hsplit]
  apply add_le_add
  · 
    have htriv : ∀ hs ∈ B0,
        ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ≤ (L : ℝ) := by
      intro hs _
      unfold weylSum
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Icc (weylLo a hs) (weylHi b hs),
          ‖phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)‖ = 1 := fun _ _ => norm_phase _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (weylInterval_card_le a b hs).trans hcard
    have hB0card : (B0.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ (k - 2) := by
      have hc := shiftBox_prod_zero_card_le hL (k - 1)
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hc
      exact_mod_cast hc
    calc ∑ hs ∈ B0, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
        ≤ ∑ _hs ∈ B0, (L : ℝ) := Finset.sum_le_sum htriv
      _ = (B0.card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((k - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ (k - 2)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hB0card hLR.le
      _ = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) := by
          push_cast
          rw [mul_pow]
          have hLpow : (L : ℝ) ^ (k - 2) * (L : ℝ) = (L : ℝ) ^ (k - 1) := by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
          calc ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 2)) * (L : ℝ)
              = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * ((L : ℝ) ^ (k - 2) * (L : ℝ)) := by ring
            _ = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) := by rw [hLpow]
  · 
    set δ : ℝ := 1 / ((CP : ℝ) * (L : ℝ) ^ k)
    have hδpos : 0 < δ := by dsimp only [δ]; positivity
    have hmaps : ∀ hs ∈ Bne, CP * (∏ i : Fin (k - 1), hs i).natAbs ∈ Icc 1 R := by
      intro hs hhs
      simp only [Bne, mem_filter] at hhs
      rw [mem_Icc]
      have hpos : 1 ≤ (∏ i : Fin (k - 1), hs i).natAbs := Int.natAbs_pos.mpr hhs.2
      have hle : (∏ i : Fin (k - 1), hs i).natAbs ≤ L ^ (k - 1) := by
        have hprod_abs : ∀ {n : ℕ} (f : Fin n → ℤ),
            (∏ i : Fin n, f i).natAbs = ∏ i : Fin n, (f i).natAbs := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ t iht =>
            intro f
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Int.natAbs_mul, iht]
        rw [hprod_abs]
        calc ∏ i : Fin (k - 1), (hs i).natAbs
            ≤ ∏ _i : Fin (k - 1), L := Finset.prod_le_prod fun i _ => by
              have hi := mem_Ioo.mp (Fintype.mem_piFinset.mp hhs.1 i)
              omega
          _ = L ^ (k - 1) := by simp
      exact ⟨Nat.mul_pos hCP_pos hpos, Nat.mul_le_mul_left CP hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Icc 1 R,
        (∑ hs ∈ Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m),
            ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ≤
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
      intro m hm
      have hm_le : m ≤ R := (mem_Icc.mp hm).2
      have hm_pos : 1 ≤ m := (mem_Icc.mp hm).1
      set Fib := Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m)
      have hpt : ∀ hs ∈ Fib,
          ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ≤
            2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
        intro hs hhs
        simp only [Fib, Bne, mem_filter] at hhs
        have hnez : ∀ i : Fin (k - 1), hs i ≠ 0 := fun i hi =>
          hhs.1.2 (Finset.prod_eq_zero (mem_univ i) hi)
        set s : ℤ := (k.factorial : ℤ) * (∏ i : Fin (k - 1), hs i) * P.leadingCoeff
        have hs_abs : s.natAbs = m := by
          dsimp only [s]
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          calc k.factorial * (∏ i : Fin (k - 1), hs i).natAbs * P.leadingCoeff.natAbs
              = (P.leadingCoeff.natAbs * k.factorial) * (∏ i : Fin (k - 1), hs i).natAbs := by ring
            _ = m := hhs.2
        have hlin :
            weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α =
              ∑ n ∈ Icc (weylLo a hs) (weylHi b hs),
                phase (((s * n + (iterFwdDiff hs P).coeff 0 : ℤ) : ℝ) * α) := by
          unfold weylSum
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [iterFwdDiff_linear_eval (by omega) hs hnez n]
        rw [hlin]
        have hkern := linear_expSum_Icc_norm_le hL
          ((weylInterval_card_le a b hs).trans hcard) s ((iterFwdDiff hs P).coeff 0) α
        rw [hs_abs] at hkern
        refine hkern.trans ?_
        have hmδ : (m : ℝ) * δ ≤ 1 / (L : ℝ) := by
          dsimp only [δ]
          have hRL : (R : ℝ) = (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
            dsimp only [R]; push_cast; rfl
          have hLk : (L : ℝ) ^ k = (L : ℝ) * (L : ℝ) ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          have hmR : (m : ℝ) ≤ (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
            rw [← hRL]; exact_mod_cast hm_le
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hLR, one_mul, hLk]
          nlinarith
        have hdenPos : 0 < (m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖ := by
          have := norm_nonneg (m • (α : AddCircle (1 : ℝ)))
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          positivity
        exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdenPos (by linarith)
      have hFibCard : (Fib.card : ℝ) ≤ (2 : ℝ) ^ (k - 1) * (T : ℝ) ^ (k - 2) := by
        by_cases hemp : Fib = ∅
        · rw [hemp, card_empty]; simp
        · obtain ⟨hs₀, hhs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hhs₀' := mem_filter.mp hhs₀
          set m' := (∏ i : Fin (k - 1), hs₀ i).natAbs
          have hm'eq : CP * m' = m := hhs₀'.2
          have hm'pos : 1 ≤ m' := Int.natAbs_pos.mpr (mem_filter.mp hhs₀'.1).2
          have hm'le : m' ≤ L ^ (k - 1) := by
            have h1 : CP * m' ≤ CP * L ^ (k - 1) := hm'eq.trans_le hm_le
            exact Nat.le_of_mul_le_mul_left h1 hCP_pos
          have hsub : Fib ⊆ (shiftBox L (k - 1)).filter (fun hs => (∏ i : Fin (k - 1), hs i).natAbs = m') := by
            intro hs hhs
            simp only [Fib, Bne, mem_filter] at hhs ⊢
            exact ⟨hhs.1.1, Nat.eq_of_mul_eq_mul_left hCP_pos (hhs.2.trans hm'eq.symm)⟩
          have hc1 := (card_le_card hsub).trans (shiftBox_prod_natAbs_eq_card_le L (k - 1) (by omega) m' hm'pos)
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rw [hsub2] at hc1
          have hc2 := hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hT m' hm'pos hm'le) _))
          exact_mod_cast hc2
      have hden_nn : 0 ≤ 2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
        have := norm_nonneg (m • (α : AddCircle (1 : ℝ)))
        positivity
      calc ∑ hs ∈ Fib, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
          ≤ ∑ _hs ∈ Fib, (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
            Finset.sum_le_sum hpt
        _ = (Fib.card : ℝ) * (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (k - 1) * (T : ℝ) ^ (k - 2)) *
              (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
            mul_le_mul_of_nonneg_right hFibCard hden_nn
        _ = (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
              (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
            have h2k : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
              rw [← pow_succ, show k - 1 + 1 = k by omega]
            rw [← h2k]
            ring
    have hvino := vinogradov_reciprocal_sum (x := α) (a := r) (q := q) hq hcop happrox R hδpos
    have hmass := circleKernelMass_le (δ := 1 / (2 * (q : ℝ))) (by positivity)
    have h12q : 1 + 1 / (1 / (2 * (q : ℝ))) = 1 + 2 * (q : ℝ) := by field_simp
    rw [h12q] at hmass
    have hcoef : 2 / ((q : ℝ) * δ) = 2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ) := by
      dsimp only [δ]
      field_simp [hqR.ne', hCPR.ne', hLR.ne']
    have hvino2 :
        (∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) ≤
          2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
            28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ)) := by
      rw [hcoef] at hvino
      have hnonneg : 0 ≤ (2 * (R : ℝ) + (q : ℝ)) * 14 := by positivity
      have hm2 := mul_le_mul_of_nonneg_left hmass hnonneg
      linarith
    calc ∑ m ∈ Icc 1 R,
            ∑ hs ∈ Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m),
              ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
        ≤ ∑ m ∈ Icc 1 R,
            (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
              (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
          Finset.sum_le_sum hfib
      _ = (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hvino2 (by positivity)

set_option maxHeartbeats 4000000 in
theorem weyl_minor_arc_clean_bound (P : Polynomial ℤ) (hk : 2 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (T : ℕ) (hT1 : 1 ≤ T)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (P.natDegree - 1) → m.divisors.card ≤ T) :
    let k := P.natDegree
    let CP := P.leadingCoeff.natAbs * k.factorial
    let R := CP * L ^ (k - 1)
    ‖weylSum P a b α‖ ^ (2 ^ (k - 1)) ≤
      (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) *
        (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
          2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
          56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
          (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
  intro k CP R
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hk; omega
  have hCP_pos : 1 ≤ CP := Nat.mul_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne))
    (Nat.factorial_pos k)
  have hR_pos : 1 ≤ R := Nat.mul_pos hCP_pos (Nat.pow_pos hL)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hCPR : (0 : ℝ) < (CP : ℝ) := by exact_mod_cast hCP_pos
  have hCP1 : (1 : ℝ) ≤ (CP : ℝ) := by exact_mod_cast hCP_pos
  have hT1R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hTpow1 : (1 : ℝ) ≤ (T : ℝ) ^ (k - 2) := one_le_pow₀ hT1R
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log (1 + 2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hmain := weyl_minor_arc_pow_bound P hk hL hcard hq hcop happrox T hT
  have hharm := harmonic_sum_le_one_add_log hR_pos
  have h2pow : 2 ^ (k - 1) - k + k = 2 ^ (k - 1) := by
    have hk2 : ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ (n - 1) := by
      intro n
      induction n with
      | zero => omega
      | succ t iht =>
        intro ht2
        rcases le_or_gt 2 t with ht | ht
        · have h1 := iht ht
          have h2 : t - 1 + 1 = t := by omega
          rw [Nat.add_sub_cancel, ← h2, pow_succ]
          omega
        · have : t = 1 := by omega
          subst this; decide
    have := hk2 k hk
    omega
  have h2k_le : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm0 :
      ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) ≤
        (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by
    have h1 : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) := by
      calc (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k := h2k_le
        _ = (2 : ℝ) ^ k * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) := by
            have h12 : (2 : ℝ) ^ k * 1 ≤ (2 : ℝ) ^ k * (CP : ℝ) :=
              mul_le_mul_of_nonneg_left hCP1 (by positivity)
            exact mul_le_mul h12 hTpow1 zero_le_one (by positivity)
    have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by positivity
    calc ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1)
        = (2 : ℝ) ^ (k - 2) * (((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2)) *
            (((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by
          ring
  have hinner_le :
      ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
        (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
          (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
            28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) ≤
      (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k *
        (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
          2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
          56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
          (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
    have hRcast : (R : ℝ) = (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
      dsimp only [R]; push_cast; rfl
    have hLk : (L : ℝ) ^ k = (L : ℝ) ^ (k - 1) * (L : ℝ) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hharm_mul :
        (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) ≤
          (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (1 + Real.log (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    have hstepA :
        ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) ≤
        (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (1 + Real.log (R : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
      apply add_le_add hterm0
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    refine hstepA.trans_eq ?_
    rw [hRcast]
    have hLkne : (L : ℝ) ^ k ≠ 0 := (pow_pos hLR k).ne'
    field_simp [hLR.ne', hqR.ne', hCPR.ne', hLkne]
    rw [hLk]
    ring
  have hcomb :
      ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) * ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k) =
        (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) := by
    push_cast
    rw [mul_pow]
    have h2eq : (2 : ℝ) ^ (2 ^ (k - 1) - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 ^ (k - 1)) := by
      rw [← pow_add, h2pow]
    have hLeq : (L : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ k = (L : ℝ) ^ (2 ^ (k - 1)) := by
      rw [← pow_add, h2pow]
    calc (2 : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ (2 ^ (k - 1) - k) *
            ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k)
        = ((2 : ℝ) ^ (2 ^ (k - 1) - k) * (2 : ℝ) ^ k) * (CP : ℝ) * (T : ℝ) ^ (k - 2) *
            ((L : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ k) := by ring
      _ = (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) := by
          rw [h2eq, hLeq]
  calc ‖weylSum P a b α‖ ^ (2 ^ (k - 1))
      ≤ ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) *
          ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k *
            (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
              2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
              56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
              (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k))) :=
        hmain.trans (mul_le_mul_of_nonneg_left hinner_le (by positivity))
    _ = (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) *
          (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
            2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
            56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
            (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
        rw [← mul_assoc, hcomb]

end KcSqrtLogWeyl

end

section

open Finset Polynomial
open scoped Classical

namespace KcSqrtLogWeyl

noncomputable section

def weylRealBudget (k L T q : ℕ) : ℝ :=
  let F := k.factorial
  let R := F * L ^ (k - 1)
  (2 : ℝ) ^ (2 ^ (k - 1) : ℕ) * F * (T : ℝ) ^ (k - 2) *
    (L : ℝ) ^ (2 ^ (k - 1) : ℕ) *
    (((k - 1 : ℕ) : ℝ) / L + 2 * (1 + Real.log R) / q +
      56 * Real.log (1 + 2 * (q : ℝ)) / L +
      (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * q / (F * (L : ℝ) ^ k))

private abbrev CoeffCircle := AddCircle (1 : ℝ)

private def torusSum {k : ℕ} (S : Finset ℤ) (a : CoeffCircle) (c : Fin k → CoeffCircle) : ℂ :=
  ∑ x ∈ S, (AddCircle.toCircle (x ^ k • a + ∑ i, x ^ i.val • c i) : ℂ)

private theorem continuous_lower {k : ℕ} (S : Finset ℤ) (a : CoeffCircle) :
    Continuous (fun c : Fin k → CoeffCircle => torusSum S a c) := by
  unfold torusSum
  apply continuous_finsetSum
  intro x _
  apply continuous_subtype_val.comp
  apply AddCircle.continuous_toCircle.comp
  fun_prop

private theorem continuous_top {k : ℕ} (S : Finset ℤ) (c : Fin k → CoeffCircle) :
    Continuous (fun a : ℝ => torusSum S (a : CoeffCircle) c) := by
  unfold torusSum
  apply continuous_finsetSum
  intro x _
  apply continuous_subtype_val.comp
  apply AddCircle.continuous_toCircle.comp
  fun_prop

private def monicWithLower {k : ℕ} (c : Fin k → ℤ) : Polynomial ℤ :=
  X ^ k + ∑ i, C (c i) * X ^ i.val

private theorem degree_monicWithLower {k : ℕ} (c : Fin k → ℤ) :
    (monicWithLower c).natDegree = k ∧ (monicWithLower c).Monic := by
  have h : (∑ i, C (c i) * X ^ i.val : Polynomial ℤ).degree < (X ^ k : Polynomial ℤ).degree := by
    rw [degree_X_pow]
    apply (Polynomial.degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  constructor
  · rw [monicWithLower, natDegree_add_eq_left_of_degree_lt h, natDegree_X_pow]
  · exact (monic_X_pow k).add_of_left h

private theorem torusSum_integer {k : ℕ} (a : ℝ) (c : Fin k → ℤ) (lo hi : ℤ) :
    torusSum (Icc lo hi) (a : CoeffCircle) (fun i => c i • (a : CoeffCircle)) =
      weylSum (monicWithLower c) lo hi a := by
  unfold torusSum weylSum
  apply sum_congr rfl
  intro x _
  have h : x ^ k • (a : CoeffCircle) + ∑ i, x ^ i.val • (c i • (a : CoeffCircle)) =
      (((((monicWithLower c).eval x : ℤ) : ℝ) * a : ℝ) : CoeffCircle) := by
    simp only [monicWithLower, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    simp only [add_zsmul, Finset.sum_smul, smul_smul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [h, AddCircle.toCircle_apply_mk, Circle.coe_exp, phase]
  congr 1
  push_cast
  ring

private theorem torus_bound_irrational {k L T q : ℕ} {r lo hi : ℤ} {a : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |a - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T)
    (ha : Irrational a) (c : Fin k → CoeffCircle) :
    ‖torusSum (Icc lo hi) (a : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  have dense : DenseRange (fun t : ℤ => t • (a : CoeffCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha)
  have productDense : DenseRange (fun t : Fin k → ℤ => fun i => t i • (a : CoeffCircle)) :=
    DenseRange.piMap (fun _ => dense)
  have closed : IsClosed {z : Fin k → CoeffCircle |
      ‖torusSum (Icc lo hi) (a : CoeffCircle) z‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q} :=
    isClosed_le ((continuous_lower _ _).norm.pow _) continuous_const
  refine productDense.induction_on c closed ?_
  intro t
  rw [torusSum_integer]
  obtain ⟨hdeg, hmon⟩ := degree_monicWithLower t
  have h := weyl_minor_arc_clean_bound (monicWithLower t) (hdeg.symm ▸ hk) hL hlen hq hcop
    happrox T hT (by simpa [hdeg] using hdiv)
  simpa only [hdeg, hmon.leadingCoeff, Int.natAbs_one, one_mul, weylRealBudget] using h

private theorem torus_bound {k L T q : ℕ} {r lo hi : ℤ} {a : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |a - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T)
    (c : Fin k → CoeffCircle) :
    ‖torusSum (Icc lo hi) (a : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  let u : ℝ := (r : ℝ) / q
  let v : ℝ := 1 / (q : ℝ) ^ 2
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv : 0 < v := by dsimp [v]; positivity
  let admissible := {b : ℝ | ‖torusSum (Icc lo hi) (b : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤
    weylRealBudget k L T q}
  have closed : IsClosed admissible :=
    isClosed_le ((continuous_top _ _).norm.pow _) continuous_const
  have inside : Set.Ioo (u - v) (u + v) ∩ {b : ℝ | Irrational b} ⊆ admissible := by
    rintro b ⟨⟨hb₁, hb₂⟩, hb⟩
    apply torus_bound_irrational hk hL hlen hq hcop _ hT hdiv hb
    change |b - u| ≤ v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have dense := dense_irrational.open_subset_closure_inter (isOpen_Ioo (α := ℝ) (a := u-v) (b := u+v))
  have endpoints := closure_minimal (dense.trans (closure_minimal inside closed)) closed
  rw [closure_Ioo (by linarith : u - v ≠ u + v)] at endpoints
  apply endpoints
  change |a - u| ≤ v at happrox
  obtain ⟨hl, hr⟩ := abs_le.mp happrox
  exact ⟨by linarith, by linarith⟩

private theorem polynomial_torusSum {k : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k) (S : Finset ℤ) :
    ∑ x ∈ S, phase (P.eval (x : ℝ)) =
      torusSum S (P.coeff k : CoeffCircle) (fun i : Fin k => (P.coeff i : CoeffCircle)) := by
  unfold torusSum
  apply sum_congr rfl
  intro x _
  have smul_pow (a : ℝ) (j : ℕ) : ((a * (x : ℝ) ^ j : ℝ) : CoeffCircle) = x ^ j • (a : CoeffCircle) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_pow, mul_comm]
  have sum_mk : ((∑ i : Fin k, P.coeff i * (x : ℝ) ^ i.val : ℝ) : CoeffCircle) =
      ∑ i : Fin k, ((P.coeff i * (x : ℝ) ^ i.val : ℝ) : CoeffCircle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
  have h : ((P.eval (x : ℝ) : ℝ) : CoeffCircle) =
      x ^ k • (P.coeff k : CoeffCircle) + ∑ i : Fin k, x ^ i.val • (P.coeff i : CoeffCircle) := by
    rw [Polynomial.eval_eq_sum_range' (n := k+1) (by omega) _, sum_range_succ,
      ← Fin.sum_univ_eq_sum_range, AddCircle.coe_add, sum_mk, smul_pow]
    simp_rw [smul_pow]
    exact add_comm _ _
  rw [← h, AddCircle.toCircle_apply_mk, Circle.coe_exp, phase]
  congr 1
  push_cast
  ring

theorem weyl_sum_real_polynomial_bound {k L T q : ℕ} {r lo hi : ℤ}
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |P.coeff k - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T) :
    ‖∑ x ∈ Icc lo hi, phase (P.eval (x : ℝ))‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  rw [polynomial_torusSum P hdeg]
  exact torus_bound hk hL hlen hq hcop happrox hT hdiv _

end

end KcSqrtLogWeyl

end

namespace KcSqrtLogWeyl

open Finset Polynomial

theorem norm_monomial_Icc {d L T q a b : ℕ} {r : ℤ} {θ : ℝ}
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hlen : (Icc a b).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (ha : |θ - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (d - 1) → m.divisors.card ≤ T) :
    ‖∑ m ∈ Icc a b, phase (θ * (m : ℝ) ^ d)‖ ^ (2 ^ (d - 1) : ℕ) ≤
      weylRealBudget d L T q := by
  classical
  have hmap : (Icc a b).map Nat.castEmbedding = Icc (a : ℤ) (b : ℤ) := by
    ext n
    constructor
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hn
      exact mem_Icc.mpr ⟨Int.ofNat_le.mpr (mem_Icc.mp hk).1, Int.ofNat_le.mpr (mem_Icc.mp hk).2⟩
    · intro hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      refine mem_map.mpr ⟨n.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change (n.toNat : ℤ) = n
      omega
  let P : Polynomial ℝ := C θ * X ^ d
  have htop : P.coeff d = θ := by simp [P, coeff_C_mul]
  have hdeg : P.natDegree ≤ d := natDegree_C_mul_X_pow_le θ d
  have hlenZ : (Icc (a : ℤ) (b : ℤ)).card ≤ L := by rwa [← hmap, card_map]
  have h := weyl_sum_real_polynomial_bound P hdeg hd hL hlenZ hq hcop (htop ▸ ha) hT hdiv
  rw [← hmap, sum_map] at h
  simpa [P, Nat.castEmbedding] using h

end KcSqrtLogWeyl
