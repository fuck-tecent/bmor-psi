import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Topology

private lemma prod_sub_eq_sum_powerset {ι α : Type*} [DecidableEq ι] [CommRing α]
    (s : Finset ι) (a b : ι → α) :
    ∏ i ∈ s, (a i - b i) =
      ∑ J ∈ s.powerset, (-1 : α) ^ J.card * (∏ i ∈ J, b i) * (∏ i ∈ s \ J, a i) := by
  have h1 : ∏ i ∈ s, (a i - b i) = ∏ i ∈ s, (-b i + a i) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_neg]

private lemma sum_powerset_neg_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) :
    ∑ J ∈ s.powerset, (-1 : ℝ) ^ J.card = 0 := by
  have h := prod_sub_eq_sum_powerset s (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [sub_self, Finset.prod_const_one, mul_one] at h
  rw [← h]
  exact Finset.prod_eq_zero hs.choose_spec rfl

private lemma sum_powerset_neg_one_mul_sum {k : ℕ} (hk : 2 ≤ k) (u : Fin k → ℝ) :
    ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * (∑ i ∈ J, u i) = 0 := by
  have hstep :
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ J.card * (∑ i ∈ J, u i) =
      ∑ i : Fin k, u i *
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => i ∈ J),
          (-1 : ℝ) ^ J.card := by
    calc
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ J.card * (∑ i ∈ J, u i)
        = ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
            ∑ i : Fin k, if i ∈ J then u i * (-1 : ℝ) ^ J.card else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext x; simp) fun i _ => by ring
      _ = ∑ i : Fin k,
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
              if i ∈ J then u i * (-1 : ℝ) ^ J.card else 0 := Finset.sum_comm
      _ = ∑ i : Fin k, u i *
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => i ∈ J),
              (-1 : ℝ) ^ J.card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hstep]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hinner :
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => i ∈ J),
        (-1 : ℝ) ^ J.card = 0 := by
    have hbij :
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => i ∈ J),
          (-1 : ℝ) ^ J.card =
        ∑ K ∈ ((Finset.univ : Finset (Fin k)).erase i).powerset,
          (-1 : ℝ) ^ (K.card + 1) := by
      refine Finset.sum_bij (fun J _ => J.erase i) ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_powerset, Finset.mem_filter] at hJ ⊢
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        have hi1 : i ∈ J₁ := (Finset.mem_filter.mp hJ₁).2
        have hi2 : i ∈ J₂ := (Finset.mem_filter.mp hJ₂).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hEq]
      · intro K hK
        have hsub := Finset.mem_powerset.mp hK
        have hiK : i ∉ K := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨insert i K, ?_, Finset.erase_insert hiK⟩
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          Finset.mem_insert_self, and_self]
      · intro J hJ
        have hi : i ∈ J := (Finset.mem_filter.mp hJ).2
        have hc : (J.erase i).card + 1 = J.card := Finset.card_erase_add_one hi
        rw [hc]
    rw [hbij]
    have hpull :
        ∑ K ∈ ((Finset.univ : Finset (Fin k)).erase i).powerset, (-1 : ℝ) ^ (K.card + 1) =
        (-1 : ℝ) * ∑ K ∈ ((Finset.univ : Finset (Fin k)).erase i).powerset, (-1 : ℝ) ^ K.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => by rw [pow_succ]; ring
    rw [hpull]
    have hne : ((Finset.univ : Finset (Fin k)).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      omega
    rw [sum_powerset_neg_one _ hne, mul_zero]
  rw [hinner, mul_zero]

private lemma prod_two_sin_eq_sum_one_sub_cos {k : ℕ} (hk1 : 1 ≤ k) (heven : Even k)
    (u : Fin k → ℝ) (t : ℝ) :
    (∏ i : Fin k, 2 * Real.sin (t * u i)) =
      (-1 : ℝ) ^ (k / 2 + 1) *
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ J.card *
            (1 - Real.cos (t * ((∑ i, u i) - 2 * ∑ i ∈ J, u i))) := by
  obtain ⟨m, rfl⟩ := heven
  have hm_eq : (m + m) / 2 = m := by omega
  let s : ℝ := ∑ i : Fin (m + m), u i
  have hcomplex :
      ((∏ i : Fin (m + m), (2 * Real.sin (t * u i)) : ℝ) : ℂ) =
        (-1 : ℂ) ^ m *
          ∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset,
            (-1 : ℂ) ^ J.card *
              Complex.exp (Complex.I * ((t * (s - 2 * ∑ i ∈ J, u i) : ℝ) : ℂ)) := by
    have hsin : ∀ i : Fin (m + m),
        ((2 * Real.sin (t * u i) : ℝ) : ℂ) =
          (-Complex.I) * (Complex.exp (Complex.I * ((t * u i : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((t * u i : ℝ) : ℂ))) := by
      intro i
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
      rw [Complex.sin]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have harg1 : ((t * u i : ℝ) : ℂ) * Complex.I = Complex.I * ((t * u i : ℝ) : ℂ) := mul_comm _ _
      have harg2 : -((t * u i : ℝ) : ℂ) * Complex.I = -Complex.I * ((t * u i : ℝ) : ℂ) := by ring
      rw [harg1, harg2]
      ring
    rw [Complex.ofReal_prod]
    simp_rw [hsin]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hIm : (-Complex.I : ℂ) ^ (m + m) = (-1 : ℂ) ^ m := by
      rw [← two_mul, pow_mul]
      have h2 : (-Complex.I : ℂ) ^ 2 = -1 := by
        rw [neg_sq, Complex.I_sq]
      rw [h2]
    rw [hIm]
    congr 1
    rw [prod_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hsplit : (∑ i ∈ (Finset.univ : Finset (Fin (m + m))) \ J, u i) + (∑ i ∈ J, u i) = s := by
      simp [s]
    have hdiff : (∑ i ∈ (Finset.univ : Finset (Fin (m + m))) \ J, u i) - (∑ i ∈ J, u i) =
        s - 2 * ∑ i ∈ J, u i := by linarith
    calc
      (∑ i ∈ J, -Complex.I * ((t * u i : ℝ) : ℂ)) +
          (∑ i ∈ Finset.univ \ J, Complex.I * ((t * u i : ℝ) : ℂ))
        = Complex.I * ((t : ℂ) * ((∑ i ∈ Finset.univ \ J, (u i : ℂ)) - (∑ i ∈ J, (u i : ℂ)))) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Complex.ofReal_mul, ← mul_assoc,
            ← Finset.mul_sum]
          ring
      _ = Complex.I * ((t * (s - 2 * ∑ i ∈ J, u i) : ℝ) : ℂ) := by
          rw [← hdiff]
          push_cast
          ring
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  have hre_rhs :
      ((-1 : ℂ) ^ m *
        ∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset,
          (-1 : ℂ) ^ J.card *
            Complex.exp (Complex.I * ((t * (s - 2 * ∑ i ∈ J, u i) : ℝ) : ℂ))).re =
      (-1 : ℝ) ^ m *
        ∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset,
          (-1 : ℝ) ^ J.card * Real.cos (t * (s - 2 * ∑ i ∈ J, u i)) := by
    have hpow : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    have hpowJ : ((-1 : ℂ) ^ J.card) = (((-1 : ℝ) ^ J.card : ℝ) : ℂ) := by push_cast; rfl
    rw [hpowJ, Complex.re_ofReal_mul]
    congr 1
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  rw [hre_rhs] at hre
  rw [hre, hm_eq]
  have hne : (Finset.univ : Finset (Fin (m + m))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]; omega
  have h0 : ∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset, (-1 : ℝ) ^ J.card = 0 :=
    sum_powerset_neg_one Finset.univ hne
  have hsub :
      ∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset,
        (-1 : ℝ) ^ J.card * (1 - Real.cos (t * (s - 2 * ∑ i ∈ J, u i))) =
      -(∑ J ∈ (Finset.univ : Finset (Fin (m + m))).powerset,
        (-1 : ℝ) ^ J.card * Real.cos (t * (s - 2 * ∑ i ∈ J, u i))) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h0, zero_sub]
  rw [hsub, pow_succ]
  ring

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    have hx : 2 * (x / 2) = x := by ring
    rw [hx] at h
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  rw [h1]
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

private lemma integrableOn_one_sub_cos_div_sq (a : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2) (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2)
        (volume.restrict (Set.Ioc 0 1)) := by
      have hcont : ContinuousOn (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2) (Set.Ioc 0 1) := by
        refine ContinuousOn.div ?_ (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt ht.1)
        exact continuousOn_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (integrableOn_const (C := a ^ 2 / 2) (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg t))]
    rw [div_le_iff₀ (sq_pos_of_pos ht0)]
    have hle := one_sub_cos_le_half_sq (t * a)
    linarith
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2)
        (volume.restrict (Set.Ioi 1)) := by
      have hcont : ContinuousOn (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2) (Set.Ioi 1) := by
        refine ContinuousOn.div ?_ (continuousOn_pow 2) fun t ht =>
          pow_ne_zero 2 (ne_of_gt (lt_trans zero_lt_one ht))
        exact continuousOn_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hdom : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 2
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg t))]
    have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * a)]) (sq_nonneg t)

private lemma integral_s_exp_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * t)) = 1 / t ^ 2 := by
  let g : ℝ → ℝ := fun s => -((s * t + 1) / t ^ 2) * Real.exp (-(s * t))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (s * Real.exp (-(s * t))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -((x * t + 1) / t ^ 2)) (-(t / t ^ 2)) s := by
      have ha : HasDerivAt (fun x : ℝ => x * t + 1) t s := by
        simpa using (hasDerivAt_id s).mul_const t |>.add_const 1
      exact (ha.div_const (t ^ 2)).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x * t))) (Real.exp (-(s * t)) * (-t)) s := by
      have hb : HasDerivAt (fun x : ℝ => -(x * t)) (-t) s := by
        simpa [mul_neg] using (hasDerivAt_id s).mul_const (-t)
      exact hb.exp
    convert h1.mul h2 using 1
    field_simp [ht.ne']
    ring
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * Real.exp (-(s * t)) := fun s hs =>
    mul_nonneg hs.out.le (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have hst : Tendsto (fun s : ℝ => s * t) atTop atTop :=
      Tendsto.atTop_mul_const ht tendsto_id
    have h1 : Tendsto (fun s : ℝ => (s * t) ^ 1 * Real.exp (-(s * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hst
    have h2 : Tendsto (fun s : ℝ => Real.exp (-(s * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hst
    have hsum : Tendsto (fun s : ℝ => -(1 / t ^ 2) * ((s * t) ^ 1 * Real.exp (-(s * t)) +
        Real.exp (-(s * t)))) atTop (𝓝 (-(1 / t ^ 2) * (0 + 0))) :=
      tendsto_const_nhds.mul (h1.add h2)
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr fun s => ?_
    dsimp only [g]
    rw [pow_one]
    ring
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  rw [hval]
  dsimp only [g]
  simp

private lemma integral_one_sub_cos_s_exp_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) * (s * Real.exp (-(s * t))) = 1 / (1 + s ^ 2) := by
  let h : ℝ → ℝ := fun t =>
    Real.exp (-(s * t)) * (-1 + s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2))
  have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt h ((1 - Real.cos t) * (s * Real.exp (-(s * t)))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(s * x))) (Real.exp (-(s * t)) * (-s)) t := by
      have ha : HasDerivAt (fun x : ℝ => -(s * x)) (-s) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-s)
      exact ha.exp
    have h2 : HasDerivAt (fun x : ℝ => -1 + s * (s * Real.cos x - Real.sin x) / (1 + s ^ 2))
        (s * (s * (-Real.sin t) - Real.cos t) / (1 + s ^ 2)) t := by
      have hc : HasDerivAt (fun x : ℝ => s * Real.cos x - Real.sin x)
          (s * (-Real.sin t) - Real.cos t) t :=
        ((Real.hasDerivAt_cos t).const_mul s).sub (Real.hasDerivAt_sin t)
      simpa using ((hc.const_mul s).div_const (1 + s ^ 2)).const_add (-1)
    convert h1.mul h2 using 1
    field_simp [hden]
    ring
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.cos t) * (s * Real.exp (-(s * t))) := by
    intro t _
    exact mul_nonneg (one_sub_cos_nonneg t) (mul_nonneg hs.le (Real.exp_pos _).le)
  have htend : Tendsto h atTop (𝓝 0) := by
    have hst : Tendsto (fun t : ℝ => s * t) atTop atTop :=
      Tendsto.const_mul_atTop hs tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(s * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hst
    let C : ℝ := 1 + s * (s + 1) / (1 + s ^ 2)
    have hC0 : 0 ≤ C := by positivity
    have hbound : Tendsto (fun t : ℝ => C * Real.exp (-(s * t))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hexp
    refine squeeze_zero_norm (fun t => ?_) hbound
    dsimp only [h]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have htri : |s * Real.cos t - Real.sin t| ≤ s + 1 := by
      calc |s * Real.cos t - Real.sin t|
          ≤ |s * Real.cos t| + |Real.sin t| := abs_sub _ _
        _ = s * |Real.cos t| + |Real.sin t| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ s * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) hs.le)
            (Real.abs_sin_le_one t)
        _ = s + 1 := by ring
    calc |-1 + s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2)|
        ≤ |-1| + |s * (s * Real.cos t - Real.sin t) / (1 + s ^ 2)| := abs_add_le _ _
      _ = 1 + s * |s * Real.cos t - Real.sin t| / (1 + s ^ 2) := by
          have hpos' : (0 : ℝ) < 1 + s ^ 2 := by positivity
          rw [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hpos']
      _ ≤ 1 + s * (s + 1) / (1 + s ^ 2) := by
          gcongr
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  rw [hval]
  dsimp only [h]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, Real.cos_zero, mul_one, Real.sin_zero,
    sub_zero, zero_sub]
  field_simp [hden]
  ring

private lemma integral_one_sub_cos_div_sq_one :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 = Real.pi / 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t s => (1 - Real.cos t) * (s * Real.exp (-(s * t)))
  have hF_meas : Measurable (Function.uncurry (fun t s => ENNReal.ofReal (F t s))) := by
    have hcont : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := μ) hF_meas.aemeasurable
  have hlhs : (∫⁻ t, ∫⁻ s, ENNReal.ofReal (F t s) ∂μ ∂μ) =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2) := by
    have hinner : ∀ᵐ t ∂μ,
        (∫⁻ s, ENNReal.ofReal (F t s) ∂μ) = ENNReal.ofReal ((1 - Real.cos t) / t ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hint_s : IntegrableOn (fun s : ℝ => s * Real.exp (-(s * t))) (Set.Ioi 0) volume := by
        let g : ℝ → ℝ := fun s => -((s * t + 1) / t ^ 2) * Real.exp (-(s * t))
        refine integrableOn_Ioi_deriv_of_nonneg' (g := g) (l := 0) ?_ ?_ ?_
        · intro s _
          have h1 : HasDerivAt (fun x : ℝ => -((x * t + 1) / t ^ 2)) (-(t / t ^ 2)) s := by
            have ha : HasDerivAt (fun x : ℝ => x * t + 1) t s := by
              simpa using (hasDerivAt_id s).mul_const t |>.add_const 1
            exact (ha.div_const (t ^ 2)).neg
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x * t))) (Real.exp (-(s * t)) * (-t)) s := by
            have hb : HasDerivAt (fun x : ℝ => -(x * t)) (-t) s := by
              simpa [mul_neg] using (hasDerivAt_id s).mul_const (-t)
            exact hb.exp
          convert h1.mul h2 using 1
          field_simp [ht0.ne']
          ring
        · intro s hs; exact mul_nonneg hs.out.le (Real.exp_pos _).le
        · have hst : Tendsto (fun s : ℝ => s * t) atTop atTop :=
            Tendsto.atTop_mul_const ht0 tendsto_id
          have h1 : Tendsto (fun s : ℝ => (s * t) ^ 1 * Real.exp (-(s * t))) atTop (𝓝 0) :=
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hst
          have h2 : Tendsto (fun s : ℝ => Real.exp (-(s * t))) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp hst
          have hsum : Tendsto (fun s : ℝ => -(1 / t ^ 2) * ((s * t) ^ 1 * Real.exp (-(s * t)) +
              Real.exp (-(s * t)))) atTop (𝓝 (-(1 / t ^ 2) * (0 + 0))) :=
            tendsto_const_nhds.mul (h1.add h2)
          rw [add_zero, mul_zero] at hsum
          exact hsum.congr fun s => by dsimp only [g]; rw [pow_one]; ring
      have hintF : Integrable (fun s => F t s) μ := hint_s.const_mul (1 - Real.cos t)
      have hnnF : 0 ≤ᵐ[μ] fun s => F t s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_nonneg (one_sub_cos_nonneg t) (mul_nonneg hs.out.le (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hintF hnnF]
      congr 1
      change ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos t) * (s * Real.exp (-(s * t))) = _
      rw [integral_const_mul, integral_s_exp_Ioi ht0]
      ring
    rw [lintegral_congr_ae hinner]
    have hint1 : Integrable (fun t : ℝ => (1 - Real.cos t) / t ^ 2) μ := by
      change IntegrableOn (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (Set.Ioi 0) volume
      simpa [mul_one] using integrableOn_one_sub_cos_div_sq 1
    have hnn1 : 0 ≤ᵐ[μ] fun t : ℝ => (1 - Real.cos t) / t ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)
    exact (ofReal_integral_eq_lintegral_ofReal hint1 hnn1).symm
  have hrhs : (∫⁻ s, ∫⁻ t, ENNReal.ofReal (F t s) ∂μ ∂μ) = ENNReal.ofReal (Real.pi / 2) := by
    have hinner : ∀ᵐ s ∂μ,
        (∫⁻ t, ENNReal.ofReal (F t s) ∂μ) = ENNReal.ofReal ((1 + s ^ 2)⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hintF : Integrable (fun t => F t s) μ := by
        have hcont : Continuous (fun t => F t s) := by unfold F; fun_prop
        have hdom : IntegrableOn (fun t : ℝ => 2 * (s * Real.exp (-(s * t)))) (Set.Ioi 0) volume := by
          have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Set.Ioi 0) volume := by
            have := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
            refine this.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
          exact (hexp.const_mul s).const_mul 2
        refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_sub_cos_nonneg t)
          (mul_nonneg hs0.le (Real.exp_pos _).le))]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos t])
          (mul_nonneg hs0.le (Real.exp_pos _).le)
      have hnnF : 0 ≤ᵐ[μ] fun t => F t s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        exact mul_nonneg (one_sub_cos_nonneg t) (mul_nonneg hs0.le (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hintF hnnF]
      congr 1
      change ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) * (s * Real.exp (-(s * t))) = (1 + s ^ 2)⁻¹
      rw [integral_one_sub_cos_s_exp_Ioi hs0, one_div]
    rw [lintegral_congr_ae hinner]
    have hint_inv : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) μ :=
      integrable_inv_one_add_sq.integrableOn
    have hnn_inv : 0 ≤ᵐ[μ] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      ae_of_all _ fun s => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv]
    congr 1
    change ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ = Real.pi / 2
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  have heq : ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2) =
      ENNReal.ofReal (Real.pi / 2) := by
    rw [← hlhs, hswap, hrhs]
  have hnn_l : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
    exact div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)
  have hnn_r : 0 ≤ Real.pi / 2 := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_l hnn_r).mp heq

private lemma integral_one_sub_cos_div_sq (a : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * a)) / t ^ 2 = Real.pi / 2 * |a| := by
  by_cases ha : a = 0
  · subst ha
    simp
  · let b : ℝ := |a|
    have hb : 0 < b := abs_pos.mpr ha
    have hcos : ∀ t : ℝ, Real.cos (t * a) = Real.cos (b * t) := by
      intro t
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · have : b = -a := abs_of_neg hneg
        rw [this, neg_mul, Real.cos_neg, mul_comm]
      · have : b = a := abs_of_pos hpos
        rw [this, mul_comm]
    have hrewrite :
        (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2) =
        fun t : ℝ => b ^ 2 * ((1 - Real.cos (b * t)) / (b * t) ^ 2) := by
      funext t
      rw [hcos t]
      field_simp [hb.ne']
    rw [hrewrite, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 hb]
    simp only [mul_zero, smul_eq_mul, integral_one_sub_cos_div_sq_one]
    field_simp [hb.ne']
    ring

theorem Conjectures.TwinPrimes.SineIntegralForCentralSubsetRamps : (by
  classical
  exact
    ∀ k : ℕ, 4 ≤ k → Even k → ∀ u : Fin k → ℝ, (∀ i, 0 < u i) →
    let s := ∑ i, u i
    let Z := ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
     (-1:ℝ)^J.card * max 0 (s-2*(∑ i ∈ J, u i))
    let f := fun t : ℝ => (∏ i, 2*Real.sin (t*u i))/t^2
    MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume ∧
     Z = ((-1:ℝ)^(k/2+1)/Real.pi) * ∫ t in Set.Ioi 0, f t) := by
  classical
  intro k hk4 heven u _hu
  dsimp only
  let s : ℝ := ∑ i : Fin k, u i
  let c : Finset (Fin k) → ℝ := fun J => s - 2 * ∑ i ∈ J, u i
  have hf_eq :
      (fun t : ℝ => (∏ i : Fin k, 2 * Real.sin (t * u i)) / t ^ 2) =
      fun t : ℝ =>
        (-1 : ℝ) ^ (k / 2 + 1) *
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℝ) ^ J.card * ((1 - Real.cos (t * c J)) / t ^ 2) := by
    funext t
    rw [prod_two_sin_eq_sum_one_sub_cos (by omega) heven u t, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_assoc]
  have hint_term : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      IntegrableOn (fun t : ℝ => (-1 : ℝ) ^ J.card * ((1 - Real.cos (t * c J)) / t ^ 2))
        (Set.Ioi 0) volume :=
    fun J _ => (integrableOn_one_sub_cos_div_sq (c J)).const_mul _
  have hint_f :
      IntegrableOn (fun t : ℝ => (∏ i : Fin k, 2 * Real.sin (t * u i)) / t ^ 2)
        (Set.Ioi 0) volume := by
    rw [hf_eq]
    exact (integrable_finsetSum _ hint_term).const_mul _
  refine ⟨hint_f, ?_⟩
  have hInt :
      ∫ t in Set.Ioi (0 : ℝ), (∏ i : Fin k, 2 * Real.sin (t * u i)) / t ^ 2 =
        (-1 : ℝ) ^ (k / 2 + 1) * (Real.pi / 2) *
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J| := by
    rw [hf_eq, integral_const_mul, integral_finsetSum _ hint_term]
    simp_rw [integral_const_mul, integral_one_sub_cos_div_sq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hInt]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsign : ((-1 : ℝ) ^ (k / 2 + 1)) * ((-1 : ℝ) ^ (k / 2 + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hrhs :
      ((-1 : ℝ) ^ (k / 2 + 1) / Real.pi) *
          ((-1 : ℝ) ^ (k / 2 + 1) * (Real.pi / 2) *
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J|) =
        (1 / 2 : ℝ) *
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J| := by
    calc
      ((-1 : ℝ) ^ (k / 2 + 1) / Real.pi) *
          ((-1 : ℝ) ^ (k / 2 + 1) * (Real.pi / 2) *
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J|)
        = (((-1 : ℝ) ^ (k / 2 + 1) * (-1 : ℝ) ^ (k / 2 + 1)) * (Real.pi / Real.pi) * (1 / 2)) *
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J| := by
          ring
      _ = (1 / 2 : ℝ) *
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J| := by
          rw [hsign, div_self hpi]; ring
  rw [hrhs]
  have hmax : ∀ x : ℝ, max 0 x = (1 / 2 : ℝ) * (x + |x|) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx, abs_of_nonpos hx]; ring
  have hZ :
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * max 0 (c J) =
        (1 / 2 : ℝ) *
          (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * c J) +
        (1 / 2 : ℝ) *
          (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * |c J|) := by
    simp_rw [hmax, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => by ring
  have hlin :
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * c J = 0 := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]; omega
    have h1 := sum_powerset_neg_one (Finset.univ : Finset (Fin k)) hne
    have h2 := sum_powerset_neg_one_mul_sum (by omega : 2 ≤ k) u
    have hsplit :
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * c J =
          s * (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card) -
          2 * (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℝ) ^ J.card * (∑ i ∈ J, u i)) := by
      simp only [c, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun J _ => by ring
    rw [hsplit, h1, h2]
    ring
  change ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * max 0 (c J) = _
  rw [hZ, hlin, mul_zero, zero_add]
