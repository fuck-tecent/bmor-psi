import Mathlib

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def laplaceW (t : ℝ) : ℝ := t ^ (1 / 2 : ℝ) * Real.exp (-t)

private def laplaceD (t : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) - t ^ (1 / 2 : ℝ)) * Real.exp (-t)

private def laplaceE (s t : ℝ) : ℝ := t ^ s * Real.exp (-t)

private theorem laplaceW_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt laplaceW (laplaceD t) t := by
  have hp := (hasDerivAt_id t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  have he := (hasDerivAt_id t).neg.exp
  convert hp.mul he using 1
  · rfl
  · simp [laplaceD, Pi.neg_apply]
    ring

private theorem laplaceW_decay : Tendsto laplaceW atTop (𝓝 0) := by
  unfold laplaceW
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 1 zero_lt_one

private theorem laplaceE_integrable (s : ℝ) (hs : -1 < s) :
    IntegrableOn (laplaceE s) (Ioi 0) := by
  unfold laplaceE
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow hs (p := 1) zero_lt_one

private theorem laplaceE_nonneg (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ laplaceE s t := by
  exact mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_nonneg _)

private theorem laplaceD_measurable : Measurable laplaceD := by
  unfold laplaceD
  fun_prop

private theorem laplaceD_parts (t : ℝ) :
    laplaceD t = (1 / 2 : ℝ) * laplaceE (-1 / 2) t - laplaceE (1 / 2) t := by
  unfold laplaceD laplaceE
  ring

private theorem laplaceD_integrable : IntegrableOn laplaceD (Ioi 0) := by
  rw [show laplaceD = (fun t => (1 / 2 : ℝ) * laplaceE (-1 / 2) t -
    laplaceE (1 / 2) t) from funext laplaceD_parts]
  exact
    ((laplaceE_integrable (-1 / 2) (by norm_num)).const_mul (1 / 2)).sub
      (laplaceE_integrable (1 / 2) (by norm_num))

private theorem laplace_tD_parts {t : ℝ} (ht : 0 < t) :
    t * laplaceD t = (1 / 2 : ℝ) * laplaceE (1 / 2) t - laplaceE (3 / 2) t := by
  rw [laplaceD_parts]
  have h (s : ℝ) : t * laplaceE s t = laplaceE (1 + s) t := by
    dsimp [laplaceE]
    rw [← mul_assoc, Real.rpow_add ht, Real.rpow_one]
  calc
    _ = (1 / 2 : ℝ) * (t * laplaceE (-1 / 2) t) - t * laplaceE (1 / 2) t := by ring
    _ = _ := by rw [h, h]; norm_num

private theorem laplace_tD_bound {t : ℝ} (ht : 0 < t) :
    t * |laplaceD t| ≤ laplaceE (1 / 2) t + laplaceE (3 / 2) t := by
  have he : t * |laplaceD t| = |t * laplaceD t| := by rw [abs_mul, abs_of_nonneg ht.le]
  rw [he, laplace_tD_parts ht]
  have h1 := laplaceE_nonneg (1 / 2) ht.le
  have h3 := laplaceE_nonneg (3 / 2) ht.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem laplace_moment :
    (∫ t in Ioi (0 : ℝ), t * (-laplaceD t)) = Real.sqrt Real.pi / 2 := by
  have h3 : (∫ t in Ioi (0 : ℝ), laplaceE (1 / 2) t) = Real.Gamma (3 / 2) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2)]
    simp only [laplaceE, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, mul_comm]
  have h5 : (∫ t in Ioi (0 : ℝ), laplaceE (3 / 2) t) = Real.Gamma (5 / 2) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 2)]
    simp only [laplaceE, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, mul_comm]
  calc
    _ = ∫ t in Ioi (0 : ℝ), laplaceE (3 / 2) t - (1 / 2 : ℝ) * laplaceE (1 / 2) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change t * (-laplaceD t) = _
      rw [mul_neg, laplace_tD_parts ht]
      ring
    _ = Real.Gamma (5 / 2) - (1 / 2 : ℝ) * Real.Gamma (3 / 2) := by
      rw [integral_sub (laplaceE_integrable (3 / 2) (by norm_num))
        ((laplaceE_integrable (1 / 2) (by norm_num)).const_mul _), integral_const_mul, h3, h5]
    _ = _ := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring

private def laplaceA (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊t⌋₊ + 1), a n

private theorem laplaceA_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    0 ≤ laplaceA a t := Finset.sum_nonneg fun n _ => ha n

private theorem laplaceA_mono {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : Monotone (laplaceA a) := by
  intro t u htu
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono htu))) (fun n _ _ => ha n)

private theorem laplaceA_bound {a : ℕ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n) (h0 : a 0 = 0)
    (hlim : Tendsto (fun t : ℝ => laplaceA a t / t) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → laplaceA a t ≤ C * t := by
  have he : ∀ᶠ t : ℝ in atTop, laplaceA a t / t < c + 1 :=
    hlim.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  let C := max (laplaceA a T) (c + 1)
  refine ⟨C, le_trans (laplaceA_nonneg ha _) (le_max_left _ _), fun t ht => ?_⟩
  by_cases htT : T ≤ t
  · exact (div_le_iff₀ ht).mp ((hT t htT).le.trans (le_max_right _ _))
  · by_cases ht1 : 1 ≤ t
    · exact ((laplaceA_mono ha (le_of_not_ge htT)).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right (le_trans (laplaceA_nonneg ha _) (le_max_left _ _)) ht1)
    · have hfloor : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge ht1)
      rw [show laplaceA a t = 0 by simp [laplaceA, hfloor, h0]]
      exact mul_nonneg (le_trans (laplaceA_nonneg ha _) (le_max_left _ _)) ht.le

private def laplaceCut (a : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ s then a n else 0

private theorem laplaceCut_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (s : ℝ) (n : ℕ) :
    0 ≤ laplaceCut a s n := by
  unfold laplaceCut
  split_ifs
  · exact ha _
  · exact le_rfl

private theorem laplaceCut_measurable (a : ℕ → ℝ) (n : ℕ) :
    Measurable (fun s : ℝ => laplaceCut a s n) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem laplaceCut_hasSum {a : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => laplaceCut a s n) (laplaceA a s) := by
  have h : HasSum (fun n : ℕ => laplaceCut a s n)
      (∑ n ∈ Finset.range (⌊s⌋₊ + 1), laplaceCut a s n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    unfold laplaceCut
    apply ite_eq_right
    intro hns
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hns)))
  convert h using 1
  unfold laplaceA
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ ⌊s⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simp [laplaceCut, (Nat.le_floor_iff hs).mp hn']

private theorem laplace_bound_fun {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x C : ℝ}
    (hx : 0 < x) (hC : ∀ t : ℝ, 0 < t → laplaceA a t ≤ C * t) {u : ℝ} (hu : 0 < u) :
    (laplaceA a (x * u) / x) * |laplaceD u| ≤ C * (laplaceE (1 / 2) u + laplaceE (3 / 2) u) := by
  have hC0 : 0 ≤ C := by
    have hh := (laplaceA_nonneg ha 1).trans (hC 1 zero_lt_one)
    simpa using hh
  have hA : laplaceA a (x * u) / x ≤ C * u := by
    apply (div_le_iff₀ hx).2
    calc
      _ ≤ C * (x * u) := hC (x * u) (mul_pos hx hu)
      _ = C * u * x := by ring
  calc
    _ ≤ (C * u) * |laplaceD u| := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    _ = C * (u * |laplaceD u|) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (laplace_tD_bound hu) hC0

private theorem laplace_bound_integrable (C : ℝ) :
    IntegrableOn (fun u => C * (laplaceE (1 / 2) u + laplaceE (3 / 2) u)) (Ioi 0) :=
  ((laplaceE_integrable (1 / 2) (by norm_num)).add
    (laplaceE_integrable (3 / 2) (by norm_num))).const_mul C

private theorem laplace_integral_cut {a : ℕ → ℝ} (h0 : a 0 = 0) {x : ℝ} (hx : 0 < x)
    (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), (laplaceCut a (x * u) n / x) * (-laplaceD u)) =
      (a n / x) * laplaceW ((n : ℝ) / x) := by
  by_cases hn : n = 0
  · subst n
    simp [laplaceCut, h0]
  let b : ℝ := (n : ℝ) / x
  have hb : 0 < b := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
  have he : (fun u => (laplaceCut a (x * u) n / x) * (-laplaceD u)) =
      (Ici b).indicator (fun u => (a n / x) * (-laplaceD u)) := by
    funext u
    simp only [laplaceCut, indicator_apply, mem_Ici, b, div_le_iff₀ hx, mul_comm u x,
      ite_div, ite_mul, zero_div, zero_mul]
  have hrestrict : (volume.restrict (Ioi (0 : ℝ))).restrict (Ici b) =
      volume.restrict (Ioi b) := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    apply Measure.restrict_congr_set
    filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := b)] with u hu
    exact ⟨fun h => hu.mpr h.1, fun h => ⟨hu.mp h, hb.trans h⟩⟩
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := b) (fun u hu => laplaceW_deriv (hb.trans_le hu))
    (laplaceD_integrable.mono_set (fun _ hu => hb.trans hu)) laplaceW_decay
  rw [he, integral_indicator measurableSet_Ici, hrestrict, integral_const_mul,
    integral_neg, hint, zero_sub, neg_neg]

private theorem laplace_hasSum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h0 : a 0 = 0)
    {x C : ℝ} (hx : 0 < x) (hC : ∀ t : ℝ, 0 < t → laplaceA a t ≤ C * t) :
    HasSum (fun n : ℕ => (a n / x) * laplaceW ((n : ℝ) / x))
      (∫ u in Ioi (0 : ℝ), (laplaceA a (x * u) / x) * (-laplaceD u)) := by
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hh (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasSum (fun n : ℕ => laplaceCut a (x * u) n / x) (laplaceA a (x * u) / x) :=
    (laplaceCut_hasSum (a := a) (mul_pos hx hu).le).div_const x
  have hi : IntegrableOn (fun u => (laplaceA a (x * u) / x) * |laplaceD u|) (Ioi 0) := by
    have hm : Measurable (fun u => (laplaceA a (x * u) / x) * |laplaceD u|) :=
      ((((laplaceA_mono ha).measurable.comp (by fun_prop)).div_const _).mul laplaceD_measurable.abs)
    refine (laplace_bound_integrable C).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hmem] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (laplaceA_nonneg ha _) hx.le) (abs_nonneg _))]
    exact laplace_bound_fun ha hx hC hu
  have hseries : HasSum (fun n : ℕ => ∫ u in Ioi (0 : ℝ),
      (laplaceCut a (x * u) n / x) * (-laplaceD u))
      (∫ u in Ioi (0 : ℝ), (laplaceA a (x * u) / x) * (-laplaceD u)) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n u => (laplaceCut a (x * u) n / x) * |laplaceD u|) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact ((((laplaceCut_measurable a n).comp (by fun_prop)).div_const _).mul
        laplaceD_measurable.neg).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg (laplaceCut_nonneg ha _ _) hx.le)]
    · filter_upwards [hmem] with u hu
      exact ((hh u hu).mul_right |laplaceD u|).summable
    · apply hi.congr
      filter_upwards [hmem] with u hu
      exact ((hh u hu).mul_right |laplaceD u|).tsum_eq.symm
    · filter_upwards [hmem] with u hu
      exact (hh u hu).mul_right (-laplaceD u)
  simpa only [laplace_integral_cut h0 hx] using hseries

private theorem laplace_integral_limit {a : ℕ → ℝ} {c C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hC : ∀ t : ℝ, 0 < t → laplaceA a t ≤ C * t)
    (hlim : Tendsto (fun t : ℝ => laplaceA a t / t) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), (laplaceA a (x * u) / x) * (-laplaceD u))
      atTop (𝓝 (c * (Real.sqrt Real.pi / 2))) := by
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hmain : (∫ u in Ioi (0 : ℝ), (c * u) * (-laplaceD u)) = c * (Real.sqrt Real.pi / 2) := by
    simp only [mul_assoc, integral_const_mul, laplace_moment]
  rw [← hmain]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => C * (laplaceE (1 / 2) u + laplaceE (3 / 2) u)) ?_ ?_
      (laplace_bound_integrable C) ?_
  · exact Eventually.of_forall fun x =>
      ((((laplaceA_mono ha).measurable.comp (by fun_prop)).div_const _).mul
        laplaceD_measurable.neg).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    filter_upwards [hmem] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (laplaceA_nonneg ha _) hx.le)]
    exact laplace_bound_fun ha hx hC hu
  · filter_upwards [hmem] with u hu
    have hh := ((hlim.comp (tendsto_id.atTop_mul_const (show 0 < u from hu))).mul_const u).mul_const
      (-laplaceD u)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (laplaceA a (x * u) / (x * u) * u) * (-laplaceD u) = _
    rw [div_mul_eq_mul_div₀, mul_div_mul_right _ _ (ne_of_gt hu)]

private theorem laplace_rescale {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (b : ℝ) :
    ((b / x) * laplaceW (t / x)) * x ^ (3 / 2 : ℝ) =
      Real.sqrt t * b * Real.exp (-t / x) := by
  rw [laplaceW, Real.div_rpow ht hx.le, Real.sqrt_eq_rpow, neg_div,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).ne']

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtProgressionLaplaceSquareRootLimit : (by
  classical
  exact
    let apLimit := fun Q : ℕ =>
      ∀ r : (ZMod Q)ˣ,
        Filter.Tendsto (fun x : ℝ =>
          (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod Q) = (r : ZMod Q)),
             ArithmeticFunction.vonMangoldt n)/x)
          Filter.atTop (nhds (1/(Q.totient : ℝ)))
    ∀ Q : ℕ, 0 < Q → apLimit Q → ∀ r : (ZMod Q)ˣ,
      let f := fun (x : ℝ) (n : ℕ) =>
        if (n : ZMod Q) = (r : ZMod Q) then
          Real.sqrt (n : ℝ)*ArithmeticFunction.vonMangoldt n*Real.exp (-(n : ℝ)/x)
        else 0
      (∀ x : ℝ, 0 < x → Summable (f x)) ∧
      Filter.Tendsto (fun x : ℝ => (∑' n : ℕ, f x n)/x^(3/2 : ℝ))
        Filter.atTop (nhds (Real.sqrt Real.pi/(2*(Q.totient : ℝ))))) := by
  classical
  dsimp only
  intro Q _ hAP r
  let a : ℕ → ℝ := fun n => if (n : ZMod Q) = (r : ZMod Q) then
    ArithmeticFunction.vonMangoldt n else 0
  let f : ℝ → ℕ → ℝ := fun x n => if (n : ZMod Q) = (r : ZMod Q) then
    Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x) else 0
  change (∀ x : ℝ, 0 < x → Summable (f x)) ∧
    Tendsto (fun x : ℝ => (∑' n : ℕ, f x n) / x ^ (3 / 2 : ℝ))
      atTop (𝓝 (Real.sqrt Real.pi / (2 * (Q.totient : ℝ))))
  have ha (n : ℕ) : 0 ≤ a n := by
    exact ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
  have h0 : a 0 = 0 := by simp [a]
  have hlim : Tendsto (fun t : ℝ => laplaceA a t / t) atTop (𝓝 (1 / (Q.totient : ℝ))) := by
    simpa only [laplaceA, Finset.sum_filter, a] using hAP r
  obtain ⟨C, _, hC⟩ := laplaceA_bound ha h0 hlim
  have hs (x : ℝ) (hx : 0 < x) : HasSum (f x)
      ((∫ u in Ioi (0 : ℝ), (laplaceA a (x * u) / x) * (-laplaceD u)) * x ^ (3 / 2 : ℝ)) := by
    convert (laplace_hasSum ha h0 hx hC).mul_right (x ^ (3 / 2 : ℝ)) using 1
    funext n
    rw [laplace_rescale hx (Nat.cast_nonneg n)]
    by_cases hh : (n : ZMod Q) = (r : ZMod Q) <;> simp [f, a, hh]
  refine ⟨fun x hx => (hs x hx).summable, ?_⟩
  have hL := laplace_integral_limit ha hC hlim
  have hscalar : (1 / (Q.totient : ℝ)) * (Real.sqrt Real.pi / 2) =
      Real.sqrt Real.pi / (2 * (Q.totient : ℝ)) := by ring
  rw [← hscalar]
  refine hL.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [(hs x hx).tsum_eq, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
