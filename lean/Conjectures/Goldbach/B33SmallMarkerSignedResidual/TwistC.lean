import Conjectures.Goldbach.B33SmallMarkerSignedResidual.TwistB

open Complex MeasureTheory Set Filter Topology
namespace TwistedGRH
theorem crit_sum_le
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {W : ℂ → ℂ}
    (hsum : Summable fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖)
    {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A)
    (hcubic : ∀ z : ℂ, z.re = 1 / 2 → ‖W z‖ * ‖z‖ ^ 3 ≤ A)
    (cnt : ℕ → ℝ)
    (hcnt : ∀ (k : ℕ) (U : Finset ℂ), (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧
      |z.im| < k + 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ cnt k)
    (G : ℕ → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hG : ∀ z : ℂ, z.re = 1 / 2 → ∀ k : ℕ, (k : ℝ) ≤ |z.im| → |z.im| < k + 1 → ‖W z‖ ≤ G k) :
    ‖∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      (∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k) +
        A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  classical
  set F : ℂ → ℝ := fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ with hF
  set Flo : ℂ → ℝ := fun z => if |z.im| ≤ T then F z else 0 with hFlo
  set Fhi : ℂ → ℝ := fun z => if T < |z.im| then F z else 0 with hFhi
  have hsplit : ∀ z, F z = Flo z + Fhi z := by
    intro z; simp only [hFlo, hFhi]
    by_cases h : |z.im| ≤ T
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), zero_add]
  have hF0 : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hlo_le : ∀ z, Flo z ≤ F z := fun z => by simp only [hFlo]; split_ifs <;> simp [hF0 z]
  have hhi_le : ∀ z, Fhi z ≤ F z := fun z => by simp only [hFhi]; split_ifs <;> simp [hF0 z]
  have hlo0 : ∀ z, 0 ≤ Flo z := fun z => by simp only [hFlo]; split_ifs <;> simp [hF0 z]
  have hhi0 : ∀ z, 0 ≤ Fhi z := fun z => by simp only [hFhi]; split_ifs <;> simp [hF0 z]
  have hslo : Summable Flo := Summable.of_nonneg_of_le hlo0 hlo_le hsum
  have hshi : Summable Fhi := Summable.of_nonneg_of_le hhi0 hhi_le hsum

  have hhigh := GoldbachZeroCount.primitive_tsum_tail_norm_bound χ hχ hT hA Fhi hhi0 (by
    intro z hz
    simp only [hFhi] at hz ⊢
    by_cases hT' : T < |z.im|
    · rw [if_pos hT'] at hz ⊢
      have hne : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0 := fun h => hz (by simp [hF, h])
      obtain ⟨hstrip, hL, hnorm⟩ := critTerm_ne_zero hne
      have hre := GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ hstrip.1 hstrip.2 hL
      refine ⟨hre, hT'.le, ?_⟩
      simp only [hF]
      rw [hnorm]
      have him : 0 < |z.im| := lt_of_lt_of_le (by linarith) hT'.le
      have hzn : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hW := hcubic z hre
      have hz3 : |z.im| ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzn 3
      have hWz : ‖W z‖ ≤ A / |z.im| ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖W z‖ * |z.im| ^ 3 ≤ ‖W z‖ * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left hz3 (norm_nonneg _)
          _ ≤ A := hW
      calc (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖
          ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (A / |z.im| ^ 3) :=
            mul_le_mul_of_nonneg_left hWz (Nat.cast_nonneg _)
        _ = A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by ring
    · rw [if_neg hT'] at hz; exact absurd rfl hz)

  obtain ⟨Z, hZ⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ T
  have hlo_eq : ∑' z, Flo z = ∑ z ∈ Z, Flo z := by
    refine tsum_eq_sum fun z hz => ?_
    simp only [hFlo]
    by_cases hT' : |z.im| ≤ T
    · rw [if_pos hT']
      by_contra hne
      have hne' : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0 := fun h => hne (by simp [hF, h])
      obtain ⟨hstrip, hL, _⟩ := critTerm_ne_zero hne'
      exact hz ((hZ z).mpr ⟨hstrip.1, hstrip.2, hT', hL⟩)
    · rw [if_neg hT']
  have hZre : ∀ z ∈ Z, z.re = 1 / 2 := fun z hz => by
    obtain ⟨h0, h1, _, hL⟩ := (hZ z).mp hz
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ h0 h1 hL
  have hpt : ∀ z ∈ Z, Flo z ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ := by
    intro z hz
    obtain ⟨h0, h1, hTz, hL⟩ := (hZ z).mp hz
    simp only [hFlo, if_pos hTz, hF]
    by_cases hne : GoldbachR581.dirichletCriticalZeroTerm χ W z = 0
    · rw [hne, norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hG0 _)
    · obtain ⟨_, _, hnorm⟩ := critTerm_ne_zero hne
      rw [hnorm]
      refine mul_le_mul_of_nonneg_left (hG z (hZre z hz) _ (Nat.floor_le (abs_nonneg _))
        (Nat.lt_floor_add_one _)) (Nat.cast_nonneg _)
  have hbin : ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ ≤
      ∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Z) (t := Finset.range (⌊T⌋₊ + 1))
      (g := fun z => ⌊|z.im|⌋₊) (fun z hz => by
        obtain ⟨_, _, hTz, _⟩ := (hZ z).mp hz
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor hTz)))]
    refine Finset.sum_le_sum fun k _ => ?_
    have heq : ∑ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = k),
        (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ =
        (∑ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = k), (analyticOrderNatAt χ.LFunction z : ℝ)) * G k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [heq]
    refine mul_le_mul_of_nonneg_right (hcnt k _ fun z hz => ?_) (hG0 k)
    obtain ⟨hzZ, hk⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, _, _, hL⟩ := (hZ z).mp hzZ
    refine ⟨hZre z hzZ, ?_, ?_, hL⟩
    · rw [← hk]; exact Nat.floor_le (abs_nonneg _)
    · rw [← hk]; exact Nat.lt_floor_add_one _
  calc ‖∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤ ∑' z, F z :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' z, Flo z + ∑' z, Fhi z := by
        rw [← hslo.tsum_add hshi]; exact tsum_congr hsplit
    _ ≤ (∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k) +
          A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
        gcongr
        · rw [hlo_eq]
          exact (Finset.sum_le_sum hpt).trans hbin
        · exact hhigh.2

lemma window_part_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (t : ℝ)
    (U : Finset ℂ) (hU : ∀ z ∈ U, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) {k : ℕ} (ht : |t| ≤ k + 1) :
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ 41 / 10 * Real.log (96 * q * (k + 4)) := by
  have h := GoldbachZeroCount.nonprincipal_window_order_le χ hχ1 t U hU
  push_cast at h
  refine h.trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle : 96 * (q : ℝ) * (|t| + 3) ≤ 96 * q * (k + 4) := by
    have : |t| + 3 ≤ (k : ℝ) + 4 := by linarith
    nlinarith
  have hpos : 0 < 96 * (q : ℝ) * (|t| + 3) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by norm_num)

lemma zeta1_norm_bound (z : ℂ) (hz : 1 / 16 ≤ z.re) :
    ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z - 1‖ * ‖z‖ * 16 := by
  have hz' : 0 < z.re := by linarith
  have he : -(z.re + 1) < -1 := by linarith
  have hI : ‖∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))‖ ≤ 16 := by
    calc _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) := by
          apply MeasureTheory.norm_integral_le_of_norm_le
            (integrableOn_Ioi_rpow_of_lt he zero_lt_one)
          filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
            measurableSet_Ioi] with t ht
          have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.neg_re, Complex.add_re,
            Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_of_le_one_left (Real.rpow_nonneg ht'.le _)
          rw [abs_le]
          constructor
          · have := Nat.floor_le ht'.le; linarith
          · have := Nat.lt_floor_add_one t; linarith
      _ ≤ 16 := by
          rw [integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow,
            show -(z.re + 1) + 1 = -z.re by ring, neg_div_neg_eq, div_le_iff₀ hz']
          linarith
  rw [GoldbachZeroCount.zeta_pole_removed_eq_floor_integral z hz']
  set I := ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
  calc ‖z - (z - 1) * z * I‖ ≤ ‖z‖ + ‖(z - 1) * z * I‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z - 1‖ * ‖z‖ * ‖I‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z - 1‖ * ‖z‖ * 16 := by
        have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ ‖z - 1‖ * ‖z‖ by positivity)
        linarith

lemma zeta1_order {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt riemannZeta₁ z = analyticOrderNatAt riemannZeta z := by
  have he : riemannZeta₁ =ᶠ[nhds z] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [compl_singleton_mem_nhds hz] with w hw
    rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
  have hfactor : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  have hζ : AnalyticAt ℂ riemannZeta z :=
    DifferentiableOn.analyticAt (s := {1}ᶜ)
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hz)
  rw [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_fun_mul hfactor hζ,
    hfactor.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz), zero_add]
  rfl

lemma zeta_small_window_order_le (t : ℝ) (ht : |t| ≤ 3 / 2) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) :
    ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z) : ℝ) ≤ 23 / 5 * Real.log 1600 := by
  set c : ℂ := ⟨3 / 2, t⟩ with hc
  have hcre : c.re = 3 / 2 := rfl
  have hcim : c.im = t := rfl
  have hc1lo : (1 / 2 : ℝ) ≤ ‖c - 1‖ := by
    have h := Complex.abs_re_le_norm (c - 1)
    rw [Complex.sub_re, hcre, Complex.one_re] at h
    norm_num at h
    linarith
  have hc1hi : ‖c - 1‖ ≤ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (c - 1)
    rw [Complex.sub_re, hcre, Complex.one_re, Complex.sub_im, hcim, Complex.one_im] at h
    norm_num at h
    linarith
  have hchi : ‖c‖ ≤ 3 := by
    have h := Complex.norm_le_abs_re_add_abs_im c
    rw [hcre, hcim] at h
    norm_num at h
    linarith
  have hζ : (1 / 3 : ℝ) ≤ ‖riemannZeta c‖ := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      GoldbachZeroCount.third_le_norm_dirichletL_at_three_halves (1 : DirichletCharacter ℂ 1)
        (s := c) hcre
  have hcne : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hcre, Complex.one_re] at this
    norm_num at this
  have hcen : (1 / 6 : ℝ) ≤ ‖riemannZeta₁ c‖ := by
    have e : riemannZeta₁ c = (c - 1) * riemannZeta c := by
      rw [riemannZeta_eq_inv_sub_mul hcne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hcne),
        one_mul]
    rw [e, norm_mul]
    nlinarith
  have hcpos : 0 < ‖riemannZeta₁ c‖ := by linarith
  have hbound : ∀ z ∈ Metric.sphere c (23 / 16), ‖riemannZeta₁ z‖ ≤ 257 := by
    intro z hz
    have hd : ‖z - c‖ = 23 / 16 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    have hre : (1 / 16 : ℝ) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - c)
      rw [hd, Complex.sub_re, hcre] at h
      have := (abs_le.mp h).1
      linarith
    have hz1 : ‖z‖ ≤ 9 / 2 := by
      have := norm_le_norm_sub_add z c
      linarith
    have hz2 : ‖z - 1‖ ≤ 7 / 2 := by
      have := norm_le_norm_sub_add (z - 1) (c - 1)
      rw [show (z - 1) - (c - 1) = z - c by ring, hd] at this
      linarith
    have h := zeta1_norm_bound z hre
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hz20 : 0 ≤ ‖z - 1‖ := norm_nonneg _
    have : ‖z - 1‖ * ‖z‖ ≤ 7 / 2 * (9 / 2) := mul_le_mul hz2 hz1 hz0 (by norm_num)
    nlinarith
  have hcount := GoldbachZeroCount.criticalLine_window_order_le
    (fun z => differentiable_riemannZeta₁.analyticAt z) t 257 (by norm_num) Z hZ
    (norm_pos_iff.mp hcpos) hbound
  have heqN : ∑ z ∈ Z, analyticOrderNatAt riemannZeta₁ z =
      ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hz' : z ≠ 1 := by
      intro he
      have := (hZ z hz).1
      rw [he, Complex.one_re] at this
      norm_num at this
    exact zeta1_order hz'
  have heq : ((∑ z ∈ Z, analyticOrderNatAt riemannZeta₁ z) : ℝ) =
      ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z) : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) heqN
  rw [← heq]
  refine hcount.trans ?_
  have hratio : (5 / 23 : ℝ) ≤ Real.log (23 / 18) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 23 / 18)
    norm_num at h ⊢
    linarith
  have hrpos : 0 < Real.log (23 / 18) := by linarith
  have hq : 257 / ‖riemannZeta₁ c‖ ≤ 1600 := by
    rw [div_le_iff₀ hcpos]; linarith
  have hlog : Real.log (257 / ‖riemannZeta₁ c‖) ≤ Real.log 1600 :=
    Real.log_le_log (by positivity) hq
  have hl1600 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  rw [div_le_iff₀ hrpos]
  have hlog0 : 0 ≤ Real.log (257 / ‖riemannZeta₁ c‖) ∨ Real.log (257 / ‖riemannZeta₁ c‖) < 0 :=
    le_or_gt 0 _
  nlinarith

noncomputable def Czeta : ℝ := 2 * (23 / 5 * Real.log 1600)

lemma Czeta_nonneg : 0 ≤ Czeta := by
  unfold Czeta
  have : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  positivity

theorem window_count : ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (k : ℕ) (U : Finset ℂ),
    (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Czeta := by
  classical
  intro q _ χ hχ k U hU
  have hlog0 : 0 ≤ Real.log (96 * q * (k + 4)) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hCz0 := Czeta_nonneg
  rw [← Finset.sum_filter_add_sum_filter_not U (fun z => 0 ≤ z.im)]
  have hpos : ∀ z ∈ U.filter (fun z => 0 ≤ z.im), z.re = 1 / 2 ∧ |z.im - (k + 1 / 2)| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨hzU, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hre, hk1, hk2, _⟩ := hU z hzU
    rw [abs_of_nonneg him] at hk1 hk2
    exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hneg : ∀ z ∈ U.filter (fun z => ¬ 0 ≤ z.im), z.re = 1 / 2 ∧ |z.im - (-(k + 1 / 2))| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨hzU, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hre, hk1, hk2, _⟩ := hU z hzU
    rw [abs_of_neg (not_le.mp him)] at hk1 hk2
    exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have ht1 : |(k : ℝ) + 1 / 2| ≤ k + 1 := by rw [abs_of_pos (by positivity)]; linarith
  have ht2 : |-((k : ℝ) + 1 / 2)| ≤ k + 1 := by rw [abs_neg]; exact ht1
  by_cases hχ1 : χ ≠ 1
  · have a := window_part_le χ hχ1 _ _ hpos ht1
    have b := window_part_le χ hχ1 _ _ hneg ht2
    linarith
  · push_neg at hχ1
    have hq1 : q = 1 := by
      have h1 : χ.conductor = q := hχ
      rw [hχ1, DirichletCharacter.conductor_one] at h1
      exact h1.symm
    subst hq1
    subst hχ1
    by_cases hk : 2 ≤ k
    · have hzeta : ∀ (t : ℝ), 5 / 2 ≤ |t| → |t| ≤ k + 1 → ∀ V : Finset ℂ,
          (∀ z ∈ V, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) →
          (∑ z ∈ V, (analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℝ)) ≤
            41 / 10 * Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4)) := by
        intro t ht ht' V hV
        have h := GoldbachZeroCount.zeta_window_order_le t ht V hV
        rw [DirichletCharacter.LFunction_modOne_eq]
        push_cast at h ⊢
        refine h.trans ?_
        have hle : 96 * (|t| + 3) ≤ 96 * (1 : ℝ) * (k + 4) := by linarith
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by norm_num)
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have a := hzeta _ (by rw [abs_of_pos (by positivity)]; linarith) ht1 _ hpos
      have b := hzeta _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) ht2 _ hneg
      linarith
    · push_neg at hk
      have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hsmall : ∀ (t : ℝ), |t| ≤ 3 / 2 → ∀ V : Finset ℂ,
          (∀ z ∈ V, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) →
          (∑ z ∈ V, (analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℝ)) ≤
            23 / 5 * Real.log 1600 := by
        intro t ht V hV
        have h := zeta_small_window_order_le t ht V hV
        rw [DirichletCharacter.LFunction_modOne_eq]
        push_cast at h ⊢
        exact h
      have a := hsmall _ (by rw [abs_of_pos (by positivity)]; linarith) _ hpos
      have b := hsmall _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ hneg
      have hmain : 0 ≤ 2 * (41 / 10 * Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4))) := by
        have : 0 ≤ Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4)) := by simpa using hlog0
        positivity
      unfold Czeta
      linarith

theorem exists_window_count : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (k : ℕ) (U : Finset ℂ),
    (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz :=
  ⟨Czeta, Czeta_nonneg, window_count⟩

noncomputable def Gw (N c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * Real.sqrt N else
    21 * Real.sqrt N / k + (if (k : ℝ) < 2 * |c| * N then 32 / Real.sqrt |c| else 0)

lemma Gw_nonneg (N c : ℝ) (k : ℕ) : 0 ≤ Gw N c k := by
  unfold Gw; split_ifs <;> positivity

lemma sum_Gw_le {N c : ℝ} (hN : 0 ≤ N) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (K + 1), Gw N c k ≤
      2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log K) + 64 * Real.sqrt |c| * N := by
  rw [Finset.sum_range_succ', Gw, if_pos rfl]
  have hsplit : ∀ k ∈ Finset.range K, Gw N c (k + 1) =
      21 * Real.sqrt N * (1 / ((k : ℝ) + 1)) +
        (if ((k : ℝ) + 1) < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
    intro k _
    simp only [Gw, if_neg (Nat.succ_ne_zero k)]
    push_cast; ring_nf
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hharm : ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log K := by
    have h := harmonic_le_one_add_log K
    have : (harmonic K : ℝ) = ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1)) := by
      simp [harmonic, one_div]
    rw [← this]; exact h
  have hcnt : ∑ k ∈ Finset.range K,
      (if ((k : ℝ) + 1) < 2 * |c| * N then 32 / Real.sqrt |c| else 0) ≤ 64 * Real.sqrt |c| * N := by
    rcases eq_or_lt_of_le (abs_nonneg c) with hc | hc
    · rw [← hc]
      have : ∀ k ∈ Finset.range K, (if ((k : ℝ) + 1) < 2 * 0 * N then 32 / Real.sqrt 0 else 0) = 0 := by
        intro k _; rw [if_neg (by simp; positivity)]
      rw [Finset.sum_congr rfl this]; simp
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      set X := 2 * |c| * N with hX
      have hX0 : 0 ≤ X := by positivity
      have hcard : (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ) ≤ X := by
        have hsub : (Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X) ⊆
            Finset.range ⌊X⌋₊ := by
          intro k hk
          obtain ⟨_, hkX⟩ := Finset.mem_filter.mp hk
          rw [Finset.mem_range]
          have : (k : ℝ) + 1 ≤ ⌊X⌋₊ := by
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ X := by push_cast; exact hkX.le
            exact_mod_cast Nat.le_floor h1
          exact_mod_cast (show (k : ℝ) < ⌊X⌋₊ by linarith)
        calc (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ)
            ≤ (Finset.range ⌊X⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
          _ = ⌊X⌋₊ := by simp
          _ ≤ X := Nat.floor_le hX0
      have hsq : 0 < Real.sqrt |c| := Real.sqrt_pos.mpr hc
      calc (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ) *
            (32 / Real.sqrt |c|) ≤ X * (32 / Real.sqrt |c|) := by gcongr
        _ = 64 * (|c| / Real.sqrt |c|) * N := by rw [hX]; ring
        _ = 64 * Real.sqrt |c| * N := by rw [Real.div_sqrt]
  have := mul_le_mul_of_nonneg_left hharm (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
  linarith

lemma one_eighth_le_log : (1 / 8 : ℝ) ≤ Real.log (3 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h ⊢
  linarith

lemma abs_hth_le (N H c θ t : ℝ) : ‖hth N H c θ t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  simp only [hth]
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
  exact mul_le_one₀ (wt_le_one _ _ _) (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_hth (N H c θ : ℝ) : Continuous (hth N H c θ) := continuous_hth_d N H c θ

lemma trivial_zero_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H c θ : ℝ}
    (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    ‖∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)‖ ≤
      5 * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hb : (1 / 8 : ℝ) ≤ Real.log N :=
    one_eighth_le_log.trans (Real.log_le_log (by norm_num) hN)
  change ‖∑' n, GoldbachR581.Triangular.laplace (hth N H c θ)
    (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ _
  have h := GoldbachR581.Triangular.norm_laplace_tsum_of_negative_real_parts hb
    (continuous_hth N H c θ)
    ((tsupport_hth hH hN0).trans (Icc_subset_Icc one_eighth_le_log le_rfl))
    (abs_hth_le N H c θ) (GoldbachR581.dirichletTrivialZero χ) (by
      intro n
      classical
      rw [GoldbachR581.dirichletTrivialZero]
      split_ifs <;> simp [Complex.mul_re] <;> linarith)
  linarith

theorem char_twist_bound_of
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) {C0 Cz : ℝ} (hC1 : 1 ≤ C0)
    (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C0) (hCz0 : 0 ≤ Cz)
    (hcount : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (k : ℕ) (U : Finset ℂ),
      (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) :
    ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) := by
  intro N H c θ hH hN q _ χ hχ
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hN32 : 3 / 2 ≤ N := by linarith
  set A := 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N with hA
  set T := A + 2 with hT
  have hA0 : 0 ≤ A := by positivity
  have hT2 : 2 ≤ T := by linarith
  have hab0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hab0' : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN32
  have hexp := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hχ (continuous_hth N H c θ)
    (tsupport_hth hH0 hN0) hab0' (hth_cubic_decay hH0 hN0) hab0
  have hsum := GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic χ
    (hth_cubic_decay (c := c) (θ := θ) hH0 hN0)

  have hcrit := crit_sum_le hGRH hχ hsum hT2 hA0
    (fun z hz => norm_laplace_hth_cubic hC1 hC hH hN z hz)
    (fun k => 2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) (fun k U hU => hcount q χ hχ k U hU)
    (Gw N c) (Gw_nonneg N c) (by
      intro z hz k hk1 hk2
      obtain ⟨htriv, hosc⟩ := norm_laplace_hth_crit (c := c) (θ := θ) hH hN z hz
      unfold Gw
      split_ifs with hk0 hlt
      · exact htriv
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have him : z.im ≠ 0 := fun h => by rw [h, abs_zero] at hk1; linarith
        refine (hosc him).trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N) hkpos hk1
        · split_ifs <;> first | exact le_rfl | positivity
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have him : z.im ≠ 0 := fun h => by rw [h, abs_zero] at hk1; linarith
        refine (hosc him).trans ?_
        rw [if_neg (fun h' => hlt (lt_of_le_of_lt hk1 h'))]
        simp only [add_zero]
        exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N) hkpos hk1)
  have htriv := trivial_zero_sum_le χ (c := c) (θ := θ) hH0 hN32

  have hK1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsumG := sum_Gw_le (c := c) hN0.le ⌊T⌋₊ hK1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcnt_le : ∀ k ∈ Finset.range (⌊T⌋₊ + 1),
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz ≤
        2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
    intro k hk
    have hkT : (k : ℝ) ≤ T := by
      have : k ≤ ⌊T⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    have : 96 * (q : ℝ) * (k + 4) ≤ 96 * q * (T + 4) := by nlinarith
    have hpos : 0 < 96 * (q : ℝ) * (k + 4) := by positivity
    have := Real.log_le_log hpos this
    linarith
  have hlogT : Real.log ⌊T⌋₊ ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by linarith))
  have hCnt0 : 0 ≤ 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
    have : 0 ≤ Real.log (96 * q * (T + 4)) := Real.log_nonneg (by nlinarith)
    positivity
  have hbin : (∑ k ∈ Finset.range (⌊T⌋₊ + 1),
      (2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) * Gw N c k) ≤
      (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
        (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N) := by
    calc _ ≤ ∑ k ∈ Finset.range (⌊T⌋₊ + 1),
          (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) * Gw N c k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcnt_le k hk) (Gw_nonneg N c k)
      _ = (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
            ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Gw N c k := by rw [Finset.mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hCnt0
          have := mul_le_mul_of_nonneg_left hlogT (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
          linarith
  have htail : A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) ≤ 8 * (Real.log ((q : ℝ) * T) + 6) := by
    have hl : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    have hAT : A ≤ T ^ 2 := by nlinarith
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [hexp]
  have heq : (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0) -
      (∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)) -
      (∑' z, GoldbachR581.dirichletCriticalZeroTerm χ
        (GoldbachR581.laplaceTransform (hth N H c θ)) z) -
      (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0) =
      -((∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)) +
        ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ
          (GoldbachR581.laplaceTransform (hth N H c θ)) z) := by ring
  rw [heq, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem char_twist_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ C0 Cz : ℝ, 1 ≤ C0 ∧ 0 ≤ Cz ∧ ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) :=
  ⟨50000, Czeta, by norm_num, Czeta_nonneg,
    char_twist_bound_of hGRH (by norm_num) S_bound Czeta_nonneg window_count⟩

noncomputable def exo (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma hth_log_nat {N H c θ : ℝ} (n : ℕ) :
    hth N H c θ (Real.log n) = wt N H n * Real.cos (c * n - θ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero, Real.exp_zero, hth, mul_zero, zero_sub]
    rw [wt_eq_zero_of_le (by norm_num), wt_eq_zero_of_le (by norm_num)]
    ring
  · simp only [hth]
    rw [Real.exp_log (by exact_mod_cast hpos)]

lemma mangoldtSum_hth_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H c θ : ℝ}
    (hH : 0 < H) (M : ℕ) (hM : N ≤ M) :
    GoldbachR581.mangoldtSum χ (hth N H c θ) =
      ∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n * Real.cos (c * n - θ) : ℝ) : ℂ) := by
  unfold GoldbachR581.mangoldtSum
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => ?_)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [hth_log_nat]
  · have hnM : M ≤ n := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    have hNn : N ≤ (n : ℝ) := hM.trans (by exact_mod_cast hnM)
    rw [hth_log_nat, wt_eq_zero_of_ge hH hNn]
    simp

lemma sum_exo_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H η : ℝ}
    (hH : 0 < H) (M : ℕ) (hM : N ≤ M) :
    ∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n : ℝ) : ℂ) * exo (n * η) =
      GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) 0) +
        Complex.I * GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) (Real.pi / 2)) := by
  rw [mangoldtSum_hth_eq χ hH M hM, mangoldtSum_hth_eq χ hH M hM, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsin : Real.cos (2 * Real.pi * η * n - Real.pi / 2) = Real.sin (2 * Real.pi * η * n) :=
    Real.cos_sub_pi_div_two _
  rw [hsin, sub_zero]
  have he : exo (n * η) = ((Real.cos (2 * Real.pi * η * n) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (2 * Real.pi * η * n) : ℝ) : ℂ) := by
    unfold exo
    rw [show (↑(2 * Real.pi * ((n : ℝ) * η)) : ℂ) = ((2 * Real.pi * η * n : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [he]
  push_cast
  ring

lemma norm_laplace_one_le_N {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) 1‖ ≤ N := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (Real.log (3 / 2)) (Real.log N)) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  calc _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, Real.exp s := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun s _ => ?_) (Real.continuous_exp.intervalIntegrable _ _)
        rw [norm_mul, one_mul, ← Complex.ofReal_exp, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact mul_le_of_le_one_left (Real.exp_pos s).le (abs_hth_le N H c θ s)
    _ = N - 3 / 2 := by
        rw [integral_exp, Real.exp_log hN0, Real.exp_log (by norm_num)]
    _ ≤ N := by linarith

lemma norm_laplace_one_le_inv {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (hc : c ≠ 0) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) 1‖ ≤ 2 / |c| := by
  have hN0 : 0 < N := by linarith
  set a0 := Real.log (3 / 2)
  set b0 := Real.log N
  have hab : a0 ≤ b0 := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc a0 b0) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  have hreal : ∀ s, ((hth N H c θ s : ℝ) : ℂ) * Complex.exp (1 * (s : ℂ)) =
      ((hth N H c θ s * Real.exp s : ℝ) : ℂ) := by
    intro s; rw [one_mul, ← Complex.ofReal_exp]; push_cast; ring
  simp_rw [hreal]
  rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]

  have hF : ∀ s, HasDerivAt (fun s => Real.sin (c * Real.exp s - θ) / c)
      (Real.cos (c * Real.exp s - θ) * Real.exp s) s := by
    intro s
    have hin : HasDerivAt (fun s => c * Real.exp s - θ) (c * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).const_mul c).sub_const θ
    have h := HasDerivAt.comp (h₂ := Real.sin) (h := fun s => c * Real.exp s - θ) s
      (Real.hasDerivAt_sin (c * Real.exp s - θ)) hin
    have h' : HasDerivAt (fun s => Real.sin (c * Real.exp s - θ))
        (Real.cos (c * Real.exp s - θ) * (c * Real.exp s)) s := h
    exact (h'.div_const c).congr_deriv (by field_simp)
  have hw : ∀ s, HasDerivAt (fun s => wt N H (Real.exp s)) (W1 N H (Real.exp s) * Real.exp s) s := by
    intro s
    have h := HasDerivAt.comp (h₂ := wt N H) (h := Real.exp) s (hasDerivAt_wt N H (Real.exp s))
      (Real.hasDerivAt_exp s)
    exact h
  have hc1 : Continuous fun s => W1 N H (Real.exp s) * Real.exp s :=
    ((continuous_W1 N H).comp Real.continuous_exp).mul Real.continuous_exp
  have hc2 : Continuous fun s => Real.cos (c * Real.exp s - θ) * Real.exp s :=
    (Real.continuous_cos.comp ((continuous_const.mul Real.continuous_exp).sub continuous_const)).mul
      Real.continuous_exp
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a0) (b := b0)
    (fun s _ => hw s) (fun s _ => hF s) (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have heq : ∫ s in a0..b0, hth N H c θ s * Real.exp s =
      ∫ s in a0..b0, wt N H (Real.exp s) * (Real.cos (c * Real.exp s - θ) * Real.exp s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hth]; ring
  rw [heq, hparts]
  have hwa : wt N H (Real.exp a0) = 0 := by
    rw [Real.exp_log (by norm_num)]; exact wt_eq_zero_of_le le_rfl
  have hwb : wt N H (Real.exp b0) = 0 := by
    rw [Real.exp_log hN0]; exact wt_eq_zero_of_ge hH le_rfl
  rw [hwa, hwb, zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  have hcp : 0 < |c| := abs_pos.mpr hc
  calc |∫ s in a0..b0, W1 N H (Real.exp s) * Real.exp s * (Real.sin (c * Real.exp s - θ) / c)|
      ≤ ∫ s in a0..b0, |W1 N H (Real.exp s) * Real.exp s * (Real.sin (c * Real.exp s - θ) / c)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a0..b0, |W1 N H (Real.exp s)| * Real.exp s / |c| := by
        refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun s _ => ?_)
        · refine Continuous.intervalIntegrable ?_ _ _
          exact (hc1.mul ((Real.continuous_sin.comp ((continuous_const.mul Real.continuous_exp).sub
            continuous_const)).div_const c)).abs
        · exact ((((continuous_W1 N H).comp Real.continuous_exp).abs.mul Real.continuous_exp).div_const
            _).intervalIntegrable _ _
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos s)]
          have := Real.abs_sin_le_one (c * Real.exp s - θ)
          calc |W1 N H (Real.exp s)| * Real.exp s * (|Real.sin (c * Real.exp s - θ)| / |c|)
              ≤ |W1 N H (Real.exp s)| * Real.exp s * (1 / |c|) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (abs_nonneg c))
                  (by positivity)
            _ = |W1 N H (Real.exp s)| * Real.exp s / |c| := by ring
    _ = (∫ s in a0..b0, |W1 N H (Real.exp s)| * Real.exp s) / |c| := intervalIntegral.integral_div _ _
    _ ≤ 2 / |c| := by
        gcongr
        have hcov := intervalIntegral.integral_comp_mul_deriv (a := a0) (b := b0) (f := Real.exp)
          (f' := Real.exp) (g := fun t => |W1 N H t|) (fun s _ => Real.hasDerivAt_exp s)
          Real.continuous_exp.continuousOn (continuous_W1 N H).abs
        simp only [Function.comp] at hcov
        rw [hcov]
        exact integral_abs_W1_le hH (Real.exp_le_exp.mpr hab)

noncomputable def Wm (N H η : ℝ) : ℂ :=
  GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) 0) 1 +
    Complex.I * GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) (Real.pi / 2)) 1

lemma norm_Wm_le {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) : ‖Wm N H η‖ ≤ 2 * N := by
  unfold Wm
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have := norm_laplace_one_le_N (c := 2 * Real.pi * η) (θ := 0) hH hN
  have := norm_laplace_one_le_N (c := 2 * Real.pi * η) (θ := Real.pi / 2) hH hN
  linarith

lemma norm_Wm_le_inv {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (hη : η ≠ 0) :
    ‖Wm N H η‖ ≤ 1 / |η| := by
  have hc : 2 * Real.pi * η ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hη
  unfold Wm
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have h1 := norm_laplace_one_le_inv (θ := 0) hH hN hc
  have h2 := norm_laplace_one_le_inv (θ := Real.pi / 2) hH hN hc
  have habs : |2 * Real.pi * η| = 2 * Real.pi * |η| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [habs] at h1 h2
  have hηp : 0 < |η| := abs_pos.mpr hη
  have : 2 / (2 * Real.pi * |η|) + 2 / (2 * Real.pi * |η|) ≤ 1 / |η| := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hηp]
    nlinarith [Real.pi_gt_three]
  linarith

noncomputable def Kc (C0 Cz : ℝ) : ℝ :=
  5 + (8.2 * (Real.log (96 * (58368 * C0 ^ 2 + 2 + 4)) + 5) + Cz) *
    (2 + 21 * (Real.log (58368 * C0 ^ 2 + 2) + 5) + 167) + 8 * (Real.log (58368 * C0 ^ 2 + 2) + 11)

lemma Kc_pos {C0 Cz : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz) : 0 < Kc C0 Cz := by
  unfold Kc
  have h1 : 0 ≤ Real.log (96 * (58368 * C0 ^ 2 + 2 + 4)) := Real.log_nonneg (by nlinarith)
  have h2 : 0 ≤ Real.log (58368 * C0 ^ 2 + 2) := Real.log_nonneg (by nlinarith)
  positivity

set_option maxHeartbeats 2000000 in

lemma bound_simplify {C0 Cz N c η q : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz) (hN : 16 ≤ N)
    (hc7 : |c| ≤ 7) (hsqc : Real.sqrt |c| ≤ 2.6 * Real.sqrt |η|) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    5 * Real.log N +
      (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
        Real.sqrt N + 2) + 4))) + Cz) *
      (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
        N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
      8 * (Real.log (q * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) ≤
    Kc C0 Cz * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  set K2 : ℝ := 58368 * C0 ^ 2 + 2 with hK2
  set a1 : ℝ := Real.log (96 * (K2 + 4)) with ha1
  set a2 : ℝ := Real.log K2 with ha2
  have hK2_1 : 1 ≤ K2 := by nlinarith
  have ha2_0 : 0 ≤ a2 := Real.log_nonneg hK2_1
  have ha1_0 : 0 ≤ a1 := Real.log_nonneg (by nlinarith)
  set P : ℝ := 8.2 * (a1 + 5) + Cz with hP
  have hP0 : 0 ≤ P := by positivity
  have hKc : Kc C0 Cz = 5 + P * (2 + 21 * (a2 + 5) + 167) + 8 * (a2 + 11) := by
    simp only [Kc, hP, ha1, ha2, hK2]
  rw [hKc]
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ N := by have := Real.exp_one_lt_d9; linarith
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hsN : 1 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
  have hsηN : 0 ≤ Real.sqrt |η| * N := mul_nonneg (Real.sqrt_nonneg _) hN0.le
  set X := Real.sqrt N + Real.sqrt |η| * N with hX
  have hX1 : 1 ≤ X := by linarith
  set T := 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2 with hT
  have hN4one : 1 ≤ N ^ 4 := one_le_pow₀ (by linarith)
  have hN4 : N ^ 3 * Real.sqrt N ≤ N ^ 4 := by
    have : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left hN0.le]; nlinarith
    calc N ^ 3 * Real.sqrt N ≤ N ^ 3 * N := by gcongr
      _ = N ^ 4 := by ring
  have hc3 : (1 + |c|) ^ 3 ≤ 512 := by
    have h8 : 1 + |c| ≤ 8 := by linarith
    calc (1 + |c|) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) h8 3
      _ = 512 := by norm_num
  have hA0 : 0 ≤ 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by positivity
  have hTle : T ≤ K2 * N ^ 4 := by
    have h1 : 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N ≤ 114 * C0 ^ 2 * 512 * N ^ 4 := by
      have hm := mul_le_mul hc3 hN4 (by positivity) (by norm_num)
      have hC : 0 ≤ 114 * C0 ^ 2 := by positivity
      calc 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N
          = 114 * C0 ^ 2 * ((1 + |c|) ^ 3 * (N ^ 3 * Real.sqrt N)) := by ring
        _ ≤ 114 * C0 ^ 2 * (512 * N ^ 4) := mul_le_mul_of_nonneg_left hm hC
        _ = 114 * C0 ^ 2 * 512 * N ^ 4 := by ring
    rw [hT, hK2]; nlinarith
  have hT2 : 2 ≤ T := by rw [hT]; linarith
  have hlogT : Real.log T ≤ a2 + 4 * L := by
    have := Real.log_le_log (by linarith) hTle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have hlog96 : Real.log (96 * q * (T + 4)) ≤ (a1 + 5) * L := by
    have hle : 96 * q * (T + 4) ≤ 96 * (K2 + 4) * N ^ 5 := by
      have h1 : T + 4 ≤ (K2 + 4) * N ^ 4 := by nlinarith
      have h2 : 96 * q * (T + 4) ≤ 96 * N * ((K2 + 4) * N ^ 4) :=
        mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      calc 96 * q * (T + 4) ≤ 96 * N * ((K2 + 4) * N ^ 4) := h2
        _ = 96 * (K2 + 4) * N ^ 5 := by ring
    have hr : Real.log (96 * (K2 + 4) * N ^ 5) = a1 + 5 * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by positivity) hle
    rw [hr] at this
    have : a1 + 5 * L ≤ (a1 + 5) * L := by nlinarith
    linarith
  have hlogqT : Real.log (q * T) + 6 ≤ (a2 + 11) * L := by
    have hle : q * T ≤ K2 * N ^ 5 := by
      have := mul_le_mul hqN hTle (by linarith) hN0.le
      calc q * T ≤ N * (K2 * N ^ 4) := this
        _ = K2 * N ^ 5 := by ring
    have hr : Real.log (K2 * N ^ 5) = a2 + 5 * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by positivity) hle
    rw [hr] at this
    have : a2 + 5 * L + 6 ≤ (a2 + 11) * L := by nlinarith
    linarith
  have hcnt : 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz ≤ P * L := by
    rw [hP]; nlinarith
  have hsum2 : 2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N ≤
      (2 + 21 * (a2 + 5) + 167) * L * X := by
    have h1 : 1 + Real.log T ≤ (a2 + 5) * L := by nlinarith
    have e1 : 2 * Real.sqrt N ≤ 2 * L * Real.sqrt N := by nlinarith
    have e2 : 21 * Real.sqrt N * (1 + Real.log T) ≤ 21 * (a2 + 5) * L * Real.sqrt N := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
      linarith
    have e3 : 64 * Real.sqrt |c| * N ≤ 167 * L * (Real.sqrt |η| * N) := by
      have h1 : 64 * Real.sqrt |c| * N ≤ 64 * (2.6 * Real.sqrt |η|) * N := by
        have := mul_le_mul_of_nonneg_left hsqc (by norm_num : (0 : ℝ) ≤ 64)
        exact mul_le_mul_of_nonneg_right this hN0.le
      have h2 : Real.sqrt |η| * N * 1 ≤ Real.sqrt |η| * N * L := mul_le_mul_of_nonneg_left hL1 hsηN
      linarith
    have : (2 + 21 * (a2 + 5) + 167) * L * X = (2 * L * Real.sqrt N + 21 * (a2 + 5) * L * Real.sqrt N) +
        167 * L * (Real.sqrt |η| * N) + (2 * L + 21 * (a2 + 5) * L) * (Real.sqrt |η| * N) +
        167 * L * Real.sqrt N := by rw [hX]; ring
    rw [this]
    have : 0 ≤ (2 * L + 21 * (a2 + 5) * L) * (Real.sqrt |η| * N) := by positivity
    have : 0 ≤ 167 * L * Real.sqrt N := by positivity
    linarith
  have e1 : 5 * L ≤ 5 * L ^ 2 * X := by nlinarith
  have e2 : (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
      (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N) ≤
      P * L * ((2 + 21 * (a2 + 5) + 167) * L * X) := by
    have h0 : 0 ≤ 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
      have : 0 ≤ Real.log (96 * q * (T + 4)) := Real.log_nonneg (by nlinarith)
      positivity
    have hlT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hnn : 0 ≤ 2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N := by
      exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
        (by positivity)
    exact mul_le_mul hcnt hsum2 hnn (by positivity)
  have e3 : 8 * (Real.log (q * T) + 6) ≤ 8 * (a2 + 11) * L ^ 2 * X := by
    have : 8 * (Real.log (q * T) + 6) ≤ 8 * ((a2 + 11) * L) := by linarith
    have h2 : (a2 + 11) * L ≤ (a2 + 11) * L ^ 2 * X := by
      have : L ≤ L ^ 2 * X := by nlinarith
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
    linarith
  have : P * L * ((2 + 21 * (a2 + 5) + 167) * L * X) = P * (2 + 21 * (a2 + 5) + 167) * L ^ 2 * X := by ring
  rw [this] at e2
  have : (5 + P * (2 + 21 * (a2 + 5) + 167) + 8 * (a2 + 11)) * L ^ 2 * X =
      5 * L ^ 2 * X + P * (2 + 21 * (a2 + 5) + 167) * L ^ 2 * X + 8 * (a2 + 11) * L ^ 2 * X := by ring
  rw [this]
  linarith

theorem twisted_prim_of {C0 Cz : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz)
    (hB : ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6)) :
    ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        (2 * Kc C0 Cz) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  intro N H η hH hN hN16 hη q _ χ hχ hqN M hM
  have hH0 : 0 < H := by linarith
  have hc7 : |2 * Real.pi * η| ≤ 7 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := Real.pi_lt_d2
    have := abs_nonneg η
    nlinarith
  have hsqc : Real.sqrt |2 * Real.pi * η| ≤ 2.6 * Real.sqrt |η| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2
    nlinarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hone : ∀ θ : ℝ, ‖GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) θ) -
      (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) θ) 1 else 0)‖ ≤
      Kc C0 Cz * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := fun θ =>
    (hB N H (2 * Real.pi * η) θ hH hN q χ hχ).trans (bound_simplify hC1 hCz hN16 hc7 hsqc hq1 hqN)
  have hcomb : (∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0) =
      (GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) 0) -
        (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) 0) 1 else 0)) +
      Complex.I * (GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) (Real.pi / 2)) -
        (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) (Real.pi / 2)) 1
          else 0)) := by
    rw [sum_exo_eq χ hH0 M hM]; unfold Wm; split_ifs <;> ring
  rw [hcomb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have a := hone 0
  have b := hone (Real.pi / 2)
  linarith

theorem twisted_prim
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨C0, Cz, hC1, hCz, hB⟩ := char_twist_bound hGRH
  exact ⟨2 * Kc C0 Cz, by have := Kc_pos hC1 hCz; positivity, twisted_prim_of hC1 hCz hB⟩

lemma exo_eq_ex (t : ℝ) : exo t = TwistedGRHResidue.ex t := rfl

lemma norm_vM (n : ℕ) : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma vM_le_log {n N : ℕ} (hn : n < N) : ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn.le)

lemma sharp_smooth {N : ℕ} {Hw : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n) -
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n‖ ≤
      (Hw + 1) * Real.log N := by
  have hH0 : 0 < Hw := by linarith
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n‖ ≤
      if (N : ℝ) - Hw < n then Real.log N else 0 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have heq : ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((1 - wt N Hw n : ℝ) : ℂ) * g n) := by
      push_cast; ring
    rw [heq, norm_mul, norm_vM, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - wt N Hw n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [wt_nonneg N Hw n, wt_le_one N Hw n]
    split_ifs with h
    · calc ArithmeticFunction.vonMangoldt n * (|1 - wt N Hw n| * ‖g n‖)
          ≤ ArithmeticFunction.vonMangoldt n * (1 * 1) := by
            apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul h1 (hg n) (norm_nonneg _) zero_le_one
        _ ≤ Real.log N := by rw [mul_one, mul_one]; exact vM_le_log hnN
    · push_neg at h
      rcases lt_or_ge n 2 with h2 | h2
      · interval_cases n <;> simp
      · rw [wt_eq_one hH0 (by exact_mod_cast h2) h]; simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  apply mul_le_mul_of_nonneg_right _ hlog

  have hsub : (Finset.range N).filter (fun n : ℕ => (N : ℝ) - Hw < n) ⊆
      Finset.Ico (N - ⌈Hw⌉₊) N := by
    intro n hn
    obtain ⟨hnN, hlt⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Ico]
    refine ⟨?_, Finset.mem_range.mp hnN⟩
    have : (N : ℝ) - ⌈Hw⌉₊ < n := lt_of_le_of_lt (by linarith [Nat.le_ceil Hw]) hlt
    have : N < n + ⌈Hw⌉₊ := by exact_mod_cast (show (N : ℝ) < n + ⌈Hw⌉₊ by linarith)
    omega
  calc (((Finset.range N).filter (fun n : ℕ => (N : ℝ) - Hw < n)).card : ℝ)
      ≤ (Finset.Ico (N - ⌈Hw⌉₊) N).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ⌈Hw⌉₊ := by rw [Nat.card_Ico]; exact_mod_cast (by omega : N - (N - ⌈Hw⌉₊) ≤ ⌈Hw⌉₊)
    _ ≤ Hw + 1 := (Nat.ceil_lt_add_one hH0.le).le

lemma decomp {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (B Bm : ℝ) (hB0 : 0 ≤ B)
    (hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤ B)
    (hmean : ‖∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ Bm) :
    ‖∑ n ∈ Finset.range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      (Real.sqrt q.totient * B + Bm / q.totient) + (Real.log q / Real.log 2) * Real.log M := by
  classical
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => n.Coprime q)]
  have hNC : ‖∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 M)
    rw [norm_mul, norm_mul, TwistedGRHResidue.norm_ex, mul_one, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg n)
  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((Finset.range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n with hA
  set e : ZMod q → ℂ := fun r => TwistedGRHResidue.ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α) =
        ∑ r ∈ Finset.univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
      (t := Finset.univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, TwistedGRHResidue.ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
  have hchar' : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
        (t := Finset.univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n =
          ∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : n.Coprime q
      · rw [if_pos hc]; ring
      · rw [if_neg hc, MulChar.map_nonunit χ (hnotunit n hc)]; ring
    rw [h1, h2]
    exact hchar χ hχ
  have hU := TwistedGRHResidue.mean_bound A e (fun r _ => TwistedGRHResidue.norm_ex _) B hB0 hchar'
  have hram : ‖∑ r ∈ Finset.univ.filter IsUnit, e r‖ ≤ 1 := by
    rw [he]; exact TwistedGRHResidue.ramanujan_units_norm_le_one a ha
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hmeanA : ‖(∑ r ∈ Finset.univ.filter IsUnit, A r) / (q.totient : ℂ)‖ ≤ Bm / q.totient := by
    have h1 : ∑ r ∈ Finset.univ.filter IsUnit, A r =
        ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
      rw [hA]
      refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
    rw [h1, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hmean hφpos.le
  have hcop : ‖∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        Real.sqrt q.totient * B + Bm / q.totient := by
    rw [hunit]
    refine hU.trans (add_le_add le_rfl ?_)
    have hBm0 : 0 ≤ Bm / q.totient := (norm_nonneg _).trans hmeanA
    calc _ ≤ (Bm / q.totient) * 1 := mul_le_mul hmeanA hram (norm_nonneg _) hBm0
      _ = _ := mul_one _
  exact (norm_add_le _ _).trans (add_le_add hcop hNC)

lemma prim_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n) -
      ∑ n ∈ Finset.range M, (χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤
      (Real.log q / Real.log 2) * Real.log M := by
  classical
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.range M,
      (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n -
      (χ.primitiveCharacter (n : ZMod χ.conductor) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n =
      if n.Coprime q then 0 else
        -((χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n) := by
    intro n _
    by_cases hc : n.Coprime q
    · rw [if_pos hc]
      have hco : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      have h := χ.primitiveCharacter_apply_of_isCoprime hco
      simp only [Int.cast_natCast] at h
      rw [h]; ring
    · rw [if_neg hc, MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime n q).mp hu))]
      ring
  rw [Finset.sum_congr rfl hpt]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (TwistedGRHResidue.nonunit_part_le hq1 M)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hc : n.Coprime q
  · rw [if_pos hc, if_neg (not_not.mpr hc), norm_zero]
  · rw [if_neg hc, if_pos hc, norm_neg, norm_mul, norm_mul, norm_vM]
    calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ArithmeticFunction.vonMangoldt n * ‖g n‖
        ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _)
            ArithmeticFunction.vonMangoldt_nonneg) (hg n) (norm_nonneg _)
            (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := by ring

def TP (K : ℝ) : Prop := ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)

lemma norm_wexo_le (N Hw η : ℝ) (n : ℕ) : ‖((wt N Hw n : ℝ) : ℂ) * exo (n * η)‖ ≤ 1 := by
  rw [norm_mul, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg _ _ _)]
  exact wt_le_one _ _ _

lemma char_bound_all {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hqN : q ≤ N) :
    ‖∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N Hw n : ℝ) : ℂ) * exo (n * η))‖ ≤
      K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hdq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη χ.conductor χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive (by exact_mod_cast hdq.trans hqN) N le_rfl
  rw [if_neg hc1, sub_zero] at h1
  have e1 : ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) :=
    Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  rw [e1] at h1
  have h2 := prim_diff χ N (fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η))
    (fun n => norm_wexo_le N Hw η n)
  set X := ∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N Hw n : ℝ) : ℂ) * exo (n * η))
  set Y := ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))
  calc ‖X‖ = ‖(X - Y) + Y‖ := by rw [sub_add_cancel]
    _ ≤ ‖X - Y‖ + ‖Y‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma mean_part {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq1 : 1 ≤ q) :
    ‖∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))‖ ≤
      ‖Wm N Hw η‖ + K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  classical
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη 1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one) (by exact_mod_cast (show 1 ≤ N by omega)) N le_rfl
  rw [if_pos rfl] at h1
  have e1 : ∑ n ∈ Finset.range N, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_assoc]
  rw [e1] at h1
  set f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => n.Coprime q) f
  have hNC : ‖∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n‖ ≤
      (Real.log q / Real.log 2) * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 N)
    rw [hf]; dsimp only
    rw [norm_mul, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_wexo_le N Hw η n)
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q), f n
  set Sn := ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n
  set Sa := ∑ n ∈ Finset.range N, f n
  have hSc : Sc = (Sa - Wm N Hw η) + Wm N Hw η - Sn := by rw [← hsplit]; ring
  rw [hSc]
  calc ‖(Sa - Wm N Hw η) + Wm N Hw η - Sn‖ ≤ ‖Sa - Wm N Hw η‖ + ‖Wm N Hw η‖ + ‖Sn‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma final_numeric {K L φ rφ sq c W E0 T Hw : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hφ : 1 ≤ φ)
    (hrφ0 : 0 ≤ rφ) (hrφ : rφ ≤ sq) (hsqφ : sq ≤ 3 / 2 * φ) (hc0 : 0 ≤ c) (hc : c ≤ 2 * L)
    (hW0 : 0 ≤ W) (hW : W ≤ 2 * T * sq) (hE0 : 0 ≤ E0) (hE : sq * E0 ≤ 2 * T) (hsqT : sq ≤ T)
    (hT1 : 1 ≤ T) (hHw : Hw + 1 ≤ T) (hsq1 : 1 ≤ sq) :
    (Hw + 1) * L + ((rφ * (K * L ^ 2 * E0 + c * L) + (W + K * L ^ 2 * E0 + c * L) / φ) + c * L) ≤
      (4 * K + 10) * L ^ 2 * T := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL21 : 1 ≤ L ^ 2 := by nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hφ0 : 0 < φ := by linarith
  have hKL : 0 ≤ K * L ^ 2 := by positivity
  have hcL : c * L ≤ 2 * L ^ 2 := by nlinarith
  have hcL0 : 0 ≤ c * L := mul_nonneg hc0 hL0
  have t1 : (Hw + 1) * L ≤ L ^ 2 * T := by
    calc (Hw + 1) * L ≤ T * L := mul_le_mul_of_nonneg_right hHw hL0
      _ ≤ T * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hT0
      _ = _ := by ring
  have hrE : rφ * E0 ≤ 2 * T := (mul_le_mul_of_nonneg_right hrφ hE0).trans hE
  have t2 : rφ * (K * L ^ 2 * E0) ≤ 2 * K * L ^ 2 * T := by
    calc rφ * (K * L ^ 2 * E0) = K * L ^ 2 * (rφ * E0) := by ring
      _ ≤ K * L ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hrE hKL
      _ = _ := by ring
  have t3 : rφ * (c * L) ≤ 2 * L ^ 2 * T := by
    calc rφ * (c * L) ≤ T * (2 * L ^ 2) := mul_le_mul (hrφ.trans hsqT) hcL hcL0 hT0
      _ = _ := by ring
  have t4 : W / φ ≤ 3 * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : W ≤ 3 * T * φ := by
      calc W ≤ 2 * T * sq := hW
        _ ≤ 2 * T * (3 / 2 * φ) := mul_le_mul_of_nonneg_left hsqφ (by linarith)
        _ = 3 * T * φ := by ring
    have h2 : 3 * T * φ ≤ 3 * L ^ 2 * T * φ := by
      have : 0 ≤ 3 * T * φ := by positivity
      nlinarith
    linarith
  have hE' : E0 ≤ 2 * T := (le_mul_of_one_le_left hE0 hsq1).trans hE
  have t5 : (K * L ^ 2 * E0) / φ ≤ 2 * K * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : K * L ^ 2 * E0 ≤ K * L ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hE' hKL
    have h2 : K * L ^ 2 * (2 * T) ≤ K * L ^ 2 * (2 * T) * φ := le_mul_of_one_le_right (by positivity) hφ
    linarith
  have t6 : (c * L) / φ ≤ 2 * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : c * L ≤ 2 * L ^ 2 * T := hcL.trans (le_mul_of_one_le_right (by positivity) hT1)
    have h2 : 2 * L ^ 2 * T ≤ 2 * L ^ 2 * T * φ := le_mul_of_one_le_right (by positivity) hφ
    linarith
  have t7 : c * L ≤ 2 * L ^ 2 * T := hcL.trans (le_mul_of_one_le_right (by positivity) hT1)
  have hsplit : (W + K * L ^ 2 * E0 + c * L) / φ = W / φ + (K * L ^ 2 * E0) / φ + (c * L) / φ := by
    ring
  rw [hsplit, mul_add]
  have t8 : L ^ 2 * T ≤ L ^ 2 * T := le_rfl
  nlinarith [t1, t2, t3, t4, t5, t6, t7]

lemma log_ge_one_of_16 {N : ℝ} (hN : 16 ≤ N) : 1 ≤ Real.log N := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

set_option maxHeartbeats 1000000 in

theorem main_bound {K : ℝ} (hK : 0 < K) (hb : TP K) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N)
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (ha : a.natAbs.Coprime q)
    (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * K + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set η := β - a / q with hη
  set Mx := max (q : ℝ) (q * N * |η|) with hMx
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0R : (0 : ℝ) < q := by linarith
  have hqNR : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hqN
  have hqleN : q ≤ N := le_trans (Nat.le_self_pow two_ne_zero q) hqN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hqs : (q : ℝ) ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hqNR
    rwa [Real.sqrt_sq hq0R.le] at h
  have hη0 : 0 ≤ |η| := abs_nonneg _
  have hqη : (q : ℝ) * N * |η| ≤ Real.sqrt N := by
    have h1 := mul_le_mul_of_nonneg_left hβ (le_of_lt (show (0 : ℝ) < q * N by positivity))
    have h2 : (q : ℝ) * N * (1 / (q * Real.sqrt N)) = Real.sqrt N := by
      field_simp
      linarith [hsN]
    linarith
  have hqηs : (q : ℝ) * |η| * Real.sqrt N ≤ 1 := by
    have h : ((q : ℝ) * |η| * Real.sqrt N) * Real.sqrt N ≤ 1 * Real.sqrt N := by
      have : ((q : ℝ) * |η| * Real.sqrt N) * Real.sqrt N = q * N * |η| := by
        rw [mul_assoc, hsN]; ring
      linarith
    exact le_of_mul_le_mul_right h hsN0
  have hη1 : |η| ≤ 1 := by
    have : (q : ℝ) * |η| * Real.sqrt N ≥ 1 * |η| * 1 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hq1R hη0) (by linarith) zero_le_one
        (by positivity)
    linarith
  have hMx1 : 1 ≤ Mx := le_max_of_le_left hq1R
  have hMx0 : 0 < Mx := by linarith
  have hMxs : Mx ≤ Real.sqrt N := max_le hqs hqη
  have hqMx : (q : ℝ) * Mx ≤ N := by
    calc (q : ℝ) * Mx ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul hqs hMxs hMx0.le hsN0.le
      _ = N := hsN
  have hηMx : (q : ℝ) * |η| * Mx ≤ 1 := by
    calc (q : ℝ) * |η| * Mx ≤ (q : ℝ) * |η| * Real.sqrt N :=
          mul_le_mul_of_nonneg_left hMxs (by positivity)
      _ ≤ 1 := hqηs
  set rM := Real.sqrt Mx with hrM
  have hrM0 : 0 < rM := Real.sqrt_pos.mpr hMx0
  have hrMM : rM * rM = Mx := Real.mul_self_sqrt hMx0.le
  have hrM1 : 1 ≤ rM := by rw [hrM, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMx1
  have hrMle : rM ≤ Mx := by nlinarith
  set T := (N : ℝ) / rM with hT
  have hTs : Real.sqrt N ≤ T := by
    rw [hT, le_div_iff₀ hrM0]
    calc Real.sqrt N * rM ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (hrMle.trans hMxs) hsN0.le
      _ = N := hsN
  have hTN : T ≤ N := by
    rw [hT, div_le_iff₀ hrM0]; nlinarith
  have hT4 : 4 ≤ T := hsN4.trans hTs
  set rq := Real.sqrt q with hsq
  have hsq0 : 0 ≤ rq := Real.sqrt_nonneg _
  have hrqrq : rq * rq = q := Real.mul_self_sqrt hq0R.le
  have hsq1 : 1 ≤ rq := by rw [hsq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1R

  have hsqrM : rq * rM ≤ Real.sqrt N := by
    rw [hsq, hrM, ← Real.sqrt_mul hq0R.le]
    exact Real.sqrt_le_sqrt (hqMx.trans (by nlinarith))
  have hsqT : rq ≤ T := by
    rw [hT, le_div_iff₀ hrM0]
    have : Real.sqrt N ≤ N := by nlinarith
    linarith
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hE00 : 0 ≤ E0 := by positivity
  have hE : rq * E0 ≤ 2 * T := by
    have h1 : rq * Real.sqrt N ≤ T := by
      rw [hT, le_div_iff₀ hrM0]
      calc rq * Real.sqrt N * rM = (rq * rM) * Real.sqrt N := by ring
        _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hsqrM hsN0.le
        _ = N := hsN
    have h2 : rq * (Real.sqrt |η| * N) ≤ T := by
      rw [hT, le_div_iff₀ hrM0]
      have h3 : rq * Real.sqrt |η| * rM ≤ 1 := by
        rw [hsq, hrM, ← Real.sqrt_mul hq0R.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hηMx
      calc rq * (Real.sqrt |η| * N) * rM = (rq * Real.sqrt |η| * rM) * N := by ring
        _ ≤ 1 * N := mul_le_mul_of_nonneg_right h3 hN0.le
        _ = N := one_mul _
    rw [hE0, mul_add]; linarith

  set Hw := T / 2 with hHw
  have hHw1 : 1 ≤ Hw := by rw [hHw]; linarith
  have hHwN : 2 + Hw ≤ (N : ℝ) := by rw [hHw]; linarith
  have hHwT : Hw + 1 ≤ T := by rw [hHw]; linarith

  set φ : ℝ := (q.totient : ℝ) with hφ
  have hφ1 : 1 ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : φ ≤ q := by rw [hφ]; exact_mod_cast Nat.totient_le q
  have hrφ : Real.sqrt φ ≤ rq := Real.sqrt_le_sqrt hφq
  have hsqφ : rq ≤ 3 / 2 * φ := by
    have h := TwistedGRHResidue.le_two_mul_totient_sq q
    rw [← hφ] at h
    have h2 : (q : ℝ) ≤ (3 / 2 * φ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3

  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set c := Real.log q / Real.log 2 with hc
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc0 : 0 ≤ c := div_nonneg hlogq0 (by linarith)
  have hc2 : c ≤ 2 * L := by
    have h1 : Real.log q ≤ L := Real.log_le_log hq0R (by exact_mod_cast hqleN)
    rw [hc, div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring

  set W := ‖Wm N Hw η‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  have hWb : W ≤ 2 * T * rq := by
    have hsq2 : W * W * Mx ≤ (2 * N) * (2 * N) * q := by
      rcases le_or_gt (N * |η|) 1 with hsmall | hbig
      · have hMq : Mx = q := by
          rw [hMx]; apply max_eq_left
          calc (q : ℝ) * N * |η| = q * (N * |η|) := by ring
            _ ≤ q * 1 := mul_le_mul_of_nonneg_left hsmall hq0R.le
            _ = q := mul_one _
        rw [hMq]
        have h1 : W ≤ 2 * N := norm_Wm_le (by linarith) (by linarith)
        have : W * W ≤ (2 * N) * (2 * N) := mul_le_mul h1 h1 hW0 (by linarith)
        exact mul_le_mul_of_nonneg_right this hq0R.le
      · have hηne : η ≠ 0 := by
          intro h; rw [h, abs_zero, mul_zero] at hbig; linarith
        have hηpos : 0 < |η| := abs_pos.mpr hηne
        have hMq : Mx = q * N * |η| := by
          rw [hMx]; apply max_eq_right
          calc (q : ℝ) = q * 1 := (mul_one _).symm
            _ ≤ q * (N * |η|) := mul_le_mul_of_nonneg_left hbig.le hq0R.le
            _ = q * N * |η| := by ring
        rw [hMq]
        have h1 : W ≤ 1 / |η| := norm_Wm_le_inv (by linarith) (by linarith) hηne
        have h1' : W * |η| ≤ 1 := by rwa [le_div_iff₀ hηpos] at h1
        have h2 : W ≤ N := by
          have : 1 / |η| < N := by rw [div_lt_iff₀ hηpos]; linarith
          linarith
        calc W * W * (q * N * |η|) = W * (W * |η|) * (q * N) := by ring
          _ ≤ N * 1 * (q * N) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul h2 h1' (by positivity) hN0.le
          _ ≤ 2 * N * (2 * N) * q := by nlinarith

    have hlhs : (W * rM) ^ 2 = W * W * Mx := by rw [mul_pow, pow_two, pow_two, hrMM]
    have hrhs : (2 * N * rq) ^ 2 = (2 * N) * (2 * N) * q := by
      rw [mul_pow, pow_two (2 * (N : ℝ)), pow_two rq, hrqrq]
    have h3 : W * rM ≤ 2 * N * rq := by
      have h4 : (W * rM) ^ 2 ≤ (2 * N * rq) ^ 2 := by rw [hlhs, hrhs]; exact hsq2
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
    rw [hT, show 2 * ((N : ℝ) / rM) * rq = (2 * N * rq) / rM by ring, le_div_iff₀ hrM0]
    linarith

  have hsharp := sharp_smooth hHw1 hHwN (fun n => TwistedGRHResidue.ex (n * β)) (fun n => le_of_eq (TwistedGRHResidue.norm_ex _))
  have hSw : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N Hw n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (n : ℝ) * β = n * η + n * ((a : ℝ) / (q : ℝ)) := by rw [hη]; ring
    rw [this, TwistedGRHResidue.ex_add, exo_eq_ex]; ring
  rw [hSw] at hsharp
  have hdec := decomp a ha N (fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η))
    (fun n => norm_wexo_le N Hw η n)
    (K * L ^ 2 * E0 + c * L) (W + K * L ^ 2 * E0 + c * L) (by positivity)
    (fun χ hχ => char_bound_all hb hHw1 hHwN h16 hη1 χ hχ hqleN)
    (mean_part hb hHw1 hHwN h16 hη1 hq)
  set S := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)
  set Sw := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))
  have hnum := final_numeric (K := K) (L := L) (φ := φ) (rφ := Real.sqrt φ) (sq := rq) (c := c)
    (W := W) (E0 := E0) (T := T) (Hw := Hw) hK.le hL1 hφ1 (Real.sqrt_nonneg _) hrφ hsqφ hc0 hc2
    hW0 hWb hE00 hE hsqT (by linarith) hHwT hsq1
  calc ‖S‖ = ‖(S - Sw) + Sw‖ := by rw [sub_add_cancel]
    _ ≤ ‖S - Sw‖ + ‖Sw‖ := norm_add_le _ _
    _ ≤ (Hw + 1) * L + ((Real.sqrt φ * (K * L ^ 2 * E0 + c * L) +
          (W + K * L ^ 2 * E0 + c * L) / φ) + c * L) := add_le_add hsharp hdec
    _ ≤ (4 * K + 10) * L ^ 2 * T := hnum

def GRHH : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0

theorem eps_bound (hGRH : GRHH) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (N q : ℕ), N0 ≤ N → ∀ (a : ℤ) (β : ℝ), 0 < q → q ^ 2 ≤ N →
      a.natAbs.Coprime q → |β - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt N) →
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤
        (N : ℝ) ^ ε * N / Real.sqrt (max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|)) ∧
      2 * ‖∑ n ∈ (Finset.range N).filter (fun n => Nat.Prime n),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤
        (N : ℝ) ^ ε * N / Real.sqrt (max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|)) := by
  obtain ⟨K, hK, hb⟩ := twisted_prim hGRH
  obtain ⟨N1, hN1⟩ := TwistedGRHResidue.log_sq_absorb_gen (2 * (4 * K + 10) + 4) (by positivity) ε hε
  refine ⟨N1 + 16, fun N q hN a β hq hqN hcop hβ => ?_⟩
  have h16 : 16 ≤ N := le_trans (Nat.le_add_left _ _) hN
  have hN1R : (N1 : ℝ) ≤ N := by
    have : N1 ≤ N := le_trans (Nat.le_add_right _ _) hN
    exact_mod_cast this
  have habs := hN1 N hN1R
  have hmain := main_bound hK hb a β h16 hq hqN hcop hβ
  set Mx := max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|) with hMx
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0R : (0 : ℝ) < q := by linarith
  have hqleN : q ≤ N := le_trans (Nat.le_self_pow two_ne_zero q) hqN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsNN : Real.sqrt N ≤ N := by nlinarith
  have hqη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ Real.sqrt N := by
    have h1 := mul_le_mul_of_nonneg_left hβ (le_of_lt (show (0 : ℝ) < q * N by positivity))
    have h2 : (q : ℝ) * N * (1 / (q * Real.sqrt N)) = Real.sqrt N := by
      field_simp
      linarith [hsN]
    linarith
  have hMx1 : 1 ≤ Mx := le_max_of_le_left hq1R
  have hMxN : Mx ≤ N := max_le (by exact_mod_cast hqleN) (hqη.trans hsNN)
  have hrM0 : 0 < Real.sqrt Mx := Real.sqrt_pos.mpr (by linarith)
  set P := (N : ℝ) / Real.sqrt Mx with hP
  have hP0 : 0 ≤ P := by positivity
  have hsP : Real.sqrt N ≤ P := by
    rw [hP, le_div_iff₀ hrM0]
    calc Real.sqrt N * Real.sqrt Mx ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMxN) hsN0.le
      _ = N := hsN
  have hL1 := log_ge_one_of_16 hNR
  set L := Real.log N with hL
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hC : (4 * K + 10) * L ^ 2 ≤ (2 * (4 * K + 10) + 4) * L ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
  have hfin : (N : ℝ) ^ ε * N / Real.sqrt Mx = (N : ℝ) ^ ε * P := by rw [hP]; ring
  rw [hfin]
  constructor
  · calc _ ≤ (4 * K + 10) * L ^ 2 * P := hmain
      _ ≤ (2 * (4 * K + 10) + 4) * L ^ 2 * P := mul_le_mul_of_nonneg_right hC hP0
      _ ≤ (N : ℝ) ^ ε * P := mul_le_mul_of_nonneg_right habs hP0
  · have hpr := TwistedGRHResidue.prime_sum_norm_le N _ (fun n => TwistedGRHResidue.norm_term_le n β)
    have h3 : 2 * Real.sqrt N * L ≤ 2 * L ^ 2 * P := by
      have := mul_le_mul hL2 hsP hsN0.le (sq_nonneg L)
      nlinarith
    have hmain' : ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤ (4 * K + 10) * L ^ 2 * P := hmain
    calc _ ≤ 2 * ((4 * K + 10) * L ^ 2 * P + 2 * Real.sqrt N * L) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
      _ ≤ (2 * (4 * K + 10) + 4) * L ^ 2 * P := by nlinarith
      _ ≤ (N : ℝ) ^ ε * P := mul_le_mul_of_nonneg_right habs hP0

theorem exists_TP (hGRH : GRHH) : ∃ K : ℝ, 0 < K ∧ TP K := twisted_prim hGRH

lemma norm_chi_exo_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (η : ℝ) (n : ℕ) :
    ‖χ (n : ZMod q) * exo (n * η)‖ ≤ 1 := by
  rw [norm_mul, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one]
  exact DirichletCharacter.norm_le_one _ _

theorem sharp_twisted_bound_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ (K + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  intro N η h16 hη q _ χ hχ hqN
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set H := Real.sqrt (N : ℝ) with hHdef
  have hH1 : 1 ≤ H := by linarith
  have hHN : 2 + H ≤ (N : ℝ) := by nlinarith
  have h1 := char_bound_all hb hH1 hHN h16 hη χ hχ hqN
  have h2 := sharp_smooth hH1 hHN (fun n => χ (n : ZMod q) * exo (n * η))
    (fun n => norm_chi_exo_le χ η n)
  set A := ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      exo (n * η) with hA
  set B := ∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N H n : ℝ) : ℂ) * exo (n * η)) with hB
  have eA : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (χ (n : ZMod q) * exo (n * η)) = A :=
    Finset.sum_congr rfl fun n _ => by ring
  have eB : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N H n : ℝ) : ℂ) * (χ (n : ZMod q) * exo (n * η)) = B :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [eA, eB] at h2
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc2 : Real.log q / Real.log 2 ≤ 2 * L := by
    have h1' : Real.log q ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast hqN)
    rw [div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1'
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hE0s : H ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0, hHdef]; linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hcL : Real.log q / Real.log 2 * L ≤ 2 * L ^ 2 * E0 := by
    have h3 : Real.log q / Real.log 2 * L ≤ 2 * L * L :=
      mul_le_mul_of_nonneg_right hc2 (by linarith)
    have h4 : 2 * L * L ≤ 2 * L ^ 2 * E0 := by
      have : 1 ≤ E0 := by linarith
      nlinarith
    linarith
  have hHL : (H + 1) * L ≤ 2 * L ^ 2 * E0 := by
    have h3 : (H + 1) * L ≤ (2 * H) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : (2 * H) * L ≤ 2 * L ^ 2 * E0 := by
      have : 0 ≤ H := by linarith
      nlinarith
    linarith
  calc ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    _ ≤ (H + 1) * L + (K * L ^ 2 * E0 + Real.log q / Real.log 2 * L) := add_le_add h2 h1
    _ ≤ (K + 4) * L ^ 2 * E0 := by nlinarith

theorem sharp_twisted_bound (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨K, hK, hb⟩ := twisted_prim hGRH
  exact ⟨K + 4, by linarith, sharp_twisted_bound_of hK hb⟩
end TwistedGRH
