import Mathlib

/- Original component Conjectures.Goldbach.KcShiftLem42DirichletMeanValue.
Source SHA256 d18e6c5f5b15533a495309525df0b1bf4788865caf9675efbeda8f2c60db8006; Git blob 82bcee852ceac9cc69e37558e1d5aa6078074d4d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace KcLem42

private lemma cpow_I_mul_eq_exp {u : ℕ} (hu : 1 ≤ u) (τ : ℝ) :
    (u : ℂ) ^ (Complex.I * (τ : ℂ)) =
      Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hu_pos.le]
  congr 1
  ring

private lemma integral_exp_I_mul_bound {a b ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤ 2 / |ξ| := by
  have hIξ : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) / (Complex.I * (ξ : ℂ)))
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => Complex.I * (ξ : ℂ) * (x : ℂ)) (Complex.I * (ξ : ℂ)) t := by
      simpa using h1.const_mul (Complex.I * (ξ : ℂ))
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (Complex.I * (ξ : ℂ))) t := h2.cexp
    simpa [mul_div_cancel_right₀ _ hIξ] using h3.div_const (Complex.I * (ξ : ℂ))
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, norm_div,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (b : ℂ) = ((ξ * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (ξ * b)
  have ha : ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (a : ℂ) = ((ξ * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (ξ * a)
  have htri : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) -
      Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ +
          ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hb, ha]; norm_num
  exact div_le_div_of_nonneg_right htri (abs_nonneg ξ)

private lemma log_diff_ge {u v : ℕ} {U : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (huU : (u : ℝ) ≤ U) (hvU : (v : ℝ) ≤ U) (huv : u ≠ v) :
    ((Nat.dist u v : ℕ) : ℝ) / U ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hU_pos : (0 : ℝ) < U := lt_of_lt_of_le hu_pos huU
  suffices hlt : ∀ {a b : ℕ}, 1 ≤ a → a < b → (b : ℝ) ≤ U →
      ((b - a : ℕ) : ℝ) / U ≤ Real.log (b : ℝ) - Real.log (a : ℝ) by
    rcases lt_or_gt_of_ne huv with h | h
    · have hle : Real.log (u : ℝ) ≤ Real.log (v : ℝ) :=
        Real.log_le_log hu_pos (by exact_mod_cast h.le)
      rw [abs_of_nonpos (by linarith), neg_sub, Nat.dist_eq_sub_of_le h.le]
      exact hlt hu1 h hvU
    · have hle : Real.log (v : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log hv_pos (by exact_mod_cast h.le)
      rw [abs_of_nonneg (by linarith), Nat.dist_eq_sub_of_le_right h.le]
      exact hlt hv1 h huU
  intro a b ha hab hbU
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog : 1 - ((b : ℝ) / (a : ℝ))⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne', inv_div] at hlog
  have h1 : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub hab.le]
    field_simp [hb_pos.ne']
  have h2 : ((b - a : ℕ) : ℝ) / U ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb_pos hbU
  linarith

private lemma sum_inv_cube_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 - 1 / (n : ℝ) by
    by_cases hN : N = 0
    · subst hN; simp
    · have h1 := h N (by omega)
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 3) ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      linarith

private lemma sum_inv_dist_cube_le {N u : ℕ} (hu : u ∈ Finset.Icc 1 N) :
    ∑ v ∈ (Finset.Icc 1 N).erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 4 := by
  let Slt := ((Finset.Icc 1 N).erase u).filter (fun v => v < u)
  let Sgt := ((Finset.Icc 1 N).erase u).filter (fun v => ¬ v < u)
  have hsplit : ∑ v ∈ (Finset.Icc 1 N).erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
      (∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3) +
      (∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlt_le : ∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 2 := by
    have heq : ∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
        ∑ k ∈ Slt.image (fun v => u - v), (1 : ℝ) / (k : ℝ) ^ 3 := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro v hv
        simp only [Slt, Finset.mem_filter] at hv
        rw [Nat.dist_eq_sub_of_le_right hv.2.le]
      · intro v1 hv1 v2 hv2 h
        have hv1' : v1 < u := (Finset.mem_filter.mp hv1).2
        have hv2' : v2 < u := (Finset.mem_filter.mp hv2).2
        dsimp only at h
        omega
    have hsub : Slt.image (fun v => u - v) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hv
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_cube_le N)
  have hgt_le : ∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 2 := by
    have heq : ∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
        ∑ k ∈ Sgt.image (fun v => v - u), (1 : ℝ) / (k : ℝ) ^ 3 := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro v hv
        simp only [Sgt, Finset.mem_filter, Finset.mem_erase] at hv
        rw [Nat.dist_eq_sub_of_le (by omega)]
      · intro v1 hv1 v2 hv2 h
        have hv1' : ¬ v1 < u := (Finset.mem_filter.mp hv1).2
        have hv2' : ¬ v2 < u := (Finset.mem_filter.mp hv2).2
        dsimp only at h
        omega
    have hsub : Sgt.image (fun v => v - u) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      simp only [Sgt, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hv
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_cube_le N)
  linarith

private noncomputable def kernelVal (T₀ T δ ξ : ℝ) : ℂ :=
  ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
    (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) *
    (∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) *
    (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))

private lemma kernelVal_zero {T₀ T δ : ℝ} (hδ : 0 < δ) :
    kernelVal T₀ T δ 0 = ((T + 4 * δ : ℝ) : ℂ) := by
  unfold kernelVal
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul, mul_one]
  push_cast
  have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  field_simp [hδne]
  ring

private lemma kernelVal_norm_le {T₀ T δ ξ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0) :
    ‖kernelVal T₀ T δ ξ‖ ≤ 2 / (δ ^ 2 * |ξ| ^ 3) := by
  unfold kernelVal
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * δ ^ 2))]
  have h1 := integral_exp_I_mul_bound (a := T₀ - 2 * δ) (b := T₀ + T + 2 * δ) hξ
  have h2 := integral_exp_I_mul_bound (a := -δ) (b := δ) hξ
  have hbd1 : (1 / (4 * δ ^ 2)) *
      ‖∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))‖ *
      ‖∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ *
      ‖∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤
      (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) := by
    gcongr
  have heq : (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) = 2 / (δ ^ 2 * |ξ| ^ 3) := by
    have hξa : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    field_simp [hδ.ne', hξa]
    ring
  linarith

private lemma triple_avg_ge {T₀ T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    (∫ τ in T₀..(T₀ + T), g τ) ≤
      (1 / (4 * δ ^ 2)) *
        ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
  have hinner : ∀ x ∈ Set.uIcc (-δ) δ, ∀ y ∈ Set.uIcc (-δ) δ,
      (∫ τ in T₀..(T₀ + T), g τ) ≤ ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    intro x hx y hy
    rw [Set.uIcc_of_le (by linarith)] at hx hy
    have hshift : (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) =
        ∫ τ in (T₀ - 2 * δ + (x + y))..(T₀ + T + 2 * δ + (x + y)), g τ := by
      have hfn : (fun s : ℝ => g (s + x + y)) = fun s : ℝ => g (s + (x + y)) := by
        ext s; ring_nf
      rw [hfn, intervalIntegral.integral_comp_add_right]
    rw [hshift]
    have hlo : T₀ - 2 * δ + (x + y) ≤ T₀ := by linarith [hx.2, hy.2]
    have hhi : T₀ + T ≤ T₀ + T + 2 * δ + (x + y) := by linarith [hx.1, hy.1]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) T₀)
      (hg_cont.intervalIntegrable (μ := volume) T₀ (T₀ + T))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) (T₀ + T))
      (hg_cont.intervalIntegrable (μ := volume) (T₀ + T) (T₀ + T + 2 * δ + (x + y)))
    have hnn1 : 0 ≤ ∫ τ in (T₀ - 2 * δ + (x + y))..T₀, g τ :=
      intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
    have hnn2 : 0 ≤ ∫ τ in (T₀ + T)..(T₀ + T + 2 * δ + (x + y)), g τ :=
      intervalIntegral.integral_nonneg hhi (fun t _ => hg_nn t)
    linarith
  let I0 := ∫ τ in T₀..(T₀ + T), g τ
  have hcont_xy : ∀ x : ℝ, Continuous (fun y : ℝ =>
      ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
    intro x
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hcont_x : Continuous (fun x : ℝ =>
      ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hstep1 : ∀ x ∈ Set.uIcc (-δ) δ,
      (2 * δ) * I0 ≤ ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    intro x hx
    have hconst : (2 * δ) * I0 = ∫ _y in (-δ)..δ, I0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) ((hcont_xy x).intervalIntegrable _ _)
    intro y hy
    exact hinner x hx y (by rw [Set.uIcc_of_le (by linarith)]; exact hy)
  have hstep2 : (4 * δ ^ 2) * I0 ≤
      ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    have hconst : (4 * δ ^ 2) * I0 = ∫ _x in (-δ)..δ, (2 * δ) * I0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hcont_x.intervalIntegrable _ _)
    intro x hx
    exact hstep1 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
  have hmul := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 1 / (4 * δ ^ 2))
  have hcancel : (1 / (4 * δ ^ 2)) * ((4 * δ ^ 2) * I0) = I0 := by
    field_simp [hδ.ne']
  linarith

private lemma triple_exp_integral (T₀ T δ ξ : ℝ) :
    ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
      (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
        Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ))) =
      kernelVal T₀ T δ ξ := by
  have hsplit : ∀ x y s : ℝ,
      Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) := by
    intro x y s
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  have hpull1 : (∫ y in (-δ)..δ,
      Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
        ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) =
      (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) *
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) :=
    intervalIntegral.integral_mul_const _ _
  simp_rw [hpull1, intervalIntegral.integral_mul_const]
  unfold kernelVal
  ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const (c := (0 : ℂ)))
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

end KcLem42

open KcLem42 in
theorem Conjectures.Goldbach.KcShiftLem42DirichletMeanValue :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (T₀ T U : ℝ), 0 ≤ T → 1 ≤ U → ∀ c : ℕ → ℂ,
      ∫ τ in Set.Icc T₀ (T₀ + T),
        ‖∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
        (T + C₃ * U) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2 := by
  refine ⟨12, by norm_num, ?_⟩
  intro T₀ T U hT hU c
  let N := Nat.floor U
  let I := Finset.Icc 1 N
  let F : ℝ → ℂ := fun τ => ∑ u ∈ I, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
  have hU_pos : (0 : ℝ) < U := by linarith
  have hIcc_eq : (∫ τ in Set.Icc T₀ (T₀ + T), ‖F τ‖ ^ 2) = ∫ τ in T₀..(T₀ + T), ‖F τ‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [hIcc_eq]
  have hF_eq : ∀ τ : ℝ, F τ =
      ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    intro τ
    apply Finset.sum_congr rfl
    intro u hu
    rw [cpow_I_mul_eq_exp (Finset.mem_Icc.mp hu).1]
  have hF_cont : Continuous (fun τ : ℝ => ‖F τ‖ ^ 2) := by
    have hFc : Continuous F := by
      have : F = fun τ : ℝ =>
          ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
        funext hF_eq
      rw [this]
      fun_prop
    exact (continuous_norm.comp hFc).pow 2
  have havg := triple_avg_ge (T₀ := T₀) hT hU_pos (fun τ => ‖F τ‖ ^ 2) hF_cont (fun _ => sq_nonneg _)
  have hexpand : ∀ t : ℝ, (‖F t‖ ^ 2 : ℝ) =
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))).re := by
    intro t
    have hnorm : (‖F t‖ ^ 2 : ℝ) = (F t * starRingEnd ℂ (F t)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm, hF_eq t, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj_exp]
    have hmul_exp : Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (c v) * Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))))
        = c u * starRingEnd ℂ (c v) *
          (Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hmul_exp]
  have hrhs_eq :
      (1 / (4 * U ^ 2)) *
        (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
    let term : ℕ → ℕ → ℝ → ℂ := fun u v t =>
      c u * starRingEnd ℂ (c v) *
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))
    have hre_s : ∀ x y : ℝ,
        (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
        (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x y
      simp_rw [hexpand]
      have hcs : Continuous (fun s : ℝ => ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcs.intervalIntegrable _ _)
    have hre_y : ∀ x : ℝ,
        (∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
        (∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x
      simp_rw [hre_s]
      have hcy : Continuous (fun y : ℝ =>
          ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcy.intervalIntegrable _ _)
    have hre_x :
        (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
        (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      simp_rw [hre_y]
      have hcx : Continuous (fun x : ℝ =>
          ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
            ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcx.intervalIntegrable _ _)
    rw [hre_x]
    have hmul_re : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := by
      intro r z; simp
    rw [hmul_re]
    congr 1
    have hsum_s : ∀ x y : ℝ,
        (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y) := by
      intro x y
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        intro v _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro u _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hsum_s]
    have hsum_y : ∀ x : ℝ,
        (∫ y in (-U)..U, ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y) := by
      intro x
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        intro v _
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
      · intro u _
        refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    simp_rw [hsum_y]
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [term]
        simp_rw [intervalIntegral.integral_const_mul]
        rw [← mul_assoc, mul_comm ((1 / (4 * U ^ 2) : ℝ) : ℂ) (c u * starRingEnd ℂ (c v)),
          mul_assoc, triple_exp_integral]
      · intro v _
        have hct : Continuous (fun x : ℝ =>
            ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    · intro u _
      refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
      have hct : Continuous (fun x : ℝ =>
          ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact hct.intervalIntegrable _ _
  have hbound :
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
      (T + 12 * U) * ∑ u ∈ I, ‖c u‖ ^ 2 := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hsplit_uv : ∀ u ∈ I,
        (∑ v ∈ I, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) =
        (T + 4 * U) * ‖c u‖ ^ 2 +
        ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
      intro u hu
      rw [← Finset.add_sum_erase I _ hu]
      congr 1
      rw [sub_self, kernelVal_zero hU_pos, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl hsplit_uv, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoff :
        (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
        8 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
      have hterm : ∀ u ∈ I, ∀ v ∈ I.erase u,
          (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
          U * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
        intro u hu v hv
        have hvI : v ∈ I := (Finset.mem_erase.mp hv).2
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
        have huU : (u : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hu).2) (Nat.floor_le hU_pos.le)
        have hvU : (v : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hvI).2) (Nat.floor_le hU_pos.le)
        have hdist_pos : (0 : ℝ) < ((Nat.dist u v : ℕ) : ℝ) := by
          exact_mod_cast Nat.dist_pos_of_ne huv
        have hlog_ge := log_diff_ge hu1 hv1 huU hvU huv
        have hξ_pos : 0 < |Real.log (u : ℝ) - Real.log (v : ℝ)| :=
          lt_of_lt_of_le (div_pos hdist_pos hU_pos) hlog_ge
        have hξ_ne : Real.log (u : ℝ) - Real.log (v : ℝ) ≠ 0 := abs_pos.mp hξ_pos
        have hk1 := kernelVal_norm_le (T₀ := T₀) (T := T) hU_pos hξ_ne
        have hk2 : 2 / (U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
            2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
          have hpow : (((Nat.dist u v : ℕ) : ℝ) / U) ^ 3 ≤
              |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 :=
            pow_le_pow_left₀ (by positivity) hlog_ge 3
          have hden : ((Nat.dist u v : ℕ) : ℝ) ^ 3 / U ≤
              U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 := by
            have := mul_le_mul_of_nonneg_left hpow (sq_nonneg U)
            have heq : U ^ 2 * (((Nat.dist u v : ℕ) : ℝ) / U) ^ 3 =
                ((Nat.dist u v : ℕ) : ℝ) ^ 3 / U := by
              field_simp [hU_pos.ne']
            linarith
          have h2 : 2 / (U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
              2 / (((Nat.dist u v : ℕ) : ℝ) ^ 3 / U) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          have heq2 : 2 / (((Nat.dist u v : ℕ) : ℝ) ^ 3 / U) =
              2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
            field_simp [hU_pos.ne', hdist_pos.ne']
          linarith
        have hre_le : (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
            ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
          calc _ ≤ ‖c u * starRingEnd ℂ (c v) *
                kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := Complex.re_le_norm _
            _ = ‖c u‖ * ‖c v‖ * ‖kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := by
                rw [norm_mul, norm_mul, RCLike.norm_conj]
            _ ≤ ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left (hk1.trans hk2) (by positivity)
        have hamgm : 2 * (‖c u‖ * ‖c v‖) ≤ ‖c u‖ ^ 2 + ‖c v‖ ^ 2 := by
          nlinarith [sq_nonneg (‖c u‖ - ‖c v‖)]
        have heq3 : ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) =
            (2 * (‖c u‖ * ‖c v‖)) * (U * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by ring
        have heq4 : U * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) =
            (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (U * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by ring
        rw [heq4]
        exact hre_le.trans (by rw [heq3]; exact mul_le_mul_of_nonneg_right hamgm (by positivity))
      have hsum1 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
          ∑ u ∈ I, ∑ v ∈ I.erase u,
            (U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) +
             U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        have := hterm u hu v hv
        linarith
      have hsymm :
          (∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) =
          ∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
        have hswap : ∀ f : ℕ → ℕ → ℝ,
            (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) = ∑ u ∈ I, ∑ v ∈ I.erase u, f v u := by
          intro f
          have h1 : (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f u v := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, if_pos rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [if_neg (Ne.symm (Finset.mem_erase.mp hv).1)]
          have h2 : (∑ u ∈ I, ∑ v ∈ I.erase u, f v u) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f v u := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, if_pos rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [if_neg (Ne.symm (Finset.mem_erase.mp hv).1)]
          rw [h1, h2, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : u = v <;> simp [h, eq_comm]
        rw [hswap (fun u v => U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3))]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [Nat.dist_comm]
      have hsum2 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) ≤
          4 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
        calc _ = ∑ u ∈ I, (U * ‖c u‖ ^ 2) * ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
              apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
          _ ≤ ∑ u ∈ I, (U * ‖c u‖ ^ 2) * 4 := by
              apply Finset.sum_le_sum
              intro u hu
              exact mul_le_mul_of_nonneg_left (sum_inv_dist_cube_le hu) (by positivity)
          _ = 4 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      simp_rw [Finset.sum_add_distrib] at hsum1
      linarith
    linarith
  linarith

end SourcePart001

