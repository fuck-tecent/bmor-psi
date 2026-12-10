import Mathlib

/- Original component Conjectures.Goldbach.KcShiftLem113HybridMeanValue.
Source SHA256 c048c9a78c773cb260aa223b34fc90ff577106eb963f1887aff80e906b118670; Git blob 8ad6c1d78875905fcfb791a24603c4dd670b5b75.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

-- The smoothed integral and its kernel follow KcShiftLem42DirichletMeanValue
-- by l1ssandra. Here the smoothing width uses the spacing in one residue class.

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace K113Finite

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

-- Distances in a single residue class are multiples of the modulus.
private lemma dist_scaled {q u v : ℕ} (h : (u : ZMod q) = (v : ZMod q)) :
    (Nat.dist u v / q) * q = Nat.dist u v := by
  have hm := (ZMod.natCast_eq_natCast_iff u v q).mp h
  apply Nat.div_mul_cancel
  rcases le_total u v with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    exact hm.dvd'
  · rw [Nat.dist_eq_sub_of_le_right hle]
    exact hm.symm.dvd'

private lemma sum_inv_dist_cube_le {N q u : ℕ} {I : Finset ℕ}
    (hu : u ∈ I) (hI : I ⊆ Finset.Icc 1 N)
    (hsame : ∀ v ∈ I, (u : ZMod q) = (v : ZMod q)) :
    ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 ≤ 4 := by
  let d := fun v => Nat.dist u v / q
  have hd (v : ℕ) (hv : v ∈ I) : d v * q = Nat.dist u v := dist_scaled (hsame v hv)
  have hmem (v : ℕ) (hv : v ∈ I.erase u) : d v ∈ Finset.Icc 1 N := by
    obtain ⟨hne, hvi⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! h
      have hz : d v = 0 := by omega
      have := hd v hvi
      rw [hz, zero_mul] at this
      have := Nat.dist_pos_of_ne hne.symm
      omega
    · apply (Nat.div_le_self _ _).trans
      have huN := (Finset.mem_Icc.mp (hI hu)).2
      have hvN := (Finset.mem_Icc.mp (hI hvi)).2
      rcases le_total u v with h | h
      · rw [Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; omega
  let Slt := (I.erase u).filter (fun v => v < u)
  let Sgt := (I.erase u).filter (fun v => ¬ v < u)
  have hsplit : ∑ v ∈ I.erase u, (1 : ℝ) / (d v : ℝ) ^ 3 =
      (∑ v ∈ Slt, (1 : ℝ) / (d v : ℝ) ^ 3) +
      (∑ v ∈ Sgt, (1 : ℝ) / (d v : ℝ) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbound (S : Finset ℕ) (hS : S ⊆ I.erase u) (hinj : Set.InjOn d ↑S) :
      ∑ v ∈ S, (1 : ℝ) / (d v : ℝ) ^ 3 ≤ 2 := by
    have hsub : S.image d ⊆ Finset.Icc 1 N := by
      intro k hk
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
      exact hmem v (hS hv)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 3)
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_image hinj] at hle
    exact hle.trans (sum_inv_cube_le N)
  have hlt := hbound Slt (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    obtain ⟨hae, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbe, hb'⟩ := Finset.mem_filter.mp hb
    have heq := congrArg (fun k : ℕ => k * q) hab
    change d a * q = d b * q at heq
    rw [hd _ (Finset.mem_erase.mp hae).2, hd _ (Finset.mem_erase.mp hbe).2,
      Nat.dist_eq_sub_of_le_right ha'.le, Nat.dist_eq_sub_of_le_right hb'.le] at heq
    omega)
  have hgt := hbound Sgt (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    obtain ⟨hae, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbe, hb'⟩ := Finset.mem_filter.mp hb
    have heq := congrArg (fun k : ℕ => k * q) hab
    change d a * q = d b * q at heq
    rw [hd _ (Finset.mem_erase.mp hae).2, hd _ (Finset.mem_erase.mp hbe).2,
      Nat.dist_eq_sub_of_le (le_of_not_gt ha'), Nat.dist_eq_sub_of_le (le_of_not_gt hb')] at heq
    omega)
  change ∑ v ∈ I.erase u, (1 : ℝ) / (d v : ℝ) ^ 3 ≤ 4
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

private lemma triple_avg_ge {T₀ T δ : ℝ} (_hT : 0 ≤ T) (hδ : 0 < δ)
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
  | empty => simp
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

private lemma residueBound {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) (T₀ T U : ℝ)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (c : ℕ → ℂ) :
    let S := (Finset.Icc 1 (Nat.floor U)).filter (fun u : ℕ => (u : ZMod q) = ↑r)
    (∫ τ in Set.Icc T₀ (T₀ + T),
      ‖∑ u ∈ S, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤
      (T + 12 * (U / (q : ℝ))) * ∑ u ∈ S, ‖c u‖ ^ 2 := by
  classical
  let N := Nat.floor U
  let I := (Finset.Icc 1 N).filter (fun u : ℕ => (u : ZMod q) = ↑r)
  let δ := U / (q : ℝ)
  have hU_pos : 0 < U := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hδ_pos : 0 < δ := div_pos hU_pos hq_pos
  have hI : I ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hsame {u v : ℕ} (hu : u ∈ I) (hv : v ∈ I) : (u : ZMod q) = (v : ZMod q) :=
    (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  dsimp only
  let F : ℝ → ℂ := fun τ => ∑ u ∈ I, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
  have hIcc_eq : (∫ τ in Set.Icc T₀ (T₀ + T), ‖F τ‖ ^ 2) = ∫ τ in T₀..(T₀ + T), ‖F τ‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [hIcc_eq]
  have hF_eq : ∀ τ : ℝ, F τ =
      ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    intro τ
    apply Finset.sum_congr rfl
    intro u hu
    rw [cpow_I_mul_eq_exp (Finset.mem_Icc.mp (hI hu)).1]
  have hF_cont : Continuous (fun τ : ℝ => ‖F τ‖ ^ 2) := by
    have hFc : Continuous F := by
      have : F = fun τ : ℝ =>
          ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
        funext hF_eq
      rw [this]
      fun_prop
    exact (continuous_norm.comp hFc).pow 2
  have havg := triple_avg_ge (T₀ := T₀) hT hδ_pos (fun τ => ‖F τ‖ ^ 2) hF_cont (fun _ => sq_nonneg _)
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
      (1 / (4 * δ ^ 2)) *
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
    let term : ℕ → ℕ → ℝ → ℂ := fun u v t =>
      c u * starRingEnd ℂ (c v) *
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))
    have hre_s : ∀ x y : ℝ,
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x y
      simp_rw [hexpand]
      have hcs : Continuous (fun s : ℝ => ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcs.intervalIntegrable _ _)
    have hre_y : ∀ x : ℝ,
        (∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x
      simp_rw [hre_s]
      have hcy : Continuous (fun y : ℝ =>
          ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcy.intervalIntegrable _ _)
    have hre_x :
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      simp_rw [hre_y]
      have hcx : Continuous (fun x : ℝ =>
          ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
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
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y) := by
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
        (∫ y in (-δ)..δ, ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y) := by
      intro x
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        intro v _
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
      · intro u _
        refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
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
        rw [← mul_assoc, mul_comm ((1 / (4 * δ ^ 2) : ℝ) : ℂ) (c u * starRingEnd ℂ (c v)),
          mul_assoc, triple_exp_integral]
      · intro v _
        have hct : Continuous (fun x : ℝ =>
            ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    · intro u _
      refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
      have hct : Continuous (fun x : ℝ =>
          ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact hct.intervalIntegrable _ _
  have hbound :
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
      (T + 12 * δ) * ∑ u ∈ I, ‖c u‖ ^ 2 := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hsplit_uv : ∀ u ∈ I,
        (∑ v ∈ I, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) =
        (T + 4 * δ) * ‖c u‖ ^ 2 +
        ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
      intro u hu
      rw [← Finset.add_sum_erase I _ hu]
      congr 1
      rw [sub_self, kernelVal_zero hδ_pos, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl hsplit_uv, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoff :
        (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
        8 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
      have hterm : ∀ u ∈ I, ∀ v ∈ I.erase u,
          (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
          δ * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
        intro u hu v hv
        have hvI : v ∈ I := (Finset.mem_erase.mp hv).2
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (hI hu)).1
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (hI hvI)).1
        have huU : (u : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI hu)).2) (Nat.floor_le hU_pos.le)
        have hvU : (v : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI hvI)).2) (Nat.floor_le hU_pos.le)
        have hd := dist_scaled (hsame hu hvI)
        have hdp : 0 < Nat.dist u v / q := by
          by_contra! hz
          have hzero : Nat.dist u v / q = 0 := Nat.eq_zero_of_le_zero hz
          rw [hzero, zero_mul] at hd
          have := Nat.dist_pos_of_ne huv
          omega
        have hdist_pos : (0 : ℝ) < ((Nat.dist u v / q : ℕ) : ℝ) := by exact_mod_cast hdp
        have hdR : ((Nat.dist u v / q : ℕ) : ℝ) * (q : ℝ) = ((Nat.dist u v : ℕ) : ℝ) := by
          exact_mod_cast hd
        have hlog_ge : ((Nat.dist u v / q : ℕ) : ℝ) / δ ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
          have heq : ((Nat.dist u v / q : ℕ) : ℝ) / δ = ((Nat.dist u v : ℕ) : ℝ) / U := by
            dsimp only [δ]
            rw [← hdR]
            field_simp
          rw [heq]
          exact log_diff_ge hu1 hv1 huU hvU huv
        have hξ_pos : 0 < |Real.log (u : ℝ) - Real.log (v : ℝ)| :=
          lt_of_lt_of_le (div_pos hdist_pos hδ_pos) hlog_ge
        have hξ_ne : Real.log (u : ℝ) - Real.log (v : ℝ) ≠ 0 := abs_pos.mp hξ_pos
        have hk1 := kernelVal_norm_le (T₀ := T₀) (T := T) hδ_pos hξ_ne
        have hk2 : 2 / (δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
            2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
          have hpow : (((Nat.dist u v / q : ℕ) : ℝ) / δ) ^ 3 ≤
              |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 :=
            pow_le_pow_left₀ (by positivity) hlog_ge 3
          have hden : ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ ≤
              δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 := by
            have := mul_le_mul_of_nonneg_left hpow (sq_nonneg δ)
            have heq : δ ^ 2 * (((Nat.dist u v / q : ℕ) : ℝ) / δ) ^ 3 =
                ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ := by
              field_simp [hδ_pos.ne']
            linarith
          have h2 : 2 / (δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
              2 / (((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          have heq2 : 2 / (((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ) =
              2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
            field_simp [hδ_pos.ne', hdist_pos.ne']
          linarith
        have hre_le : (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
            ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
          calc _ ≤ ‖c u * starRingEnd ℂ (c v) *
                kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := Complex.re_le_norm _
            _ = ‖c u‖ * ‖c v‖ * ‖kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := by
                rw [norm_mul, norm_mul, RCLike.norm_conj]
            _ ≤ ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left (hk1.trans hk2) (by positivity)
        have hamgm : 2 * (‖c u‖ * ‖c v‖) ≤ ‖c u‖ ^ 2 + ‖c v‖ ^ 2 := by
          nlinarith [sq_nonneg (‖c u‖ - ‖c v‖)]
        have heq3 : ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) =
            (2 * (‖c u‖ * ‖c v‖)) * (δ * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by ring
        have heq4 : δ * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) =
            (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (δ * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by ring
        rw [heq4]
        exact hre_le.trans (by rw [heq3]; exact mul_le_mul_of_nonneg_right hamgm (by positivity))
      have hsum1 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
          ∑ u ∈ I, ∑ v ∈ I.erase u,
            (δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) +
             δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        have := hterm u hu v hv
        linarith
      have hsymm :
          (∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) =
          ∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
        have hswap : ∀ f : ℕ → ℕ → ℝ,
            (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) = ∑ u ∈ I, ∑ v ∈ I.erase u, f v u := by
          intro f
          have h1 : (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f u v := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
          have h2 : (∑ u ∈ I, ∑ v ∈ I.erase u, f v u) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f v u := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
          rw [h1, h2, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : u = v <;> simp [h, eq_comm]
        rw [hswap (fun u v => δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3))]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [Nat.dist_comm]
      have hsum2 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) ≤
          4 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
        calc _ = ∑ u ∈ I, (δ * ‖c u‖ ^ 2) * ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
              apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
          _ ≤ ∑ u ∈ I, (δ * ‖c u‖ ^ 2) * 4 := by
              apply Finset.sum_le_sum
              intro u hu
              exact mul_le_mul_of_nonneg_left (sum_inv_dist_cube_le (q := q) hu hI (fun _ hv => hsame hu hv)) (by positivity)
          _ = 4 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      simp_rw [Finset.sum_add_distrib] at hsum1
      linarith
    linarith
  linarith

end K113Finite

-- The Parseval calculation follows BeattyCommonExceptions by lifesize.

namespace K113Orth
open scoped BigOperators ComplexConjugate

private theorem norm_sq_transform {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℂ) (f : J → ℂ) (Q : ℝ)
    (horth : ∀ x y, ∑ a, w a x * conj (w a y) = if x = y then (Q:ℂ) else 0) :
    ∑ a, ‖∑ x, w a x * f x‖^2 = Q * ∑ x, ‖f x‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj']
  calc
    (∑ a, (∑ x, w a x * f x) * conj (∑ y, w a y * f y)) =
        ∑ a, ∑ x, ∑ y, (w a x * conj (w a y)) * (f x * conj (f y)) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (∑ a, w a x * conj (w a y)) * (f x * conj (f y)) := by
      rw [Finset.sum_comm]
      congr 1 with x
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [horth, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]

private theorem unit_parseval {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ r : (ZMod q)ˣ, χ r * f r‖^2 =
      (q.totient:ℝ) * ∑ r, ‖f r‖^2 := by
  classical
  apply norm_sq_transform
  intro r s
  have hconj (χ : DirichletCharacter ℂ q) :
      conj (χ s) = χ ((s:ZMod q)⁻¹) := by
    change star (χ s) = _
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ ((s:ZMod q)⁻¹) * χ r :=
      Finset.sum_congr rfl fun χ _ => by rw [hconj, mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ s.isUnit]
      simp [Units.val_inj, eq_comm]

private lemma select_unit {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (x : ZMod q) (f : ZMod q → M) :
    (∑ r : (ZMod q)ˣ, if x = ↑r then f r else 0) = if IsUnit x then f x else 0 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [Units.val_inj]
  · have h (r : (ZMod q)ˣ) : x ≠ ↑r := fun he => hx (he ▸ r.isUnit)
    simp [hx, h]

private lemma charOrth {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ ψ : DirichletCharacter ℂ q, ‖∑ u ∈ S, a u * ψ (u : ZMod q)‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ,
        ‖∑ u ∈ S.filter (fun u : ℕ => (u : ZMod q) = ↑r), a u‖ ^ 2 := by
  classical
  rw [← unit_parseval]
  apply Finset.sum_congr rfl
  intro χ _
  congr 2
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [select_unit (u : ZMod q) (fun x => χ x * a u)]
  by_cases hu : IsUnit (u : ZMod q)
  · simp [hu, mul_comm]
  · simp [hu, χ.map_nonunit hu]

private lemma energyPartition {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℂ) :
    (∑ r : (ZMod q)ˣ, ∑ u ∈ S.filter (fun u : ℕ => (u : ZMod q) = ↑r), ‖c u‖ ^ 2) ≤
      ∑ u ∈ S, ‖c u‖ ^ 2 := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [select_unit (u : ZMod q) (fun _ => ‖c u‖ ^ 2)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

end K113Orth

-- Each pair of dyadic shells contributes a geometric factor of one eighth.

namespace K113Weight

open MeasureTheory Set
open scoped ENNReal

private lemma weight_fraction {t : ℝ} (ht : 0 < t) (s x : ℝ) :
    (1 + |x - s| / t) ^ (-(4 : ℝ)) = (t / (t + |x - s|)) ^ 4 := by
  rw [Real.rpow_neg (by positivity)]
  norm_num [← inv_pow]
  congr 1
  field_simp

private lemma scale_decay (j : ℕ) {A B t d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < t) (hd : t ≤ d) :
    (t / ((2 : ℝ) ^ j * d)) ^ 4 * (16*A*((2 : ℝ) ^ j * d + B)) ≤
      (1 / 8 : ℝ) ^ j * (16 * (t/d)^3 * A * (t+B)) := by
  let r := (2 : ℝ)^j
  have hr : 1 ≤ r := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hdp := ht.trans_le hd
  have htd : t ≤ r * d := hd.trans (le_mul_of_one_le_left hdp.le hr)
  have hfrac : t / (r*d) ≤ 1 := (div_le_one (by positivity)).2 htd
  have hsmall : (t / (r*d))^4 * B ≤ (t / (r*d))^3 * B := by
    apply mul_le_mul_of_nonneg_right _ hB
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hfrac
  have hpow : (r^3)⁻¹ = (1/8 : ℝ)^j := by
    dsimp [r]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num [← inv_pow]
  change (t/(r*d))^4 * (16*A*(r*d+B)) ≤ _
  calc
    _ = 16*A*((t/(r*d))^3*t + (t/(r*d))^4*B) := by
      field_simp
    _ ≤ 16*A*((t/(r*d))^3*t + (t/(r*d))^3*B) := by gcongr
    _ = (r^3)⁻¹ * (16*(t/d)^3*A*(t+B)) := by
      field_simp
    _ = _ := by rw [hpow]

private lemma weighted (F : ℝ → ℝ) (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ a l : ℝ, 0 ≤ l → (∫ x in Set.Icc a (a+l), F x) ≤ 16*A*(l+B))
    (t s : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, (1+|x-s|/t)^(-(4:ℝ))*F x) ≤ 80*A*(t+B) ∧
      ∀ d : ℝ, t ≤ d → (∫ x in {x : ℝ | d < |x-s|}, (1+|x-s|/t)^(-(4:ℝ))*F x) ≤
        304*(t/d)^3*A*(t+B) := by
  let G := fun x : ℝ => (t / (t + |x-s|))^4 * F x
  have hg : Continuous G := by
    dsimp [G]
    exact (((continuous_const.div (continuous_const.add (continuous_id.sub continuous_const).abs)
      (fun x => ne_of_gt (by dsimp; positivity))).pow 4).mul hc)
  have hgn : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by positivity) (hn x)
  let m := fun (S : Set ℝ) => ∫⁻ x in S, ENNReal.ofReal (G x)
  have hlocal (a l b : ℝ) (hl : 0 ≤ l) (hb : 0 ≤ b)
      (hw : ∀ x ∈ Set.Icc a (a+l), (t / (t+|x-s|))^4 ≤ b) :
      m (Set.Icc a (a+l)) ≤ ENNReal.ofReal (b * (16*A*(l+B))) := by
    dsimp [m]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc) (ae_of_all _ hgn)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ x in Set.Icc a (a+l), b * F x := by
        apply setIntegral_mono_on hg.integrableOn_Icc (hc.const_mul b).integrableOn_Icc measurableSet_Icc
        intro x hx
        exact mul_le_mul_of_nonneg_right (hw x hx) (hn x)
      _ = b * ∫ x in Set.Icc a (a+l), F x := integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (h a l hl) hb
  let R := fun (d : ℝ) (j : ℕ) => (2 : ℝ)^j * d
  let pos := fun (d : ℝ) (j : ℕ) => Set.Icc (s + R d j) (s + R d j + R d j)
  let neg := fun (d : ℝ) (j : ℕ) => Set.Icc (s - 2*R d j) (s - 2*R d j + R d j)
  have hcover (d : ℝ) (hd : 0 < d) :
      {x : ℝ | d < |x-s|} ⊆ ⋃ j : ℕ, pos d j ∪ neg d j := by
    intro x hx
    change d < |x-s| at hx
    obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (x := |x-s|/d) ((one_le_div hd).2 hx.le)
      (show (1 : ℝ) < 2 by norm_num)
    have h1 := (le_div_iff₀ hd).1 hlo
    have h2 := (div_lt_iff₀ hd).1 hhi
    rw [pow_succ] at h2
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rcases le_total s x with hs | hs
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h1 h2
      change s+2^j*d ≤ x ∧ x ≤ s+2^j*d+2^j*d
      constructor <;> linarith
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hs)] at h1 h2
      change s-2*(2^j*d) ≤ x ∧ x ≤ s-2*(2^j*d)+2^j*d
      constructor <;> linarith
  have htail (d : ℝ) (hd : t ≤ d) : m {x : ℝ | d < |x-s|} ≤
      ENNReal.ofReal (40*(t/d)^3*A*(t+B)) := by
    have hdp := ht.trans_le hd
    let C := 32*(t/d)^3*A*(t+B)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpiece (j : ℕ) : m (pos d j ∪ neg d j) ≤ ENNReal.ofReal ((1/8 : ℝ)^j * C) := by
      let r := R d j
      have hr : 0 < r := by dsimp [r, R]; positivity
      have step (a : ℝ) (ha : ∀ x ∈ Set.Icc a (a+r), r ≤ |x-s|) :
          m (Set.Icc a (a+r)) ≤ ENNReal.ofReal ((1/8 : ℝ)^j * (16*(t/d)^3*A*(t+B))) := by
        refine (hlocal a r ((t/r)^4) hr.le (by positivity) ?_).trans ?_
        · intro x hx
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_left ht.le hr (by linarith [ha x hx])
        · exact ENNReal.ofReal_le_ofReal (scale_decay j hA hB ht hd)
      have p := step (s+r) (fun x hx => le_trans (by linarith [hx.1]) (le_abs_self (x-s)))
      have n := step (s-2*r) (fun x hx => le_trans (by linarith [hx.2]) (neg_le_abs (x-s)))
      let b := (1/8 : ℝ)^j * (16*(t/d)^3*A*(t+B))
      have hb : 0 ≤ b := by dsimp [b]; positivity
      calc
        _ ≤ m (pos d j) + m (neg d j) := lintegral_union_le ..
        _ ≤ ENNReal.ofReal b + ENNReal.ofReal b := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_add hb hb]; congr 1; dsimp [b,C]; ring
    have hser := (hasSum_geometric_of_lt_one (show 0 ≤ (1/8 : ℝ) by norm_num) (by norm_num)).mul_right C
    calc
      _ ≤ m (⋃ j : ℕ, pos d j ∪ neg d j) := lintegral_mono_set (hcover d hdp)
      _ ≤ ∑' j : ℕ, m (pos d j ∪ neg d j) := lintegral_iUnion_le ..
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1/8 : ℝ)^j*C) := tsum_le_tsum hpiece
      _ = ENNReal.ofReal ((1-(1/8 : ℝ))⁻¹*C) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) hC) hser.summable,
          hser.tsum_eq]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        norm_num
        nlinarith [show 0 ≤ (t/d)^3*A*(t+B) by positivity]
  let central := Set.Icc (s-t) (s-t + 2*t)
  have hcenter : m central ≤ ENNReal.ofReal (32*A*(t+B)) := by
    refine (hlocal (s-t) (2*t) 1 (by positivity) (by norm_num) ?_).trans ?_
    · intro x _
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith [abs_nonneg (x-s)]))
    · apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hA hB]
  have hline : m Set.univ ≤ ENNReal.ofReal (80*A*(t+B)) := by
    have hcov : Set.univ ⊆ central ∪ {x : ℝ | t < |x-s|} := by
      intro x _
      by_cases hxt : |x-s| ≤ t
      · left
        obtain ⟨hl,hr⟩ := abs_le.mp hxt
        exact ⟨by linarith, by linarith⟩
      · exact Or.inr (lt_of_not_ge hxt)
    have ht' := htail t (le_refl t)
    rw [div_self ht.ne'] at ht'
    calc
      _ ≤ m (central ∪ {x : ℝ | t < |x-s|}) := lintegral_mono_set hcov
      _ ≤ m central + m {x : ℝ | t < |x-s|} := lintegral_union_le ..
      _ ≤ ENNReal.ofReal (32*A*(t+B)) + ENNReal.ofReal (40*1^3*A*(t+B)) := by gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [show 0 ≤ A*(t+B) by positivity]
  have transfer (S : Set ℝ) (c : ℝ) (hc' : 0 ≤ c) (hmc : m S ≤ ENNReal.ofReal c) :
      (∫ x in S, G x) ≤ c := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgn) hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hc' hmc
  simp_rw [weight_fraction ht]
  constructor
  · simpa [G] using transfer Set.univ _ (by positivity) hline
  · intro d hd
    have hdp := ht.trans_le hd
    apply (transfer _ _ (by positivity) (htail d hd)).trans
    nlinarith [show 0 ≤ (t/d)^3*A*(t+B) by positivity]

end K113Weight

namespace K113

private noncomputable def polynomial (S : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ u ∈ S, a u * (u : ℂ) ^ (Complex.I * (x : ℂ))

private lemma continuousPolynomial (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (a : ℕ → ℂ) :
    Continuous (polynomial S a) := by
  apply continuous_finsetSum
  intro u hu
  have hz : (u : ℂ) ≠ 0 := by exact_mod_cast (hS u hu).ne'
  apply continuous_const.mul
  exact (continuous_const.mul Complex.continuous_ofReal).const_cpow (.inl hz)

private lemma polynomialNorm (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (a : ℕ → ℂ) (x : ℝ) :
    ‖polynomial S a x‖ ≤ ∑ u ∈ S, ‖a u‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hS u hu)]
  simp [Complex.mul_re]

private lemma integrableWeightedPolynomial (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u)
    (a : ℕ → ℂ) (t s : ℝ) (ht : 0 < t) :
    Integrable fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ)) * ‖polynomial S a x‖ ^ 2 := by
  have h₀ := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 4) (by norm_num)
  have hw : Integrable (fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ))) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos ht] using
      (h₀.comp_div ht.ne').comp_sub_right s
  apply hw.mul_bdd ((continuousPolynomial S hS a).norm.pow 2).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖‖polynomial S a x‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (polynomialNorm S hS a x) 2

private lemma averageBound {q : ℕ} [NeZero q] (U : ℝ) (hU : 1 ≤ U) (c : ℕ → ℂ)
    (a l : ℝ) (hl : 0 ≤ l) :
    (∫ x in Set.Icc a (a + l), ∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial (Finset.Icc 1 (Nat.floor U)) (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) ≤
    16 * ((Nat.totient q : ℝ) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) *
      (l + U / (q : ℝ)) := by
  classical
  let I := Finset.Icc 1 (Nat.floor U)
  let S := fun r : (ZMod q)ˣ => I.filter (fun u : ℕ => (u : ZMod q) = ↑r)
  let R := fun (r : (ZMod q)ˣ) (x : ℝ) => ‖polynomial (S r) c x‖ ^ 2
  have hR (r : (ZMod q)ˣ) : Continuous (R r) :=
    (continuousPolynomial (S r) (fun u hu => (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1) c).norm.pow 2
  have horth (x : ℝ) : (∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial I (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, R r x := by
    have hswap (ψ : DirichletCharacter ℂ q) (u : ℕ) :
        c u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (x : ℂ)) =
        c u * (u : ℂ) ^ (Complex.I * (x : ℂ)) * ψ (u : ZMod q) := mul_right_comm ..
    simpa only [polynomial, hswap, R, S] using
      K113Orth.charOrth (q := q) I (fun u => c u * (u : ℂ) ^ (Complex.I * (x : ℂ)))
  change (∫ x in Set.Icc a (a+l), ∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial I (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) ≤ _
  simp_rw [horth]
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => (hR r).integrableOn_Icc)]
  have hδ : 0 ≤ U / (q : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hE : 0 ≤ ∑ u ∈ I, ‖c u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ,
          (l + 12 * (U / (q : ℝ))) * ∑ u ∈ S r, ‖c u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => K113Finite.residueBound r a l U hl hU c))
        (Nat.cast_nonneg _)
    _ = (Nat.totient q : ℝ) * ((l + 12 * (U / (q : ℝ))) *
          ∑ r : (ZMod q)ˣ, ∑ u ∈ S r, ‖c u‖ ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ (Nat.totient q : ℝ) * (16 * (l + U / (q : ℝ)) * ∑ u ∈ I, ‖c u‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (K113Orth.energyPartition (q := q) I c) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hE)
    _ = _ := by ring

end K113

open K113 in
theorem Conjectures.Goldbach.KcShiftLem113HybridMeanValue : (∀ (q : ℕ) [NeZero q], ∀ (T₀ T U : ℝ), 0 ≤ T → 1 ≤ U → ∀ c : ℕ → ℂ,
  let P := fun (ψ : DirichletCharacter ℂ q) (τ : ℝ) => ∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ));
  (∑ ψ : DirichletCharacter ℂ q, ∫ τ in Set.Icc T₀ (T₀ + T), ‖P ψ τ‖ ^ 2 ≤
    16 * (Nat.totient q : ℝ) * (T + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
  (∀ T₂ σ₀ : ℝ, 0 < T₂ →
    (∑ ψ : DirichletCharacter ℂ q, ∫ τ : ℝ, (1 + |τ - σ₀| / T₂) ^ (-(4 : ℝ)) * ‖P ψ τ‖ ^ 2 ≤
      80 * (Nat.totient q : ℝ) * (T₂ + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
    (∀ D : ℝ, T₂ ≤ D →
      (∑ ψ : DirichletCharacter ℂ q, ∫ τ in {τ : ℝ | D < |τ - σ₀|}, (1 + |τ - σ₀| / T₂) ^ (-(4 : ℝ)) * ‖P ψ τ‖ ^ 2 ≤
        304 * (T₂ / D) ^ 3 * (Nat.totient q : ℝ) * (T₂ + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2)))) := by
  classical
  intro q _ T₀ T U hT hU c
  let I := Finset.Icc 1 (Nat.floor U)
  let P (ψ : DirichletCharacter ℂ q) := polynomial I (fun u => c u * ψ (u : ZMod q))
  let F := fun x : ℝ => ∑ ψ : DirichletCharacter ℂ q, ‖P ψ x‖ ^ 2
  let A := (Nat.totient q : ℝ) * ∑ u ∈ I, ‖c u‖ ^ 2
  let B := U / (q : ℝ)
  have hI (u : ℕ) (hu : u ∈ I) : 0 < u := (Finset.mem_Icc.mp hu).1
  have hP (ψ : DirichletCharacter ℂ q) : Continuous (P ψ) :=
    continuousPolynomial I hI _
  have hF : Continuous F := continuous_finsetSum _ fun ψ _ => (hP ψ).norm.pow 2
  have hpos (x : ℝ) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hmean (a l : ℝ) (hl : 0 ≤ l) : (∫ x in Set.Icc a (a+l), F x) ≤ 16*A*(l+B) :=
    averageBound U hU c a l hl
  constructor
  · change (∑ ψ, ∫ x in Set.Icc T₀ (T₀+T), ‖P ψ x‖ ^ 2) ≤ _
    have hi (ψ : DirichletCharacter ℂ q) :
        IntegrableOn (fun x => ‖P ψ x‖ ^ 2) (Set.Icc T₀ (T₀+T)) :=
      ((hP ψ).norm.pow 2).integrableOn_Icc
    rw [← integral_finsetSum Finset.univ (fun ψ _ => hi ψ)]
    exact (hmean T₀ T hT).trans_eq (by dsimp [A, B, I]; ring)
  · intro t s ht
    let W := fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ))
    have hi (ψ : DirichletCharacter ℂ q) : Integrable (fun x => W x * ‖P ψ x‖ ^ 2) :=
      integrableWeightedPolynomial I hI _ t s ht
    have hsum (x : ℝ) : (∑ ψ, W x * ‖P ψ x‖ ^ 2) = W x * F x := (Finset.mul_sum ..).symm
    obtain ⟨hfull, htail⟩ := K113Weight.weighted F hF hpos A B hA hB hmean t s ht
    constructor
    · change (∑ ψ, ∫ x : ℝ, W x * ‖P ψ x‖ ^ 2) ≤ _
      rw [← integral_finsetSum Finset.univ (fun ψ _ => hi ψ)]
      simp_rw [hsum]
      exact hfull.trans_eq (by dsimp [A, B, I]; ring)
    · intro d hd
      change (∑ ψ, ∫ x in {x : ℝ | d < |x-s|}, W x * ‖P ψ x‖ ^ 2) ≤ _
      rw [← integral_finsetSum Finset.univ (fun ψ _ => (hi ψ).integrableOn)]
      simp_rw [hsum]
      exact (htail d hd).trans_eq (by dsimp [A, B, I]; ring)

end SourcePart001

