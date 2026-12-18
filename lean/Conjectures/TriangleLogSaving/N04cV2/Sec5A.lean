import Conjectures.TriangleLogSaving.N04cV2.Sec4A

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2
namespace TriangleLogSavingN04cV2

/-! Section 5: Evaluation of the smooth main term I_tri(f₀, f₀) -/

noncomputable def I_mul (A B X η : ℝ) : ℂ :=
  ∫ u in (X / (1 + η))..(X * (1 + η)), f₀ A B X u * (∫ v in (X / (1 + η))..(X ^ 2 / u), f₀ A B X v)

lemma f0_ibp_bound {A B X u : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hn : (N : ℝ) = 2 * X) (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N)
    (hu_lo : (N : ℝ) / 4 ≤ u) (hu_hi : u ≤ 3 / 2 * X) (hux : u ≠ X) :
    ‖f₀ A B X u‖ ≤ 2 * Real.sqrt N * Real.log N / |u - X| := by
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hu0 : 0 < u := by linarith
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hw0 : 0 < u / X := div_pos hu0 hXp
  have hw1 : u / X ≠ 1 := by intro h; exact hux (by rwa [div_eq_one_iff_eq hXp.ne'] at h)
  have hw_lo : 1 / 2 ≤ u / X := (le_div_iff₀ hXp).mpr (by linarith)
  have hw_hi : u / X ≤ 3 / 2 := (div_le_iff₀ hXp).mpr hu_hi
  have hlog_lo : |u - X| / (2 * X) ≤ |Real.log (u / X)| := by
    have h1 := (abs_log_bounds hw_lo hw_hi).1
    have h2 : |u / X - 1| = |u - X| / X := by
      rw [show u / X - 1 = (u - X) / X by field_simp [hXp.ne'], abs_div, abs_of_pos hXp]
    rw [h2] at h1
    linarith [show |u - X| / X / 2 = |u - X| / (2 * X) by ring]
  have hd_pos : 0 < |u - X| := abs_pos.mpr (sub_ne_zero.mpr hux)
  have hZ : ‖Z₀ A B (u / X)‖ ≤ 2 * X * Real.log N / |u - X| := by
    have hp1 : 0 < |u - X| / (2 * X) := div_pos hd_pos (by positivity)
    calc ‖Z₀ A B (u / X)‖ ≤ Real.log N / |Real.log (u / X)| := Z0_ibp_bound ha hab hbN hw1 hw0
      _ ≤ Real.log N / (|u - X| / (2 * X)) := div_le_div_of_nonneg_left hl0 hp1 hlog_lo
      _ = 2 * X * Real.log N / |u - X| := by field_simp [hXp.ne', hd_pos.ne']
  have hsqrt_u : (Real.sqrt u)⁻¹ ≤ 2 / Real.sqrt N := by
    have hsu : Real.sqrt N / 2 ≤ Real.sqrt u := by
      rw [show Real.sqrt N / 2 = Real.sqrt ((N : ℝ) / 4) by rw [Real.sqrt_div hNp.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt hu_lo
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hu0)]
    calc (1 : ℝ) ≤ Real.sqrt u / (Real.sqrt N / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = 2 / Real.sqrt N * Real.sqrt u := by ring
  unfold f₀
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hu0),
    div_eq_mul_inv]
  have hsqN : 2 * X = (Real.sqrt N) ^ 2 := by rw [← hn, Real.sq_sqrt hNp.le]
  calc ‖Z₀ A B (u / X)‖ * (Real.sqrt u)⁻¹
      ≤ (2 * X * Real.log N / |u - X|) * (2 / Real.sqrt N) :=
        mul_le_mul hZ hsqrt_u (by positivity) (by positivity)
    _ = 2 * Real.sqrt N * Real.log N / |u - X| := by
        rw [hsqN]; field_simp [hsn.ne', hd_pos.ne']

lemma I_tri_to_I_mul {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hNη : 1 / Real.sqrt N ≤ η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    ‖I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X) - I_mul A B X η‖ ≤
      96 * (N : ℝ) * η * (Real.log N) ^ 3 := by
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hA0 : 0 < A := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith⟩)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  let x₀ := X * (1 - η)
  let x₀' := X / (1 + η)
  let x₁ := X * (1 + η)
  have h1η_pos : 0 < 1 + η := by linarith
  have hx0_ge : (N : ℝ) / 4 ≤ x₀ := by unfold x₀; nlinarith
  have hx0_pos : 0 < x₀ := by linarith
  have hx0_x0' : x₀ ≤ x₀' := by
    unfold x₀ x₀'
    rw [le_div_iff₀ h1η_pos]
    nlinarith [sq_nonneg η]
  have hx0'_x1 : x₀' ≤ x₁ := by
    unfold x₀' x₁
    rw [div_le_iff₀ h1η_pos]
    nlinarith [sq_nonneg η]
  have hx01 : x₀ ≤ x₁ := hx0_x0'.trans hx0'_x1
  have hx1_le : x₁ ≤ 3 / 2 * X := by unfold x₁; nlinarith
  have hstrip_len : x₀' - x₀ ≤ X * η ^ 2 := by
    unfold x₀ x₀'
    have h1 : X / (1 + η) - X * (1 - η) = X * η ^ 2 / (1 + η) := by field_simp [h1η_pos.ne']; ring
    rw [h1]
    exact div_le_self (by positivity) (by linarith)
  have hf0_c : ContinuousOn (f₀ A B X) (Set.Icc x₀ x₁) := f₀_continuousOn hA0 hab hXp hx0_pos
  have hf0_int {p q : ℝ} (hp : p ∈ Set.Icc x₀ x₁) (hq : q ∈ Set.Icc x₀ x₁) :
      IntervalIntegrable (f₀ A B X) volume p q := by
    refine (hf0_c.mono ?_).intervalIntegrable
    exact Set.uIcc_subset_Icc hp hq
  have hstrip_pt {v : ℝ} (hv : v ∈ Set.Icc x₀ x₀') :
      ‖f₀ A B X v‖ ≤ 8 * Real.log N / (η * Real.sqrt N) := by
    have hv_lo : (N : ℝ) / 4 ≤ v := hx0_ge.trans hv.1
    have hv_hi : v ≤ 3 / 2 * X := hv.2.trans (hx0'_x1.trans hx1_le)
    have hvX : v < X := by
      have : x₀' < X := by unfold x₀'; rw [div_lt_iff₀ h1η_pos]; nlinarith
      exact hv.2.trans_lt this
    have hd : X * η / 2 ≤ |v - X| := by
      rw [abs_of_neg (sub_neg.mpr hvX)]
      have h1 : X - x₀' = X * η / (1 + η) := by unfold x₀'; field_simp [h1η_pos.ne']; ring
      have h2 : X * η / 2 ≤ X * η / (1 + η) := div_le_div_of_nonneg_left (by positivity) h1η_pos (by linarith)
      linarith [hv.2]
    have hbd := f0_ibp_bound hN1 hn ha hab hBN hv_lo hv_hi hvX.ne
    refine hbd.trans ?_
    have hdp : 0 < X * η / 2 := by positivity
    calc 2 * Real.sqrt N * Real.log N / |v - X|
        ≤ 2 * Real.sqrt N * Real.log N / (X * η / 2) := div_le_div_of_nonneg_left (by positivity) hdp hd
      _ = 8 * Real.log N / (η * Real.sqrt N) := by
          have : 2 * X = (Real.sqrt N) ^ 2 := by rw [← hn, Real.sq_sqrt hNp.le]
          field_simp [hXp.ne', hη.ne', hsn.ne']; nlinarith
  have hstrip_int : ‖∫ v in x₀..x₀', f₀ A B X v‖ ≤ 4 * Real.sqrt N * η * Real.log N := by
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hx0_x0').trans
      (intervalIntegral.integral_mono_on hx0_x0' (hf0_int ⟨le_rfl, hx01⟩ ⟨hx0_x0', hx0'_x1⟩).norm
        intervalIntegrable_const fun v hv => hstrip_pt hv)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans ?_
    calc (x₀' - x₀) * (8 * Real.log N / (η * Real.sqrt N))
        ≤ (X * η ^ 2) * (8 * Real.log N / (η * Real.sqrt N)) :=
          mul_le_mul_of_nonneg_right hstrip_len (by positivity)
      _ = 4 * Real.sqrt N * η * Real.log N := by
          have : 2 * X = (Real.sqrt N) ^ 2 := by rw [← hn, Real.sq_sqrt hNp.le]
          field_simp [hη.ne', hsn.ne']; nlinarith
  have hL1_sub {p q : ℝ} (hpq : p ≤ q) (hp : x₀ ≤ p) (hq : q ≤ x₁) :
      ‖∫ v in p..q, f₀ A B X v‖ ≤ 8 * Real.sqrt N * (Real.log N) ^ 2 := by
    have hi_norm := (hf0_int ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩).norm
    have hi_full := (hf0_int ⟨le_rfl, hx01⟩ ⟨hx01, le_rfl⟩).norm
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hpq).trans
      (intervalIntegral.integral_mono_interval hp hpq hq
        (ae_of_all _ fun _ => norm_nonneg _) hi_full)
    exact h1.trans (f0_L1_bound hN16 hn hη hη4 hNη ha hab hB)
  have hinner_c1 : ContinuousOn (fun u => ∫ v in x₀..((N : ℝ) - u), f₀ A B X v) (Set.Icc x₀ x₁) := by
    have hi : IntervalIntegrable (f₀ A B X) volume x₀ x₁ := hf0_int ⟨le_rfl, hx01⟩ ⟨hx01, le_rfl⟩
    have hG : ContinuousOn (fun t => ∫ v in x₀..t, f₀ A B X v) (Set.Icc x₀ x₁) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hx01] at h1
    exact hG.comp (continuousOn_const.sub continuousOn_id) fun u hu =>
      ⟨by unfold x₀ x₁ at *; linarith [hu.2], by unfold x₀ x₁ at *; linarith [hu.1]⟩
  have hinner_c2 : ContinuousOn (fun u => ∫ v in x₀'..(X ^ 2 / u), f₀ A B X v) (Set.Icc x₀' x₁) := by
    have hi : IntervalIntegrable (f₀ A B X) volume x₀' x₁ :=
      hf0_int ⟨hx0_x0', hx0'_x1⟩ ⟨hx01, le_rfl⟩
    have hG : ContinuousOn (fun t => ∫ v in x₀'..t, f₀ A B X v) (Set.Icc x₀' x₁) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hx0'_x1] at h1
    have hdiv : ContinuousOn (fun u => X ^ 2 / u) (Set.Icc x₀' x₁) :=
      continuousOn_const.div (continuousOn_id (s := Set.Icc x₀' x₁)) fun u hu =>
        (hx0_pos.trans_le (hx0_x0'.trans hu.1)).ne'
    refine hG.comp hdiv fun u hu => ?_
    have hu0 : 0 < u := hx0_pos.trans_le (hx0_x0'.trans hu.1)
    have hlo : x₀' ≤ X ^ 2 / u := by
      unfold x₀' at *
      rw [le_div_iff₀ hu0, div_mul_eq_mul_div, div_le_iff₀ h1η_pos]
      have hux1 : u ≤ X * (1 + η) := hu.2
      calc X * u ≤ X * (X * (1 + η)) := mul_le_mul_of_nonneg_left hux1 hXp.le
        _ = X ^ 2 * (1 + η) := by ring
    have hhi : X ^ 2 / u ≤ x₁ := by
      unfold x₀' x₁ at *
      rw [div_le_iff₀ hu0]
      have hx0u : X / (1 + η) ≤ u := hu.1
      calc X ^ 2 = X * (1 + η) * (X / (1 + η)) := by field_simp [h1η_pos.ne']
        _ ≤ X * (1 + η) * u := mul_le_mul_of_nonneg_left hx0u (by positivity)
    exact ⟨hlo, hhi⟩
  have hx0'_sub_int (u : ℝ) (hu : u ∈ Set.Icc x₀' x₁) :
      (∫ v in x₀..((N : ℝ) - u), f₀ A B X v) =
        (∫ v in x₀..x₀', f₀ A B X v) + (∫ v in x₀'..(X ^ 2 / u), f₀ A B X v) +
          (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v) := by
    have hu0 : 0 < u := hx0_pos.trans_le (hx0_x0'.trans hu.1)
    have hdiv_mem : X ^ 2 / u ∈ Set.Icc x₀ x₁ := by
      have hx0'u : x₀' ≤ X ^ 2 / u := by
        unfold x₀' at *; rw [le_div_iff₀ hu0, div_mul_eq_mul_div, div_le_iff₀ h1η_pos]
        calc X * u ≤ X * x₁ := mul_le_mul_of_nonneg_left hu.2 hXp.le
          _ = X ^ 2 * (1 + η) := by change X * (X * (1 + η)) = X ^ 2 * (1 + η); ring
      have hx1u : X ^ 2 / u ≤ x₁ := by
        unfold x₀' x₁ at *; rw [div_le_iff₀ hu0]
        calc X ^ 2 = X * (1 + η) * (X / (1 + η)) := by field_simp [h1η_pos.ne']
          _ ≤ X * (1 + η) * u := mul_le_mul_of_nonneg_left hu.1 (by positivity)
      exact ⟨hx0_x0'.trans hx0'u, hx1u⟩
    have hnu_mem : (N : ℝ) - u ∈ Set.Icc x₀ x₁ :=
      ⟨by unfold x₀ x₁ at *; linarith [hu.2], by unfold x₀ x₁ at *; linarith [hx0_x0'.trans hu.1]⟩
    have i1 := hf0_int ⟨le_rfl, hx01⟩ ⟨hx0_x0', hx0'_x1⟩
    have i2 := hf0_int ⟨hx0_x0', hx0'_x1⟩ hdiv_mem
    have i3 := hf0_int hdiv_mem hnu_mem
    have i12 := hf0_int ⟨le_rfl, hx01⟩ hdiv_mem
    rw [← intervalIntegral.integral_add_adjacent_intervals i12 i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hf_split1 : I_tri x₀ x₁ N (f₀ A B X) (f₀ A B X) =
      (∫ u in x₀..x₀', f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)) +
        (∫ u in x₀'..x₁, f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)) := by
    have hi_full : IntervalIntegrable (fun u => f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v))
        volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hf0_c hinner_c1
      exact (hf0_c.mul hinner_c1).intervalIntegrable
    have hs1 : Set.uIcc x₀ x₀' ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hx0_x0', Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_right hx0'_x1
    have hs2 : Set.uIcc x₀' x₁ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hx0'_x1, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_left hx0_x0'
    exact (intervalIntegral.integral_add_adjacent_intervals (hi_full.mono_set hs1) (hi_full.mono_set hs2)).symm
  have hf_split2 : (∫ u in x₀'..x₁, f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)) =
      ((∫ u in x₀'..x₁, f₀ A B X u) * (∫ v in x₀..x₀', f₀ A B X v)) +
        I_mul A B X η +
        (∫ u in x₀'..x₁, f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)) := by
    have hf0_2 : ContinuousOn (f₀ A B X) (Set.Icc x₀' x₁) := hf0_c.mono (Set.Icc_subset_Icc_left hx0_x0')
    have hc_t2 : ContinuousOn (fun u => f₀ A B X u * (∫ v in x₀..x₀', f₀ A B X v)) (Set.Icc x₀' x₁) :=
      hf0_2.mul continuousOn_const
    have hc_t3 : ContinuousOn (fun u => f₀ A B X u * (∫ v in x₀'..(X ^ 2 / u), f₀ A B X v)) (Set.Icc x₀' x₁) :=
      hf0_2.mul hinner_c2
    have hc_t4 : ContinuousOn (fun u => f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v))
        (Set.Icc x₀' x₁) := by
      have heq_sub : ContinuousOn (fun u => (∫ v in x₀..((N : ℝ) - u), f₀ A B X v) -
          ((∫ v in x₀..x₀', f₀ A B X v) + (∫ v in x₀'..(X ^ 2 / u), f₀ A B X v))) (Set.Icc x₀' x₁) :=
        (hinner_c1.mono (Set.Icc_subset_Icc_left hx0_x0')).sub (continuousOn_const.add hinner_c2)
      refine (hf0_2.mul heq_sub).congr fun u hu => ?_
      simp only [Pi.mul_apply]
      rw [hx0'_sub_int u hu]; ring_nf
    rw [← Set.uIcc_of_le hx0'_x1] at hc_t2 hc_t3 hc_t4
    have hcongr : (∫ u in x₀'..x₁, f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)) =
        ∫ u in x₀'..x₁, ((f₀ A B X u * (∫ v in x₀..x₀', f₀ A B X v)) +
          (f₀ A B X u * (∫ v in x₀'..(X ^ 2 / u), f₀ A B X v)) +
          (f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v))) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx0'_x1] at hu
      rw [hx0'_sub_int u hu]; ring
    rw [hcongr, intervalIntegral.integral_add (hc_t2.intervalIntegrable.add hc_t3.intervalIntegrable)
        hc_t4.intervalIntegrable,
      intervalIntegral.integral_add hc_t2.intervalIntegrable hc_t3.intervalIntegrable,
      intervalIntegral.integral_mul_const]
    rfl
  have hT1_bd : ‖∫ u in x₀..x₀', f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)‖ ≤
      32 * (N : ℝ) * η * (Real.log N) ^ 3 := by
    have hc_prod : ContinuousOn (fun u => f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v))
        (Set.Icc x₀ x₀') :=
      (hf0_c.mono (Set.Icc_subset_Icc_right hx0'_x1)).mul
        (hinner_c1.mono (Set.Icc_subset_Icc_right hx0'_x1))
    rw [← Set.uIcc_of_le hx0_x0'] at hc_prod
    have h1_mono : ∫ u in x₀..x₀', ‖f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)‖ ≤
        ∫ _ in x₀..x₀', (8 * Real.log N / (η * Real.sqrt N) * (8 * Real.sqrt N * (Real.log N) ^ 2)) :=
      intervalIntegral.integral_mono_on hx0_x0' hc_prod.norm.intervalIntegrable
        intervalIntegrable_const fun u hu => by
          have hnu1 : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2.trans hx0'_x1]
          have hnu2 : (N : ℝ) - u ≤ x₁ := by unfold x₀ x₁ at *; linarith [hu.1]
          rw [norm_mul]
          exact mul_le_mul (hstrip_pt hu) (hL1_sub hnu1 le_rfl hnu2) (norm_nonneg _) (by positivity)
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hx0_x0').trans h1_mono
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans ?_
    calc (x₀' - x₀) * (8 * Real.log N / (η * Real.sqrt N) * (8 * Real.sqrt N * (Real.log N) ^ 2))
        ≤ (X * η ^ 2) * (8 * Real.log N / (η * Real.sqrt N) * (8 * Real.sqrt N * (Real.log N) ^ 2)) :=
          mul_le_mul_of_nonneg_right hstrip_len (by positivity)
      _ = 32 * (N : ℝ) * η * (Real.log N) ^ 3 := by
          rw [hn]; field_simp [hη.ne', hsn.ne']; ring
  have hT2_bd : ‖(∫ u in x₀'..x₁, f₀ A B X u) * (∫ v in x₀..x₀', f₀ A B X v)‖ ≤
      32 * (N : ℝ) * η * (Real.log N) ^ 3 := by
    rw [norm_mul]
    have h1 := mul_le_mul (hL1_sub hx0'_x1 hx0_x0' le_rfl) hstrip_int (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    calc (8 * Real.sqrt N * (Real.log N) ^ 2) * (4 * Real.sqrt N * η * Real.log N)
        = 32 * (Real.sqrt N) ^ 2 * η * (Real.log N) ^ 3 := by ring
      _ = 32 * (N : ℝ) * η * (Real.log N) ^ 3 := by rw [Real.sq_sqrt hNp.le]
  have hT3_pt {u : ℝ} (hu : u ∈ Set.Icc x₀' x₁) :
      ‖f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)‖ ≤ 32 * (Real.log N) ^ 2 := by
    have hu0 : 0 < u := hx0_pos.trans_le (hx0_x0'.trans hu.1)
    have hnu_le : (N : ℝ) - u ≤ X ^ 2 / u := by
      rw [le_div_iff₀ hu0]
      have : ((N : ℝ) - u) * u = (2 * X - u) * u := by rw [hn]
      nlinarith [sq_nonneg (u - X)]
    have hswap_int : (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v) =
        -∫ v in ((N : ℝ) - u)..(X ^ 2 / u), f₀ A B X v :=
      intervalIntegral.integral_symm _ _
    rcases eq_or_ne u X with hux_eq | hux
    · subst u
      have heq : (N : ℝ) - X = X ^ 2 / X := by rw [hn]; field_simp [hXp.ne']; ring
      rw [hswap_int, heq, intervalIntegral.integral_same, norm_mul, norm_neg, norm_zero, mul_zero]
      positivity
    · let d := |u - X|
      have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hux)
      have hfu := f0_ibp_bound hN1 hn ha hab hBN (hx0_ge.trans (hx0_x0'.trans hu.1))
        (hu.2.trans hx1_le) hux
      have hlen : X ^ 2 / u - ((N : ℝ) - u) ≤ 4 * d ^ 2 / N := by
        have heq : X ^ 2 / u - ((N : ℝ) - u) = (u - X) ^ 2 / u := by
          rw [hn]; field_simp [hu0.ne']; ring
        rw [heq, ← sq_abs (u - X)]
        have h1 : (N : ℝ) / 4 ≤ u := hx0_ge.trans (hx0_x0'.trans hu.1)
        calc d ^ 2 / u ≤ d ^ 2 / ((N : ℝ) / 4) := div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) h1
          _ = 4 * d ^ 2 / N := by ring
      have hdiv_mem : X ^ 2 / u ∈ Set.Icc x₀ x₁ := by
        have hx0'u : x₀' ≤ X ^ 2 / u := by
          unfold x₀' at *; rw [le_div_iff₀ hu0, div_mul_eq_mul_div, div_le_iff₀ h1η_pos]
          calc X * u ≤ X * (X * (1 + η)) := mul_le_mul_of_nonneg_left hu.2 hXp.le
            _ = X ^ 2 * (1 + η) := by ring
        have hx1u : X ^ 2 / u ≤ x₁ := by
          unfold x₀' x₁ at *; rw [div_le_iff₀ hu0]
          calc X ^ 2 = X * (1 + η) * (X / (1 + η)) := by field_simp [h1η_pos.ne']
            _ ≤ X * (1 + η) * u := mul_le_mul_of_nonneg_left hu.1 (by positivity)
        exact ⟨hx0_x0'.trans hx0'u, hx1u⟩
      have hnu_mem : (N : ℝ) - u ∈ Set.Icc x₀ x₁ :=
        ⟨by unfold x₀ x₁ at *; linarith [hu.2], by unfold x₀ x₁ at *; linarith [hx0_x0'.trans hu.1]⟩
      have hfv {v : ℝ} (hv : v ∈ Set.Icc ((N : ℝ) - u) (X ^ 2 / u)) :
          ‖f₀ A B X v‖ ≤ 4 * Real.sqrt N * Real.log N / d := by
        have hv_mem : v ∈ Set.Icc x₀ x₁ := ⟨hnu_mem.1.trans hv.1, hv.2.trans hdiv_mem.2⟩
        have hv_sep : d / 2 ≤ |v - X| ∧ v ≠ X := by
          rcases lt_or_gt_of_ne hux with hu_lt | hu_gt
          · have hd_eq : d = X - u := by dsimp only [d]; rw [abs_of_neg (sub_neg.mpr hu_lt)]; ring
            have hv_gt : X < v := by
              have : X < (N : ℝ) - u := by rw [hn]; linarith
              exact this.trans_le hv.1
            have hv_sub : d / 2 ≤ v - X := by rw [hd_eq]; linarith [show (N : ℝ) - u = 2 * X - u by rw [hn], hv.1]
            exact ⟨by rwa [abs_of_pos (sub_pos.mpr hv_gt)], hv_gt.ne'⟩
          · have hd_eq : d = u - X := by dsimp only [d]; exact abs_of_pos (sub_pos.mpr hu_gt)
            have hv_lt : v < X := by
              have : X ^ 2 / u < X := by rw [div_lt_iff₀ hu0]; nlinarith only [hu_gt, hXp]
              exact hv.2.trans_lt this
            have hX_sub : d / 2 ≤ X - v := by
              have hu32 : u ≤ 3 / 2 * X := hu.2.trans hx1_le
              have h1 : X - X ^ 2 / u = X * d / u := by rw [hd_eq]; field_simp [hu0.ne']
              have h2 : d / 2 ≤ X * d / u := by
                rw [le_div_iff₀ hu0]
                calc d / 2 * u ≤ d / 2 * (3 / 2 * X) := mul_le_mul_of_nonneg_left hu32 (by positivity)
                  _ ≤ X * d := by nlinarith only [hd_pos, hXp]
              linarith only [h1, h2, hv.2]
            exact ⟨by rw [abs_of_neg (sub_neg.mpr hv_lt)]; linarith only [hX_sub], hv_lt.ne⟩
        have hbdv := f0_ibp_bound hN1 hn ha hab hBN (hx0_ge.trans hv_mem.1) (hv_mem.2.trans hx1_le) hv_sep.2
        refine hbdv.trans ?_
        calc 2 * Real.sqrt N * Real.log N / |v - X|
            ≤ 2 * Real.sqrt N * Real.log N / (d / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hv_sep.1
          _ = 4 * Real.sqrt N * Real.log N / d := by ring
      have hinner_bd : ‖∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v‖ ≤
          (4 * d ^ 2 / N) * (4 * Real.sqrt N * Real.log N / d) := by
        rw [hswap_int, norm_neg]
        have hi := (hf0_int hnu_mem hdiv_mem).norm
        have hm := (intervalIntegral.norm_integral_le_integral_norm hnu_le).trans
          (intervalIntegral.integral_mono_on hnu_le hi intervalIntegrable_const fun v hv => hfv hv)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      rw [norm_mul]
      calc ‖f₀ A B X u‖ * ‖∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v‖
          ≤ (2 * Real.sqrt N * Real.log N / d) * ((4 * d ^ 2 / N) * (4 * Real.sqrt N * Real.log N / d)) :=
            mul_le_mul hfu hinner_bd (norm_nonneg _) (by positivity)
        _ = 32 * (Real.log N) ^ 2 := by
            have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
            field_simp [hNp.ne', hd_pos.ne']
            rw [hsqN]; ring
  have hT3_bd : ‖∫ u in x₀'..x₁, f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)‖ ≤
      32 * (N : ℝ) * η * (Real.log N) ^ 3 := by
    have hinner_c3 : ContinuousOn (fun u => ∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)
        (Set.Icc x₀' x₁) := by
      have heq_sub : ContinuousOn (fun u => (∫ v in x₀..((N : ℝ) - u), f₀ A B X v) -
          ((∫ v in x₀..x₀', f₀ A B X v) + (∫ v in x₀'..(X ^ 2 / u), f₀ A B X v))) (Set.Icc x₀' x₁) :=
        (hinner_c1.mono (Set.Icc_subset_Icc_left hx0_x0')).sub (continuousOn_const.add hinner_c2)
      refine heq_sub.congr fun u hu => ?_
      dsimp only
      rw [hx0'_sub_int u hu]; ring
    have hc_prod : ContinuousOn (fun u => f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v))
        (Set.Icc x₀' x₁) := (hf0_c.mono (Set.Icc_subset_Icc_left hx0_x0')).mul hinner_c3
    rw [← Set.uIcc_of_le hx0'_x1] at hc_prod
    have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx0'_x1).trans
      (intervalIntegral.integral_mono_on hx0'_x1 hc_prod.norm.intervalIntegrable
        (intervalIntegrable_const (μ := volume)) fun u hu => hT3_pt hu)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen_le : x₁ - x₀' ≤ (N : ℝ) * η := by
      unfold x₁ x₀'
      have h1_eq : X * (1 + η) - X / (1 + η) = X * η * ((2 + η) / (1 + η)) := by
        field_simp [h1η_pos.ne']; ring
      have h2_le : (2 + η) / (1 + η) ≤ 2 := by rw [div_le_iff₀ h1η_pos]; linarith
      rw [h1_eq]
      calc X * η * ((2 + η) / (1 + η)) ≤ X * η * 2 := mul_le_mul_of_nonneg_left h2_le (by positivity)
        _ = (N : ℝ) * η := by rw [hn]; ring
    have hlog23 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by nlinarith [hl1]
    calc ‖∫ u in x₀'..x₁, f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)‖
        ≤ (x₁ - x₀') * (32 * (Real.log N) ^ 2) := h1
      _ ≤ ((N : ℝ) * η) * (32 * (Real.log N) ^ 3) :=
          mul_le_mul hlen_le (by linarith) (by positivity) (by positivity)
      _ = 32 * (N : ℝ) * η * (Real.log N) ^ 3 := by ring
  have hdiff : I_tri x₀ x₁ N (f₀ A B X) (f₀ A B X) - I_mul A B X η =
      (∫ u in x₀..x₀', f₀ A B X u * (∫ v in x₀..((N : ℝ) - u), f₀ A B X v)) +
        ((∫ u in x₀'..x₁, f₀ A B X u) * (∫ v in x₀..x₀', f₀ A B X v)) +
        (∫ u in x₀'..x₁, f₀ A B X u * (∫ v in (X ^ 2 / u)..((N : ℝ) - u), f₀ A B X v)) := by
    rw [hf_split1, hf_split2]; ring
  rw [hdiff]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hT1_bd hT2_bd)) hT3_bd)
  linarith [htri]

lemma exp_sinc_int {η' θ : ℝ} (hη' : 0 < η') :
    ∫ s in (-η')..η', Complex.exp (Complex.I * ((θ * s : ℝ) : ℂ)) =
      ((2 * η' * Real.sinc (η' * θ) : ℝ) : ℂ) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · have hder : ∀ s ∈ Set.uIcc (-η') η',
        HasDerivAt (fun t => Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) / (Complex.I * (θ : ℂ)))
          (Complex.exp (Complex.I * ((θ * s : ℝ) : ℂ))) s := fun s _ => by
      have hd := (((hasDerivAt_id s).const_mul θ).ofReal_comp.const_mul Complex.I).cexp
      have hden : Complex.I * (θ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
      refine (hd.div_const _).congr_deriv ?_
      simp only [id_eq]; push_cast
      rw [mul_one, mul_div_cancel_right₀ _ hden]
    have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((θ * s : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.continuousOn.intervalIntegrable]
    have he1 : Complex.exp (Complex.I * ((θ * η' : ℝ) : ℂ)) =
        (Real.cos (θ * η') : ℂ) + (Real.sin (θ * η') : ℂ) * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    have he2 : Complex.exp (Complex.I * ((θ * (-η') : ℝ) : ℂ)) =
        (Real.cos (θ * η') : ℂ) - (Real.sin (θ * η') : ℂ) * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
      simp [mul_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
    rw [← sub_div, he1, he2, Real.sinc_of_ne_zero (mul_ne_zero hη'.ne' hθ)]
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hηc : (η' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη'.ne'
    rw [mul_comm θ η']
    push_cast
    field_simp [hθc, hηc, Complex.I_ne_zero]
    ring

noncomputable def I_bot (A B η : ℝ) : ℂ :=
  let η' := Real.log (1 + η)
  (∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)) *
    (∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
      Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ))))

noncomputable def I_diag (A B η : ℝ) : ℂ :=
  let η' := Real.log (1 + η)
  ∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
    ((∫ y in A..B, znD y * (2 * η' * Real.sinc (η' * (y - z))) : ℝ) : ℂ)

lemma I_mul_split {A B X η : ℝ} (hA0 : 0 < A) (hab : A ≤ B) (hX : 0 < X) (hη : 0 < η) :
    I_mul A B X η = (X : ℂ) * (I_diag A B η - I_bot A B η) := by
  let η' := Real.log (1 + η)
  have h1η : 0 < 1 + η := by linarith
  have hη' : 0 < η' := Real.log_pos (by linarith)
  have hη'_neg : -η' ≤ η' := by linarith
  have hx0'_eq : X / (1 + η) = X * Real.exp (-η') := by
    rw [Real.exp_neg, Real.exp_log h1η, div_eq_mul_inv]
  have hx1_eq : X * (1 + η) = X * Real.exp η' := by rw [Real.exp_log h1η]
  have hsub_u := integral_sub_X_exp (g := fun u => f₀ A B X u * (∫ v in (X / (1 + η))..(X ^ 2 / u), f₀ A B X v))
    hX (a := -η') (b := η')
  rw [← hx0'_eq, ← hx1_eq] at hsub_u
  have hsub_v (s : ℝ) : (X * Real.exp s) • (f₀ A B X (X * Real.exp s) *
      (∫ v in (X / (1 + η))..(X ^ 2 / (X * Real.exp s)), f₀ A B X v)) =
      (X : ℂ) * (((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
        (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t))) := by
    have h1 := integral_sub_X_exp (g := f₀ A B X) hX (a := -η') (b := -s)
    have hdiv_eq : X ^ 2 / (X * Real.exp s) = X * Real.exp (-s) := by
      rw [Real.exp_neg]; field_simp [hX.ne']
    rw [← hx0'_eq, ← hdiv_eq] at h1
    rw [h1]
    have hs_eq : (X * Real.exp s) • (-(Z₀ A B ((X * Real.exp s) / X)) / (Real.sqrt (X * Real.exp s) : ℂ)) =
        -((Real.sqrt X : ℂ) * ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)) := by
      have hsq : (Real.sqrt (X * Real.exp s) : ℝ) = Real.sqrt X * Real.exp (s / 2) := by
        rw [Real.sqrt_mul hX.le, ← Real.exp_half s]
      rw [mul_div_cancel_left₀ _ hX.ne', Complex.real_smul, hsq]
      have hsqX : (X : ℂ) = (Real.sqrt X : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hX.le).symm
      have hsqe : (Real.exp s : ℂ) = ((Real.exp (s / 2) : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast (show Real.exp s = Real.exp (s / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf)
      have hsnz : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
      have henz : ((Real.exp (s / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (s / 2)).ne'
      rw [Complex.ofReal_mul, hsqX, hsqe]
      push_cast
      field_simp [hsnz, henz]
    have hinner_eq : (∫ t in (-η')..(-s), (X * Real.exp t) • f₀ A B X (X * Real.exp t)) =
        -(Real.sqrt X : ℂ) * ∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hsq : (Real.sqrt (X * Real.exp t) : ℝ) = Real.sqrt X * Real.exp (t / 2) := by
        rw [Real.sqrt_mul hX.le, ← Real.exp_half t]
      unfold f₀
      rw [mul_div_cancel_left₀ _ hX.ne', Complex.real_smul, hsq]
      have hsqX : (X : ℂ) = (Real.sqrt X : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hX.le).symm
      have hsqe : (Real.exp t : ℂ) = ((Real.exp (t / 2) : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast (show Real.exp t = Real.exp (t / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf)
      have hsnz : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
      have henz : ((Real.exp (t / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (t / 2)).ne'
      rw [Complex.ofReal_mul, hsqX, hsqe]
      push_cast
      field_simp [hsnz, henz]
    rw [← smul_mul_assoc, hinner_eq]
    unfold f₀
    rw [hs_eq]
    have hsqX : (Real.sqrt X : ℂ) * (Real.sqrt X : ℂ) = (X : ℂ) := by
      rw [← sq]; exact_mod_cast Real.sq_sqrt hX.le
    calc -((Real.sqrt X : ℂ) * ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)) *
          (-(Real.sqrt X : ℂ) * ∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t))
        = ((Real.sqrt X : ℂ) * (Real.sqrt X : ℂ)) * (((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
            ∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t)) := by ring
      _ = _ := by rw [hsqX]
  have hinner_eval (s : ℝ) (hs : s ∈ Set.Icc (-η') η') :
      (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t)) =
        (∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ)))) -
        (∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)))) := by
    have hns : -η' ≤ -s := by linarith [hs.2]
    have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
    have hc_prod : ContinuousOn (Function.uncurry fun t z : ℝ =>
        (znD z : ℂ) * Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ)))
        (Set.Icc (-η') (-s) ×ˢ Set.Icc A B) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (znD p.2 : ℂ)) (Set.Icc (-η') (-s) ×ˢ Set.Icc A B) :=
        Complex.continuous_ofReal.comp_continuousOn
          (hD_c.comp (continuousOn_snd (s := Set.Icc (-η') (-s) ×ˢ Set.Icc A B)) fun _ hp => hp.2)
      have h2 : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ)))
          (Set.Icc (-η') (-s) ×ˢ Set.Icc A B) :=
        Complex.continuous_exp.comp_continuousOn ((continuousOn_const.add
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd (s := _))).mul continuousOn_const)).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst (s := _))))
      exact h1.mul h2
    have hpull : (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t)) =
        ∫ t in (-η')..(-s), ∫ z in A..B,
          (znD z : ℂ) * Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold Z₀
      rw [Real.log_exp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have hexp : ((Real.exp (t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((z * t : ℝ) : ℂ)) =
          Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((Real.exp (t / 2) : ℝ) : ℂ) * ((znD z : ℂ) * Complex.exp (Complex.I * ((z * t : ℝ) : ℂ)))
          = (znD z : ℂ) * (((Real.exp (t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((z * t : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]
    rw [hpull, interval_swap_cont hns hab _ hc_prod]
    have hden_ne {z : ℝ} (hz : z ∈ Set.Icc A B) : (1 / 2 : ℂ) + (z : ℂ) * Complex.I ≠ 0 := by
      intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hA0.trans_le hz.1]
    have hinner_z (z : ℝ) (hz : z ∈ Set.Icc A B) :
        (∫ t in (-η')..(-s), (znD z : ℂ) * Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ))) =
        ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ))) -
        ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ))) := by
      rw [intervalIntegral.integral_const_mul]
      have hder : ∀ t ∈ Set.uIcc (-η') (-s), HasDerivAt (fun x : ℝ =>
            Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (x : ℂ)) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I))
          (Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ))) t := fun t _ => by
        have hd1 := ((hasDerivAt_id t).ofReal_comp.const_mul ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)).cexp
        refine (hd1.div_const _).congr_deriv ?_
        simp only [id_eq]; push_cast
        rw [mul_one, mul_div_cancel_right₀ _ (hden_ne hz)]
      have hc_t : Continuous (fun t : ℝ => Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc_t.continuousOn.intervalIntegrable]
      push_cast
      have he1 : (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * -(s : ℂ)) = -(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ)) := by ring
      have he2 : (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * -(η' : ℂ)) = -(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)) := by ring
      rw [he1, he2]; ring
    have hcongr : (∫ z in A..B, ∫ t in (-η')..(-s),
          (znD z : ℂ) * Complex.exp (((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (t : ℂ))) =
        ∫ z in A..B, (((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
            Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ))) -
          ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
            Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)))) :=
      intervalIntegral.integral_congr fun z hz => by rw [Set.uIcc_of_le hab] at hz; exact hinner_z z hz
    have hc_z (x : ℝ) : IntervalIntegrable (fun z => ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
        Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (x : ℂ)))) volume A B := by
      have hc : ContinuousOn (fun z => ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (x : ℂ)))) (Set.Icc A B) :=
        ((Complex.continuous_ofReal.comp_continuousOn hD_c).div
          (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const))
          fun z hz => hden_ne hz).mul
          (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.add
            ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
              continuousOn_const)).mul continuousOn_const).neg)
      rw [← Set.uIcc_of_le hab] at hc; exact hc.intervalIntegrable
    rw [hcongr, intervalIntegral.integral_sub (hc_z s) (hc_z η')]
  have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
  have hZ0_c : ContinuousOn (fun s : ℝ => Z₀ A B (Real.exp s)) (Set.Icc (-η') η') :=
    (Z₀_continuousOn hA0 hab (a := Real.exp (-η')) (b := Real.exp η') (Real.exp_pos _)).comp
      Real.continuous_exp.continuousOn fun s hs => ⟨Real.exp_le_exp.mpr hs.1, Real.exp_le_exp.mpr hs.2⟩
  have heZ_c : ContinuousOn (fun s : ℝ => ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s))
      (Set.Icc (-η') η') :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp
      (continuous_id.div_const 2)).continuousOn).mul hZ0_c
  let cbot : ℂ := ∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
    Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)))
  let Ftop (s : ℝ) : ℂ := Z₀ A B (Real.exp s) * ∫ z in A..B,
    ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) * Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ))
  have hprod_eq (s : ℝ) (hs : s ∈ Set.Icc (-η') η') :
      ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
          (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t)) =
        Ftop s - ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) * cbot := by
    rw [hinner_eval s hs, mul_sub]
    have hft : ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
        (∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ)))) = Ftop s := by
      dsimp only [Ftop]
      rw [mul_assoc, ← mul_assoc ((Real.exp (s / 2) : ℝ) : ℂ) (Z₀ A B (Real.exp s)),
        mul_comm ((Real.exp (s / 2) : ℝ) : ℂ) (Z₀ A B (Real.exp s)), mul_assoc (Z₀ A B (Real.exp s))]
      refine congrArg (Z₀ A B (Real.exp s) * ·) ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have hexp : ((Real.exp (s / 2) : ℝ) : ℂ) * Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ))) =
          Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((Real.exp (s / 2) : ℝ) : ℂ) * (((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
            Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ))))
          = ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) * (((Real.exp (s / 2) : ℝ) : ℂ) *
              Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (s : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    rw [hft]
  have hden_ne {z : ℝ} (hz : z ∈ Set.Icc A B) : (1 / 2 : ℂ) + (z : ℂ) * Complex.I ≠ 0 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hA0.trans_le hz.1]
  have hc_top : ContinuousOn (Function.uncurry fun s z : ℝ =>
      Z₀ A B (Real.exp s) * (((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
        Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ)))) (Set.Icc (-η') η' ×ˢ Set.Icc A B) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Z₀ A B (Real.exp p.1)) (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
      hZ0_c.comp (continuousOn_fst (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)) fun _ hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => (znD p.2 : ℂ) / ((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hD_c.comp (continuousOn_snd (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)) fun _ hp => hp.2)).div
        (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_snd (s := Set.Icc (-η') η' ×ˢ Set.Icc A B))).mul continuousOn_const))
        fun _ hp => hden_ne hp.2
    have h3 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-Complex.I * ((p.2 * p.1 : ℝ) : ℂ)))
        (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_snd (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)).mul (continuousOn_fst (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)))))
    exact h1.mul (h2.mul h3)
  have hFtop_c : ContinuousOn Ftop (Set.Icc (-η') η') := by
    let g_c (s z : ℝ) : ℂ := ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
      Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ))
    have hD_bd : ContinuousOn (fun z : ℝ => (znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) (Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn hD_c).div
        (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const))
        fun z hz => hden_ne hz
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_bd
    have hG_c : Continuous (fun s => ∫ z in Set.Ioc A B, g_c s z) := by
      refine continuous_of_dominated (bound := fun _ => max M0 0)
        (fun s => by
          have hc : ContinuousOn (fun z => g_c s z) (Set.Icc A B) :=
            hD_bd.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
              (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul continuousOn_const))))
          exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun z hz => by
          simp only [g_c, norm_mul]
          rw [show -Complex.I * ((z * s : ℝ) : ℂ) = Complex.I * ((-z * s : ℝ) : ℂ) by push_cast; ring,
            mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hM0 z (Set.Ioc_subset_Icc_self hz)).trans (le_max_left _ _))
        (integrable_const _) (ae_of_all _ fun z => Continuous.mul continuous_const
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))))
    refine hZ0_c.mul (hG_c.continuousOn.congr fun s _ => ?_)
    exact intervalIntegral.integral_of_le (μ := volume) hab
  have hFtop_eval : (∫ s in (-η')..η', Ftop s) = I_diag A B η := by
    have h1 : (∫ s in (-η')..η', Ftop s) = ∫ s in (-η')..η', ∫ z in A..B,
        Z₀ A B (Real.exp s) * (((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [Ftop]
      rw [← intervalIntegral.integral_const_mul]
    rw [h1, interval_swap_cont hη'_neg hab _ hc_top]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hab] at hz
    have hpull_z : (∫ s in (-η')..η', Z₀ A B (Real.exp s) * (((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ)))) =
        ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          (∫ s in (-η')..η', Z₀ A B (Real.exp s) * Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hpull_z]
    congr 1
    have hinner_sy : (∫ s in (-η')..η', Z₀ A B (Real.exp s) * Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ))) =
        ∫ s in (-η')..η', ∫ y in A..B, (znD y : ℂ) * Complex.exp (Complex.I * (((y - z) * s : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold Z₀
      rw [Real.log_exp, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hexp : Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((z * s : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((y - z) * s : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc, hexp]
    have hc_sy : ContinuousOn (Function.uncurry fun s y : ℝ =>
        (znD y : ℂ) * Complex.exp (Complex.I * (((y - z) * s : ℝ) : ℂ)))
        (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hD_c.comp (continuousOn_snd (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)) fun _ hp => hp.2)).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_snd (s := Set.Icc (-η') η' ×ˢ Set.Icc A B)).sub continuousOn_const).mul
              (continuousOn_fst (s := Set.Icc (-η') η' ×ˢ Set.Icc A B))))))
    rw [hinner_sy, interval_swap_cont hη'_neg hab _ hc_sy]
    have hsinc_y : (∫ y in A..B, ∫ s in (-η')..η',
          (znD y : ℂ) * Complex.exp (Complex.I * (((y - z) * s : ℝ) : ℂ))) =
        ∫ y in A..B, ((znD y * (2 * η' * Real.sinc (η' * (y - z))) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [intervalIntegral.integral_const_mul, exp_sinc_int hη']
      push_cast; ring
    rw [hsinc_y, intervalIntegral.integral_ofReal]
  have houter_eq : (∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
        (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t))) =
      I_diag A B η - I_bot A B η := by
    have hcongr : (∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
          (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t))) =
        ∫ s in (-η')..η', (Ftop s - ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) * cbot) :=
      intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le hη'_neg] at hs; exact hprod_eq s hs
    rw [← Set.uIcc_of_le hη'_neg] at hFtop_c heZ_c
    rw [hcongr, intervalIntegral.integral_sub hFtop_c.intervalIntegrable (heZ_c.mul_const cbot).intervalIntegrable,
      hFtop_eval, intervalIntegral.integral_mul_const]
    rfl
  unfold I_mul
  rw [hsub_u]
  have hpull_X : (∫ s in (-η')..η', (X * Real.exp s) • (f₀ A B X (X * Real.exp s) *
        (∫ v in (X / (1 + η))..(X ^ 2 / (X * Real.exp s)), f₀ A B X v))) =
      (X : ℂ) * ∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s) *
        (∫ t in (-η')..(-s), ((Real.exp (t / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => hsub_v s
  rw [hpull_X, houter_eq]

lemma I_bot_bound {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    ‖(X : ℂ) * I_bot A B η‖ ≤ 12 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) := by
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  let η' := Real.log (1 + η)
  have hη' : 0 < η' := Real.log_pos (by linarith)
  have hη'_neg : -η' ≤ η' := by linarith
  have hη'_lo : η / 2 ≤ η' := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 + η) (by linarith : 1 + η ≤ 3 / 2)).1
    rw [abs_of_pos hη', show (1 : ℝ) + η - 1 = η by ring, abs_of_pos hη] at h1
    exact h1
  have hη'_hi : η' ≤ η := by
    simpa [η'] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
  have hD_bd {y : ℝ} (hy : y ∈ Set.Icc A B) : |znD y| ≤ Real.log N := by
    have hy0 : 0 < y := hA0.trans_le hy.1
    have h100 : 100 ≤ y := ha.trans hy.1
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    rw [abs_of_nonneg hD0]; unfold znD
    have hlog : Real.log (y / (2 * Real.pi)) ≤ Real.log N :=
      Real.log_le_log (div_pos hy0 (by positivity))
        ((div_le_self hy0.le (by linarith [Real.pi_gt_three])).trans (hy.2.trans hBN))
    exact (div_le_self (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four]))
      (by linarith [Real.pi_gt_three])).trans hlog
  have hden_ge {y : ℝ} (hy : A ≤ y) : y ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    have hy0 : 0 < y := hA0.trans_le hy
    have him : (((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
    calc y = |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hy0]
      _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hden_ne {y : ℝ} (hy : A ≤ y) : (1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h; have := hden_ge hy; rw [h, norm_zero] at this; linarith [hA0.trans_le hy]
  have hF1 : ‖∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)‖ ≤ 3 * (Real.log N) ^ 2 := by
    have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
    have hc_prod : ContinuousOn (Function.uncurry fun s y : ℝ =>
        (znD y : ℂ) * Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ)))
        (Set.Icc (-η') η' ×ˢ Set.Icc A B) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (znD p.2 : ℂ)) (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
        Complex.continuous_ofReal.comp_continuousOn (hD_c.comp (continuousOn_snd (s := _)) fun _ hp => hp.2)
      have h2 : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ)))
          (Set.Icc (-η') η' ×ˢ Set.Icc A B) :=
        Complex.continuous_exp.comp_continuousOn ((continuousOn_const.add
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd (s := _))).mul continuousOn_const)).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst (s := _))))
      exact h1.mul h2
    have hpull : (∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)) =
        ∫ s in (-η')..η', ∫ y in A..B,
          (znD y : ℂ) * Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold Z₀; rw [Real.log_exp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hexp : ((Real.exp (s / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)) =
          Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.exp (s / 2) : ℝ) : ℂ) * ((znD y : ℂ) * Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)))
          = (znD y : ℂ) * (((Real.exp (s / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * s : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]
    rw [hpull, interval_swap_cont hη'_neg hab _ hc_prod]
    let G (y : ℝ) : ℂ := ((znD y : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (η' : ℂ)) -
        Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (-η' : ℝ)))
    have hG_eq (y : ℝ) (hy : y ∈ Set.Icc A B) :
        (∫ s in (-η')..η', (znD y : ℂ) * Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ))) = G y := by
      rw [intervalIntegral.integral_const_mul]
      have hder : ∀ s ∈ Set.uIcc (-η') η', HasDerivAt (fun t : ℝ =>
            Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
          (Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ))) s := fun s _ => by
        have hd1 := ((hasDerivAt_id s).ofReal_comp.const_mul ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).cexp
        refine (hd1.div_const _).congr_deriv ?_
        simp only [id_eq]; push_cast
        rw [mul_one, mul_div_cancel_right₀ _ (hden_ne hy.1)]
      have hc_s : Continuous (fun s : ℝ => Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc_s.continuousOn.intervalIntegrable]
      dsimp only [G]; push_cast; ring
    have hcongr : (∫ y in A..B, ∫ s in (-η')..η',
          (znD y : ℂ) * Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ))) = ∫ y in A..B, G y :=
      intervalIntegral.integral_congr fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact hG_eq y hy
    have hG_c : ContinuousOn G (Set.Icc A B) := by
      refine ((Complex.continuous_ofReal.comp_continuousOn hD_c).div
        (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const))
        fun y hy => hden_ne hy.1).mul ?_
      refine (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.add
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
          continuousOn_const)).mul continuousOn_const)).sub
        (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.add
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
            continuousOn_const)).mul continuousOn_const))
    have hexp_half : Real.exp (η' / 2) ≤ 2 := by
      have h1 : Real.exp (η' / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hexp_neg : Real.exp (-η' / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_id (s := Set.Icc A B)).inv₀ fun y hy => (hA0.trans_le hy.1).ne'
    have hlog_int : ∫ y in A..B, y⁻¹ = Real.log (B / A) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun y => y⁻¹)
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (hA0.trans_le hy.1).ne')
        hcont_inv.intervalIntegrable, Real.log_div hB0.ne' hA0.ne']
    rw [← Set.uIcc_of_le hab] at hG_c
    rw [hcongr]
    have hmaj_i : IntervalIntegrable (fun y => (3 * Real.log N) * y⁻¹) volume A B :=
      (hcont_inv.const_mul (3 * Real.log N)).intervalIntegrable
    have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hG_c.norm.intervalIntegrable hmaj_i fun y hy => by
          have hy0 : 0 < y := hA0.trans_le hy.1
          have hsub_bd : ‖Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (η' : ℂ)) -
              Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (-η' : ℝ))‖ ≤ 3 := by
            have hn1 : ‖Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (η' : ℂ))‖ ≤ 2 := by
              have he : Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (η' : ℂ)) =
                  ((Real.exp (η' / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * η' : ℝ) : ℂ)) := by
                rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
              rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hexp_half
            have hn2 : ‖Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (-η' : ℝ))‖ ≤ 1 := by
              have he : Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (-η' : ℝ)) =
                  ((Real.exp (-η' / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * (-η') : ℝ) : ℂ)) := by
                rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
              rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hexp_neg
            exact (norm_sub_le _ _).trans (by linarith)
          dsimp only [G]
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
          have hq : |znD y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ Real.log N * y⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul (hD_bd hy) (inv_anti₀ hy0 (hden_ge hy.1)) (inv_nonneg.mpr (norm_nonneg _)) hl0
          calc (|znD y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖) *
                ‖Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (η' : ℂ)) -
                  Complex.exp (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (-η' : ℝ))‖
              ≤ (Real.log N * y⁻¹) * 3 := mul_le_mul hq hsub_bd (norm_nonneg _) (by positivity)
            _ = (3 * Real.log N) * y⁻¹ := by ring)
    rw [intervalIntegral.integral_const_mul, hlog_int] at hm
    have hlogBA : Real.log (B / A) ≤ Real.log N :=
      Real.log_le_log (div_pos hB0 hA0) ((div_le_self hB0.le (by linarith)).trans hBN)
    exact hm.trans ((mul_le_mul_of_nonneg_left hlogBA (by positivity)).trans_eq (by ring))
  have hF2 : ‖∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
      Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)))‖ ≤ 4 * Real.log N / (A * η') := by
    have hpull : (∫ z in A..B, ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ)))) =
        ((Real.exp (-η' / 2) : ℝ) : ℂ) * ∫ z in A..B,
          ((znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
            Complex.exp (Complex.I * ((z * (-η') : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have hexp : Complex.exp (-(((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * (η' : ℂ))) =
          ((Real.exp (-η' / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((z * (-η') : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    let den (z : ℝ) : ℂ := (1 / 2 : ℂ) + (z : ℂ) * Complex.I
    let u (z : ℝ) : ℂ := (znD z : ℂ) / den z
    let u' (z : ℝ) : ℂ := ((1 / (2 * Real.pi * z) : ℝ) : ℂ) / den z -
      Complex.I * (znD z : ℂ) / (den z) ^ 2
    let v (z : ℝ) : ℂ := Complex.exp (Complex.I * ((z * (-η') : ℝ) : ℂ)) / (Complex.I * (-η' : ℂ))
    let v' (z : ℝ) : ℂ := Complex.exp (Complex.I * ((z * (-η') : ℝ) : ℂ))
    have hu : ∀ z ∈ Set.uIcc A B, HasDerivAt u (u' z) z := fun z hz => by
      rw [Set.uIcc_of_le hab] at hz
      have hz0 : 0 < z := hA0.trans_le hz.1
      have hd_zn : HasDerivAt (fun t => (znD t : ℂ)) ((1 / (2 * Real.pi * z) : ℝ) : ℂ) z := by
        have hd := (((hasDerivAt_id z).div_const (2 * Real.pi)).log
          (div_ne_zero hz0.ne' (by positivity))).div_const (2 * Real.pi)
        refine (hd.congr_deriv ?_).ofReal_comp
        simp only [id_eq]; field_simp [hz0.ne', Real.pi_ne_zero]
      have hd_den : HasDerivAt den Complex.I z := by
        have := ((hasDerivAt_id z).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
        refine this.congr_deriv ?_; push_cast; ring
      have hd := hd_zn.div hd_den (hden_ne hz.1)
      refine hd.congr_deriv ?_
      have hne := hden_ne hz.1
      dsimp only [u']; field_simp [hne]
    have hv : ∀ z ∈ Set.uIcc A B, HasDerivAt v (v' z) z := fun z _ => by
      have hd := (((hasDerivAt_id z).mul_const (-η')).ofReal_comp.const_mul Complex.I).cexp
      have hne : Complex.I * (-η' : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hη'.ne'))
      refine (hd.div_const _).congr_deriv ?_
      simp only [id_eq]; push_cast
      rw [one_mul, mul_div_cancel_right₀ _ hne]; dsimp only [v']; push_cast; rfl
    have hu'c : ContinuousOn u' (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      have hdc : ContinuousOn den (Set.Icc A B) :=
        continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const)
      have hc1 : ContinuousOn (fun z => ((1 / (2 * Real.pi * z) : ℝ) : ℂ)) (Set.Icc A B) :=
        Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div (continuousOn_const.mul (continuousOn_id (s := Set.Icc A B))) fun z hz =>
            mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) (hA0.trans_le hz.1).ne')
      exact (hc1.div hdc fun z hz => hden_ne hz.1).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (znD_continuousOn hA0 hab))).div
          (hdc.pow 2) fun z hz => pow_ne_zero 2 (hden_ne hz.1))
    have hv'c : ContinuousOn v' (Set.uIcc A B) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'c.intervalIntegrable hv'c.intervalIntegrable
    have hv_bd (z : ℝ) : ‖v z‖ = (η')⁻¹ := by
      dsimp only [v]
      rw [norm_div, mul_comm Complex.I ((z * (-η') : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I,
        norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos hη', one_div]
    have hu_bd {z : ℝ} (hz : z ∈ Set.Icc A B) : ‖u z‖ ≤ Real.log N / A := by
      dsimp only [u, den]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (hD_bd hz) (inv_anti₀ hA0 (hz.1.trans (hden_ge hz.1)))
        (inv_nonneg.mpr (norm_nonneg _)) hl0
    have hB_bd : ‖u B * v B‖ ≤ Real.log N / (A * η') := by
      rw [norm_mul, hv_bd]
      exact (mul_le_mul_of_nonneg_right (hu_bd ⟨hab, le_rfl⟩) (by positivity)).trans_eq (by ring)
    have hA_bd : ‖u A * v A‖ ≤ Real.log N / (A * η') := by
      rw [norm_mul, hv_bd]
      exact (mul_le_mul_of_nonneg_right (hu_bd ⟨le_rfl, hab⟩) (by positivity)).trans_eq (by ring)
    have hI_bd : ‖∫ z in A..B, u' z * v z‖ ≤ 2 * Real.log N / (A * η') := by
      have hcont_inv2 : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact ((continuousOn_id (s := Set.Icc A B)).pow 2).inv₀ fun y hy =>
          by dsimp; exact pow_ne_zero 2 (hA0.trans_le hy.1).ne'
      have hinv2_int : ∫ y in A..B, (y ^ 2)⁻¹ = A⁻¹ - B⁻¹ := by
        have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := fun y hy => by
          rw [Set.uIcc_of_le hab] at hy
          exact ((hasDerivAt_inv (hA0.trans_le hy.1).ne').neg).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv2.intervalIntegrable]
        ring
      have hi_uv : IntervalIntegrable (fun z => ‖u' z * v z‖) volume A B :=
        ((hu'c.mul (hv'c.div_const _)).norm).intervalIntegrable
      have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
        (intervalIntegral.integral_mono_on hab hi_uv
          (hcont_inv2.const_mul (2 * Real.log N / η')).intervalIntegrable fun z hz => by
            have hz0 : 0 < z := hA0.trans_le hz.1
            have hsq : z ^ 2 ≤ ‖den z‖ ^ 2 :=
              sq_le_sq' (by linarith [hden_ge hz.1]) (hden_ge hz.1)
            have ht1 : ‖((1 / (2 * Real.pi * z) : ℝ) : ℂ) / den z‖ ≤ (z ^ 2)⁻¹ := by
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg zero_le_one (by positivity : 0 ≤ 2 * Real.pi * z))]
              calc 1 / (2 * Real.pi * z) / ‖den z‖ ≤ (1 / z) / z :=
                    div_le_div₀ (by positivity)
                      (div_le_div_of_nonneg_left zero_le_one hz0 (by nlinarith [Real.pi_gt_three]))
                      hz0 (hden_ge hz.1)
                _ = (z ^ 2)⁻¹ := by ring
            have ht2 : ‖Complex.I * (znD z : ℂ) / (den z) ^ 2‖ ≤ Real.log N * (z ^ 2)⁻¹ := by
              rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
                div_eq_mul_inv]
              exact mul_le_mul (hD_bd hz) (inv_anti₀ (sq_pos_of_pos hz0) hsq)
                (inv_nonneg.mpr (sq_nonneg _)) hl0
            have hu'z : ‖u' z‖ ≤ 2 * Real.log N * (z ^ 2)⁻¹ := by
              have h1 := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
              have h2 : (z ^ 2)⁻¹ ≤ Real.log N * (z ^ 2)⁻¹ := by nlinarith [inv_nonneg.mpr (sq_nonneg z), hl1]
              linarith
            rw [norm_mul, hv_bd]
            calc ‖u' z‖ * (η')⁻¹ ≤ (2 * Real.log N * (z ^ 2)⁻¹) * (η')⁻¹ :=
                  mul_le_mul_of_nonneg_right hu'z (by positivity)
              _ = (2 * Real.log N / η') * (z ^ 2)⁻¹ := by ring)
      rw [intervalIntegral.integral_const_mul, hinv2_int] at hm
      have hsub_le : A⁻¹ - B⁻¹ ≤ A⁻¹ := by linarith [inv_pos.mpr hB0]
      exact hm.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hbibp : ‖∫ z in A..B, u z * v' z‖ ≤ 4 * Real.log N / (A * η') := by
      rw [hibp]
      have htri := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB_bd hA_bd)) hI_bd)
      exact htri.trans_eq (by ring)
    have hexp1 : Real.exp (-η' / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_mul hexp1 hbibp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [I_bot]
  change ‖(X : ℂ) * ((∫ s in (-η')..η', ((Real.exp (s / 2) : ℝ) : ℂ) * Z₀ A B (Real.exp s)) * _)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
  calc X * (‖∫ s in (-η')..η', _‖ * ‖∫ z in A..B, _‖)
      ≤ X * ((3 * (Real.log N) ^ 2) * (4 * Real.log N / (A * η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hF1 hF2 (norm_nonneg _) (by positivity)) hXp.le
    _ ≤ (N : ℝ) / 2 * ((3 * (Real.log N) ^ 2) * (4 * Real.log N / (A * (η / 2)))) := by
        rw [show X = (N : ℝ) / 2 by linarith]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hη'_lo hA0.le)
    _ = 12 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) := by field_simp [hA0.ne', hη.ne']; ring


end TriangleLogSavingN04cV2
