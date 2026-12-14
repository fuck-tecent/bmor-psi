import Conjectures.Tfc.Tf049.Defs

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Pointwise

noncomputable section
namespace TF049

private def cone {N : ℕ} (e : X N) (θ : ℝ) : Set (X N) :=
  {y : X N | y ≠ 0 ∧ ‖(‖y‖)⁻¹ • y - e‖ ≤ θ}

private lemma measurableSet_cone {N : ℕ} (e : X N) (θ : ℝ) : MeasurableSet (cone e θ) := by
  have h1 : MeasurableSet {y : X N | y ≠ 0} := (measurableSet_singleton (0 : X N)).compl
  have hm : Measurable (fun y : X N => ‖(‖y‖)⁻¹ • y - e‖) :=
    ((measurable_norm.inv.smul measurable_id).sub measurable_const).norm
  have h2 : MeasurableSet {y : X N | ‖(‖y‖)⁻¹ • y - e‖ ≤ θ} := measurableSet_Iic.preimage hm
  exact h1.inter h2

private lemma exists_linearIsometryEquiv_map_unit {N : ℕ} {e₀ e : X N}
    (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1) :
    ∃ U : X N ≃ₗᵢ[ℝ] X N, U e₀ = e := by
  by_cases h : e = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (X N), h.symm⟩
  let w : X N := e - e₀
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let f : X N →ₗ[ℝ] X N :=
    { toFun := fun v => v - (2 * inner ℝ w v / ‖w‖ ^ 2) • w
      map_add' := fun x y => by
        simp only [inner_add_right, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
        congr 2
        ring }
  have hf_inner : ∀ v : X N, inner ℝ w (f v) = -inner ℝ w v := by
    intro v
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hwn]
    ring
  have hf_inv : Function.Involutive f := by
    intro v
    have hi : inner ℝ w (f v) = -inner ℝ w v := hf_inner v
    change f v - (2 * inner ℝ w (f v) / ‖w‖ ^ 2) • w = v
    rw [hi]
    change v - (2 * inner ℝ w v / ‖w‖ ^ 2) • w - (2 * -inner ℝ w v / ‖w‖ ^ 2) • w = v
    rw [show 2 * -inner ℝ w v / ‖w‖ ^ 2 = -(2 * inner ℝ w v / ‖w‖ ^ 2) by ring,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ v : X N, ‖f v‖ = ‖v‖ := by
    intro v
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        real_inner_comm v w]
      field_simp [hwn]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hf_e₀ : f e₀ = e := by
    have hww : ‖w‖ ^ 2 = 2 - 2 * inner ℝ e e₀ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, he, he₀,
        real_inner_comm e₀ e]
      ring
    have hwe : inner ℝ w e₀ = inner ℝ e e₀ - 1 := by
      simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, he₀]
      ring
    have hc : 2 * inner ℝ w e₀ / ‖w‖ ^ 2 = -1 := by
      rw [div_eq_iff hwn]
      linarith
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, hc, neg_smul, one_smul, sub_neg_eq_add, w]
    abel
  refine ⟨{ toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv, norm_map' := hf_norm }, ?_⟩
  exact hf_e₀

private lemma volume_cone_inter_closedBall_eq {N : ℕ} {e₀ e : X N}
    (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1) (θ : ℝ) :
    volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) =
      volume (cone e₀ θ ∩ Metric.closedBall (0 : X N) 1) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_unit he₀ he
  have hpre :
      U ⁻¹' (cone e θ ∩ Metric.closedBall (0 : X N) 1) =
        cone e₀ θ ∩ Metric.closedBall (0 : X N) 1 := by
    ext y
    simp only [mem_preimage, mem_inter_iff, cone, mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, U.norm_map]
    have hne : U y ≠ 0 ↔ y ≠ 0 := by
      constructor
      · intro h hy
        exact h (by rw [hy, map_zero])
      · intro h hy
        exact h (U.injective (by rw [hy, map_zero]))
    have hdiff : (‖y‖)⁻¹ • U y - e = U ((‖y‖)⁻¹ • y - e₀) := by
      rw [map_sub, map_smul, hU]
    rw [hne, hdiff, U.norm_map]
  have hmeas : MeasurableSet (cone e θ ∩ Metric.closedBall (0 : X N) 1) :=
    (measurableSet_cone e θ).inter measurableSet_closedBall
  rw [← hpre]
  exact (U.measurePreserving.measure_preimage hmeas.nullMeasurableSet).symm

private lemma cone_volume_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ c_box : ℝ, 0 < c_box ∧
      ∀ (e : X N), ‖e‖ = 1 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (c_box * θ ^ (N - 1)) ≤
          volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) /
            volume (Metric.closedBall (0 : X N) 1) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let e₀ : X N := EuclideanSpace.single i0 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hV_pos : 0 < volume (Metric.closedBall (0 : X N) 1) :=
    (Metric.measure_ball_pos volume (0 : X N) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hV_lt : volume (Metric.closedBall (0 : X N) 1) < ⊤ := measure_closedBall_lt_top
  let V₁ : ℝ := volume.real (Metric.closedBall (0 : X N) 1)
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  have hV₁_eq : ENNReal.ofReal V₁ = volume (Metric.closedBall (0 : X N) 1) :=
    ENNReal.ofReal_toReal hV_lt.ne
  let c_vol : ℝ := (1 / 4 : ℝ) * (1 / (2 * Real.sqrt (N : ℝ))) ^ (N - 1)
  have hc_vol_pos : 0 < c_vol := by positivity
  let c_box : ℝ := c_vol / V₁
  have hc_box_pos : 0 < c_box := div_pos hc_vol_pos hV₁_pos
  refine ⟨c_box, hc_box_pos, ?_⟩
  intro e he θ hθ hθ8
  rw [volume_cone_inter_closedBall_eq he₀ he θ]
  let s : ℝ := θ / (4 * Real.sqrt (N : ℝ))
  have hs_pos : 0 < s := by positivity
  let I : Fin N → Set ℝ := fun i => if i = i0 then Icc (1 / 2 : ℝ) (3 / 4) else Icc (-s) s
  let box : Set (X N) := (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm ⁻¹' (Set.univ.pi I)
  have hbox_sub : box ⊆ cone e₀ θ ∩ Metric.closedBall (0 : X N) 1 := by
    intro y hy
    have hy0 : 1 / 2 ≤ y i0 ∧ y i0 ≤ 3 / 4 := by
      have hmem := hy i0 (mem_univ i0)
      simpa [I] using hmem
    have hyi : ∀ i : Fin N, i ≠ i0 → -s ≤ y i ∧ y i ≤ s := by
      intro i hi
      have hmem := hy i (mem_univ i)
      simpa [I, hi] using hmem
    let Sperp : ℝ := ∑ i ∈ Finset.univ.erase i0, (y i) ^ 2
    have hSperp_nn : 0 ≤ Sperp := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    have hSperp_le : Sperp ≤ θ ^ 2 / 16 := by
      have hterm : ∀ i ∈ Finset.univ.erase i0, (y i) ^ 2 ≤ s ^ 2 := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hb := hyi i hne
        have habs : |y i| ≤ s := abs_le.mpr hb
        rw [← sq_abs (y i)]
        nlinarith [abs_nonneg (y i), habs]
      have hsum := Finset.sum_le_card_nsmul (Finset.univ.erase i0) (fun i => (y i) ^ 2) (s ^ 2) hterm
      have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (N : ℝ) := by
        have hc : (Finset.univ.erase i0).card ≤ N := by
          simp [Finset.card_erase_of_mem]
        exact_mod_cast hc
      have hns : (N : ℝ) * s ^ 2 = θ ^ 2 / 16 := by
        simp only [s, div_pow, mul_pow, Real.sq_sqrt hNpos.le]
        field_simp [hNpos.ne']
        ring
      calc Sperp ≤ (Finset.univ.erase i0).card • s ^ 2 := hsum
        _ = ((Finset.univ.erase i0).card : ℝ) * s ^ 2 := nsmul_eq_mul _ _
        _ ≤ (N : ℝ) * s ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg s)
        _ = θ ^ 2 / 16 := hns
    have hnorm_sq : ‖y‖ ^ 2 = (y i0) ^ 2 + Sperp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase Finset.univ (fun i => (y i) ^ 2) (Finset.mem_univ i0)]
    have hnorm_le_one : ‖y‖ ≤ 1 := by
      have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by
        have h1 : (y i0) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [hy0.1, hy0.2]
        have h2 : θ ^ 2 / 16 ≤ 1 / 1024 := by nlinarith [hθ, hθ8]
        linarith
      nlinarith [norm_nonneg y]
    have hnorm_ge_y0 : y i0 ≤ ‖y‖ := by
      have hsq : (y i0) ^ 2 ≤ ‖y‖ ^ 2 := by linarith
      nlinarith [norm_nonneg y, hy0.1]
    have hnorm_ge_half : (1 / 2 : ℝ) ≤ ‖y‖ := le_trans hy0.1 hnorm_ge_y0
    have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hnorm_ge_half
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
    have hcone : ‖(‖y‖)⁻¹ • y - e₀‖ ≤ θ := by
      have hu_sq : ‖(‖y‖)⁻¹ • y - e₀‖ ^ 2 = (y i0 / ‖y‖ - 1) ^ 2 + Sperp / ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        congr 1
        · simp [e₀, div_eq_inv_mul]
        · rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [e₀, hne, div_eq_inv_mul, mul_pow]
      have h1mu_nn : 0 ≤ 1 - y i0 / ‖y‖ := by
        rw [sub_nonneg, div_le_one hnorm_pos]
        exact hnorm_ge_y0
      have h1mu_le : 1 - y i0 / ‖y‖ ≤ θ / 2 := by
        have hden_ge : (1 / 2 : ℝ) ≤ ‖y‖ * (‖y‖ + y i0) := by
          nlinarith [hnorm_ge_half, hy0.1]
        have hden_pos : 0 < ‖y‖ * (‖y‖ + y i0) := lt_of_lt_of_le (by norm_num) hden_ge
        have hid : 1 - y i0 / ‖y‖ = Sperp / (‖y‖ * (‖y‖ + y i0)) := by
          have hadd_pos : 0 < ‖y‖ + y i0 := by linarith
          field_simp [hnorm_pos.ne', hadd_pos.ne']
          linarith [hnorm_sq]
        rw [hid]
        have h1 : Sperp / (‖y‖ * (‖y‖ + y i0)) ≤ Sperp / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left hSperp_nn (by norm_num) hden_ge
        have h2 : Sperp / (1 / 2 : ℝ) = 2 * Sperp := by ring
        nlinarith [hSperp_le, hθ, hθ8]
      have hterm1 : (y i0 / ‖y‖ - 1) ^ 2 ≤ θ ^ 2 / 4 := by
        have hsq : (1 - y i0 / ‖y‖) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith [h1mu_nn, h1mu_le]
        linarith
      have hterm2 : Sperp / ‖y‖ ^ 2 ≤ θ ^ 2 / 4 := by
        have hsq_ge : (1 / 4 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith [hnorm_ge_half]
        have h1 : Sperp / ‖y‖ ^ 2 ≤ Sperp / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left hSperp_nn (by norm_num) hsq_ge
        have h2 : Sperp / (1 / 4 : ℝ) = 4 * Sperp := by ring
        linarith [hSperp_le]
      have htot : ‖(‖y‖)⁻¹ • y - e₀‖ ^ 2 ≤ θ ^ 2 := by
        nlinarith [hu_sq, hterm1, hterm2, hθ]
      nlinarith [norm_nonneg ((‖y‖)⁻¹ • y - e₀), hθ]
    refine ⟨⟨hy_ne, hcone⟩, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le_one
  have hbox_vol : volume box = ENNReal.ofReal (c_vol * θ ^ (N - 1)) := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).measure_preimage_equiv
      (Set.univ.pi I)
    change volume box = volume (Set.univ.pi I) at hmp
    rw [hmp, volume_pi_pi I,
      ← Finset.mul_prod_erase Finset.univ (fun i => volume (I i)) (Finset.mem_univ i0)]
    have h0 : volume (I i0) = ENNReal.ofReal (1 / 4 : ℝ) := by
      simp only [I, ite_true, Real.volume_Icc]
      congr 1
      norm_num
    have hrest :
        ∏ i ∈ Finset.univ.erase i0, volume (I i) = (ENNReal.ofReal (2 * s)) ^ (N - 1) := by
      have hcongr : ∀ i ∈ Finset.univ.erase i0, volume (I i) = ENNReal.ofReal (2 * s) := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp only [I, hne, ite_false, Real.volume_Icc]
        congr 1
        ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      simp [Finset.card_erase_of_mem]
    rw [h0, hrest, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * s),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1
    have h2s : 2 * s = (1 / (2 * Real.sqrt (N : ℝ))) * θ := by
      simp only [s]
      ring
    rw [h2s, mul_pow]
    simp only [c_vol]
    ring
  have hle_vol : ENNReal.ofReal (c_vol * θ ^ (N - 1)) ≤
      volume (cone e₀ θ ∩ Metric.closedBall (0 : X N) 1) := by
    rw [← hbox_vol]
    exact measure_mono hbox_sub
  calc ENNReal.ofReal (c_box * θ ^ (N - 1))
      = ENNReal.ofReal (c_vol * θ ^ (N - 1) / V₁) := by
        congr 1
        simp only [c_box]
        ring
    _ = ENNReal.ofReal (c_vol * θ ^ (N - 1)) / ENNReal.ofReal V₁ :=
        ENNReal.ofReal_div_of_pos hV₁_pos
    _ = ENNReal.ofReal (c_vol * θ ^ (N - 1)) / volume (Metric.closedBall (0 : X N) 1) := by
        rw [hV₁_eq]
    _ ≤ volume (cone e₀ θ ∩ Metric.closedBall (0 : X N) 1) /
          volume (Metric.closedBall (0 : X N) 1) :=
        ENNReal.div_le_div_right hle_vol _

private lemma lintegral_cone_radial {N : ℕ} (hN : 2 ≤ N) (e : X N) (θ : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in cone e θ, F ‖y‖ ∂volume =
      (volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) /
        volume (Metric.closedBall (0 : X N) 1)) *
      ∫⁻ y : X N, F ‖y‖ ∂volume := by
  let _ : NeZero N := ⟨by omega⟩
  have _ : Nontrivial (X N) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congrArg norm h
    simp at this
  let c : ℝ≥0∞ :=
    volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) / volume (Metric.closedBall (0 : X N) 1)
  have hV_pos : 0 < volume (Metric.closedBall (0 : X N) 1) :=
    (Metric.measure_ball_pos volume (0 : X N) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hV_lt : volume (Metric.closedBall (0 : X N) 1) < ⊤ := measure_closedBall_lt_top
  have hc_mul : c * volume (Metric.closedBall (0 : X N) 1) =
      volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) :=
    ENNReal.div_mul_cancel hV_pos.ne' hV_lt.ne
  let μ₁ : Measure ℝ := (volume.restrict (cone e θ)).map (fun y : X N => ‖y‖)
  let μ₂ : Measure ℝ := (volume : Measure (X N)).map (fun y : X N => ‖y‖)
  have hpre_Iic : ∀ r : ℝ, (fun y : X N => ‖y‖) ⁻¹' Iic r = Metric.closedBall (0 : X N) r := by
    intro r
    ext y
    simp [Metric.mem_closedBall, dist_zero_right]
  have hμ_eq : μ₁ = c • μ₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion (Set.range Iic) (fun n : ℕ => Iic (n : ℝ))
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact ⟨min a b, Iic_inter_Iic.symm⟩
    · ext r
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge r
    · intro n
      exact ⟨(n : ℝ), rfl⟩
    · intro n
      have hle : μ₁ (Iic (n : ℝ)) ≤ volume (Metric.closedBall (0 : X N) (n : ℝ)) := by
        rw [Measure.map_apply measurable_norm measurableSet_Iic, hpre_Iic,
          Measure.restrict_apply measurableSet_closedBall]
        exact measure_mono inter_subset_left
      exact (lt_of_le_of_lt hle measure_closedBall_lt_top).ne
    · rintro _ ⟨r, rfl⟩
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply measurable_norm measurableSet_Iic,
        Measure.map_apply measurable_norm measurableSet_Iic,
        hpre_Iic, Measure.restrict_apply measurableSet_closedBall, inter_comm]
      by_cases hr : r ≤ 0
      · have hsub : Metric.closedBall (0 : X N) r ⊆ ({0} : Set (X N)) := by
          intro y hy
          simp only [Metric.mem_closedBall, dist_zero_right] at hy
          simp only [mem_singleton_iff]
          exact norm_eq_zero.mp (le_antisymm (hy.trans hr) (norm_nonneg y))
        have h0 : volume (Metric.closedBall (0 : X N) r) = 0 :=
          measure_mono_null hsub (measure_singleton (0 : X N))
        have h0' : volume (cone e θ ∩ Metric.closedBall (0 : X N) r) = 0 :=
          measure_mono_null inter_subset_right h0
        rw [h0, h0', mul_zero]
      · have hr : 0 < r := lt_of_not_ge hr
        have hball_smul :
            Metric.closedBall (0 : X N) r = r • Metric.closedBall (0 : X N) 1 := by
          ext y
          constructor
          · intro hy
            refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
            simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le
              _ = 1 := inv_mul_cancel₀ hr.ne'
          · rintro ⟨z, hz, rfl⟩
            simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
            calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.le
              _ = r := mul_one r
        have hcone_smul : ∀ {t : ℝ}, 0 < t → ∀ z : X N, t • z ∈ cone e θ ↔ z ∈ cone e θ := by
          intro t ht z
          simp only [cone, mem_ofPred_eq, smul_ne_zero_iff, ht.ne', ne_eq, not_false_eq_true,
            true_and, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
          have hmul : ‖z‖⁻¹ * t⁻¹ * t = ‖z‖⁻¹ := by
            rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
          rw [hmul]
        have hinter_smul :
            cone e θ ∩ Metric.closedBall (0 : X N) r =
              r • (cone e θ ∩ Metric.closedBall (0 : X N) 1) := by
          ext y
          constructor
          · rintro ⟨hyc, hyb⟩
            refine ⟨r⁻¹ • y, ⟨(hcone_smul (inv_pos.mpr hr) y).mpr hyc, ?_⟩,
              smul_inv_smul₀ hr.ne' y⟩
            simp only [Metric.mem_closedBall, dist_zero_right] at hyb ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hyb (inv_pos.mpr hr).le
              _ = 1 := inv_mul_cancel₀ hr.ne'
          · rintro ⟨z, ⟨hzc, hzb⟩, rfl⟩
            refine ⟨(hcone_smul hr z).mpr hzc, ?_⟩
            rw [hball_smul]
            exact smul_mem_smul_set hzb
        rw [hinter_smul, hball_smul,
          Measure.addHaar_smul_of_nonneg volume hr.le,
          Measure.addHaar_smul_of_nonneg volume hr.le,
          ← mul_assoc, mul_comm c, mul_assoc, hc_mul]
  calc ∫⁻ y in cone e θ, F ‖y‖ ∂volume
      = ∫⁻ r, F r ∂μ₁ := (lintegral_map hF measurable_norm).symm
    _ = ∫⁻ r, F r ∂(c • μ₂) := by rw [hμ_eq]
    _ = c * ∫⁻ r, F r ∂μ₂ := lintegral_smul_measure c F
    _ = c * ∫⁻ y : X N, F ‖y‖ ∂volume := by rw [lintegral_map hF measurable_norm]

theorem collar_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ c₁ d_c : ℝ, 0 < c₁ ∧ 0 < d_c ∧ d_c < min 1 ((N : ℝ) / 2) ∧
      ∀ α δ : ℝ, 0 < α → α < d_c → 0 < δ → δ < TF046Ann.R N / 4 →
        ∀ g₁ g₂ : ℝ → ℝ, Measurable g₁ → Measurable g₂ →
          (∀ r, 0 ≤ g₁ r) → (∀ r, 0 ≤ g₂ r) →
          Integrable (fun x : X N => g₁ ‖x‖) volume →
          Integrable (fun x : X N => g₂ ‖x‖) volume →
          ENNReal.ofReal (c₁ * α * δ ^ (α - 1) *
            (∫ x in collar N δ, g₁ ‖x‖) * (∫ x in collar N δ, g₂ ‖x‖)) ≤
            ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖ * g₁ ‖x‖) := by
  let _ : NeZero N := ⟨by omega⟩
  have _ : Nontrivial (X N) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congrArg norm h
    simp at this
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hR_pos : 0 < TF046Ann.R N := R_pos N
  have harea_pos : 0 < TF046M.area N := TF046M.area_pos hN
  obtain ⟨d₀, hd₀_pos, hd₀_mass⟩ :=
    Metric.tendsto_nhds_nhds.mp (TF046M.mass_at_zero hN) (1 / 2) (by norm_num)
  let d_c : ℝ := min (d₀ / 2) (min (1 / 2) ((N : ℝ) / 4))
  have hd_c_pos : 0 < d_c := lt_min (half_pos hd₀_pos) (lt_min (by norm_num) (by positivity))
  have hd_c_lt : d_c < min 1 ((N : ℝ) / 2) := by
    apply lt_min
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  obtain ⟨c_box, hc_box_pos, hc_box⟩ := cone_volume_lower_bound hN
  let c_kern : ℝ := (1 / (2 * TF046M.area N)) * (3 : ℝ) ^ (-(N : ℝ))
  have hc_kern_pos : 0 < c_kern := by positivity
  let c₁ : ℝ := c_kern * (c_box / (2 * TF046Ann.R N) ^ (N - 1))
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, d_c, hc₁_pos, hd_c_pos, hd_c_lt, ?_⟩
  intro α δ hα hαd hδ hδR g₁ g₂ hg₁m hg₂m hg₁nn hg₂nn hg₁int hg₂int
  have hα_lt_N : α < (N : ℝ) := by
    have h1 : d_c < (N : ℝ) / 2 := lt_of_lt_of_le hd_c_lt (min_le_right _ _)
    linarith
  have hmass_ge : (1 / 2 : ℝ) ≤ TF046M.mass N α := by
    have hα_lt_d0 : α < d₀ := by
      have h1 : d_c ≤ d₀ / 2 := min_le_left _ _
      linarith
    have hdist : dist α 0 < d₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα]
      exact hα_lt_d0
    have hmd := hd₀_mass hdist
    rw [Real.dist_eq] at hmd
    linarith [(abs_lt.mp hmd).1]
  have hcoeff_ge : (1 / (2 * TF046M.area N)) * α ≤ TF046M.coeff N α := by
    have hac := TF046M.area_coeff hN hα
    have heq : TF046M.coeff N α = α * TF046M.mass N α / TF046M.area N := by
      rw [eq_div_iff harea_pos.ne']
      exact hac
    rw [heq]
    have h1 : α * (1 / 2 : ℝ) / TF046M.area N ≤ α * TF046M.mass N α / TF046M.area N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass_ge hα.le) harea_pos.le
    calc (1 / (2 * TF046M.area N)) * α = α * (1 / 2 : ℝ) / TF046M.area N := by ring
      _ ≤ α * TF046M.mass N α / TF046M.area N := h1
  have hcollar_meas : MeasurableSet (collar N δ) := by
    have h : collar N δ = (fun x : X N => ‖x‖) ⁻¹' Icc (TF046Ann.R N - δ) (TF046Ann.R N + δ) := by
      ext x
      rfl
    rw [h]
    exact measurableSet_Icc.preimage measurable_norm
  let F : ℝ → ℝ≥0∞ :=
    fun r => if TF046Ann.R N - δ ≤ r ∧ r ≤ TF046Ann.R N + δ then ENNReal.ofReal (g₂ r) else 0
  have hF_meas : Measurable F := by
    have hI : MeasurableSet {r : ℝ | TF046Ann.R N - δ ≤ r ∧ r ≤ TF046Ann.R N + δ} :=
      measurableSet_Icc
    exact Measurable.ite hI (ENNReal.measurable_ofReal.comp hg₂m) measurable_const
  have hF_ind : ∀ y : X N, F ‖y‖ = (collar N δ).indicator (fun z => ENNReal.ofReal (g₂ ‖z‖)) y := by
    intro y
    by_cases hy : y ∈ collar N δ
    · have hy' : TF046Ann.R N - δ ≤ ‖y‖ ∧ ‖y‖ ≤ TF046Ann.R N + δ := hy
      rw [indicator_of_mem hy]
      simp only [F, hy', and_self, ite_true]
    · have hy' : ¬(TF046Ann.R N - δ ≤ ‖y‖ ∧ ‖y‖ ≤ TF046Ann.R N + δ) := hy
      rw [indicator_of_notMem hy]
      simp only [F, hy', ite_false]
  have hF_lintegral :
      ∫⁻ y : X N, F ‖y‖ ∂volume = ENNReal.ofReal (∫ y in collar N δ, g₂ ‖y‖) := by
    simp_rw [hF_ind]
    rw [lintegral_indicator hcollar_meas]
    exact (ofReal_integral_eq_lintegral_ofReal hg₂int.integrableOn
      (ae_of_all _ fun y => hg₂nn ‖y‖)).symm
  have hpt : ∀ x ∈ collar N δ,
      ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) * ENNReal.ofReal (∫ y in collar N δ, g₂ ‖y‖) ≤
        ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume := by
    intro x hx
    have hx_norm_pos : 0 < ‖x‖ := by
      have : TF046Ann.R N - δ ≤ ‖x‖ := hx.1
      linarith
    let e : X N := (‖x‖)⁻¹ • x
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ hx_norm_pos.ne']
    let θ : ℝ := δ / (2 * TF046Ann.R N)
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hdist_le : ∀ y ∈ cone e θ, y ∈ collar N δ → ‖x - y‖ ≤ 3 * δ := by
      intro y hyc hycol
      have hy_ne : y ≠ 0 := hyc.1
      have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hdecomp : x - y = (‖x‖ - ‖y‖) • e + ‖y‖ • (e - (‖y‖)⁻¹ • y) := by
        rw [sub_smul, smul_sub, smul_inv_smul₀ hy_norm_pos.ne']
        have hxe : ‖x‖ • e = x := smul_inv_smul₀ hx_norm_pos.ne' x
        rw [hxe]
        abel
      have htri : ‖x - y‖ ≤ |‖x‖ - ‖y‖| + ‖y‖ * ‖(‖y‖)⁻¹ • y - e‖ := by
        calc ‖x - y‖ = ‖(‖x‖ - ‖y‖) • e + ‖y‖ • (e - (‖y‖)⁻¹ • y)‖ := by rw [hdecomp]
          _ ≤ ‖(‖x‖ - ‖y‖) • e‖ + ‖‖y‖ • (e - (‖y‖)⁻¹ • y)‖ := norm_add_le _ _
          _ = |‖x‖ - ‖y‖| * ‖e‖ + |‖y‖| * ‖e - (‖y‖)⁻¹ • y‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
          _ = |‖x‖ - ‖y‖| + ‖y‖ * ‖(‖y‖)⁻¹ • y - e‖ := by
            rw [he, mul_one, abs_of_pos hy_norm_pos, norm_sub_rev]
      have habs_le : |‖x‖ - ‖y‖| ≤ 2 * δ := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hycol.1, hycol.2]
      have hsec_le : ‖y‖ * ‖(‖y‖)⁻¹ • y - e‖ ≤ δ := by
        have hy_le : ‖y‖ ≤ 2 * TF046Ann.R N := by linarith [hycol.2, hδR]
        calc ‖y‖ * ‖(‖y‖)⁻¹ • y - e‖ ≤ (2 * TF046Ann.R N) * θ :=
              mul_le_mul hy_le hyc.2 (norm_nonneg _) (by positivity)
          _ = δ := by
              simp only [θ]
              field_simp [hR_pos.ne']
      linarith
    have hK_lower : ∀ y ∈ cone e θ, y ∈ collar N δ → y ≠ x →
        c_kern * α * δ ^ (α - (N : ℝ)) ≤ K N α (x - y) := by
      intro y hyc hycol hyx
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
      have hxy_le : ‖x - y‖ ≤ 3 * δ := hdist_le y hyc hycol
      have hexp_neg : α - (N : ℝ) ≤ 0 := by linarith
      have hrpow1 : (3 * δ) ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le hexp_neg
      have hrpow2 : (3 : ℝ) ^ (-(N : ℝ)) * δ ^ (α - (N : ℝ)) ≤ (3 * δ) ^ (α - (N : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hδ.le, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        have h3a : (1 : ℝ) ≤ (3 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.le
        have h1 : (3 : ℝ) ^ (-(N : ℝ)) ≤ (3 : ℝ) ^ α * (3 : ℝ) ^ (-(N : ℝ)) := by
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-(N : ℝ))]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδ.le _)
      have hK_eq : K N α (x - y) = TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) := by
        simp only [K, TF046.riesz, hxy_ne, ite_false, TF046M.coeff]
      rw [hK_eq]
      calc c_kern * α * δ ^ (α - (N : ℝ))
          = ((1 / (2 * TF046M.area N)) * α) * ((3 : ℝ) ^ (-(N : ℝ)) * δ ^ (α - (N : ℝ))) := by
            simp only [c_kern]
            ring
        _ ≤ TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) :=
            mul_le_mul hcoeff_ge (hrpow2.trans hrpow1) (by positivity)
              (le_trans (by positivity) hcoeff_ge)
    have hae_ne : ∀ᵐ y ∂volume.restrict (cone e θ), y ≠ x := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      have : {y : X N | ¬y ≠ x} = {x} := by ext y; simp
      rw [this]
      exact measure_singleton x
    have hae_in : ∀ᵐ y ∂volume.restrict (cone e θ), y ∈ cone e θ :=
      ae_restrict_mem (measurableSet_cone e θ)
    have hae_le : ∀ᵐ y ∂volume.restrict (cone e θ),
        ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) * F ‖y‖ ≤
          ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) := by
      filter_upwards [hae_in, hae_ne] with y hyc hyx
      by_cases hycol : y ∈ collar N δ
      · have hFy : F ‖y‖ = ENNReal.ofReal (g₂ ‖y‖) := by
          rw [hF_ind, indicator_of_mem hycol]
        rw [hFy, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hK_lower y hyc hycol hyx) (hg₂nn ‖y‖))
      · have hFy : F ‖y‖ = 0 := by
          rw [hF_ind, indicator_of_notMem hycol]
        rw [hFy, mul_zero]
        exact zero_le
    have hstep1 :
        ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) * ∫⁻ y in cone e θ, F ‖y‖ ∂volume ≤
          ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume := by
      calc ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) * ∫⁻ y in cone e θ, F ‖y‖ ∂volume
          = ∫⁻ y in cone e θ, ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) * F ‖y‖ ∂volume :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ y in cone e θ, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume :=
            lintegral_mono_ae hae_le
        _ ≤ ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume :=
            setLIntegral_le_lintegral _ _
    have hc_le :
        ENNReal.ofReal ((c_box / (2 * TF046Ann.R N) ^ (N - 1)) * δ ^ (N - 1)) ≤
          volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) /
            volume (Metric.closedBall (0 : X N) 1) := by
      have hrew : (c_box / (2 * TF046Ann.R N) ^ (N - 1)) * δ ^ (N - 1) = c_box * θ ^ (N - 1) := by
        simp only [θ, div_pow]
        ring
      rw [hrew]
      exact hc_box e he θ hθ_pos hθ_le
    have hprod_eq :
        ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) *
          ENNReal.ofReal ((c_box / (2 * TF046Ann.R N) ^ (N - 1)) * δ ^ (N - 1)) =
        ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hδ_pow : δ ^ (α - (N : ℝ)) * δ ^ (N - 1) = δ ^ (α - 1) := by
        rw [← Real.rpow_natCast δ (N - 1), ← Real.rpow_add hδ,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        congr 1
        ring
      calc c_kern * α * δ ^ (α - (N : ℝ)) *
            (c_box / (2 * TF046Ann.R N) ^ (N - 1) * δ ^ (N - 1))
          = (c_kern * (c_box / (2 * TF046Ann.R N) ^ (N - 1))) * α *
              (δ ^ (α - (N : ℝ)) * δ ^ (N - 1)) := by ring
        _ = c₁ * α * δ ^ (α - 1) := by rw [hδ_pow]
    calc ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) * ENNReal.ofReal (∫ y in collar N δ, g₂ ‖y‖)
        = ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) *
            ENNReal.ofReal ((c_box / (2 * TF046Ann.R N) ^ (N - 1)) * δ ^ (N - 1)) *
            ∫⁻ y : X N, F ‖y‖ ∂volume := by
          rw [hprod_eq, hF_lintegral]
      _ ≤ ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) *
            (volume (cone e θ ∩ Metric.closedBall (0 : X N) 1) /
              volume (Metric.closedBall (0 : X N) 1)) *
            ∫⁻ y : X N, F ‖y‖ ∂volume := by
          gcongr
      _ = ENNReal.ofReal (c_kern * α * δ ^ (α - (N : ℝ))) *
            ∫⁻ y in cone e θ, F ‖y‖ ∂volume := by
          rw [mul_assoc, lintegral_cone_radial hN e θ hF_meas]
      _ ≤ ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume := hstep1
  have hI₁_nn : 0 ≤ ∫ x in collar N δ, g₁ ‖x‖ :=
    integral_nonneg fun x => hg₁nn ‖x‖
  have hI₂_nn : 0 ≤ ∫ x in collar N δ, g₂ ‖x‖ :=
    integral_nonneg fun x => hg₂nn ‖x‖
  have hconst_ne_top :
      ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) * ENNReal.ofReal (∫ x in collar N δ, g₂ ‖x‖) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hI₁_eq :
      ENNReal.ofReal (∫ x in collar N δ, g₁ ‖x‖) =
        ∫⁻ x in collar N δ, ENNReal.ofReal (g₁ ‖x‖) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hg₁int.integrableOn (ae_of_all _ fun x => hg₁nn ‖x‖)
  calc ENNReal.ofReal (c₁ * α * δ ^ (α - 1) *
          (∫ x in collar N δ, g₁ ‖x‖) * (∫ x in collar N δ, g₂ ‖x‖))
      = ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) *
          ENNReal.ofReal (∫ x in collar N δ, g₂ ‖x‖) *
          ENNReal.ofReal (∫ x in collar N δ, g₁ ‖x‖) := by
        rw [show c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, g₁ ‖x‖) * (∫ x in collar N δ, g₂ ‖x‖) =
            (c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, g₂ ‖x‖)) * (∫ x in collar N δ, g₁ ‖x‖) by ring,
          ENNReal.ofReal_mul (mul_nonneg (by positivity) hI₂_nn),
          ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) *
          ENNReal.ofReal (∫ x in collar N δ, g₂ ‖x‖) *
          ∫⁻ x in collar N δ, ENNReal.ofReal (g₁ ‖x‖) ∂volume := by
        rw [hI₁_eq]
    _ = ∫⁻ x in collar N δ,
          (ENNReal.ofReal (c₁ * α * δ ^ (α - 1)) *
            ENNReal.ofReal (∫ y in collar N δ, g₂ ‖y‖)) *
            ENNReal.ofReal (g₁ ‖x‖) ∂volume :=
        (lintegral_const_mul' _ _ hconst_ne_top).symm
    _ ≤ ∫⁻ x in collar N δ,
          ∫⁻ y, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖ * g₁ ‖x‖) ∂volume ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hcollar_meas] with x hx
        have hmul :
            (∫⁻ y, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖) ∂volume) * ENNReal.ofReal (g₁ ‖x‖) =
              ∫⁻ y, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖ * g₁ ‖x‖) ∂volume := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          congr 1
          ext y
          exact (ENNReal.ofReal_mul' (hg₁nn ‖x‖)).symm
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right (hpt x hx) zero_le
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖ * g₁ ‖x‖) :=
        setLIntegral_le_lintegral _ _

end TF049
end
