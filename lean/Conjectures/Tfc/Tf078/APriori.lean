import Conjectures.Tfc.Tf078.TrialAndLog

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

/-! ### Section 1: Clean Radial Representative and Radial Euler-Lagrange -/

noncomputable def cleanRad (f : ℝ → ℝ) (R : ℝ) (r : ℝ) : ℝ :=
  if r ∈ Ioo (0 : ℝ) R then max (f r) 0 else 0

noncomputable def potRad (g : ℝ → ℝ) (R : ℝ) (r : ℝ) : ℝ :=
  (1 / (Real.pi * r)) * ∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r + s) / (r - s)|) * (g s) ^ (6 : ℕ)

lemma measurable_cleanRad {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) (R : ℝ) :
    Measurable (cleanRad f R) := by
  have hm := measurable_of_antitoneOn_Ici hf
  have heq : cleanRad f R = fun r : ℝ =>
      if r ∈ Ioo (0 : ℝ) R then max (if 0 ≤ r then f r else f 0) 0 else 0 := by
    ext r
    dsimp only [cleanRad]
    by_cases hr : r ∈ Ioo (0 : ℝ) R
    · simp [hr, hr.1.le]
    · simp [hr]
  rw [heq]
  exact Measurable.ite measurableSet_Ioo (hm.max measurable_const) measurable_const

lemma cleanRad_nonneg (f : ℝ → ℝ) (R r : ℝ) : 0 ≤ cleanRad f R r := by
  dsimp only [cleanRad]
  split_ifs
  · exact le_max_right _ _
  · exact le_refl 0

lemma cleanRad_zero_of_ge (f : ℝ → ℝ) {R r : ℝ} (hr : R ≤ r) : cleanRad f R r = 0 := by
  dsimp only [cleanRad]
  rw [if_neg (fun h => not_lt_of_ge hr h.2)]

lemma cleanRad_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) (R : ℝ) :
    AntitoneOn (cleanRad f R) (Ioo 0 R) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only [cleanRad]
  rw [if_pos hr₁, if_pos hr₂]
  exact max_le_max_right 0 (hf hr₁.1.le hr₂.1.le hle)

lemma cleanRad_le_top {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) (R : ℝ) :
    ∀ r ∈ Ioo (0 : ℝ) R, cleanRad f R r ≤ max (f 0) 0 := by
  intro r hr
  dsimp only [cleanRad]
  rw [if_pos hr]
  exact max_le_max_right 0 (hf (Set.mem_Ici.mpr (le_refl 0)) hr.1.le hr.1.le)

lemma measurable_potRad {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s) (hg_bdd : ∀ s ∈ Ioo 0 R, g s ≤ M) :
    Measurable (fun r : ℝ => if 0 < r then potRad g R r else 0) := by
  have hprod : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 * Real.log (|(p.1 + p.2) / (p.1 - p.2)|) * (g p.2) ^ (6 : ℕ))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => p.2 * Real.log (|(p.1 + p.2) / (p.1 - p.2)|)) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ => (g p.2) ^ (6 : ℕ)) := (hg_meas.comp measurable_snd).pow_const 6
    exact ENNReal.measurable_ofReal.comp (h1.mul h2)
  have hlint_meas : Measurable (fun r : ℝ =>
      (∫⁻ s in Ioo (0 : ℝ) R,
        ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|) * (g s) ^ (6 : ℕ))).toReal) :=
    ENNReal.measurable_toReal.comp (hprod.lintegral_prod_right')
  have heq : (fun r : ℝ => if 0 < r then potRad g R r else 0) =
      fun r : ℝ => if 0 < r then (1 / (Real.pi * r)) *
        (∫⁻ s in Ioo (0 : ℝ) R,
          ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|) * (g s) ^ (6 : ℕ))).toReal else 0 := by
    ext r
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr]
      dsimp only [potRad]
      congr 1
      have hmeas_s : Measurable (fun s : ℝ => s * Real.log (|(r + s) / (r - s)|) * (g s) ^ (6 : ℕ)) :=
        (by fun_prop : Measurable (fun s : ℝ => s * Real.log (|(r + s) / (r - s)|))).mul (hg_meas.pow_const 6)
      have hae_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 R),
          0 ≤ s * Real.log (|(r + s) / (r - s)|) * (g s) ^ (6 : ℕ) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hae_ne : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with s hne hs
        exact mul_nonneg (mul_nonneg hs.1.le (log_abs_ratio_nonneg hr hs.1 hne)) (pow_nonneg (hg_nn s) 6)
      exact integral_eq_lintegral_of_nonneg_ae hae_nn hmeas_s.aestronglyMeasurable
    · rw [if_neg hr, if_neg hr]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi ((by fun_prop : Measurable (fun r : ℝ => 1 / (Real.pi * r))).mul hlint_meas)
    measurable_const

structure RadProfile (u : X3 → ℝ) (R : ℝ) where
  g : ℝ → ℝ
  g_meas : Measurable g
  g_nn : ∀ r, 0 ≤ g r
  g_zero : ∀ r, R ≤ r → g r = 0
  g_anti : AntitoneOn g (Ioo 0 R)
  g_pos : ∀ r ∈ Ioo (0 : ℝ) R, 0 < g r
  g_bdd_top : ∃ U : ℝ, ∀ r ∈ Ioo (0 : ℝ) R, g r ≤ U
  ae_eq : ∀ᵐ x : X3 ∂volume, u x = g ‖x‖
  A_eq : AFun u = 4 * Real.pi * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (g r) ^ (2 : ℕ)
  B_eq : BFun u = 4 * Real.pi * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (g r) ^ (10 : ℕ)
  el_ae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
    (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = potRad g R r

lemma exists_radProfile {u : X3 → ℝ} (hu : groundFun u) (hcent : centeredFun u)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ᵐ x : X3 ∂volume, (0 < u x ↔ ‖x‖ < R)) :
    Nonempty (RadProfile u R) := by
  rcases hcent with ⟨f, hf_anti, hf_ae⟩
  let g := cleanRad f R
  have hg_meas : Measurable g := measurable_cleanRad hf_anti R
  have hg_nn : ∀ r, 0 ≤ g r := cleanRad_nonneg f R
  have hg_zero : ∀ r, R ≤ r → g r = 0 := fun r hr => cleanRad_zero_of_ge f hr
  have hg_anti : AntitoneOn g (Ioo 0 R) := cleanRad_antitoneOn hf_anti R
  have hg_bdd : ∀ r ∈ Ioo (0 : ℝ) R, g r ≤ max (f 0) 0 := cleanRad_le_top hf_anti R
  have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hae_eq : ∀ᵐ x : X3 ∂volume, u x = g ‖x‖ := by
    filter_upwards [hu.2.1, hf_ae, hsupp, hne0] with x hnn hf hs hx0
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_cases hlt : ‖x‖ < R
    · have hpos : 0 < u x := hs.mpr hlt
      dsimp only [g, cleanRad]
      rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hr0, hlt⟩ hn), ← hf, max_eq_left hpos.le]
    · push Not at hlt
      have hnp : ¬ (0 < u x) := fun h => not_lt_of_ge hlt (hs.mp h)
      have hu0 : u x = 0 := le_antisymm (not_lt.mp hnp) hnn
      rw [hu0, hg_zero ‖x‖ hlt]
  have hg_pos : ∀ r ∈ Ioo (0 : ℝ) R, 0 < g r := by
    have hae_pos_X : ∀ᵐ x : X3 ∂volume, ‖x‖ ∈ {s : ℝ | 0 < g s ↔ s < R} := by
      filter_upwards [hae_eq, hsupp] with x hx hs
      change 0 < g ‖x‖ ↔ ‖x‖ < R
      rw [← hx]; exact hs
    have hS_meas : MeasurableSet {s : ℝ | 0 < g s ↔ s < R} := by
      have h1 : MeasurableSet {s : ℝ | 0 < g s} := measurableSet_lt measurable_const hg_meas
      have h2 : MeasurableSet {s : ℝ | s < R} := measurableSet_lt measurable_id measurable_const
      have hrew : {s : ℝ | 0 < g s ↔ s < R} =
          ({s : ℝ | 0 < g s} ∩ {s : ℝ | s < R}) ∪ ({s : ℝ | 0 < g s}ᶜ ∩ {s : ℝ | s < R}ᶜ) := by
        ext s; simp [iff_iff_and_or_not_and_not]
      rw [hrew]; exact (h1.inter h2).union (h1.compl.inter h2.compl)
    have hae_rad : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < g s ↔ s < R :=
      ae_radial_of_ae_X3 hS_meas hae_pos_X
    intro r hr
    by_contra hle
    push Not at hle
    have hzero_on : ∀ s ∈ Ioo r R, ¬ (0 < g s) := by
      intro s hs
      have hgs : g s ≤ g r := hg_anti hr ⟨lt_trans hr.1 hs.1, hs.2⟩ hs.1.le
      linarith
    have hsub : Ioo r R ⊆ {s : ℝ | ¬ (s ∈ Ioi (0 : ℝ) → (0 < g s ↔ s < R))} := by
      intro s hs h
      exact hzero_on s hs ((h (lt_trans hr.1 hs.1)).mpr hs.2)
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae_rad
    have hvol0 : volume (Ioo r R) = 0 := measure_mono_null hsub hae_rad
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith [hr.2]
  obtain ⟨hA_int, hB_int, _, _, _, _, _, _, _⟩ := ground_identities hu
  have hA_eq : AFun u = 4 * Real.pi * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (g r) ^ (2 : ℕ) := by
    have hcongr : ∀ᵐ x : X3 ∂volume, |u x| ^ (2 : ℕ) = (g ‖x‖) ^ (2 : ℕ) := by
      filter_upwards [hae_eq] with x hx
      rw [hx, abs_of_nonneg (hg_nn ‖x‖)]
    have hg2_int : Integrable (fun x : X3 => (g ‖x‖) ^ (2 : ℕ)) := hA_int.congr hcongr
    have hrad := (integral_radial_3d (hg_meas.pow_const 2) hg2_int).2
    have hIoi := (integrable_radial_3d_iff (hg_meas.pow_const 2)).mp hg2_int
    dsimp only [AFun]
    rw [integral_congr_ae hcongr, hrad]
    congr 1
    have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := (Ioo_union_Ici_eq_Ioi hR).symm
    have hdisj : Disjoint (Ioo 0 R) (Ici R) := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2 h1.2)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici
      (hIoi.mono_set (fun _ h => h.1)) (hIoi.mono_set (fun _ h => lt_of_lt_of_le hR h))]
    have hz : ∫ r in Ici R, r ^ 2 * (g r) ^ (2 : ℕ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun r hr => by rw [hg_zero r hr]; simp)
    rw [hz, add_zero]
  have hB_eq : BFun u = 4 * Real.pi * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (g r) ^ (10 : ℕ) := by
    have hcongr : ∀ᵐ x : X3 ∂volume, |u x| ^ (10 : ℝ) = (g ‖x‖) ^ (10 : ℕ) := by
      filter_upwards [hae_eq] with x hx
      rw [hx, abs_of_nonneg (hg_nn ‖x‖)]
      norm_cast
    have hg10_int : Integrable (fun x : X3 => (g ‖x‖) ^ (10 : ℕ)) := hB_int.congr hcongr
    have hrad := (integral_radial_3d (hg_meas.pow_const 10) hg10_int).2
    have hIoi := (integrable_radial_3d_iff (hg_meas.pow_const 10)).mp hg10_int
    dsimp only [BFun]
    rw [integral_congr_ae hcongr, hrad]
    congr 1
    have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := (Ioo_union_Ici_eq_Ioi hR).symm
    have hdisj : Disjoint (Ioo 0 R) (Ici R) := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2 h1.2)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici
      (hIoi.mono_set (fun _ h => h.1)) (hIoi.mono_set (fun _ h => lt_of_lt_of_le hR h))]
    have hz : ∫ r in Ici R, r ^ 2 * (g r) ^ (10 : ℕ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun r hr => by rw [hg_zero r hr]; simp)
    rw [hz, add_zero]
  have hel_ae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = potRad g R r := by
    let P : ℝ → ℝ := fun r => if 0 < r then potRad g R r else 0
    have hP_meas : Measurable P := measurable_potRad hR hg_meas hg_nn hg_bdd
    have hS_meas : MeasurableSet {r : ℝ | r ∈ Ioo (0 : ℝ) R → (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = P r} := by
      have heq_m : MeasurableSet {r : ℝ | (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = P r} :=
        measurableSet_eq_fun ((hg_meas.pow_const 4).add ((hg_meas.pow_const 4).inv)) hP_meas
      have hrew : {r : ℝ | r ∈ Ioo (0 : ℝ) R → (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = P r} =
          (Ioo (0 : ℝ) R)ᶜ ∪ {r : ℝ | (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = P r} := by
        ext r; simp [imp_iff_not_or]
      rw [hrew]; exact measurableSet_Ioo.compl.union heq_m
    have hae_X : ∀ᵐ x : X3 ∂volume,
        ‖x‖ ∈ {r : ℝ | r ∈ Ioo (0 : ℝ) R → (g r) ^ (4 : ℕ) + ((g r) ^ (4 : ℕ))⁻¹ = P r} := by
      filter_upwards [hu.2.2.1, hae_eq, hne0] with x hel hux hx0
      intro hmem
      have hpot := potFun_radial_ball hR hg_meas hg_nn hg_bdd hg_zero hae_eq hx0
      dsimp only [P]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hmem.1 hn)]
      dsimp only [potRad]
      rw [← hpot]
      rw [hux] at hel
      have hpos : 0 < g ‖x‖ := hg_pos ‖x‖ hmem
      have h9 : (g ‖x‖) ^ ((10 : ℝ) - 1) = (g ‖x‖) ^ (9 : ℕ) := by
        rw [show (10 : ℝ) - 1 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h5 : (g ‖x‖) ^ ((6 : ℝ) - 1) = (g ‖x‖) ^ (5 : ℕ) := by
        rw [show (6 : ℝ) - 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h9, h5] at hel
      have hg4_ne : (g ‖x‖) ^ (4 : ℕ) ≠ 0 := (pow_pos hpos 4).ne'
      field_simp [hg4_ne]
      nlinarith [show ((g ‖x‖) ^ (4 : ℕ)) ^ 2 + 1 = ((g ‖x‖) + (g ‖x‖) ^ (9 : ℕ)) / g ‖x‖ by
        field_simp [hpos.ne']; ring,
        show potFun u x * (g ‖x‖) ^ (4 : ℕ) = (potFun u x * (g ‖x‖) ^ (5 : ℕ)) / g ‖x‖ by
          field_simp [hpos.ne']]
    have hrad := ae_radial_of_ae_X3 hS_meas hae_X
    rw [ae_restrict_iff' measurableSet_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioi] at hrad
    filter_upwards [hrad] with r hr hmem
    have hres := hr hmem.1 hmem
    dsimp only [P] at hres
    rwa [ite_eq_left_iff.mpr (fun hn => absurd hmem.1 hn)] at hres
  exact ⟨⟨g, hg_meas, hg_nn, hg_zero, hg_anti, hg_pos, ⟨max (f 0) 0, hg_bdd⟩, hae_eq, hA_eq, hB_eq, hel_ae⟩⟩

/-! ### Section 2: Tonelli Truncation Bound and Maxwell Lower Bound -/

private lemma tonelli_DFun_trunc_bound {u : X3 → ℝ} (hu : groundFun u) {R r₁ : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) :
    let Bset : Set X3 := {x : X3 | ‖x‖ ≤ r₁}
    let Sset : Set X3 := {x : X3 | r₁ < ‖x‖}
    let w : X3 → ℝ := Bset.indicator u
    DFun u - DFun w ≤ 2 * (∫ x in Sset, |u x| ^ (2 : ℕ) + |u x| ^ (10 : ℝ)) := by
  intro Bset Sset w
  have hB_meas : MeasurableSet Bset := measurableSet_le continuous_norm.measurable measurable_const
  have hS_meas : MeasurableSet Sset := measurableSet_lt measurable_const continuous_norm.measurable
  have hS_compl : Sset = Bsetᶜ := by ext x; simp [Bset, Sset]
  obtain ⟨hA_int, hB_int, hD_int, _, _, _, _, _, _⟩ := ground_identities hu
  obtain ⟨U, hU⟩ := rp.g_bdd_top
  have hpot_int_u : ∀ x : X3, x ≠ 0 → Integrable (fun y : X3 => KFun (x - y) * |u y| ^ (6 : ℝ)) := by
    intro x hx
    have hcongr : ∀ᵐ y : X3 ∂volume, KFun (x - y) * |u y| ^ (6 : ℝ) = KFun (x - y) * (rp.g ‖y‖) ^ (6 : ℕ) := by
      filter_upwards [rp.ae_eq] with y hy
      rw [hy, abs_of_nonneg (rp.g_nn ‖y‖)]; norm_cast
    have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
    have hker := integrableOn_log_abs_ratio (norm_pos_iff.mpr hx) hR
    have hs_Ioo : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (rp.g s) ^ (6 : ℕ)) (Ioo 0 R) := by
      refine (hker.bdd_mul (c := U ^ 6) (rp.g_meas.pow_const 6).aestronglyMeasurable ?_).congr
        (Filter.Eventually.of_forall (fun s => by ring))
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (rp.g_nn s) 6)]
        exact pow_le_pow_left₀ (rp.g_nn s) (hU s hs) 6)
    have hs_Ioi : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (rp.g s) ^ (6 : ℕ)) (Ioi 0) := by
      rw [IntegrableOn, (Ioo_union_Ici_eq_Ioi hR).symm]
      exact hs_Ioo.union ((integrableOn_zero (μ := volume) (s := Ici R)).congr_fun
        (fun s hs => by rw [rp.g_zero s hs]; simp) measurableSet_Ici)
    exact (integral_K_radial_3d_of_nonneg hx (rp.g_meas.pow_const 6)
      (fun s => pow_nonneg (rp.g_nn s) 6) hs_Ioi).1.congr (hcongr.mono (fun _ h => h.symm))
  have hpot_w_le : ∀ x : X3, x ≠ 0 → potFun w x ≤ potFun u x := by
    intro x hx
    dsimp only [potFun]
    have hint_u := hpot_int_u x hx
    have hint_w : Integrable (fun y : X3 => KFun (x - y) * |w y| ^ (6 : ℝ)) := by
      have hrew : (fun y : X3 => KFun (x - y) * |w y| ^ (6 : ℝ)) =
          Bset.indicator (fun y : X3 => KFun (x - y) * |u y| ^ (6 : ℝ)) := by
        ext y; dsimp only [w]; by_cases hy : y ∈ Bset <;> simp [hy, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
      rw [hrew]; exact hint_u.indicator hB_meas
    refine integral_mono hint_w hint_u (fun y => ?_)
    apply mul_le_mul_of_nonneg_left _ (KFun_nonneg _)
    dsimp only [w]
    by_cases hy : y ∈ Bset
    · simp [hy]
    · simp [hy, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
  have hpot_u_nn : ∀ x : X3, 0 ≤ potFun u x := fun x =>
    integral_nonneg (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hpot_w_nn : ∀ x : X3, 0 ≤ potFun w x := fun x =>
    integral_nonneg (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  let um6 : X3 → ℝ≥0∞ := fun x => ENNReal.ofReal ((rp.g ‖x‖) ^ (6 : ℕ))
  let wm6 : X3 → ℝ≥0∞ := Bset.indicator um6
  let vm6 : X3 → ℝ≥0∞ := Sset.indicator um6
  have hum6_m : Measurable um6 := ENNReal.measurable_ofReal.comp ((rp.g_meas.comp continuous_norm.measurable).pow_const 6)
  have hwm6_m : Measurable wm6 := hum6_m.indicator hB_meas
  have hvm6_m : Measurable vm6 := hum6_m.indicator hS_meas
  have hum6_add : ∀ x : X3, um6 x = wm6 x + vm6 x := by
    intro x; dsimp only [wm6, vm6]
    by_cases hx : x ∈ Bset
    · have hns : x ∉ Sset := by rw [hS_compl]; exact not_not.mpr hx
      simp [hx, hns]
    · have hs : x ∈ Sset := by rw [hS_compl]; exact hx
      simp [hx, hs]
  have hK_m : Measurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2))) :=
    ENNReal.measurable_ofReal.comp (measurable_KFun.comp (measurable_fst.sub measurable_snd))
  have hD_enn_ineq :
      ∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * um6 x ≤
        (∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y) * wm6 x) +
        2 * (∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * vm6 x) := by
    let F1 : X3 → ℝ≥0∞ := fun x => (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y) * wm6 x
    let F2 : X3 → ℝ≥0∞ := fun x => (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * vm6 y) * wm6 x
    let F3 : X3 → ℝ≥0∞ := fun x => (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * vm6 x
    have hm1 : Measurable F1 := ((hK_m.mul (hwm6_m.comp measurable_snd)).lintegral_prod_right').mul hwm6_m
    have hm2 : Measurable F2 := ((hK_m.mul (hvm6_m.comp measurable_snd)).lintegral_prod_right').mul hwm6_m
    have h1 : ∀ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * um6 x =
        F1 x + F2 x + F3 x := by
      intro x
      dsimp only [F1, F2, F3]
      rw [hum6_add x, mul_add]
      congr 1
      have hKw_m : Measurable (fun y : X3 => ENNReal.ofReal (KFun (x - y)) * wm6 y) :=
        (ENNReal.measurable_ofReal.comp (measurable_KFun.comp (measurable_const.sub measurable_id))).mul hwm6_m
      have hy_split : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y =
          (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y) +
          (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * vm6 y) := by
        rw [← lintegral_add_left hKw_m]
        refine lintegral_congr (fun y => ?_)
        rw [hum6_add y, mul_add]
      rw [hy_split, add_mul]
    have hL_split : ∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * um6 x =
        (∫⁻ x : X3, F1 x) + (∫⁻ x : X3, F2 x) + (∫⁻ x : X3, F3 x) := by
      have hm12 : Measurable (fun x : X3 => F1 x + F2 x) := hm1.add hm2
      have hsum : ∫⁻ x : X3, (F1 x + F2 x) + F3 x = (∫⁻ x : X3, F1 x) + (∫⁻ x : X3, F2 x) + (∫⁻ x : X3, F3 x) := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1]
      rw [← hsum]
      exact lintegral_congr h1
    rw [hL_split]
    have hswap : ∫⁻ x : X3, F2 x ≤ ∫⁻ x : X3, F3 x := by
      dsimp only [F2, F3]
      have hpull : ∀ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * vm6 y) * wm6 x =
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * vm6 y * wm6 x := fun x =>
        (lintegral_mul_const _ ((ENNReal.measurable_ofReal.comp (measurable_KFun.comp (measurable_const.sub measurable_id))).mul hvm6_m)).symm
      simp_rw [hpull]
      rw [lintegral_lintegral_swap ((hK_m.mul (hvm6_m.comp measurable_snd)).mul (hwm6_m.comp measurable_fst)).aemeasurable]
      refine lintegral_mono (fun y => ?_)
      have hsymm : ∀ x : X3, ENNReal.ofReal (KFun (x - y)) * vm6 y * wm6 x =
          (ENNReal.ofReal (KFun (y - x)) * wm6 x) * vm6 y := by
        intro x
        have hneg : x - y = -(y - x) := by abel
        rw [hneg, KFun_symm]; ring
      simp_rw [hsymm]
      have hKw_y : Measurable (fun x : X3 => ENNReal.ofReal (KFun (y - x)) * wm6 x) :=
        (ENNReal.measurable_ofReal.comp (measurable_KFun.comp (measurable_const.sub measurable_id))).mul hwm6_m
      rw [lintegral_mul_const _ hKw_y]
      gcongr with x
      dsimp only [wm6]; by_cases hx : x ∈ Bset <;> simp [hx]
    calc (∫⁻ x, F1 x) + (∫⁻ x, F2 x) + (∫⁻ x, F3 x)
        ≤ (∫⁻ x, F1 x) + (∫⁻ x, F3 x) + (∫⁻ x, F3 x) := by gcongr
      _ = (∫⁻ x, F1 x) + 2 * (∫⁻ x, F3 x) := by ring
  have hpot_u_enn : ∀ x : X3, x ≠ 0 →
      ENNReal.ofReal (potFun u x) = ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y := by
    intro x hx
    dsimp only [potFun]
    rw [ofReal_integral_eq_lintegral_ofReal (hpot_int_u x hx)
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [rp.ae_eq] with y hy
    rw [ENNReal.ofReal_mul (KFun_nonneg _), hy, abs_of_nonneg (rp.g_nn ‖y‖)]
    norm_cast
  have hpot_w_enn : ∀ x : X3, x ≠ 0 →
      ENNReal.ofReal (potFun w x) = ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y := by
    intro x hx
    dsimp only [potFun]
    have hint_w : Integrable (fun y : X3 => KFun (x - y) * |w y| ^ (6 : ℝ)) := by
      have hrew : (fun y : X3 => KFun (x - y) * |w y| ^ (6 : ℝ)) =
          Bset.indicator (fun y : X3 => KFun (x - y) * |u y| ^ (6 : ℝ)) := by
        ext y; dsimp only [w]; by_cases hy : y ∈ Bset <;> simp [hy, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
      rw [hrew]; exact (hpot_int_u x hx).indicator hB_meas
    rw [ofReal_integral_eq_lintegral_ofReal hint_w
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [rp.ae_eq] with y hy
    rw [ENNReal.ofReal_mul (KFun_nonneg _)]
    dsimp only [w, wm6, um6]
    by_cases hyB : y ∈ Bset
    · simp only [Set.indicator_of_mem hyB, hy, abs_of_nonneg (rp.g_nn ‖y‖)]
      norm_cast
    · simp [Set.indicator_of_notMem hyB, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
  have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hDu_enn : ENNReal.ofReal (DFun u) =
      ∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * um6 x := by
    dsimp only [DFun]
    rw [ofReal_integral_eq_lintegral_ofReal hD_int
      (Filter.Eventually.of_forall (fun x => mul_nonneg (hpot_u_nn x) (Real.rpow_nonneg (abs_nonneg _) _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hne0, rp.ae_eq] with x hx0 hux
    rw [ENNReal.ofReal_mul (hpot_u_nn x), hpot_u_enn x hx0, hux, abs_of_nonneg (rp.g_nn ‖x‖)]
    norm_cast
  have hDw_int : Integrable (fun x : X3 => potFun w x * |w x| ^ (6 : ℝ)) := by
    have hmeas_pw : AEStronglyMeasurable (fun x : X3 => potFun w x * |w x| ^ (6 : ℝ)) volume := by
      have hm_enn : Measurable (fun x : X3 =>
          ((∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y) * wm6 x).toReal) :=
        ENNReal.measurable_toReal.comp (((hK_m.mul (hwm6_m.comp measurable_snd)).lintegral_prod_right').mul hwm6_m)
      refine hm_enn.aestronglyMeasurable.congr ?_
      filter_upwards [hne0, rp.ae_eq] with x hx0 hux
      rw [← hpot_w_enn x hx0]
      dsimp only [w, wm6, um6]
      by_cases hxB : x ∈ Bset
      · simp only [Set.indicator_of_mem hxB, hux, abs_of_nonneg (rp.g_nn ‖x‖)]
        rw [← ENNReal.ofReal_mul (hpot_w_nn x), ENNReal.toReal_ofReal (mul_nonneg (hpot_w_nn x) (pow_nonneg (rp.g_nn ‖x‖) 6))]
        norm_cast
      · simp [Set.indicator_of_notMem hxB, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
    refine hD_int.mono' hmeas_pw ?_
    filter_upwards [hne0] with x hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpot_w_nn x) (Real.rpow_nonneg (abs_nonneg _) _))]
    have hw6 : |w x| ^ (6 : ℝ) ≤ |u x| ^ (6 : ℝ) := by
      dsimp only [w]; by_cases hxB : x ∈ Bset
      · simp [hxB]
      · simp [hxB, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
    exact mul_le_mul (hpot_w_le x hx0) hw6 (Real.rpow_nonneg (abs_nonneg _) _) (hpot_u_nn x)
  have hDw_enn : ENNReal.ofReal (DFun w) =
      ∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * wm6 y) * wm6 x := by
    dsimp only [DFun]
    rw [ofReal_integral_eq_lintegral_ofReal hDw_int
      (Filter.Eventually.of_forall (fun x => mul_nonneg (hpot_w_nn x) (Real.rpow_nonneg (abs_nonneg _) _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hne0, rp.ae_eq] with x hx0 hux
    rw [ENNReal.ofReal_mul (hpot_w_nn x), hpot_w_enn x hx0]
    dsimp only [w, wm6, um6]
    by_cases hxB : x ∈ Bset
    · simp only [Set.indicator_of_mem hxB, hux, abs_of_nonneg (rp.g_nn ‖x‖)]; norm_cast
    · simp [Set.indicator_of_notMem hxB, Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0)]
  have hDS_enn : ENNReal.ofReal (∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ)) =
      ∫⁻ x : X3, (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * um6 y) * vm6 x := by
    rw [← integral_indicator hS_meas, ofReal_integral_eq_lintegral_ofReal (hD_int.indicator hS_meas)
      (Filter.Eventually.of_forall (fun x => Set.indicator_nonneg (fun y _ => mul_nonneg (hpot_u_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) x))]
    refine lintegral_congr_ae ?_
    filter_upwards [hne0, rp.ae_eq] with x hx0 hux
    dsimp only [vm6, um6]
    by_cases hxS : x ∈ Sset
    · simp only [Set.indicator_of_mem hxS, ENNReal.ofReal_mul (hpot_u_nn x), hpot_u_enn x hx0, hux, abs_of_nonneg (rp.g_nn ‖x‖)]
      norm_cast
    · simp [Set.indicator_of_notMem hxS]
  rw [← hDu_enn, ← hDw_enn, ← hDS_enn] at hD_enn_ineq
  have hDw_nn : 0 ≤ DFun w := integral_nonneg (fun x => mul_nonneg (hpot_w_nn x) (Real.rpow_nonneg (abs_nonneg _) _))
  have hDS_nn : 0 ≤ ∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ) :=
    setIntegral_nonneg hS_meas (fun x _ => mul_nonneg (hpot_u_nn x) (Real.rpow_nonneg (abs_nonneg _) _))
  have h2S : ENNReal.ofReal (DFun w) + 2 * ENNReal.ofReal (∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ)) =
      ENNReal.ofReal (DFun w + 2 * ∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ)) := by
    rw [ENNReal.ofReal_add hDw_nn (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [h2S] at hD_enn_ineq
  have hD_le_real : DFun u ≤ DFun w + 2 * ∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hD_enn_ineq
  have hS_el : ∫ x in Sset, potFun u x * |u x| ^ (6 : ℝ) = ∫ x in Sset, |u x| ^ (2 : ℕ) + |u x| ^ (10 : ℝ) := by
    refine setIntegral_congr_ae hS_meas ?_
    filter_upwards [hu.2.1, hu.2.2.1] with x hnn hel _
    rw [abs_of_nonneg hnn]
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; simp [Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0), Real.zero_rpow (by norm_num : (10 : ℝ) ≠ 0)]
    · have h10 : (u x) ^ ((10 : ℝ) - 1) * u x = (u x) ^ (10 : ℝ) := by
        conv_rhs => rw [show (10 : ℝ) = ((10 : ℝ) - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have h6 : (u x) ^ ((6 : ℝ) - 1) * u x = (u x) ^ (6 : ℝ) := by
        conv_rhs => rw [show (6 : ℝ) = ((6 : ℝ) - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have hmul := congrArg (fun z => z * u x) hel
      have h2 : u x * u x = (u x) ^ (2 : ℕ) := by ring
      nlinarith [show (u x + (u x) ^ ((10 : ℝ) - 1)) * u x = (u x) ^ (2 : ℕ) + (u x) ^ (10 : ℝ) by rw [add_mul, h2, h10],
        show (potFun u x * (u x) ^ ((6 : ℝ) - 1)) * u x = potFun u x * (u x) ^ (6 : ℝ) by rw [mul_assoc, h6]]
  linarith

set_option maxHeartbeats 600000 in
lemma ground_maxwell_lb {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) : ∀ r ∈ Ioo (0 : ℝ) R, 5 ≤ (rp.g r) ^ (8 : ℕ) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨r₀, hr₀, hlt5⟩
  set ε : ℝ := 5 - (rp.g r₀) ^ (8 : ℕ)
  have hε : 0 < ε := sub_pos.mpr hlt5
  obtain ⟨hA_int, hB_int, _, _, _, hC_eq, hD36, hE_eq, hA_pos⟩ := ground_identities hu
  have hC_pos : 0 < CFun u := by linarith
  have hD_pos : 0 < DFun u := by linarith
  let C_const : ℝ := 4 * Real.pi * (R ^ 2 * ((rp.g r₀) ^ (2 : ℕ) / 2 + (rp.g r₀) ^ (10 : ℕ) / 10))
  have hCc_nn : 0 ≤ C_const := by
    have h1 := rp.g_nn r₀
    positivity
  set η : ℝ := min (CFun u / 3) (CFun u * (ε / 35))
  have hη : 0 < η := lt_min (by linarith) (mul_pos hC_pos (by positivity))
  set r₁ : ℝ := max ((r₀ + R) / 2) (R - η / (C_const + 1))
  have hr₀_lt_r₁ : r₀ < r₁ := lt_of_lt_of_le (by linarith [hr₀.2]) (le_max_left _ _)
  have hr₁_lt_R : r₁ < R := by
    apply max_lt
    · linarith [hr₀.2]
    · have hpos : 0 < η / (C_const + 1) := div_pos hη (by linarith)
      linarith
  have hr₁_pos : 0 < r₁ := lt_trans hr₀.1 hr₀_lt_r₁
  let Bset : Set X3 := {x : X3 | ‖x‖ ≤ r₁}
  let Sset : Set X3 := {x : X3 | r₁ < ‖x‖}
  have hB_meas : MeasurableSet Bset := measurableSet_le continuous_norm.measurable measurable_const
  have hS_meas : MeasurableSet Sset := measurableSet_lt measurable_const continuous_norm.measurable
  have hS_compl : Sset = Bsetᶜ := by ext x; simp [Bset, Sset]
  let w : X3 → ℝ := Bset.indicator u
  have hw2 : MemLp w 2 volume := hu.1.1.indicator hB_meas.nullMeasurableSet
  have hw10 : MemLp w (ENNReal.ofReal (10 : ℝ)) volume := hu.1.2.1.indicator hB_meas.nullMeasurableSet
  have hw_nz : ¬ (w =ᵐ[volume] (fun _ => 0)) := by
    intro h0
    have hae_X : ∀ᵐ x : X3 ∂volume, ‖x‖ ∈ {s : ℝ | s ≤ r₁ → rp.g s = 0} := by
      filter_upwards [h0, rp.ae_eq] with x hx hux
      intro hle
      change rp.g ‖x‖ = 0
      rw [← hux]
      have hw_eq : w x = u x := Set.indicator_of_mem hle u
      rw [← hw_eq]; exact hx
    have hset_m : MeasurableSet {s : ℝ | s ≤ r₁ → rp.g s = 0} := by
      have h1 : MeasurableSet {s : ℝ | s ≤ r₁} := measurableSet_le measurable_id measurable_const
      have h2 : MeasurableSet {s : ℝ | rp.g s = 0} := measurableSet_eq_fun rp.g_meas measurable_const
      have hrew : {s : ℝ | s ≤ r₁ → rp.g s = 0} = {s : ℝ | s ≤ r₁}ᶜ ∪ {s : ℝ | rp.g s = 0} := by
        ext s; simp [imp_iff_not_or]
      rw [hrew]; exact h1.compl.union h2
    have hrad := ae_radial_of_ae_X3 hset_m hae_X
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hrad
    have hsub : Ioo 0 r₁ ⊆ {s : ℝ | ¬ (s ∈ Ioi (0 : ℝ) → (s ≤ r₁ → rp.g s = 0))} := by
      intro s hs h
      have hgs := h hs.1 hs.2.le
      have hpos := rp.g_pos s ⟨hs.1, lt_trans hs.2 hr₁_lt_R⟩
      linarith
    have hvol0 : volume (Ioo 0 r₁) = 0 := measure_mono_null hsub hrad
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  have hA_split : AFun u - AFun w = ∫ x in Sset, |u x| ^ (2 : ℕ) := by
    dsimp only [AFun, w]
    have hind : (fun x : X3 => |Bset.indicator u x| ^ (2 : ℕ)) = Bset.indicator (fun x : X3 => |u x| ^ (2 : ℕ)) := by
      ext x; by_cases hx : x ∈ Bset <;> simp [hx]
    rw [hind, integral_indicator hB_meas]
    have hadd := integral_add_compl hB_meas hA_int
    rw [← hS_compl] at hadd
    linarith
  have hB_split : BFun u - BFun w = ∫ x in Sset, |u x| ^ (10 : ℝ) := by
    dsimp only [BFun, w]
    have hind : (fun x : X3 => |Bset.indicator u x| ^ (10 : ℝ)) = Bset.indicator (fun x : X3 => |u x| ^ (10 : ℝ)) := by
      ext x; by_cases hx : x ∈ Bset <;> simp [hx, Real.zero_rpow (by norm_num : (10 : ℝ) ≠ 0)]
    rw [hind, integral_indicator hB_meas]
    have hadd := integral_add_compl hB_meas hB_int
    rw [← hS_compl] at hadd
    linarith
  set ΔA : ℝ := AFun u - AFun w
  set ΔB : ℝ := BFun u - BFun w
  set ΔC : ℝ := CFun u - CFun w
  have hΔC_eq : ΔC = ΔA / 2 + ΔB / 10 := by
    dsimp only [ΔC, ΔA, ΔB, CFun, AFun, BFun]; ring
  have hΔA_rad : ΔA = 4 * Real.pi * ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (2 : ℕ) := by
    rw [hA_split]
    let f2 : ℝ → ℝ := fun r => if r ∈ Ioo r₁ R then (rp.g r) ^ (2 : ℕ) else 0
    have hf2_meas : Measurable f2 := Measurable.ite measurableSet_Ioo (rp.g_meas.pow_const 2) measurable_const
    have hcongr : ∀ᵐ x : X3 ∂volume, Sset.indicator (fun y => |u y| ^ (2 : ℕ)) x = f2 ‖x‖ := by
      filter_upwards [rp.ae_eq] with x hx
      dsimp only [f2]
      by_cases h1 : r₁ < ‖x‖
      · rw [Set.indicator_of_mem h1, hx, abs_of_nonneg (rp.g_nn ‖x‖)]
        by_cases h2 : ‖x‖ < R
        · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1, h2⟩ hn)]
        · push Not at h2
          rw [if_neg (fun h => not_lt_of_ge h2 h.2), rp.g_zero ‖x‖ h2]; simp
      · rw [Set.indicator_of_notMem h1, if_neg (fun h => h1 h.1)]
    have hf2_int : Integrable (fun x : X3 => f2 ‖x‖) := (hA_int.indicator hS_meas).congr hcongr
    have hrad := (integral_radial_3d hf2_meas hf2_int).2
    rw [← integral_indicator hS_meas, integral_congr_ae hcongr, hrad]
    congr 1
    have hsub : Ioo r₁ R ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr₁_pos hs.1
    have heq_f : ∀ s ∈ Ioi (0 : ℝ), s ^ 2 * f2 s = (Ioo r₁ R).indicator (fun r => r ^ 2 * (rp.g r) ^ (2 : ℕ)) s := by
      intro s _
      dsimp only [f2]
      by_cases hs : s ∈ Ioo r₁ R <;> simp [hs]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_f,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hΔB_rad : ΔB = 4 * Real.pi * ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (10 : ℕ) := by
    rw [hB_split]
    let f10 : ℝ → ℝ := fun r => if r ∈ Ioo r₁ R then (rp.g r) ^ (10 : ℕ) else 0
    have hf10_meas : Measurable f10 := Measurable.ite measurableSet_Ioo (rp.g_meas.pow_const 10) measurable_const
    have hcongr : ∀ᵐ x : X3 ∂volume, Sset.indicator (fun y => |u y| ^ (10 : ℝ)) x = f10 ‖x‖ := by
      filter_upwards [rp.ae_eq] with x hx
      dsimp only [f10]
      by_cases h1 : r₁ < ‖x‖
      · rw [Set.indicator_of_mem h1, hx, abs_of_nonneg (rp.g_nn ‖x‖)]
        norm_cast
        by_cases h2 : ‖x‖ < R
        · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1, h2⟩ hn)]
        · push Not at h2
          rw [if_neg (fun h => not_lt_of_ge h2 h.2), rp.g_zero ‖x‖ h2]; simp
      · rw [Set.indicator_of_notMem h1, if_neg (fun h => h1 h.1)]
    have hf10_int : Integrable (fun x : X3 => f10 ‖x‖) := (hB_int.indicator hS_meas).congr hcongr
    have hrad := (integral_radial_3d hf10_meas hf10_int).2
    rw [← integral_indicator hS_meas, integral_congr_ae hcongr, hrad]
    congr 1
    have hsub : Ioo r₁ R ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr₁_pos hs.1
    have heq_f : ∀ s ∈ Ioi (0 : ℝ), s ^ 2 * f10 s = (Ioo r₁ R).indicator (fun r => r ^ 2 * (rp.g r) ^ (10 : ℕ)) s := by
      intro s _
      dsimp only [f10]
      by_cases hs : s ∈ Ioo r₁ R <;> simp [hs]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_f,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hint_g2 : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (2 : ℕ)) (Ioo r₁ R) := by
    refine MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 2)).aestronglyMeasurable
      (R ^ 2 * (rp.g r₀) ^ (2 : ℕ)) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        have hle := rp.g_anti hr₀ ⟨lt_trans hr₁_pos hr.1, hr.2⟩ (lt_trans hr₀_lt_r₁ hr.1).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))]
        exact mul_le_mul (pow_le_pow_left₀ (lt_trans hr₁_pos hr.1).le hr.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn r) hle 2) (sq_nonneg _) (sq_nonneg R))))
  have hint_g10 : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (10 : ℕ)) (Ioo r₁ R) := by
    refine MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 10)).aestronglyMeasurable
      (R ^ 2 * (rp.g r₀) ^ (10 : ℕ)) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        have hle := rp.g_anti hr₀ ⟨lt_trans hr₁_pos hr.1, hr.2⟩ (lt_trans hr₀_lt_r₁ hr.1).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg (rp.g_nn r) 10))]
        exact mul_le_mul (pow_le_pow_left₀ (lt_trans hr₁_pos hr.1).le hr.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn r) hle 10) (pow_nonneg (rp.g_nn r) 10) (sq_nonneg R))))
  have hΔA_pos : 0 < ΔA := by
    rw [hΔA_rad]
    refine mul_pos (by positivity) ?_
    have hmid : (r₁ + R) / 2 ∈ Ioo r₁ R := ⟨by linarith, by linarith⟩
    have hlow : ∀ r ∈ Ioo r₁ ((r₁ + R) / 2), r₁ ^ 2 * (rp.g ((r₁ + R) / 2)) ^ (2 : ℕ) ≤ r ^ 2 * (rp.g r) ^ (2 : ℕ) := by
      intro r hr
      have hle := rp.g_anti ⟨lt_trans hr₁_pos hr.1, lt_trans hr.2 hmid.2⟩ ⟨lt_trans hr₁_pos hmid.1, hmid.2⟩ hr.2.le
      exact mul_le_mul (pow_le_pow_left₀ hr₁_pos.le hr.1.le 2)
        (pow_le_pow_left₀ (rp.g_nn _) hle 2) (sq_nonneg _) (sq_nonneg r)
    have hsub_int : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (2 : ℕ)) (Ioo r₁ ((r₁ + R) / 2)) :=
      hint_g2.mono_set (Ioo_subset_Ioo_right hmid.2.le)
    have h1 : ∫ _ in Ioo r₁ ((r₁ + R) / 2), r₁ ^ 2 * (rp.g ((r₁ + R) / 2)) ^ (2 : ℕ) ≤
        ∫ r in Ioo r₁ ((r₁ + R) / 2), r ^ 2 * (rp.g r) ^ (2 : ℕ) :=
      setIntegral_mono_on (integrableOn_const (C := r₁ ^ 2 * (rp.g ((r₁ + R) / 2)) ^ (2 : ℕ))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        hsub_int measurableSet_Ioo hlow
    have h2 : ∫ r in Ioo r₁ ((r₁ + R) / 2), r ^ 2 * (rp.g r) ^ (2 : ℕ) ≤
        ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (2 : ℕ) :=
      setIntegral_mono_set hint_g2 (Filter.Eventually.of_forall (fun r => mul_nonneg (sq_nonneg r) (sq_nonneg _)))
        (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hmid.2.le))
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at h1
    have hgmid_pos : 0 < rp.g ((r₁ + R) / 2) := rp.g_pos _ ⟨lt_trans hr₁_pos hmid.1, hmid.2⟩
    have hlen_pos : 0 < (r₁ + R) / 2 - r₁ := by linarith
    have hpos_lhs : 0 < ((r₁ + R) / 2 - r₁) * (r₁ ^ 2 * (rp.g ((r₁ + R) / 2)) ^ (2 : ℕ)) := by positivity
    linarith
  have hΔB_nn : 0 ≤ ΔB := by
    rw [hB_split]; exact setIntegral_nonneg hS_meas (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hΔC_pos : 0 < ΔC := by linarith
  have hΔC_lt : ΔC < η := by
    have hle2 : ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (2 : ℕ) ≤ (R - r₁) * (R ^ 2 * (rp.g r₀) ^ (2 : ℕ)) := by
      have hm := setIntegral_mono_on hint_g2
        (integrableOn_const (C := R ^ 2 * (rp.g r₀) ^ (2 : ℕ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo (fun r hr => by
          have hle := rp.g_anti hr₀ ⟨lt_trans hr₁_pos hr.1, hr.2⟩ (lt_trans hr₀_lt_r₁ hr.1).le
          exact mul_le_mul (pow_le_pow_left₀ (lt_trans hr₁_pos hr.1).le hr.2.le 2)
            (pow_le_pow_left₀ (rp.g_nn r) hle 2) (sq_nonneg _) (sq_nonneg R))
      rwa [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at hm
    have hle10 : ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (10 : ℕ) ≤ (R - r₁) * (R ^ 2 * (rp.g r₀) ^ (10 : ℕ)) := by
      have hm := setIntegral_mono_on hint_g10
        (integrableOn_const (C := R ^ 2 * (rp.g r₀) ^ (10 : ℕ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo (fun r hr => by
          have hle := rp.g_anti hr₀ ⟨lt_trans hr₁_pos hr.1, hr.2⟩ (lt_trans hr₀_lt_r₁ hr.1).le
          exact mul_le_mul (pow_le_pow_left₀ (lt_trans hr₁_pos hr.1).le hr.2.le 2)
            (pow_le_pow_left₀ (rp.g_nn r) hle 10) (pow_nonneg (rp.g_nn r) 10) (sq_nonneg R))
      rwa [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at hm
    have hΔC_le : ΔC ≤ (R - r₁) * C_const := by
      rw [hΔC_eq, hΔA_rad, hΔB_rad]
      dsimp only [C_const]
      nlinarith [Real.pi_pos]
    have hR_sub : R - r₁ ≤ η / (C_const + 1) := by
      have hge : R - η / (C_const + 1) ≤ r₁ := le_max_right _ _
      linarith
    have hmul : (R - r₁) * C_const ≤ (η / (C_const + 1)) * C_const :=
      mul_le_mul_of_nonneg_right hR_sub hCc_nn
    have hlt_η : (η / (C_const + 1)) * C_const < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hΔD_ub : DFun u - DFun w ≤ 2 * (ΔA + ΔB) := by
    have hton := tonelli_DFun_trunc_bound (r₁ := r₁) hu hR rp
    have hadd_S : ∫ x in Sset, |u x| ^ (2 : ℕ) + |u x| ^ (10 : ℝ) = ΔA + ΔB := by
      rw [integral_add hA_int.integrableOn hB_int.integrableOn, ← hA_split, ← hB_split]
    linarith
  have h12_ineq : 12 * ΔC - 2 * (ΔA + ΔB) ≥ (4 / 5 : ℝ) * ε * ΔC := by
    have hB_le_5A : ΔB ≤ (5 - ε) * ΔA := by
      rw [hΔB_rad, hΔA_rad]
      have hrew : (5 - ε) * (4 * Real.pi * ∫ r in Ioo r₁ R, r ^ 2 * (rp.g r) ^ (2 : ℕ)) =
          4 * Real.pi * ∫ r in Ioo r₁ R, (5 - ε) * (r ^ 2 * (rp.g r) ^ (2 : ℕ)) := by
        rw [integral_const_mul]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_on hint_g10 (hint_g2.const_mul (5 - ε)) measurableSet_Ioo (fun r hr => ?_)
      have hle := rp.g_anti hr₀ ⟨lt_trans hr₁_pos hr.1, hr.2⟩ (lt_trans hr₀_lt_r₁ hr.1).le
      have hg8 : (rp.g r) ^ (8 : ℕ) ≤ 5 - ε := by
        have hp8 := pow_le_pow_left₀ (rp.g_nn r) hle 8
        dsimp only [ε]; linarith
      have h10 : r ^ 2 * (rp.g r) ^ (10 : ℕ) = (rp.g r) ^ (8 : ℕ) * (r ^ 2 * (rp.g r) ^ (2 : ℕ)) := by ring
      rw [h10]
      exact mul_le_mul_of_nonneg_right hg8 (mul_nonneg (sq_nonneg r) (sq_nonneg _))
    have hC_le_A : ΔC ≤ ΔA := by
      have h5 : ΔB ≤ 5 * ΔA := by nlinarith
      linarith [hΔC_eq]
    nlinarith [hΔC_eq]
  set ΔD : ℝ := DFun u - DFun w
  have hΔD_le : ΔD ≤ (12 - (4 / 5 : ℝ) * ε) * ΔC := by linarith
  set δC : ℝ := ΔC / CFun u
  set δD : ℝ := ΔD / DFun u
  have hδC_pos : 0 < δC := div_pos hΔC_pos hC_pos
  have hδC_lt1 : δC < 1 / 3 := by
    have hlt := lt_of_lt_of_le hΔC_lt (min_le_left _ _)
    rw [div_lt_iff₀ hC_pos]; linarith
  have hδC_lt2 : δC < ε / 35 := by
    have hlt := lt_of_lt_of_le hΔC_lt (min_le_right _ _)
    rw [div_lt_iff₀ hC_pos]; linarith
  have hδD_le : δD ≤ (4 / 3 - (4 / 45 : ℝ) * ε) * δC := by
    dsimp only [δD, δC]
    have hD9 : DFun u = 9 * CFun u := by linarith
    rw [hD9, div_le_iff₀ (by positivity)]
    have : (4 / 3 - (4 / 45 : ℝ) * ε) * (ΔC / CFun u) * (9 * CFun u) = (12 - (4 / 5 : ℝ) * ε) * ΔC := by
      field_simp [hC_pos.ne']; ring
    linarith
  have hδD_lt : δD < 1 := by
    have h1 : (4 / 3 - (4 / 45 : ℝ) * ε) * δC ≤ (4 / 3 : ℝ) * δC :=
      mul_le_mul_of_nonneg_right (by linarith) hδC_pos.le
    linarith
  have hCw_eq : CFun w = CFun u * (1 - δC) := by
    dsimp only [δC, ΔC]; field_simp [hC_pos.ne']; ring
  have hDw_eq : DFun w = DFun u * (1 - δD) := by
    dsimp only [δD, ΔD]; field_simp [hD_pos.ne']; ring
  have hCw_pos : 0 < CFun w := by rw [hCw_eq]; exact mul_pos hC_pos (by linarith)
  have hDw_pos : 0 < DFun w := by rw [hDw_eq]; exact mul_pos hD_pos (by linarith)
  have hscale := ground_energy_le_scaling hu hw2 hw10 hw_nz hCw_pos hDw_pos
  have hpow_lt : (1 - δC) ^ 4 < (1 - δD) ^ 3 := by
    have hL : (1 - δC) ^ 4 ≤ 1 - 4 * δC + 6 * δC ^ 2 := by
      have h1 : (1 - δC) ^ 4 - (1 - 4 * δC + 6 * δC ^ 2) = δC ^ 3 * (δC - 4) := by ring
      have h2 : δC ^ 3 * (δC - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδC_pos.le 3) (by linarith)
      linarith
    have hR : 1 - 3 * δD ≤ (1 - δD) ^ 3 := by
      have h2 : (1 - δD) ^ 3 - (1 - 3 * δD) = δD ^ 2 * (3 - δD) := by ring
      have h3 : 0 ≤ δD ^ 2 * (3 - δD) := mul_nonneg (sq_nonneg δD) (by linarith)
      linarith
    have hmid : 6 * δC ^ 2 < 4 * δC - 3 * δD := by
      have h1 : 4 * δC - 3 * δD ≥ (4 / 15 : ℝ) * ε * δC := by
        have h3 := mul_le_mul_of_nonneg_left hδD_le (by norm_num : (0 : ℝ) ≤ 3)
        linarith
      have h2 : 6 * δC < (4 / 15 : ℝ) * ε := by linarith
      have h3 : 6 * δC ^ 2 < (4 / 15 : ℝ) * ε * δC := by
        have hm := mul_lt_mul_of_pos_right h2 hδC_pos
        linarith [show 6 * δC * δC = 6 * δC ^ 2 by ring]
      linarith
    linarith
  have hE_lt : (729 / 4 : ℝ) * (CFun w) ^ 4 / (DFun w) ^ 3 < EFun u := by
    rw [hCw_eq, hDw_eq, mul_pow, mul_pow, div_lt_iff₀ (by positivity)]
    have hid : (729 / 4 : ℝ) * (CFun u) ^ 4 = EFun u * (DFun u) ^ 3 := by
      rw [hC_eq, hD36, hE_eq]; ring
    have hcalc : (729 / 4 : ℝ) * ((CFun u) ^ 4 * (1 - δC) ^ 4) =
        (EFun u * (DFun u) ^ 3) * (1 - δC) ^ 4 := by
      have : (729 / 4 : ℝ) * ((CFun u) ^ 4 * (1 - δC) ^ 4) =
          ((729 / 4 : ℝ) * (CFun u) ^ 4) * (1 - δC) ^ 4 := by ring
      rw [this, hid]
    rw [hcalc]
    have hED_pos : 0 < EFun u * (DFun u) ^ 3 := by rw [hE_eq]; positivity
    have hm := mul_lt_mul_of_pos_left hpow_lt hED_pos
    linarith [show EFun u * ((DFun u) ^ 3 * (1 - δD) ^ 3) = (EFun u * (DFun u) ^ 3) * (1 - δD) ^ 3 by ring]
  linarith

/-! ### Section 3: Layer-Cake Potential Bound and Origin Inequality -/

lemma radial_pot_le_origin {R U : ℝ} (hR : 0 < R) (hU : 0 < U)
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ s ∈ Ioo (0 : ℝ) R, 0 ≤ ρ s)
    (hρ_ub : ∀ s ∈ Ioo (0 : ℝ) R, ρ s ≤ U)
    (hρ_anti : AntitoneOn ρ (Ioo 0 R))
    {r : ℝ} (hr : 0 < r) :
    (1 / (Real.pi * r)) * ∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r + s) / (r - s)|) * ρ s ≤
      (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, ρ s := by
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|))
  have hw_meas : Measurable w := by fun_prop
  let ind : ℝ → ℝ → ℝ≥0∞ := fun s y => if y < ρ s then 1 else 0
  have hind_meas : Measurable (Function.uncurry ind) :=
    Measurable.ite (measurableSet_lt measurable_snd (hρ_meas.comp measurable_fst)) measurable_const measurable_const
  have hlayer : ∀ s ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (ρ s) = ∫⁻ y in Ioo (0 : ℝ) U, ind s y := by
    intro s hs
    have hset : Iio (ρ s) ∩ Ioo (0 : ℝ) U = Ioo 0 (ρ s) := by
      ext y; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 (hρ_ub s hs)⟩
    have hind_eq : ∀ y : ℝ, ind s y = (Iio (ρ s)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      intro y; dsimp only [ind]; by_cases hy : y < ρ s <;> simp [hy]
    simp_rw [hind_eq]
    rw [lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      hset, lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hstep_y : ∀ y ∈ Ioo (0 : ℝ) U,
      ∫⁻ s in Ioo (0 : ℝ) R, w s * ind s y ≤
        ENNReal.ofReal (2 * r) * ∫⁻ s in Ioo (0 : ℝ) R, ind s y := by
    intro y _
    let Sy : Set ℝ := {s ∈ Ioo (0 : ℝ) R | y < ρ s}
    by_cases hne : Sy.Nonempty
    · set t : ℝ := sSup Sy
      have hbdd : BddAbove Sy := ⟨R, fun s hs => hs.1.2.le⟩
      obtain ⟨s₀, hs₀⟩ := hne
      have ht_pos : 0 < t := lt_of_lt_of_le hs₀.1.1 (le_csSup hbdd hs₀)
      have ht_le : t ≤ R := csSup_le ⟨s₀, hs₀⟩ (fun s hs => hs.1.2.le)
      have hIoo_sub : Ioo 0 t ⊆ Sy := by
        intro s hs
        obtain ⟨s₁, hs₁, hlt⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ hs.2
        have hs_mem : s ∈ Ioo 0 R := ⟨hs.1, lt_of_lt_of_le hs.2 ht_le⟩
        exact ⟨hs_mem, lt_of_lt_of_le hs₁.2 (hρ_anti hs_mem hs₁.1 hlt.le)⟩
      have hSy_sub : Sy ⊆ Ioc 0 t := fun s hs => ⟨hs.1.1, le_csSup hbdd hs⟩
      have hSy_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) R), ind s y = (Ioo 0 t).indicator (fun _ => (1 : ℝ≥0∞)) s := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hae_t : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
        filter_upwards [hae_t] with s hnet hs
        dsimp only [ind]
        by_cases hlt : s < t
        · have hm : s ∈ Ioo 0 t := ⟨hs.1, hlt⟩
          have hsy : s ∈ Sy := hIoo_sub hm
          rw [ite_eq_left_iff.mpr (fun hn => absurd hsy.2 hn), Set.indicator_of_mem hm]
        · have hnm : s ∉ Ioo 0 t := fun h => hlt h.2
          have hnsy : s ∉ Sy := by
            intro hsy
            have hle := (hSy_sub hsy).2
            exact hnet (le_antisymm hle (not_lt.mp hlt))
          have hny : ¬ (y < ρ s) := fun hy => hnsy ⟨hs, hy⟩
          rw [if_neg hny, Set.indicator_of_notMem hnm]
      have hL_eq : ∫⁻ s in Ioo (0 : ℝ) R, w s * ind s y = ∫⁻ s in Ioo (0 : ℝ) t, w s := by
        have h1 : ∫⁻ s in Ioo (0 : ℝ) R, w s * ind s y =
            ∫⁻ s in Ioo (0 : ℝ) R, (Ioo 0 t).indicator w s := by
          refine lintegral_congr_ae ?_
          filter_upwards [hSy_ae] with s hs
          rw [hs]; by_cases hm : s ∈ Ioo 0 t <;> simp [hm]
        rw [h1, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Ioo_subset_Ioo_right ht_le)]
      have hR_eq : ∫⁻ s in Ioo (0 : ℝ) R, ind s y = ENNReal.ofReal t := by
        rw [lintegral_congr_ae hSy_ae, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Ioo_subset_Ioo_right ht_le),
          lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      rw [hL_eq, hR_eq, ← ENNReal.ofReal_mul (by positivity)]
      have hint_w : IntegrableOn (fun s : ℝ => s * Real.log (|(r + s) / (r - s)|)) (Ioo 0 t) :=
        integrableOn_log_abs_ratio hr ht_pos
      have hae_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 t), 0 ≤ s * Real.log (|(r + s) / (r - s)|) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hae_r : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
        filter_upwards [hae_r] with s hner hs
        exact mul_nonneg hs.1.le (log_abs_ratio_nonneg hr hs.1 hner)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_w hae_nn]
      exact ENNReal.ofReal_le_ofReal (integral_s_log_abs_ratio_le hr ht_pos)
    · have hzero : ∀ s ∈ Ioo (0 : ℝ) R, ind s y = 0 := by
        intro s hs; dsimp only [ind]
        rw [if_neg (fun hy => hne ⟨s, hs, hy⟩)]
      have hL0 : ∫⁻ s in Ioo (0 : ℝ) R, w s * ind s y = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun s hs => by rw [hzero s hs, mul_zero])]
        simp
      rw [hL0]; exact bot_le
  have hton : ∫⁻ s in Ioo (0 : ℝ) R, w s * ENNReal.ofReal (ρ s) ≤
      ENNReal.ofReal (2 * r) * ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (ρ s) := by
    have hL1 : ∫⁻ s in Ioo (0 : ℝ) R, w s * ENNReal.ofReal (ρ s) =
        ∫⁻ s in Ioo (0 : ℝ) R, ∫⁻ y in Ioo (0 : ℝ) U, w s * ind s y := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
      have hmy : Measurable (fun y : ℝ => ind s y) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
      rw [hlayer s hs, ← lintegral_const_mul _ hmy]
    have hR1 : ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (ρ s) =
        ∫⁻ s in Ioo (0 : ℝ) R, ∫⁻ y in Ioo (0 : ℝ) U, ind s y :=
      setLIntegral_congr_fun measurableSet_Ioo hlayer
    have hm_ind : Measurable (fun y : ℝ => ∫⁻ s in Ioo (0 : ℝ) R, ind s y) :=
      hind_meas.lintegral_prod_left'
    rw [hL1, hR1,
      lintegral_lintegral_swap ((hw_meas.comp measurable_fst).mul hind_meas).aemeasurable,
      lintegral_lintegral_swap hind_meas.aemeasurable,
      ← lintegral_const_mul _ hm_ind]
    refine setLIntegral_mono_ae (measurable_const.mul hm_ind).aemeasurable ?_
    exact Filter.Eventually.of_forall hstep_y
  have hint_ρ : IntegrableOn ρ (Ioo 0 R) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      hρ_meas.aestronglyMeasurable U ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall (fun s hs => by rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn s hs)]; exact hρ_ub s hs)))
  have hint_wρ : IntegrableOn (fun s : ℝ => s * Real.log (|(r + s) / (r - s)|) * ρ s) (Ioo 0 R) := by
    refine ((integrableOn_log_abs_ratio hr hR).bdd_mul (c := U) hρ_meas.aestronglyMeasurable ?_).congr
      (Filter.Eventually.of_forall (fun s => by ring))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun s hs => by rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn s hs)]; exact hρ_ub s hs)
  have hL_ofReal : ENNReal.ofReal (∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r + s) / (r - s)|) * ρ s) =
      ∫⁻ s in Ioo (0 : ℝ) R, w s * ENNReal.ofReal (ρ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_wρ ?_]
    · refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hae_r : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
      filter_upwards [hae_r] with s hner hs
      exact ENNReal.ofReal_mul (mul_nonneg hs.1.le (log_abs_ratio_nonneg hr hs.1 hner))
    · change ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ s * Real.log (|(r + s) / (r - s)|) * ρ s
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hae_r : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
      filter_upwards [hae_r] with s hner hs
      exact mul_nonneg (mul_nonneg hs.1.le (log_abs_ratio_nonneg hr hs.1 hner)) (hρ_nn s hs)
  have hR_ofReal : ENNReal.ofReal (∫ s in Ioo (0 : ℝ) R, ρ s) =
      ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (ρ s) :=
    ofReal_integral_eq_lintegral_ofReal hint_ρ
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hρ_nn))
  rw [← hL_ofReal, ← hR_ofReal, ← ENNReal.ofReal_mul (by positivity)] at hton
  have hint_ρ_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) R, ρ s := setIntegral_nonneg measurableSet_Ioo hρ_nn
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hint_ρ_nn)).mp hton
  have hdiv : (1 / (Real.pi * r)) * ∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r + s) / (r - s)|) * ρ s ≤
      (1 / (Real.pi * r)) * (2 * r * ∫ s in Ioo (0 : ℝ) R, ρ s) :=
    mul_le_mul_of_nonneg_left hreal (by positivity)
  have hsim : (1 / (Real.pi * r)) * (2 * r * ∫ s in Ioo (0 : ℝ) R, ρ s) =
      (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, ρ s := by
    field_simp [Real.pi_pos.ne', hr.ne']
  linarith

lemma origin_M_ineq {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) :
    let M := sSup (rp.g '' Ioo 0 R)
    (5 : ℝ) ≤ M ^ (8 : ℕ) ∧ (∀ r ∈ Ioo (0 : ℝ) R, rp.g r ≤ M) ∧
    M ^ (4 : ℕ) + (M ^ (4 : ℕ))⁻¹ ≤ (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ) := by
  set M := sSup (rp.g '' Ioo 0 R)
  have hne : (rp.g '' Ioo 0 R).Nonempty := ⟨rp.g (R / 2), R / 2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨U, hU⟩ := rp.g_bdd_top
  have hbdd : BddAbove (rp.g '' Ioo 0 R) := ⟨U, by rintro _ ⟨r, hr, rfl⟩; exact hU r hr⟩
  have hle_M : ∀ r ∈ Ioo (0 : ℝ) R, rp.g r ≤ M := fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩
  have hmax := ground_maxwell_lb hu hR rp
  have hM5 : (5 : ℝ) ≤ M ^ (8 : ℕ) := by
    have hmid := hmax (R / 2) ⟨by linarith, by linarith⟩
    have hle := hle_M (R / 2) ⟨by linarith, by linarith⟩
    exact le_trans hmid (pow_le_pow_left₀ (rp.g_nn _) hle 8)
  have hM_gt1 : 1 < M := by
    by_contra hle; push Not at hle
    have hM_nn : 0 ≤ M := le_trans (rp.g_nn (R / 2)) (hle_M (R / 2) ⟨by linarith, by linarith⟩)
    have h8 : M ^ (8 : ℕ) ≤ 1 := pow_le_one₀ hM_nn hle
    linarith
  have hM_pos : 0 < M := by linarith
  have hM6_pos : 0 < M ^ (6 : ℕ) := pow_pos hM_pos 6
  have hstep : ∀ r₁ ∈ Ioo (0 : ℝ) R,
      (rp.g r₁) ^ (4 : ℕ) + ((rp.g r₁) ^ (4 : ℕ))⁻¹ ≤ (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ) := by
    intro r₁ hr₁
    have hex : ∃ r ∈ Ioo 0 r₁, (rp.g r) ^ (4 : ℕ) + ((rp.g r) ^ (4 : ℕ))⁻¹ = potRad rp.g R r := by
      by_contra hnone
      push Not at hnone
      have hel := rp.el_ae
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hel
      have hsub : Ioo 0 r₁ ⊆ {r : ℝ | ¬ (r ∈ Ioo (0 : ℝ) R → (rp.g r) ^ (4 : ℕ) + ((rp.g r) ^ (4 : ℕ))⁻¹ = potRad rp.g R r)} := by
        intro r hr h
        exact hnone r hr (h ⟨hr.1, lt_trans hr.2 hr₁.2⟩)
      have hvol0 : volume (Ioo 0 r₁) = 0 := measure_mono_null hsub hel
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
      linarith [hr₁.1]
    obtain ⟨r, hr, hel_r⟩ := hex
    have hr_mem : r ∈ Ioo 0 R := ⟨hr.1, lt_trans hr.2 hr₁.2⟩
    have hgr_ge : rp.g r₁ ≤ rp.g r := rp.g_anti hr_mem hr₁ hr.2.le
    have hgr1_gt1 : 1 < rp.g r₁ := by
      by_contra hle; push Not at hle
      have h8 := pow_le_one₀ (rp.g_nn r₁) hle (n := 8)
      linarith [hmax r₁ hr₁]
    have hmono : (rp.g r₁) ^ (4 : ℕ) + ((rp.g r₁) ^ (4 : ℕ))⁻¹ ≤ (rp.g r) ^ (4 : ℕ) + ((rp.g r) ^ (4 : ℕ))⁻¹ := by
      have ha : 1 ≤ (rp.g r₁) ^ (4 : ℕ) := one_le_pow₀ hgr1_gt1.le
      have hab : (rp.g r₁) ^ (4 : ℕ) ≤ (rp.g r) ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith) hgr_ge 4
      have hprod : 1 ≤ (rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ) := by nlinarith
      have hne1 : (rp.g r₁) ^ (4 : ℕ) ≠ 0 := by linarith
      have hne2 : (rp.g r) ^ (4 : ℕ) ≠ 0 := by linarith
      have hdiff : ((rp.g r) ^ (4 : ℕ) + ((rp.g r) ^ (4 : ℕ))⁻¹) - ((rp.g r₁) ^ (4 : ℕ) + ((rp.g r₁) ^ (4 : ℕ))⁻¹) =
          ((rp.g r) ^ (4 : ℕ) - (rp.g r₁) ^ (4 : ℕ)) * ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ) - 1) /
            ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ)) := by
        rw [eq_div_iff (mul_ne_zero hne1 hne2)]
        have hgr_ne : rp.g r ≠ 0 := (rp.g_pos r hr_mem).ne'
        have hgr1_ne : rp.g r₁ ≠ 0 := (rp.g_pos r₁ hr₁).ne'
        have h1 : ((rp.g r) ^ (4 : ℕ))⁻¹ * ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ)) = (rp.g r₁) ^ (4 : ℕ) := by
          field_simp [hgr_ne]
        have h2 : ((rp.g r₁) ^ (4 : ℕ))⁻¹ * ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ)) = (rp.g r) ^ (4 : ℕ) := by
          field_simp [hgr1_ne]
        linear_combination h1 - h2
      have hnn : 0 ≤ ((rp.g r) ^ (4 : ℕ) - (rp.g r₁) ^ (4 : ℕ)) * ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ) - 1) /
          ((rp.g r₁) ^ (4 : ℕ) * (rp.g r) ^ (4 : ℕ)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have hpot_ub := radial_pot_le_origin hR hM6_pos (rp.g_meas.pow_const 6)
      (fun s _ => pow_nonneg (rp.g_nn s) 6)
      (fun s hs => pow_le_pow_left₀ (rp.g_nn s) (hle_M s hs) 6)
      (fun s₁ hs₁ s₂ hs₂ hle => pow_le_pow_left₀ (rp.g_nn s₂) (rp.g_anti hs₁ hs₂ hle) 6)
      hr.1
    dsimp only [potRad] at hel_r
    linarith
  have hM_ineq : M ^ (4 : ℕ) + (M ^ (4 : ℕ))⁻¹ ≤ (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ) := by
    by_contra hlt
    push Not at hlt
    let RHS := (2 / Real.pi) * ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ)
    have hcont : ContinuousAt (fun t : ℝ => t ^ (4 : ℕ) + (t ^ (4 : ℕ))⁻¹) M :=
      (continuousAt_id.pow 4).add ((continuousAt_id.pow 4).inv₀ (pow_pos hM_pos 4).ne')
    have hmem : Ioi RHS ∈ 𝓝 (M ^ (4 : ℕ) + (M ^ (4 : ℕ))⁻¹) := Ioi_mem_nhds hlt
    have hpre := hcont.preimage_mem_nhds hmem
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨δ, hδ, hball⟩ := hpre
    have hlt_M : M - δ / 2 < M := by linarith
    obtain ⟨y, ⟨r₁, hr₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt_M
    have hdist : dist (rp.g r₁) M < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_M r₁ hr₁))]
      linarith
    have hgt : RHS < (rp.g r₁) ^ (4 : ℕ) + ((rp.g r₁) ^ (4 : ℕ))⁻¹ := hball hdist
    linarith [hstep r₁ hr₁]
  exact ⟨hM5, hle_M, hM_ineq⟩

/-! ### Section 4: Zero-Rpow Young Bootstrap and Convexity R Bound -/

noncomputable def x0Lo : ℝ := 1495348 / 1000000

lemma x0Lo_le_g_sq {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R) :
    x0Lo ≤ (rp.g r) ^ (2 : ℕ) := by
  have h5 := ground_maxwell_lb hu hR rp r hr
  have hx4 : x0Lo ^ (4 : ℕ) ≤ 5 := by dsimp only [x0Lo]; norm_num
  have h4 : x0Lo ^ (4 : ℕ) ≤ ((rp.g r) ^ (2 : ℕ)) ^ (4 : ℕ) := by
    have : ((rp.g r) ^ (2 : ℕ)) ^ (4 : ℕ) = (rp.g r) ^ (8 : ℕ) := by ring
    linarith
  by_contra hlt
  push Not at hlt
  have hlt4 : ((rp.g r) ^ (2 : ℕ)) ^ (4 : ℕ) < x0Lo ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt (sq_nonneg _) (by decide)
  linarith

lemma R_le_945 {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) : R ≤ 945 / 1000 := by
  obtain ⟨_, _, _, _, _, _, _, hE_eq, _⟩ := ground_identities hu
  have hE528 : AFun u ≤ 528 / 100 := by rw [← hE_eq]; exact ground_energy_le_528 hu
  have hint_g2 : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (2 : ℕ)) (Ioo 0 R) := by
    obtain ⟨U, hU⟩ := rp.g_bdd_top
    have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
    exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 2)).aestronglyMeasurable
      (R ^ 2 * U ^ 2) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))]
        exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn r) (hU r hr) 2) (sq_nonneg _) (sq_nonneg R))))
  have hc_r2 : IntegrableOn (fun r : ℝ => r ^ 2 * x0Lo) (Ioo 0 R) :=
    (show Continuous (fun r : ℝ => r ^ 2 * x0Lo) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlb : ∫ r in Ioo (0 : ℝ) R, r ^ 2 * x0Lo ≤ ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (rp.g r) ^ (2 : ℕ) :=
    setIntegral_mono_on hc_r2 hint_g2 measurableSet_Ioo
      (fun r hr => mul_le_mul_of_nonneg_left (x0Lo_le_g_sq hu hR rp hr) (sq_nonneg r))
  have hval : ∫ r in Ioo (0 : ℝ) R, r ^ 2 * x0Lo = x0Lo * R ^ 3 / 3 := by
    rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_pow]
    ring
  have hA_lb : 4 * Real.pi * (x0Lo * R ^ 3 / 3) ≤ 528 / 100 := by
    rw [rp.A_eq] at hE528
    have hmul := mul_le_mul_of_nonneg_left (by linarith : x0Lo * R ^ 3 / 3 ≤ ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (rp.g r) ^ (2 : ℕ))
      (by positivity : 0 ≤ 4 * Real.pi)
    linarith
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hR3 : R ^ 3 ≤ (945 / 1000 : ℝ) ^ 3 := by
    have h1 : 4 * (3.141592 : ℝ) * (x0Lo * R ^ 3 / 3) ≤ 528 / 100 := by
      have hpos : 0 ≤ x0Lo * R ^ 3 / 3 := by dsimp only [x0Lo]; positivity
      nlinarith
    dsimp only [x0Lo] at h1
    linarith
  by_contra hlt
  push Not at hlt
  have h3 : (945 / 1000 : ℝ) ^ 3 < R ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by decide)
  linarith

lemma young_g6_bound {u : X3 → ℝ} (hu : groundFun u) {R Rcap : ℝ} (hR : 0 < R) (hRcap : R ≤ Rcap)
    (rp : RadProfile u R) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let M := sSup (rp.g '' Ioo 0 R)
    (R ≤ r₀ → ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ) ≤ r₀ * M ^ (6 : ℕ)) ∧
    (r₀ < R → ∫ s in Ioo (0 : ℝ) R, (rp.g s) ^ (6 : ℕ) ≤
      (3 / (5 * r₀ ^ 2 * M ^ (4 : ℕ))) * (BFun u / (4 * Real.pi)) +
      r₀ * M ^ (6 : ℕ) - (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / Rcap ^ 2) := by
  set M := sSup (rp.g '' Ioo 0 R)
  obtain ⟨hM5, hle_M, _⟩ := origin_M_ineq hu hR rp
  have hM_pos : 0 < M := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ M := le_trans (rp.g_nn (R / 2)) (hle_M (R / 2) ⟨by linarith, by linarith⟩)
    have h0 : sSup (rp.g '' Ioo 0 R) = 0 := le_antisymm hle hnn
    rw [h0] at hM5; norm_num at hM5
  have hint_g6 : IntegrableOn (fun s : ℝ => (rp.g s) ^ (6 : ℕ)) (Ioo 0 R) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (rp.g_meas.pow_const 6).aestronglyMeasurable (M ^ 6)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (rp.g_nn s) 6)]
        exact pow_le_pow_left₀ (rp.g_nn s) (hle_M s hs) 6)))
  have hint_g10 : IntegrableOn (fun s : ℝ => s ^ 2 * (rp.g s) ^ (10 : ℕ)) (Ioo 0 R) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 10)).aestronglyMeasurable
      (R ^ 2 * M ^ 10) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg (rp.g_nn s) 10))]
        exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn s) (hle_M s hs) 10) (pow_nonneg (rp.g_nn s) 10) (sq_nonneg R))))
  constructor
  · intro hle
    have h1 := setIntegral_mono_on hint_g6
      (integrableOn_const (C := M ^ (6 : ℕ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo (fun s hs => pow_le_pow_left₀ (rp.g_nn s) (hle_M s hs) 6)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hR.le] at h1
    nlinarith [pow_nonneg hM_pos.le 6]
  · intro hlt
    set a : ℝ := 3 / (5 * r₀ ^ 2 * M ^ (4 : ℕ))
    have hsplit : Ioo (0 : ℝ) R = Ioo 0 r₀ ∪ Ico r₀ R := (Ioo_union_Ico_eq_Ioo hr₀ hlt.le).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) r₀) (Ico r₀ R) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.1 h1.2)
    have hsub1 : Ioo (0 : ℝ) r₀ ⊆ Ioo 0 R := Ioo_subset_Ioo_right hlt.le
    have hsub2 : Ico r₀ R ⊆ Ioo 0 R := fun s hs => ⟨lt_of_lt_of_le hr₀ hs.1, hs.2⟩
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico (hint_g6.mono_set hsub1) (hint_g6.mono_set hsub2)]
    have hpiece1 : ∫ s in Ioo (0 : ℝ) r₀, (rp.g s) ^ (6 : ℕ) ≤
        a * (∫ s in Ioo (0 : ℝ) r₀, s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (4 / 5 : ℝ) * r₀ * M ^ (6 : ℕ) := by
      have hc1 : Continuous (fun s : ℝ => M ^ (6 : ℕ) - a * s ^ 2 * M ^ (10 : ℕ)) := by fun_prop
      have hint_rhs1 : IntegrableOn (fun s : ℝ => a * (s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (M ^ (6 : ℕ) - a * s ^ 2 * M ^ (10 : ℕ))) (Ioo 0 r₀) :=
        ((hint_g10.mono_set hsub1).const_mul a).add (hc1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      have hpt1 : ∀ s ∈ Ioo (0 : ℝ) r₀, (rp.g s) ^ (6 : ℕ) ≤
          a * (s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (M ^ (6 : ℕ) - a * s ^ 2 * M ^ (10 : ℕ)) := by
        intro s hs
        set t := rp.g s
        have ht_nn : 0 ≤ t := rp.g_nn s
        have ht_le : t ≤ M := hle_M s (hsub1 hs)
        have hM10 : t ^ (10 : ℕ) ≤ M ^ (10 : ℕ) := pow_le_pow_left₀ ht_nn ht_le 10
        have hs2 : s ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
        have has2 : a * s ^ 2 ≤ 3 / (5 * M ^ (4 : ℕ)) := by
          dsimp only [a]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hM_pos 4]
        have hdiff1 : a * s ^ 2 * (M ^ (10 : ℕ) - t ^ (10 : ℕ)) ≤ (3 / (5 * M ^ (4 : ℕ))) * (M ^ (10 : ℕ) - t ^ (10 : ℕ)) :=
          mul_le_mul_of_nonneg_right has2 (by linarith)
        have halg : (3 / (5 * M ^ (4 : ℕ))) * (M ^ (10 : ℕ) - t ^ (10 : ℕ)) ≤ M ^ (6 : ℕ) - t ^ (6 : ℕ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hfac : (M ^ (6 : ℕ) - t ^ (6 : ℕ)) * (5 * M ^ (4 : ℕ)) - 3 * (M ^ (10 : ℕ) - t ^ (10 : ℕ)) =
              (M ^ 2 - t ^ 2) ^ 2 * (2 * M ^ 6 + 4 * M ^ 4 * t ^ 2 + 6 * M ^ 2 * t ^ 4 + 3 * t ^ 6) := by
            ring
          have hnn : 0 ≤ (M ^ 2 - t ^ 2) ^ 2 * (2 * M ^ 6 + 4 * M ^ 4 * t ^ 2 + 6 * M ^ 2 * t ^ 4 + 3 * t ^ 6) := by
            positivity
          linarith
        linarith
      have hm1 := setIntegral_mono_on (hint_g6.mono_set hsub1) hint_rhs1 measurableSet_Ioo hpt1
      rw [integral_add ((hint_g10.mono_set hsub1).const_mul a) (hc1.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
        integral_const_mul] at hm1
      have hrem1 : ∫ s in Ioo (0 : ℝ) r₀, (M ^ (6 : ℕ) - a * s ^ 2 * M ^ (10 : ℕ)) = (4 / 5 : ℝ) * r₀ * M ^ (6 : ℕ) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀.le,
          intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            ((by fun_prop : Continuous (fun s : ℝ => a * s ^ 2 * M ^ (10 : ℕ))).intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have h2 : ∫ s in (0 : ℝ)..r₀, a * s ^ 2 * M ^ (10 : ℕ) = a * M ^ (10 : ℕ) * (r₀ ^ 3 / 3) := by
          have hrew : (fun s : ℝ => a * s ^ 2 * M ^ (10 : ℕ)) = fun s => (a * M ^ (10 : ℕ)) * s ^ 2 := by ext s; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow]; ring
        rw [h2]
        dsimp only [a]
        field_simp [hr₀.ne', (pow_pos hM_pos 4).ne']
        ring
      linarith
    have hpiece2 : ∫ s in Ico r₀ R, (rp.g s) ^ (6 : ℕ) ≤
        a * (∫ s in Ico r₀ R, s ^ 2 * (rp.g s) ^ (10 : ℕ)) +
        (1 / 5 : ℝ) * r₀ * M ^ (6 : ℕ) - (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / R ^ 2 := by
      have hc2 : ContinuousOn (fun s : ℝ => (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹) (Icc r₀ R) :=
        continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ (fun s hs => (pow_pos (lt_of_lt_of_le hr₀ hs.1) 3).ne'))
      have hint_inv : IntegrableOn (fun s : ℝ => (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹) (Ico r₀ R) :=
        hc2.integrableOn_Icc.mono_set Ico_subset_Icc_self
      have hint_rhs2 : IntegrableOn (fun s : ℝ =>
          a * (s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹) (Ico r₀ R) :=
        ((hint_g10.mono_set hsub2).const_mul a).add hint_inv
      have hpt2 : ∀ s ∈ Ico r₀ R, (rp.g s) ^ (6 : ℕ) ≤
          a * (s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹ := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hr₀ hs.1
        set X : ℝ := s * (rp.g s) ^ (2 : ℕ)
        set Y : ℝ := r₀ * M ^ (2 : ℕ)
        have hX_nn : 0 ≤ X := mul_nonneg hs_pos.le (sq_nonneg _)
        have hY_nn : 0 ≤ Y := mul_nonneg hr₀.le (sq_nonneg _)
        have h5 : 0 ≤ 3 * X ^ 5 + 2 * Y ^ 5 - 5 * X ^ 3 * Y ^ 2 := by
          have hfac : 3 * X ^ 5 + 2 * Y ^ 5 - 5 * X ^ 3 * Y ^ 2 =
              (X - Y) ^ 2 * (3 * X ^ 3 + 6 * X ^ 2 * Y + 4 * X * Y ^ 2 + 2 * Y ^ 3) := by ring
          rw [hfac]; positivity
        have hden : 0 < 5 * r₀ ^ 2 * M ^ (4 : ℕ) * s ^ 3 := by positivity
        have hrew : a * (s ^ 2 * (rp.g s) ^ (10 : ℕ)) + (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹ - (rp.g s) ^ (6 : ℕ) =
            (3 * X ^ 5 + 2 * Y ^ 5 - 5 * X ^ 3 * Y ^ 2) / (5 * r₀ ^ 2 * M ^ (4 : ℕ) * s ^ 3) := by
          dsimp only [a, X, Y]
          field_simp [hr₀.ne', hM_pos.ne', hs_pos.ne']
        have hnn : 0 ≤ (3 * X ^ 5 + 2 * Y ^ 5 - 5 * X ^ 3 * Y ^ 2) / (5 * r₀ ^ 2 * M ^ (4 : ℕ) * s ^ 3) :=
          div_nonneg h5 hden.le
        linarith
      have hm2 := setIntegral_mono_on (hint_g6.mono_set hsub2) hint_rhs2 measurableSet_Ico hpt2
      rw [integral_add ((hint_g10.mono_set hsub2).const_mul a) hint_inv, integral_const_mul] at hm2
      have hrem2 : ∫ s in Ico r₀ R, (2 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) * (s ^ 3)⁻¹ =
          (1 / 5 : ℝ) * r₀ * M ^ (6 : ℕ) - (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / R ^ 2 := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le,
          intervalIntegral.integral_const_mul]
        have hFTC : ∫ s in r₀..R, (s ^ 3)⁻¹ = (1 / 2 : ℝ) * (r₀ ^ 2)⁻¹ - (1 / 2 : ℝ) * (R ^ 2)⁻¹ := by
          let F : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * (s ^ 2)⁻¹
          have hderiv : ∀ s ∈ Set.uIcc r₀ R, HasDerivAt F ((s ^ 3)⁻¹) s := by
            intro s hs
            rw [Set.uIcc_of_le hlt.le] at hs
            have hs_pos : 0 < s := lt_of_lt_of_le hr₀ hs.1
            have h1 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s := by
              have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
                simpa using hasDerivAt_pow 2 s
              exact hsq.inv (pow_pos hs_pos 2).ne'
            have h2 := h1.const_mul (-(1 / 2 : ℝ))
            refine h2.congr_deriv ?_
            field_simp [hs_pos.ne']
          have hc_inv : ContinuousOn (fun s : ℝ => (s ^ 3)⁻¹) (Set.uIcc r₀ R) := by
            rw [Set.uIcc_of_le hlt.le]
            exact (continuousOn_id.pow 3).inv₀ (fun s hs => (pow_pos (lt_of_lt_of_le hr₀ hs.1) 3).ne')
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_inv.intervalIntegrable)]
          dsimp only [F]; ring
        rw [hFTC]
        field_simp [hr₀.ne', hR.ne']
      linarith
    have hsum10 : (∫ s in Ioo (0 : ℝ) r₀, s ^ 2 * (rp.g s) ^ (10 : ℕ)) +
        (∫ s in Ico r₀ R, s ^ 2 * (rp.g s) ^ (10 : ℕ)) = BFun u / (4 * Real.pi) := by
      rw [← setIntegral_union hdisj measurableSet_Ico (hint_g10.mono_set hsub1) (hint_g10.mono_set hsub2),
        ← hsplit, rp.B_eq]
      field_simp [Real.pi_pos.ne']
    have hRcap_le : (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / Rcap ^ 2 ≤ (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / R ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hR 2) (pow_le_pow_left₀ hR.le hRcap 2)
    have ha_sum : a * (∫ s in Ioo (0 : ℝ) r₀, s ^ 2 * (rp.g s) ^ (10 : ℕ)) +
        a * (∫ s in Ico r₀ R, s ^ 2 * (rp.g s) ^ (10 : ℕ)) = a * (BFun u / (4 * Real.pi)) := by
      rw [← mul_add, hsum10]
    dsimp only [a] at hpiece1 hpiece2 ha_sum
    linarith

lemma M_bound_step {u : X3 → ℝ} (hu : groundFun u) {R Rcap M_cap c1_lb : ℝ}
    (hR : 0 < R) (hRcap : R ≤ Rcap) (hRcap_pos : 0 < Rcap) (rp : RadProfile u R)
    (hM_cap_gt : (14 / 10 : ℝ) ≤ M_cap)
    (hc1 : c1_lb ≤ (2 / (3.141593 : ℝ)) * (9261 / 5000 : ℝ) / Rcap ^ 2)
    (hc1_nn : 0 ≤ c1_lb)
    (hpoly : ∀ M : ℝ, M_cap ≤ M →
      0 < M ^ 8 - (1337 / 1000 : ℝ) * M ^ 7 - (6369 / 5000 : ℝ) * M ^ 6 + c1_lb * M + 1) :
    sSup (rp.g '' Ioo 0 R) ≤ M_cap := by
  set M := sSup (rp.g '' Ioo 0 R)
  obtain ⟨_, _, hM_ineq⟩ := origin_M_ineq hu hR rp
  obtain ⟨_, _, _, _, hB_eq, _, _, hE_eq, _⟩ := ground_identities hu
  have hB_ub : BFun u ≤ 35 * (528 / 100 : ℝ) := by
    have hE := ground_energy_le_528 hu
    linarith
  by_contra hgt
  push Not at hgt
  have hM_pos : 0 < M := by linarith
  set r₀ : ℝ := 21 / (10 * M ^ (3 : ℕ))
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨hcase1, hcase2⟩ := young_g6_bound hu hR hRcap rp hr₀
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  rcases le_or_gt R r₀ with hle | hlt
  · have h1 := hcase1 hle
    have h2 : M ^ (4 : ℕ) ≤ (2 / Real.pi) * (r₀ * M ^ (6 : ℕ)) := by
      have hinv : 0 ≤ (M ^ (4 : ℕ))⁻¹ := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.pi)
      linarith
    have h3 : (2 / Real.pi) * (r₀ * M ^ (6 : ℕ)) ≤ (1337 / 1000 : ℝ) * M ^ (3 : ℕ) := by
      have hrew : (2 / Real.pi) * (r₀ * M ^ (6 : ℕ)) = (21 / (5 * Real.pi)) * M ^ (3 : ℕ) := by
        dsimp only [r₀]; field_simp [hM_pos.ne', Real.pi_pos.ne']; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM_pos.le 3)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hM_le : M ≤ 1337 / 1000 := by
      have h4 : M ^ (4 : ℕ) ≤ (1337 / 1000 : ℝ) * M ^ (3 : ℕ) := le_trans h2 h3
      have hM3 : 0 < M ^ (3 : ℕ) := pow_pos hM_pos 3
      nlinarith [show M ^ (4 : ℕ) = M * M ^ (3 : ℕ) by ring]
    linarith
  · have h1 := hcase2 hlt
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.pi)
    have hRHS_le : (2 / Real.pi) * ((3 / (5 * r₀ ^ 2 * M ^ (4 : ℕ))) * (BFun u / (4 * Real.pi)) +
        r₀ * M ^ (6 : ℕ) - (1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / Rcap ^ 2) ≤
        (6369 / 5000 : ℝ) * M ^ (2 : ℕ) + (1337 / 1000 : ℝ) * M ^ (3 : ℕ) - c1_lb * (M ^ (3 : ℕ))⁻¹ := by
      have ht1 : (2 / Real.pi) * ((3 / (5 * r₀ ^ 2 * M ^ (4 : ℕ))) * (BFun u / (4 * Real.pi))) ≤
          (6369 / 5000 : ℝ) * M ^ (2 : ℕ) := by
        have hrew : (2 / Real.pi) * ((3 / (5 * r₀ ^ 2 * M ^ (4 : ℕ))) * (BFun u / (4 * Real.pi))) =
            ((2 / Real.pi) * (20 / 147 : ℝ) * (BFun u / (4 * Real.pi))) * M ^ (2 : ℕ) := by
          dsimp only [r₀]; field_simp [hM_pos.ne', Real.pi_pos.ne']; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
        have hpi2 : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_gt.le 2
        have hfrac : (2 / Real.pi) * (20 / 147 : ℝ) * (BFun u / (4 * Real.pi)) =
            (10 / 147 : ℝ) * BFun u / Real.pi ^ 2 := by field_simp [Real.pi_pos.ne']; ring
        rw [hfrac, div_le_iff₀ (pow_pos Real.pi_pos 2)]
        nlinarith
      have ht2 : (2 / Real.pi) * (r₀ * M ^ (6 : ℕ)) ≤ (1337 / 1000 : ℝ) * M ^ (3 : ℕ) := by
        have hrew : (2 / Real.pi) * (r₀ * M ^ (6 : ℕ)) = (21 / (5 * Real.pi)) * M ^ (3 : ℕ) := by
          dsimp only [r₀]; field_simp [hM_pos.ne', Real.pi_pos.ne']; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM_pos.le 3)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have ht3 : c1_lb * (M ^ (3 : ℕ))⁻¹ ≤ (2 / Real.pi) * ((1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / Rcap ^ 2) := by
        have hrew : (2 / Real.pi) * ((1 / 5 : ℝ) * r₀ ^ 3 * M ^ (6 : ℕ) / Rcap ^ 2) =
            ((2 / Real.pi) * (9261 / 5000 : ℝ) / Rcap ^ 2) * (M ^ (3 : ℕ))⁻¹ := by
          dsimp only [r₀]; field_simp [hM_pos.ne', Real.pi_pos.ne', hRcap_pos.ne']; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hinv_pi : 2 / (3.141593 : ℝ) ≤ 2 / Real.pi :=
          div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_lt.le
        have hstep : (2 / (3.141593 : ℝ)) * (9261 / 5000 : ℝ) / Rcap ^ 2 ≤
            (2 / Real.pi) * (9261 / 5000 : ℝ) / Rcap ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_pi (by norm_num)) (sq_nonneg Rcap)
        linarith
      linarith
    have hcomb : M ^ (4 : ℕ) + (M ^ (4 : ℕ))⁻¹ ≤
        (6369 / 5000 : ℝ) * M ^ (2 : ℕ) + (1337 / 1000 : ℝ) * M ^ (3 : ℕ) - c1_lb * (M ^ (3 : ℕ))⁻¹ := by
      linarith
    have hmul4 := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hM_pos.le 4)
    have hL4 : (M ^ (4 : ℕ) + (M ^ (4 : ℕ))⁻¹) * M ^ (4 : ℕ) = M ^ 8 + 1 := by
      field_simp [hM_pos.ne']
    have hR4 : ((6369 / 5000 : ℝ) * M ^ (2 : ℕ) + (1337 / 1000 : ℝ) * M ^ (3 : ℕ) - c1_lb * (M ^ (3 : ℕ))⁻¹) * M ^ (4 : ℕ) =
        (6369 / 5000 : ℝ) * M ^ 6 + (1337 / 1000 : ℝ) * M ^ 7 - c1_lb * M := by
      field_simp [hM_pos.ne']
    have hpos_p := hpoly M hgt.le
    linarith

lemma R_conv_step {u : X3 → ℝ} (hu : groundFun u) {R M_cap R_target : ℝ}
    (hR : 0 < R) (rp : RadProfile u R)
    (hM_ub : sSup (rp.g '' Ioo 0 R) ≤ M_cap)
    (hb_gt : x0Lo < M_cap ^ 2)
    (hR_target_nn : 0 ≤ R_target)
    (hnum : let a := x0Lo; let b := M_cap ^ 2; let S := (b ^ 5 - a ^ 5) / (b - a);
      3 * ((S - 35) * (528 / 100 : ℝ) / (S * a - a ^ 5)) / (4 * (3.141592 : ℝ)) ≤ R_target ^ 3) :
    R ≤ R_target := by
  set a := x0Lo
  set b := M_cap ^ 2
  set S := (b ^ 5 - a ^ 5) / (b - a)
  have ha_pos : 0 < a := by dsimp only [a, x0Lo]; norm_num
  have hb_pos : 0 < b := lt_trans ha_pos hb_gt
  have hba : 0 < b - a := sub_pos.mpr hb_gt
  have hS_eq : S = b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4 := by
    dsimp only [S]; field_simp [hba.ne']; ring
  have hSa_gt : 0 < S * a - a ^ 5 := by
    rw [hS_eq]
    have : (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) * a - a ^ 5 =
        a * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3) := by ring
    rw [this]; positivity
  have hpt : ∀ r ∈ Ioo (0 : ℝ) R, (rp.g r) ^ (10 : ℕ) ≤ a ^ 5 + S * ((rp.g r) ^ (2 : ℕ) - a) := by
    intro r hr
    set t := (rp.g r) ^ (2 : ℕ)
    have ht_ge : a ≤ t := x0Lo_le_g_sq hu hR rp hr
    obtain ⟨_, hle_M, _⟩ := origin_M_ineq hu hR rp
    have ht_le : t ≤ b := pow_le_pow_left₀ (rp.g_nn r) (le_trans (hle_M r hr) hM_ub) 2
    have h10 : (rp.g r) ^ (10 : ℕ) = t ^ 5 := by dsimp only [t]; ring
    rw [h10, hS_eq]
    have hfac : a ^ 5 + (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) * (t - a) - t ^ 5 =
        (t - a) * (b - t) * ((b ^ 3 + b ^ 2 * t + b * t ^ 2 + t ^ 3) +
          a * (b ^ 2 + b * t + t ^ 2) + a ^ 2 * (b + t) + a ^ 3) := by ring
    have hnn : 0 ≤ (t - a) * (b - t) * ((b ^ 3 + b ^ 2 * t + b * t ^ 2 + t ^ 3) +
        a * (b ^ 2 + b * t + t ^ 2) + a ^ 2 * (b + t) + a ^ 3) := by
      have ht_nn : 0 ≤ t := sq_nonneg _
      have h1 : 0 ≤ t - a := by linarith
      have h2 : 0 ≤ b - t := by linarith
      positivity
    linarith
  obtain ⟨_, _, _, _, hB_eq, _, _, hE_eq, hA_pos⟩ := ground_identities hu
  have hE528 : AFun u ≤ 528 / 100 := by rw [← hE_eq]; exact ground_energy_le_528 hu
  have hB_le_S : 35 * AFun u ≤ (a ^ 5 - S * a) * (4 * Real.pi * R ^ 3 / 3) + S * AFun u := by
    have hint2 : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (2 : ℕ)) (Ioo 0 R) := by
      obtain ⟨U, hU⟩ := rp.g_bdd_top
      have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
      exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 2)).aestronglyMeasurable
        (R ^ 2 * U ^ 2) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))]
          exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le 2)
            (pow_le_pow_left₀ (rp.g_nn r) (hU r hr) 2) (sq_nonneg _) (sq_nonneg R))))
    have hint10 : IntegrableOn (fun r : ℝ => r ^ 2 * (rp.g r) ^ (10 : ℕ)) (Ioo 0 R) := by
      obtain ⟨U, hU⟩ := rp.g_bdd_top
      have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
      exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 10)).aestronglyMeasurable
        (R ^ 2 * U ^ 10) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg (rp.g_nn r) 10))]
          exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le 2)
            (pow_le_pow_left₀ (rp.g_nn r) (hU r hr) 10) (pow_nonneg (rp.g_nn r) 10) (sq_nonneg R))))
    have hint_r2 : IntegrableOn (fun r : ℝ => (a ^ 5 - S * a) * r ^ 2) (Ioo 0 R) :=
      (show Continuous (fun r : ℝ => (a ^ 5 - S * a) * r ^ 2) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun r : ℝ => (a ^ 5 - S * a) * r ^ 2 + S * (r ^ 2 * (rp.g r) ^ (2 : ℕ))) (Ioo 0 R) :=
      hint_r2.add (hint2.const_mul S)
    have hm := setIntegral_mono_on hint10 hint_rhs measurableSet_Ioo (fun r hr => by
      have hp := hpt r hr
      have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg r)
      nlinarith)
    have hr2_val : ∫ r in Ioo (0 : ℝ) R, r ^ 2 = R ^ 3 / 3 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, integral_pow]; ring
    rw [integral_add hint_r2 (hint2.const_mul S), integral_const_mul, integral_const_mul, hr2_val] at hm
    have hmul4 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * Real.pi)
    rw [← rp.B_eq, hB_eq] at hmul4
    have hdist : 4 * Real.pi * ((a ^ 5 - S * a) * (R ^ 3 / 3) + S * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (rp.g r) ^ (2 : ℕ)) =
        (a ^ 5 - S * a) * (4 * Real.pi * R ^ 3 / 3) + S * (4 * Real.pi * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (rp.g r) ^ (2 : ℕ)) := by
      ring
    rw [hdist, ← rp.A_eq] at hmul4
    exact hmul4
  have hS_ge35 : 35 ≤ S := by
    have hV_pos : 0 < 4 * Real.pi * R ^ 3 / 3 := by positivity
    nlinarith
  have hV_ub : 4 * Real.pi * R ^ 3 / 3 ≤ (S - 35) * (528 / 100 : ℝ) / (S * a - a ^ 5) := by
    rw [le_div_iff₀ hSa_gt]
    nlinarith
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hR3_ub : R ^ 3 ≤ R_target ^ 3 := by
    have h1 : 4 * (3.141592 : ℝ) * R ^ 3 / 3 ≤ (S - 35) * (528 / 100 : ℝ) / (S * a - a ^ 5) := by
      have hpos : 0 < R ^ 3 := pow_pos hR 3
      nlinarith
    have h2 : R ^ 3 ≤ 3 * ((S - 35) * (528 / 100 : ℝ) / (S * a - a ^ 5)) / (4 * (3.141592 : ℝ)) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    exact le_trans h2 hnum
  by_contra hlt
  push Not at hlt
  have h3 : R_target ^ 3 < R ^ 3 := pow_lt_pow_left₀ hlt hR_target_nn (by decide)
  linarith

theorem ground_M_and_R_bounds {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) :
    sSup (rp.g '' Ioo 0 R) ≤ 1955 / 1000 ∧ R ≤ 917 / 1000 := by
  have hR0 : R ≤ 945 / 1000 := R_le_945 hu hR rp
  have hM1 : sSup (rp.g '' Ioo 0 R) ≤ 1957 / 1000 := by
    refine M_bound_step (c1_lb := 13203 / 10000) hu hR hR0 (by norm_num) rp (by norm_num) (by norm_num) (by norm_num) (fun M hM => ?_)
    set t : ℝ := M - 1957 / 1000
    have ht : 0 ≤ t := sub_nonneg.mpr hM
    have hM_eq : M = 1957 / 1000 + t := by dsimp only [t]; ring
    rw [hM_eq]
    have hexp : (1957 / 1000 + t) ^ 8 - (1337 / 1000 : ℝ) * (1957 / 1000 + t) ^ 7 -
        (6369 / 5000 : ℝ) * (1957 / 1000 + t) ^ 6 + (13203 / 10000 : ℝ) * (1957 / 1000 + t) + 1 =
        (((1957 / 1000 : ℝ) ^ 8 - (1337 / 1000) * (1957 / 1000) ^ 7 - (6369 / 5000) * (1957 / 1000) ^ 6 +
          (13203 / 10000) * (1957 / 1000) + 1)) +
        ((8 * (1957 / 1000 : ℝ) ^ 7 - 7 * (1337 / 1000) * (1957 / 1000) ^ 6 - 6 * (6369 / 5000) * (1957 / 1000) ^ 5 +
          (13203 / 10000))) * t +
        ((28 * (1957 / 1000 : ℝ) ^ 6 - 21 * (1337 / 1000) * (1957 / 1000) ^ 5 - 15 * (6369 / 5000) * (1957 / 1000) ^ 4)) * t ^ 2 +
        ((56 * (1957 / 1000 : ℝ) ^ 5 - 35 * (1337 / 1000) * (1957 / 1000) ^ 4 - 20 * (6369 / 5000) * (1957 / 1000) ^ 3)) * t ^ 3 +
        ((70 * (1957 / 1000 : ℝ) ^ 4 - 35 * (1337 / 1000) * (1957 / 1000) ^ 3 - 15 * (6369 / 5000) * (1957 / 1000) ^ 2)) * t ^ 4 +
        ((56 * (1957 / 1000 : ℝ) ^ 3 - 21 * (1337 / 1000) * (1957 / 1000) ^ 2 - 6 * (6369 / 5000) * (1957 / 1000))) * t ^ 5 +
        ((28 * (1957 / 1000 : ℝ) ^ 2 - 7 * (1337 / 1000) * (1957 / 1000) - (6369 / 5000))) * t ^ 6 +
        ((8 * (1957 / 1000 : ℝ) - (1337 / 1000))) * t ^ 7 + t ^ 8 := by ring
    rw [hexp]
    have hc0 : (0 : ℝ) < (1957 / 1000 : ℝ) ^ 8 - (1337 / 1000) * (1957 / 1000) ^ 7 -
        (6369 / 5000) * (1957 / 1000) ^ 6 + (13203 / 10000) * (1957 / 1000) + 1 := by norm_num
    have hc1 : (0 : ℝ) ≤ 8 * (1957 / 1000 : ℝ) ^ 7 - 7 * (1337 / 1000) * (1957 / 1000) ^ 6 -
        6 * (6369 / 5000) * (1957 / 1000) ^ 5 + (13203 / 10000) := by norm_num
    have hc2 : (0 : ℝ) ≤ 28 * (1957 / 1000 : ℝ) ^ 6 - 21 * (1337 / 1000) * (1957 / 1000) ^ 5 -
        15 * (6369 / 5000) * (1957 / 1000) ^ 4 := by norm_num
    have hc3 : (0 : ℝ) ≤ 56 * (1957 / 1000 : ℝ) ^ 5 - 35 * (1337 / 1000) * (1957 / 1000) ^ 4 -
        20 * (6369 / 5000) * (1957 / 1000) ^ 3 := by norm_num
    have hc4 : (0 : ℝ) ≤ 70 * (1957 / 1000 : ℝ) ^ 4 - 35 * (1337 / 1000) * (1957 / 1000) ^ 3 -
        15 * (6369 / 5000) * (1957 / 1000) ^ 2 := by norm_num
    have hc5 : (0 : ℝ) ≤ 56 * (1957 / 1000 : ℝ) ^ 3 - 21 * (1337 / 1000) * (1957 / 1000) ^ 2 -
        6 * (6369 / 5000) * (1957 / 1000) := by norm_num
    have hc6 : (0 : ℝ) ≤ 28 * (1957 / 1000 : ℝ) ^ 2 - 7 * (1337 / 1000) * (1957 / 1000) -
        (6369 / 5000) := by norm_num
    have hc7 : (0 : ℝ) ≤ 8 * (1957 / 1000 : ℝ) - (1337 / 1000) := by norm_num
    positivity
  have hR1 : R ≤ 918 / 1000 := by
    refine R_conv_step hu hR rp hM1 (by dsimp only [x0Lo]; norm_num) (by norm_num) ?_
    dsimp only [x0Lo]; norm_num
  have hM2 : sSup (rp.g '' Ioo 0 R) ≤ 1955 / 1000 := by
    refine M_bound_step (c1_lb := 1749 / 1250) hu hR hR1 (by norm_num) rp (by norm_num) (by norm_num) (by norm_num) (fun M hM => ?_)
    set t : ℝ := M - 1955 / 1000
    have ht : 0 ≤ t := sub_nonneg.mpr hM
    have hM_eq : M = 1955 / 1000 + t := by dsimp only [t]; ring
    rw [hM_eq]
    have hexp : (1955 / 1000 + t) ^ 8 - (1337 / 1000 : ℝ) * (1955 / 1000 + t) ^ 7 -
        (6369 / 5000 : ℝ) * (1955 / 1000 + t) ^ 6 + (1749 / 1250 : ℝ) * (1955 / 1000 + t) + 1 =
        (((1955 / 1000 : ℝ) ^ 8 - (1337 / 1000) * (1955 / 1000) ^ 7 - (6369 / 5000) * (1955 / 1000) ^ 6 +
          (1749 / 1250) * (1955 / 1000) + 1)) +
        ((8 * (1955 / 1000 : ℝ) ^ 7 - 7 * (1337 / 1000) * (1955 / 1000) ^ 6 - 6 * (6369 / 5000) * (1955 / 1000) ^ 5 +
          (1749 / 1250))) * t +
        ((28 * (1955 / 1000 : ℝ) ^ 6 - 21 * (1337 / 1000) * (1955 / 1000) ^ 5 - 15 * (6369 / 5000) * (1955 / 1000) ^ 4)) * t ^ 2 +
        ((56 * (1955 / 1000 : ℝ) ^ 5 - 35 * (1337 / 1000) * (1955 / 1000) ^ 4 - 20 * (6369 / 5000) * (1955 / 1000) ^ 3)) * t ^ 3 +
        ((70 * (1955 / 1000 : ℝ) ^ 4 - 35 * (1337 / 1000) * (1955 / 1000) ^ 3 - 15 * (6369 / 5000) * (1955 / 1000) ^ 2)) * t ^ 4 +
        ((56 * (1955 / 1000 : ℝ) ^ 3 - 21 * (1337 / 1000) * (1955 / 1000) ^ 2 - 6 * (6369 / 5000) * (1955 / 1000))) * t ^ 5 +
        ((28 * (1955 / 1000 : ℝ) ^ 2 - 7 * (1337 / 1000) * (1955 / 1000) - (6369 / 5000))) * t ^ 6 +
        ((8 * (1955 / 1000 : ℝ) - (1337 / 1000))) * t ^ 7 + t ^ 8 := by ring
    rw [hexp]
    have hc0 : (0 : ℝ) < (1955 / 1000 : ℝ) ^ 8 - (1337 / 1000) * (1955 / 1000) ^ 7 -
        (6369 / 5000) * (1955 / 1000) ^ 6 + (1749 / 1250) * (1955 / 1000) + 1 := by norm_num
    have hc1 : (0 : ℝ) ≤ 8 * (1955 / 1000 : ℝ) ^ 7 - 7 * (1337 / 1000) * (1955 / 1000) ^ 6 -
        6 * (6369 / 5000) * (1955 / 1000) ^ 5 + (1749 / 1250) := by norm_num
    have hc2 : (0 : ℝ) ≤ 28 * (1955 / 1000 : ℝ) ^ 6 - 21 * (1337 / 1000) * (1955 / 1000) ^ 5 -
        15 * (6369 / 5000) * (1955 / 1000) ^ 4 := by norm_num
    have hc3 : (0 : ℝ) ≤ 56 * (1955 / 1000 : ℝ) ^ 5 - 35 * (1337 / 1000) * (1955 / 1000) ^ 4 -
        20 * (6369 / 5000) * (1955 / 1000) ^ 3 := by norm_num
    have hc4 : (0 : ℝ) ≤ 70 * (1955 / 1000 : ℝ) ^ 4 - 35 * (1337 / 1000) * (1955 / 1000) ^ 3 -
        15 * (6369 / 5000) * (1955 / 1000) ^ 2 := by norm_num
    have hc5 : (0 : ℝ) ≤ 56 * (1955 / 1000 : ℝ) ^ 3 - 21 * (1337 / 1000) * (1955 / 1000) ^ 2 -
        6 * (6369 / 5000) * (1955 / 1000) := by norm_num
    have hc6 : (0 : ℝ) ≤ 28 * (1955 / 1000 : ℝ) ^ 2 - 7 * (1337 / 1000) * (1955 / 1000) -
        (6369 / 5000) := by norm_num
    have hc7 : (0 : ℝ) ≤ 8 * (1955 / 1000 : ℝ) - (1337 / 1000) := by norm_num
    positivity
  have hR2 : R ≤ 917 / 1000 := by
    refine R_conv_step hu hR rp hM2 (by dsimp only [x0Lo]; norm_num) (by norm_num) ?_
    dsimp only [x0Lo]; norm_num
  exact ⟨hM2, hR2⟩

/-! ### Section 5: Pointwise Antitone Upper Bounds for Certificate -/

theorem pointwise_profile_bounds {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R)
    (rp : RadProfile u R) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let x := (rp.g (r * R)) ^ (2 : ℕ)
    x0Lo ≤ x ∧
    x ≤ (1955 / 1000 : ℝ) ^ 2 ∧
    r ^ 3 * x ^ 5 ≤ 35 * (1955 / 1000 : ℝ) ^ 2 ∧
    (4 * (3.141592 : ℝ) / 3) * R ^ 3 * (r ^ 3 * x ^ 5 + (1 - r ^ 3) * (5 * x0Lo)) ≤ 35 * (528 / 100 : ℝ) := by
  have hrR : r * R ∈ Ioo (0 : ℝ) R := ⟨mul_pos hr.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr.2⟩
  obtain ⟨hM_ub, _⟩ := ground_M_and_R_bounds hu hR rp
  obtain ⟨_, hle_M, _⟩ := origin_M_ineq hu hR rp
  obtain ⟨_, _, _, _, hB_eq, _, _, hE_eq, _⟩ := ground_identities hu
  set x := (rp.g (r * R)) ^ (2 : ℕ)
  have hx_lb : x0Lo ≤ x := x0Lo_le_g_sq hu hR rp hrR
  have hx_ub : x ≤ (1955 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (rp.g_nn _) (le_trans (hle_M (r * R) hrR) hM_ub) 2
  have hint10 : IntegrableOn (fun s : ℝ => s ^ 2 * (rp.g s) ^ (10 : ℕ)) (Ioo 0 R) := by
    obtain ⟨U, hU⟩ := rp.g_bdd_top
    have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
    exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 10)).aestronglyMeasurable
      (R ^ 2 * U ^ 10) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg (rp.g_nn s) 10))]
        exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn s) (hU s hs) 10) (pow_nonneg (rp.g_nn s) 10) (sq_nonneg R))))
  have hint2 : IntegrableOn (fun s : ℝ => s ^ 2 * (rp.g s) ^ (2 : ℕ)) (Ioo 0 R) := by
    obtain ⟨U, hU⟩ := rp.g_bdd_top
    have hU_nn : 0 ≤ U := le_trans (rp.g_nn (R / 2)) (hU (R / 2) ⟨by linarith, by linarith⟩)
    exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (rp.g_meas.pow_const 2)).aestronglyMeasurable
      (R ^ 2 * U ^ 2) ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg _))]
        exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2.le 2)
          (pow_le_pow_left₀ (rp.g_nn s) (hU s hs) 2) (sq_nonneg _) (sq_nonneg R))))
  have hsplit : Ioo (0 : ℝ) R = Ioo 0 (r * R) ∪ Ico (r * R) R := (Ioo_union_Ico_eq_Ioo hrR.1 hrR.2.le).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) (r * R)) (Ico (r * R) R) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.1 h1.2)
  have hsub1 : Ioo (0 : ℝ) (r * R) ⊆ Ioo 0 R := Ioo_subset_Ioo_right hrR.2.le
  have hsub2 : Ico (r * R) R ⊆ Ioo 0 R := fun s hs => ⟨lt_of_lt_of_le hrR.1 hs.1, hs.2⟩
  have hI1 : (r * R) ^ 3 / 3 * x ^ 5 ≤ ∫ s in Ioo (0 : ℝ) (r * R), s ^ 2 * (rp.g s) ^ (10 : ℕ) := by
    have hc : IntegrableOn (fun s : ℝ => s ^ 2 * x ^ 5) (Ioo 0 (r * R)) :=
      (show Continuous (fun s : ℝ => s ^ 2 * x ^ 5) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hm := setIntegral_mono_on hc (hint10.mono_set hsub1) measurableSet_Ioo (fun s hs => by
      have hanti := rp.g_anti (hsub1 hs) hrR hs.2.le
      have h10 : x ^ 5 = (rp.g (r * R)) ^ (10 : ℕ) := by dsimp only [x]; ring
      rw [h10]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp.g_nn _) hanti 10) (sq_nonneg s))
    rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hrR.1.le, integral_pow] at hm
    nlinarith
  have hI2 : (R ^ 3 - (r * R) ^ 3) / 3 * (5 * x0Lo) ≤ ∫ s in Ico (r * R) R, s ^ 2 * (rp.g s) ^ (10 : ℕ) := by
    have hc : IntegrableOn (fun s : ℝ => s ^ 2 * (5 * x0Lo)) (Ico (r * R) R) :=
      (show Continuous (fun s : ℝ => s ^ 2 * (5 * x0Lo)) by fun_prop).integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hm := setIntegral_mono_on hc (hint10.mono_set hsub2) measurableSet_Ico (fun s hs => by
      have h8 := ground_maxwell_lb hu hR rp s (hsub2 hs)
      have h2 := x0Lo_le_g_sq hu hR rp (hsub2 hs)
      have h10 : 5 * x0Lo ≤ (rp.g s) ^ (10 : ℕ) := by
        have : (rp.g s) ^ (10 : ℕ) = (rp.g s) ^ (8 : ℕ) * (rp.g s) ^ (2 : ℕ) := by ring
        rw [this]
        have hx0_nn : 0 ≤ x0Lo := by dsimp only [x0Lo]; norm_num
        nlinarith
      exact mul_le_mul_of_nonneg_left h10 (sq_nonneg s))
    rw [integral_mul_const, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hrR.2.le, integral_pow] at hm
    nlinarith
  have hB_lb : 4 * Real.pi * ((r * R) ^ 3 / 3 * x ^ 5 + (R ^ 3 - (r * R) ^ 3) / 3 * (5 * x0Lo)) ≤ BFun u := by
    rw [rp.B_eq, hsplit, setIntegral_union hdisj measurableSet_Ico (hint10.mono_set hsub1) (hint10.mono_set hsub2)]
    nlinarith [Real.pi_pos]
  have hscale_inv : r ^ 3 * x ^ 5 ≤ 35 * (1955 / 1000 : ℝ) ^ 2 := by
    have hA_ub : AFun u ≤ 4 * Real.pi * (R ^ 3 / 3 * (1955 / 1000 : ℝ) ^ 2) := by
      rw [rp.A_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hc : IntegrableOn (fun s : ℝ => s ^ 2 * (1955 / 1000 : ℝ) ^ 2) (Ioo 0 R) :=
        (show Continuous (fun s : ℝ => s ^ 2 * (1955 / 1000 : ℝ) ^ 2) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hm := setIntegral_mono_on hint2 hc measurableSet_Ioo (fun s hs => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rp.g_nn s) (le_trans (hle_M s hs) hM_ub) 2) (sq_nonneg s))
      have hr2_val : ∫ s in Ioo (0 : ℝ) R, s ^ 2 = R ^ 3 / 3 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, integral_pow]; ring
      rw [integral_mul_const, hr2_val] at hm
      nlinarith
    have hI2_nn : 0 ≤ (R ^ 3 - (r * R) ^ 3) / 3 * (5 * x0Lo) := by
      have h1 : (r * R) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hrR.1.le hrR.2.le 3
      have h2 : 0 ≤ x0Lo := by dsimp only [x0Lo]; norm_num
      nlinarith
    have h1 : 4 * Real.pi * ((r * R) ^ 3 / 3 * x ^ 5) ≤ 35 * (4 * Real.pi * (R ^ 3 / 3 * (1955 / 1000 : ℝ) ^ 2)) := by
      nlinarith [Real.pi_pos]
    have hfac : 0 < 4 * Real.pi * R ^ 3 / 3 := by positivity
    have h2 : (4 * Real.pi * R ^ 3 / 3) * (r ^ 3 * x ^ 5) ≤ (4 * Real.pi * R ^ 3 / 3) * (35 * (1955 / 1000 : ℝ) ^ 2) := by
      nlinarith [show 4 * Real.pi * ((r * R) ^ 3 / 3 * x ^ 5) = (4 * Real.pi * R ^ 3 / 3) * (r ^ 3 * x ^ 5) by ring,
        show 35 * (4 * Real.pi * (R ^ 3 / 3 * (1955 / 1000 : ℝ) ^ 2)) =
          (4 * Real.pi * R ^ 3 / 3) * (35 * (1955 / 1000 : ℝ) ^ 2) by ring]
    nlinarith
  have henergy_ub : (4 * (3.141592 : ℝ) / 3) * R ^ 3 * (r ^ 3 * x ^ 5 + (1 - r ^ 3) * (5 * x0Lo)) ≤
      35 * (528 / 100 : ℝ) := by
    have hB_ub : BFun u ≤ 35 * (528 / 100 : ℝ) := by
      have hE := ground_energy_le_528 hu
      linarith
    have hrew : 4 * Real.pi * ((r * R) ^ 3 / 3 * x ^ 5 + (R ^ 3 - (r * R) ^ 3) / 3 * (5 * x0Lo)) =
        (4 * Real.pi / 3) * R ^ 3 * (r ^ 3 * x ^ 5 + (1 - r ^ 3) * (5 * x0Lo)) := by ring
    rw [hrew] at hB_lb
    have hpi := Real.pi_gt_d6
    have hpos : 0 ≤ R ^ 3 * (r ^ 3 * x ^ 5 + (1 - r ^ 3) * (5 * x0Lo)) := by
      have hx_nn : 0 ≤ x := sq_nonneg _
      have hr_nn : 0 ≤ r := hr.1.le
      have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr_nn hr.2.le
      have h1r3 : 0 ≤ 1 - r ^ 3 := sub_nonneg.mpr hr3
      have hx0_nn : 0 ≤ x0Lo := by dsimp only [x0Lo]; norm_num
      positivity
    nlinarith
  exact ⟨hx_lb, hx_ub, hscale_inv, henergy_ub⟩

end Tf078Helpers
