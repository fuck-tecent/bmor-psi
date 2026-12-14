import Mathlib
import Conjectures.Tfc.Tf049.CollarLower
import Conjectures.Tfc.Tf048SmoothTests.Reduction
import Conjectures.Tfc.Tf048SmoothTests.Orthogonality
import Conjectures.Tfc.Tf048SmoothTests.LinearLocalization
import Conjectures.Tfc.Tf048SmoothTests.SecondVariationUpper

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF048Smooth

/-- Any a.e. radial `AEMeasurable` function on `X N` (`N ≥ 2`) admits a Borel-measurable
    radial profile `hr : ℝ → ℝ` with `∀ᵐ x, h x = hr ‖x‖`. -/
private lemma radial_measurable_rep {N : ℕ} (hN : 2 ≤ N)
    (h : X N → ℝ) (hm : AEMeasurable h volume)
    (hrad : ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, h x = g ‖x‖) :
    ∃ hr : ℝ → ℝ, Measurable hr ∧ ∀ᵐ x ∂volume, h x = hr ‖x‖ := by
  have : Nontrivial (X N) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro heq
    have h1 := congrArg (fun z : X N => z ⟨0, by omega⟩) heq
    simp at h1
  obtain ⟨g, hg⟩ := hrad
  let ν := (volume : Measure (X N))
  have mp := ν.measurePreserving_homeomorphUnitSphereProd
  have ha : ∀ᵐ x ∂ν, hm.mk h x = g ‖x‖ := hm.ae_eq_mk.symm.trans hg
  rw [← restrict_compl_singleton (μ := ν) 0,
    ae_restrict_iff_subtype (measurableSet_singleton _).compl] at ha
  have hb : ∀ᵐ z ∂(ν.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (X N) - 1))),
      hm.mk h (z.2.val • (z.1.val : X N)) = g z.2.val := by
    rw [← mp.map_eq, (Homeomorph.measurableEmbedding _).ae_map_iff]
    filter_upwards [ha] with x hx
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply,
      homeomorphUnitSphereProd_apply_snd_coe]
    exact hx
  have : NeZero ν.toSphere := ⟨ν.toSphere_ne_zero⟩
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod hb).exists
  refine ⟨fun t => hm.mk h (t • (w.val : X N)),
    hm.measurable_mk.comp (continuous_id.smul continuous_const).measurable, ?_⟩
  have hu : ∀ᵐ x ∂ν, g ‖x‖ = hm.mk h (‖x‖ • (w.val : X N)) := by
    rw [← restrict_compl_singleton (μ := ν) 0,
      ae_restrict_iff_subtype (measurableSet_singleton _).compl]
    have hv := mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hw)
    filter_upwards [hv] with x hx
    simpa only [homeomorphUnitSphereProd_apply_snd_coe] using hx.symm
  filter_upwards [hg, hu] with x hx hy
  exact hx.trans hy

/-- Combine `eigen_orthogonality`, `linear_collar_sign_masses`, `collar_lower_bound`, and
    `second_variation_upper_bound` to rule out nonzero radial eigenfunctions `S.operator g = g`
    for small `α`. -/
theorem no_radial_eigenfunction {N : ℕ} (hN : 2 ≤ N) :
    ∃ β_eig : ℝ, 0 < β_eig ∧ β_eig ≤ min 2 ((N : ℝ) / 3) ∧ β_eig ≤ bound N (4 / 3) ∧
      ∀ α : ℝ, 0 < α → α < β_eig →
        ∀ u : X N → ℝ, actual N α (4 / 3) 4 u →
          ∀ S : TF046S.Schur N, S.A = TF046S.weighted α (Wnorm N α (4 / 3) 4 u) →
            ∀ g : TF046.L N,
              (∃ h : ℝ → ℝ, ∀ᵐ x ∂volume, g x = h ‖x‖) →
              S.operator g = g → g = 0 := by
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hR_pos : 0 < TF046Ann.R N := by
    have := (TF046.frozen_components N (4 / 3) 4 hN hp hp2 hq).2.2.1
    exact this
  obtain ⟨c₀, hc₀, hloc⟩ := linear_collar_sign_masses hN
  obtain ⟨c₁, d_c, hc₁, hd_c, _, hcollar⟩ := collar_lower_bound hN
  obtain ⟨d₀, K₃, hd₀, _, hK₃, hupper⟩ := second_variation_upper_bound hN
  let δ : ℝ := min (TF046Ann.R N / 8) (min (1 / 4) ((c₁ * c₀ ^ 2 / (2 * K₃)) ^ 2))
  have hδ_pos : 0 < δ := by
    have : 0 < c₁ * c₀ ^ 2 / (2 * K₃) := by positivity
    positivity
  have hδ_lt_R4 : δ < TF046Ann.R N / 4 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_sq : δ ≤ (c₁ * c₀ ^ 2 / (2 * K₃)) ^ 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d_loc, hd_loc, _, hloc_δ⟩ := hloc δ hδ_pos hδ_lt_R4
  let β_eig : ℝ := min (min d_loc (min d_c d₀)) (min (1 / 2) (min ((N : ℝ) / 5) (bound N (4 / 3))))
  have hβ_pos : 0 < β_eig := by
    have hb_pos : 0 < bound N (4 / 3) := by
      unfold bound; positivity
    positivity
  have hβ_le_min : β_eig ≤ min 2 ((N : ℝ) / 3) := by
    refine le_min ?_ ?_
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hβ_le_bound : β_eig ≤ bound N (4 / 3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨β_eig, hβ_pos, hβ_le_min, hβ_le_bound, ?_⟩
  intro α hα hαβ u hu S hSA g hgrad hg
  have hα_loc : α < d_loc := hαβ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα_c : α < d_c := hαβ.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_0 : α < d₀ := hαβ.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα_half : α < 1 / 2 := hαβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα4 : α < (N : ℝ) / 4 :=
    (hαβ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans (by linarith)
  have hαb : α < bound N (4 / 3) := hαβ.trans_le hβ_le_bound
  let W := Wnorm N α (4 / 3) 4 u
  let v : X N → ℝ := fun x => Real.sqrt (W x) * g x
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x : X N, |v x|
  have hWpos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  obtain ⟨hv_int, hveq, _⟩ := eigen_v_integrable hN hα hαb hα4 hu hSA hg
  have horth := eigen_orthogonality hN hα hαb hα4 hu hSA hg
  have ⟨hvp_mass, hvm_mass⟩ := hloc_δ α hα hα_loc u hu v hv_int hveq horth
  have hup := hupper α hα hα_0 u hu S hSA g hg
  -- Express `v` via a Borel-measurable radial profile `vr : ℝ → ℝ`
  have hv_rad : ∃ hr : ℝ → ℝ, ∀ᵐ x ∂volume, v x = hr ‖x‖ := by
    obtain ⟨h_g, hh_g⟩ := hgrad
    obtain ⟨ρ_rad, _, _, hρ_rad⟩ := actual_rho_antitone hN hp hp2 hq hu
    let C := Cval N α (4 / 3) 4 u
    let θ := TF046Ann.θ N (4 / 3) 4 α
    let wr : ℝ → ℝ := fun r =>
      (C * (θ * (2 / (4 / 3 : ℝ) - 1) * (ρ_rad r) ^ (2 / (4 / 3 : ℝ) - 2) +
        (1 - θ) * (4 / (4 / 3 : ℝ) - 1) * (ρ_rad r) ^ (4 / (4 / 3 : ℝ) - 2)))⁻¹
    refine ⟨fun r => Real.sqrt (wr r) * h_g r, ?_⟩
    filter_upwards [hh_g] with x hx
    dsimp only [v, W, Wnorm, wr, C, θ]
    rw [hρ_rad x, hx]
  obtain ⟨vr, hvr_m, hvr_ae⟩ := radial_measurable_rep hN v hv_int.aemeasurable hv_rad
  let g₁ : ℝ → ℝ := fun r => max (vr r) 0
  let g₂ : ℝ → ℝ := fun r => max (-vr r) 0
  have hg₁_m : Measurable g₁ := hvr_m.max measurable_const
  have hg₂_m : Measurable g₂ := hvr_m.neg.max measurable_const
  have hg₁_nn : ∀ r, 0 ≤ g₁ r := fun r => le_max_right _ _
  have hg₂_nn : ∀ r, 0 ≤ g₂ r := fun r => le_max_right _ _
  have hvp_ae : ∀ᵐ x ∂volume, vp x = g₁ ‖x‖ := by
    filter_upwards [hvr_ae] with x hx; simp only [vp, g₁, hx]
  have hvm_ae : ∀ᵐ x ∂volume, vm x = g₂ ‖x‖ := by
    filter_upwards [hvr_ae] with x hx; simp only [vm, g₂, hx]
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hg₁_int : Integrable (fun x : X N => g₁ ‖x‖) volume := hvp_int.congr hvp_ae
  have hg₂_int : Integrable (fun x : X N => g₂ ‖x‖) volume := hvm_int.congr hvm_ae
  have hlow := hcollar α δ hα hα_c hδ_pos hδ_lt_R4 g₁ g₂ hg₁_m hg₂_m hg₁_nn hg₂_nn hg₁_int hg₂_int
  have hcollar_meas : MeasurableSet (collar N δ) := by
    unfold collar
    exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  -- Match the collar integrals and double lintegral between `g₁ ‖·‖, g₂ ‖·‖` and `vp, vm`
  have hint_g1 : (∫ x in collar N δ, g₁ ‖x‖) = ∫ x in collar N δ, vp x :=
    setIntegral_congr_ae hcollar_meas (hvp_ae.mono fun x hx _ => hx.symm)
  have hint_g2 : (∫ x in collar N δ, g₂ ‖x‖) = ∫ x in collar N δ, vm x :=
    setIntegral_congr_ae hcollar_meas (hvm_ae.mono fun x hx _ => hx.symm)
  have hdbl_eq : (∫⁻ x : X N, ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * g₂ ‖y‖ * g₁ ‖x‖)) =
      ∫⁻ x : X N, ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * vm y * vp x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hvp_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hvm_ae] with y hy
    rw [hx, hy]
  rw [hint_g1, hint_g2, hdbl_eq] at hlow
  have hchain : ENNReal.ofReal (c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, vp x) *
      (∫ x in collar N δ, vm x)) ≤ ENNReal.ofReal (K₃ * α * M ^ 2) :=
    hlow.trans hup
  have hM_nn : 0 ≤ M := integral_nonneg fun x => abs_nonneg _
  have hreal_ineq : c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, vp x) * (∫ x in collar N δ, vm x) ≤
      K₃ * α * M ^ 2 := by
    have hK_nn : 0 ≤ K₃ * α * M ^ 2 := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hK_nn).mp hchain
  have hδ_pow : 2 * K₃ / (c₁ * c₀ ^ 2) ≤ δ ^ (α - 1) := by
    have h1 : δ ^ (-(1 : ℝ) / 2) ≤ δ ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos (hδ_le_quarter.trans (by norm_num)) (by linarith)
    have hsqrt : Real.sqrt δ ≤ c₁ * c₀ ^ 2 / (2 * K₃) := by
      calc Real.sqrt δ ≤ Real.sqrt ((c₁ * c₀ ^ 2 / (2 * K₃)) ^ 2) := Real.sqrt_le_sqrt hδ_le_sq
        _ = c₁ * c₀ ^ 2 / (2 * K₃) := Real.sqrt_sq (by positivity)
    have h2 : 2 * K₃ / (c₁ * c₀ ^ 2) ≤ δ ^ (-(1 : ℝ) / 2) := by
      have hrew : δ ^ (-(1 : ℝ) / 2) = (Real.sqrt δ)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ_pos.le]; congr 1; ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have h3 : 2 * K₃ * Real.sqrt δ ≤ c₁ * c₀ ^ 2 := by
        rwa [le_div_iff₀ (by positivity), mul_comm] at hsqrt
      have h4 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      calc 2 * K₃ = (2 * K₃ * Real.sqrt δ) * (Real.sqrt δ)⁻¹ := by field_simp [h4.ne']
        _ ≤ (c₁ * c₀ ^ 2) * (Real.sqrt δ)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (Real.sqrt δ)⁻¹ * (c₁ * c₀ ^ 2) := by ring
    exact h2.trans h1
  have hlower_M : 2 * K₃ * α * M ^ 2 ≤
      c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, vp x) * (∫ x in collar N δ, vm x) := by
    have hprod_mass : c₀ ^ 2 * M ^ 2 ≤ (∫ x in collar N δ, vp x) * (∫ x in collar N δ, vm x) := by
      have h1 := mul_le_mul hvp_mass hvm_mass (by positivity)
        (le_trans (by positivity) hvp_mass)
      linarith [show c₀ * M * (c₀ * M) = c₀ ^ 2 * M ^ 2 by ring]
    have hcoeff : 2 * K₃ ≤ c₁ * c₀ ^ 2 * δ ^ (α - 1) := by
      have := mul_le_mul_of_nonneg_left hδ_pow (show 0 ≤ c₁ * c₀ ^ 2 by positivity)
      have hrew : c₁ * c₀ ^ 2 * (2 * K₃ / (c₁ * c₀ ^ 2)) = 2 * K₃ := by field_simp
      linarith
    calc 2 * K₃ * α * M ^ 2
        ≤ (c₁ * c₀ ^ 2 * δ ^ (α - 1)) * α * M ^ 2 := by gcongr
      _ = c₁ * α * δ ^ (α - 1) * (c₀ ^ 2 * M ^ 2) := by ring
      _ ≤ c₁ * α * δ ^ (α - 1) * ((∫ x in collar N δ, vp x) * (∫ x in collar N δ, vm x)) := by
          gcongr
      _ = c₁ * α * δ ^ (α - 1) * (∫ x in collar N δ, vp x) * (∫ x in collar N δ, vm x) := by ring
  have hM_zero : M = 0 := by
    have hle : 2 * K₃ * α * M ^ 2 ≤ K₃ * α * M ^ 2 := hlower_M.trans hreal_ineq
    have hKα : 0 < K₃ * α := mul_pos hK₃ hα
    have hsq : M ^ 2 ≤ 0 := by nlinarith
    have hsq0 : M ^ 2 = 0 := le_antisymm hsq (sq_nonneg M)
    exact sq_eq_zero_iff.mp hsq0
  have hv_ae_zero : ∀ᵐ x ∂volume, v x = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (v x)) hv_int.abs).mp hM_zero
    filter_upwards [h1] with x hx
    exact abs_eq_zero.mp hx
  have hg_ae_zero : ∀ᵐ x ∂volume, g x = 0 := by
    filter_upwards [hv_ae_zero] with x hx
    have hsq_pos : 0 < Real.sqrt (W x) := Real.sqrt_pos.mpr (hWpos x)
    exact (mul_eq_zero.mp hx).resolve_left hsq_pos.ne'
  refine Lp.ext ?_
  filter_upwards [hg_ae_zero, Lp.coeFn_zero ℝ 2 (volume : Measure (X N))] with x hx1 hx2
  rw [hx1, hx2]; rfl

end TF048Smooth

theorem Conjectures.Tfc.Tf048SmoothTests : (by
    classical
    exact
    ∀ N : ℕ, 2 ≤ N → ∃ β : ℝ, 0 < β ∧ β ≤ min 2 ((N : ℝ)/3) ∧
    ∀ α : ℝ, 0 < α → α < β →
    let p := (4/3 : ℝ); let q := (4 : ℝ);
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let Y := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    ∀ u : X → ℝ, ground u →
      ∃ a : X, dec a u ∧
      let W := fun x => 2*(u x)^(2/3 : ℝ)/(1+4*(u x)^2);
      ∃ T : Y →L[ℝ] Y, T.toLinearMap.IsSymmetric ∧
        (∀ (φ : X → ℝ) (f : Y), (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
          (∀ᵐ x ∂MeasureTheory.volume, f x = φ x) →
          ∀ᵐ x ∂MeasureTheory.volume, (T f) x = Real.sqrt (W x) * ∫ y : X, K (x-y)*Real.sqrt (W y)*φ y) ∧
        (∀ f : Y, rad a (fun x => f x) → T f = f → f = 0)) := by
  intro N hN
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  obtain ⟨β_eig, hβ_eig_pos, hβ_eig_min, hβ_eig_bd, hno_eig⟩ := TF048Smooth.no_radial_eigenfunction hN
  obtain ⟨d46, _, hd46_pos, _, _, h46⟩ := (Conjectures.Tfc.Tf046SmoothTests N (4 / 3) 4 hN hp hp2 hq).1
  refine ⟨min β_eig d46, lt_min hβ_eig_pos hd46_pos, (min_le_left _ _).trans hβ_eig_min, ?_⟩
  intro α hα hα_lt
  dsimp only
  intro v hv
  have hα_eig : α < β_eig := hα_lt.trans_le (min_le_left _ _)
  have hα_46 : α < d46 := hα_lt.trans_le (min_le_right _ _)
  have hα_bd : α < bound N (4 / 3) := hα_eig.trans_le hβ_eig_bd
  have hαN : α < (N : ℝ) := hα_bd.trans_le bound_le_N
  obtain ⟨a, u, hu, hvu⟩ := (h46 α hα hα_46).1 v hv
  -- `dec a v`: since `v (x + a) = u x` a.e. and `u x = g_dec ‖x‖`
  let mp_add : MeasurePreserving (fun x : X N => x + a) volume volume :=
    MeasureTheory.measurePreserving_add_right volume a
  let mp_sub : MeasurePreserving (fun x : X N => x + (-a)) volume volume :=
    MeasureTheory.measurePreserving_add_right volume (-a)
  have hvu_shift : ∀ᵐ x ∂volume, v x = u (x - a) := by
    filter_upwards [mp_sub.quasiMeasurePreserving.ae hvu] with x hx
    simpa [sub_eq_add_neg, add_assoc] using hx
  have hdec : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, v x = g ‖x - a‖ := by
    obtain ⟨g, hg_anti, hg_eq⟩ := hu.2.2.2.2
    refine ⟨g, hg_anti, ?_⟩
    filter_upwards [hvu_shift] with x hx
    rw [hx, hg_eq]
  -- Construct Schur operators `S₀` (physical centered) and `S = S₀.dil hl` (normalized)
  have : NeZero N := ⟨by omega⟩
  have he_ae : ∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = TF046.rawV α (4 / 3) u x * (u x) ^ ((4 / 3 : ℝ) - 1) :=
    hu.1.2.2.1
  have hu_pos : ∀ x, 0 < u x := hu.2.2.1
  have hel := TF046.rawV_euler (by norm_num : (0 : ℝ) < 4 / 3) hu_pos hu.2.1 hu.2.2.2.1 hu.2.2.2.2 he_ae
  obtain ⟨S₀, hS₀, -⟩ := TF046S.make_schur hp hp2 hq hα hαN hu_pos hu.2.1 hel
  have hl : 0 < TF046Ann.length 4 u :=
    ((TF046.frozen_components N (4 / 3) 4 hN hp hp2 hq).2.2.2.1 α u hu).2.1
  have hw_dil : ∀ x, TF048Smooth.Wnorm N α (4 / 3) 4 u x =
      (TF046Ann.length 4 u) ^ α * TF046S.wo (4 / 3) 4 (u (TF046Ann.length 4 u • x)) :=
    TF046.frozen_weight N (4 / 3) 4 hN hp hp2 hq α u hu
  let S : TF046S.Schur N := S₀.dil hl
  have hSA : S.A = TF046S.weighted α (TF048Smooth.Wnorm N α (4 / 3) 4 u) := by
    funext x y
    change (TF046Ann.length 4 u) ^ N * S₀.A (TF046Ann.length 4 u • x)
      (TF046Ann.length 4 u • y) = _
    rw [hS₀]
    exact TF046S.weighted_dil hl hw_dil x y
  -- Translation linear isometry `τ : L N ≃ₗᵢ[ℝ] L N` with `(τ f) x = f (x + a)` a.e.
  let τ : TF046.L N →ₗᵢ[ℝ] TF046.L N :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun x : X N => x + a) mp_add
  let τ_inv : TF046.L N →ₗᵢ[ℝ] TF046.L N :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun x : X N => x + (-a)) mp_sub
  have hτ_inv_left : ∀ f : TF046.L N, τ_inv (τ f) = f := by
    intro f
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (τ f) mp_sub
    have h2 := mp_sub.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f mp_add)
    filter_upwards [h1, h2] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : X N => x + (-a)) mp_sub (τ f)) x = f x
    rw [hx1]
    change (Lp.compMeasurePreserving (fun x : X N => x + a) mp_add f) (x + -a) = f x
    change (Lp.compMeasurePreserving (fun x : X N => x + a) mp_add f) (x + -a) = f (x + -a + a) at hx2
    rw [hx2, neg_add_cancel_right]
  have hτ_inv_right : ∀ f : TF046.L N, τ (τ_inv f) = f := by
    intro f
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (τ_inv f) mp_add
    have h2 := mp_add.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f mp_sub)
    filter_upwards [h1, h2] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : X N => x + a) mp_add (τ_inv f)) x = f x
    rw [hx1]
    change (Lp.compMeasurePreserving (fun x : X N => x + (-a)) mp_sub f) (x + a) = f x
    change (Lp.compMeasurePreserving (fun x : X N => x + (-a)) mp_sub f) (x + a) = f (x + a + -a) at hx2
    rw [hx2, add_neg_cancel_right]
  let T : TF046.L N →L[ℝ] TF046.L N :=
    τ_inv.toContinuousLinearMap.comp (S₀.operator.comp τ.toContinuousLinearMap)
  -- Identify `wo (4/3) 4 (u (x - a))` with `W_phys x = 2 * (v x)^(2/3) / (1 + 4 * (v x)^2)` a.e.
  have hW_eq : ∀ᵐ x ∂volume,
      TF046S.wo (4 / 3) 4 (u (x - a)) = 2 * (v x) ^ ((2 : ℝ) / 3) / (1 + 4 * (v x) ^ 2) := by
    filter_upwards [hvu_shift] with x hx
    rw [hx]
    unfold TF046S.wo
    have h1 : 2 * (4 / 3 : ℝ) - 2 = (2 : ℝ) / 3 := by norm_num
    have h2 : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    rw [h1, h2, Real.rpow_two]
    have hden : (0 : ℝ) < 1 + 4 * (u (x - a)) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < (2 - 4 / 3) + (4 - 4 / 3) * (u (x - a)) ^ 2 := by positivity
    field_simp [hden.ne', hden2.ne']
    ring
  refine ⟨a, hdec, T, ?_, ?_, ?_⟩
  · -- Symmetry of `T`
    intro f g
    change inner ℝ (τ_inv (S₀.operator (τ f))) g = inner ℝ f (τ_inv (S₀.operator (τ g)))
    calc inner ℝ (τ_inv (S₀.operator (τ f))) g
        = inner ℝ (τ (τ_inv (S₀.operator (τ f)))) (τ g) := (τ.inner_map_map _ _).symm
      _ = inner ℝ (S₀.operator (τ f)) (τ g) := by rw [hτ_inv_right]
      _ = inner ℝ (τ f) (S₀.operator (τ g)) := S₀.symmetric (τ f) (τ g)
      _ = inner ℝ (τ_inv (τ f)) (τ_inv (S₀.operator (τ g))) := (τ_inv.inner_map_map _ _).symm
      _ = inner ℝ f (τ_inv (S₀.operator (τ g))) := by rw [hτ_inv_left]
  · -- Smooth-test formula for `T`
    intro φ f hφ_smooth hφ_supp hfφ
    let φ_a : X N → ℝ := fun x => φ (x + a)
    have hφa_smooth : ∀ k : ℕ, ContDiff ℝ k φ_a := fun k =>
      (hφ_smooth k).comp (contDiff_id.add contDiff_const)
    have hφa_supp : HasCompactSupport φ_a :=
      hφ_supp.comp_homeomorph (Homeomorph.addRight a)
    have hφa_mem : MemLp φ_a 2 volume :=
      (hφa_smooth 0).continuous.memLp_of_hasCompactSupport hφa_supp
    have hτf_eq : τ f = hφa_mem.toLp φ_a := by
      refine Lp.ext ?_
      have h1 := Lp.coeFn_compMeasurePreserving f mp_add
      have h2 := mp_add.quasiMeasurePreserving.ae hfφ
      filter_upwards [h1, h2, hφa_mem.coeFn_toLp] with x hx1 hx2 hx3
      change (Lp.compMeasurePreserving (fun x : X N => x + a) mp_add f) x = (hφa_mem.toLp φ_a) x
      rw [hx1, hx3]; exact hx2
    have hreal := (S₀.realises hS₀).2 φ_a hφa_smooth hφa_supp hφa_mem
    have hTf_ae := Lp.coeFn_compMeasurePreserving (S₀.operator (τ f)) mp_sub
    have hreal_sub := mp_sub.quasiMeasurePreserving.ae (by rwa [← hτf_eq] at hreal)
    filter_upwards [hTf_ae, hreal_sub, hW_eq] with x hx1 hx2 hxW
    change (Lp.compMeasurePreserving (fun x : X N => x + (-a)) mp_sub (S₀.operator (τ f))) x = _
    rw [hx1]
    change (S₀.operator (τ f)) (x + -a) = _
    rw [hx2]
    have hxa : x + -a = x - a := (sub_eq_add_neg x a).symm
    rw [hxa, hxW]
    congr 1
    -- Change of variables `y ↦ y + a` in the inner integral
    have hchg := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (X N)))
      (fun y : X N => K N α (x - y) * Real.sqrt (TF046S.wo (4 / 3) 4 (u (y - a))) * φ y) a
    have hcongr : (∫ y : X N, K N α (x - y) * Real.sqrt (TF046S.wo (4 / 3) 4 (u (y - a))) * φ y) =
        ∫ y : X N, K N α (x - y) * Real.sqrt (2 * (v y) ^ ((2 : ℝ) / 3) / (1 + 4 * (v y) ^ 2)) * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hW_eq] with y hy
      rw [hy]
    refine Eq.trans ?_ (hchg.trans hcongr)
    congr 1; funext y
    have hsub1 : x - a - y = x - (y + a) := by abel
    simp only [φ_a, add_sub_cancel_right, hsub1]
  · -- No radial eigenvalue 1
    intro f hfrad hTf
    let f₀ : TF046.L N := τ f
    have hf₀_eig : S₀.operator f₀ = f₀ := by
      have h1 : τ (T f) = τ f := congrArg τ hTf
      simpa only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        hτ_inv_right] using h1
    have hf₀_rad : ∃ h : ℝ → ℝ, ∀ᵐ x ∂volume, f₀ x = h ‖x‖ := by
      obtain ⟨h, hh⟩ := hfrad
      refine ⟨h, ?_⟩
      have h1 := Lp.coeFn_compMeasurePreserving f mp_add
      have h2 := mp_add.quasiMeasurePreserving.ae hh
      filter_upwards [h1, h2] with x hx1 hx2
      change (Lp.compMeasurePreserving (fun x : X N => x + a) mp_add f) x = h ‖x‖
      rw [hx1]
      simpa [add_sub_cancel_right] using hx2
    -- Rescale `f₀` by `ℓ = TF046Ann.length 4 u > 0`
    generalize hℓ_eq : TF046Ann.length 4 u = ℓ at hl hw_dil hSA
    let g_raw : X N → ℝ := fun x => ℓ ^ ((N : ℝ) / 2) * f₀ (ℓ • x)
    have hqmp : QuasiMeasurePreserving (fun x : X N => ℓ • x) volume volume :=
      (volume : Measure (X N)).quasiMeasurePreserving_smul hl.ne'
    have hg_mem : MemLp g_raw 2 volume := by
      have h1 : MemLp (fun x : X N => f₀ (ℓ • x)) 2 volume := by
        have hsm : AEStronglyMeasurable (fun x : X N => f₀ (ℓ • x)) volume :=
          (Lp.aestronglyMeasurable f₀).comp_quasiMeasurePreserving hqmp
        have hsq0 : Integrable (fun x : X N => ‖f₀ x‖ ^ 2) volume :=
          (Lp.memLp f₀).integrable_sq.congr
            (Filter.Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
        have hsq : Integrable (fun x : X N => ‖f₀ (ℓ • x)‖ ^ 2) volume :=
          hsq0.comp_smul hl.ne'
        exact (memLp_two_iff_integrable_sq_norm hsm).mpr hsq
      exact h1.const_mul (ℓ ^ ((N : ℝ) / 2))
    let g : TF046.L N := hg_mem.toLp g_raw
    have hg_ae : ∀ᵐ x ∂volume, g x = ℓ ^ ((N : ℝ) / 2) * f₀ (ℓ • x) := hg_mem.coeFn_toLp
    have hg_eig : S.operator g = g := by
      have hint := S₀.intertwine hl (ℓ ^ ((N : ℝ) / 2)) f₀ g hg_ae
      refine Lp.ext ?_
      filter_upwards [hint, hg_ae] with x hx1 hx2
      change (S.operator g) x = g x
      rw [hx1, hf₀_eig, hx2]
    have hg_rad : ∃ h : ℝ → ℝ, ∀ᵐ x ∂volume, g x = h ‖x‖ := by
      obtain ⟨h, hh⟩ := hf₀_rad
      refine ⟨fun r => ℓ ^ ((N : ℝ) / 2) * h (ℓ * r), ?_⟩
      filter_upwards [hg_ae, hqmp.ae hh] with x hx1 hx2
      change f₀ (ℓ • x) = h ‖ℓ • x‖ at hx2
      rw [hx1, hx2, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    have hg_zero : g = 0 := hno_eig α hα hα_eig u hu S hSA g hg_rad hg_eig
    have hf₀_zero : f₀ = 0 := by
      refine Lp.ext ?_
      have hg0_base : ∀ᵐ x ∂volume, g x = (0 : X N → ℝ) x := by
        rw [hg_zero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure (X N))
      have hg0 : ∀ᵐ x ∂volume, ℓ ^ ((N : ℝ) / 2) * f₀ (ℓ • x) = 0 := by
        filter_upwards [hg_ae, hg0_base] with x hx1 hx2
        change g x = 0 at hx2
        linarith
      have hqmp_inv : QuasiMeasurePreserving (fun x : X N => ℓ⁻¹ • x) volume volume :=
        (volume : Measure (X N)).quasiMeasurePreserving_smul (inv_ne_zero hl.ne')
      filter_upwards [hqmp_inv.ae hg0, Lp.coeFn_zero ℝ 2 (volume : Measure (X N))] with x hx1 hx2
      change ℓ ^ ((N : ℝ) / 2) * f₀ (ℓ • (ℓ⁻¹ • x)) = 0 at hx1
      rw [smul_inv_smul₀ hl.ne'] at hx1
      have hpow : 0 < ℓ ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos hl _
      have hf0x : f₀ x = 0 := (mul_eq_zero.mp hx1).resolve_left hpow.ne'
      rw [hf0x, hx2]; rfl
    have h1 : τ_inv f₀ = 0 := by rw [hf₀_zero, map_zero]
    rwa [hτ_inv_left] at h1
