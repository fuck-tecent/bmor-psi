import Conjectures.Tfc.Tf049
import Conjectures.Tfc.Tf050.UniformCapture
import Conjectures.Tfc.Tf050.ScalarEntropy
import Conjectures.Tfc.Tf050.UniformLocalization

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049 TF050
open scoped ENNReal

noncomputable section
namespace TF050

private lemma actual_rho_eq_uniform_high_q {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀) :
    ∃ b : ℝ, 0 < b ∧ b < TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < b → q₀ ≤ q →
        ∀ u₁ u₂ : TF049.X N → ℝ, TF049.actual N α p q u₁ → TF049.actual N α p q u₂ →
          TF046Ann.ρ p q u₁ =ᵐ[volume] TF046Ann.ρ p q u₂ := by
  obtain ⟨hCpk, ⟨d_g, K_g, hd_g, _, hK_g, hg_bound⟩, hann⟩ :=
    uniform_high_q_capture hN hp hp2 hq₀
  obtain ⟨d_C, hd_C, _, hC_near⟩ := hCpk (1 / 2) (by norm_num)
  obtain ⟨c₁, d_c, hc₁, hd_c, _, hcollar⟩ := TF049.collar_lower_bound hN
  obtain ⟨c₀, hc₀, hloc⟩ := uniform_collar_sign_masses hN hp hp2 hq₀ hCpk hann
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let K₃ : ℝ := 8 * K_g ^ 2 / (N : ℝ)
  have hK₃ : 0 < K₃ := div_pos (by positivity) hNpos
  let c₂ : ℝ := c₁ * c₀ ^ 2
  have hc₂ : 0 < c₂ := mul_pos hc₁ (sq_pos_of_pos hc₀)
  have hRpos : 0 < TF046Ann.R N := TF049.R_pos N
  let δ : ℝ := min (TF046Ann.R N / 8) (c₂ / (4 * K₃))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hc₂ (by positivity))
  have hδR : δ < TF046Ann.R N / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_ratio : 4 * K₃ ≤ c₂ / δ := by
    rw [le_div_iff₀ hδ]
    have hle : δ ≤ c₂ / (4 * K₃) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * K₃ by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  obtain ⟨d_loc, hd_loc, _, hloc_δ⟩ := hloc δ hδ hδR
  have htend_pow : Tendsto (fun α : ℝ => δ ^ α) (𝓝 0) (𝓝 1) := by
    simpa [Real.rpow_zero] using (Real.continuousAt_const_rpow hδ.ne' (b := (0 : ℝ))).tendsto
  obtain ⟨d_pow, hd_pow, hpow_gt⟩ :=
    Metric.eventually_nhds_iff.mp (htend_pow.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hbp : 0 < TF049.bound N p := TF049.bound_pos hN hp
  let b : ℝ := min (TF049.bound N p / 2)
    (min ((N : ℝ) / 2) (min d_g (min d_C (min d_c (min d_loc d_pow)))))
  have hb_pos : 0 < b := by unfold b; positivity
  have hb_lt : b < TF049.bound N p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨b, hb_pos, hb_lt, ?_⟩
  intro α q hα hα_b hq_ge u₁ u₂ hu₁ hu₂
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα_bd : α < TF049.bound N p := hα_b.trans hb_lt
  have h1 := lt_of_lt_of_le hα_b (min_le_right _ _)
  have hα_N2 : α < (N : ℝ) / 2 := lt_of_lt_of_le h1 (min_le_left _ _)
  have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hα_dg : α < d_g := lt_of_lt_of_le h2 (min_le_left _ _)
  have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
  have hα_dC : α < d_C := lt_of_lt_of_le h3 (min_le_left _ _)
  have h4 := lt_of_lt_of_le h3 (min_le_right _ _)
  have hα_dc : α < d_c := lt_of_lt_of_le h4 (min_le_left _ _)
  have h5 := lt_of_lt_of_le h4 (min_le_right _ _)
  have hα_loc : α < d_loc := lt_of_lt_of_le h5 (min_le_left _ _)
  have hα_pow : α < d_pow := lt_of_lt_of_le h5 (min_le_right _ _)
  have hαhalf : α / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    linarith only [hα_N2]
  have hδ_pow : (1 / 2 : ℝ) < δ ^ α :=
    hpow_gt (show dist α 0 < d_pow by simpa [Real.dist_eq, abs_of_pos hα] using hα_pow)
  have hC2 : TF049.Cval N α p q u₁ ≤ 2 := by
    have := (hC_near α q hα hα_dC hq_ge u₁ hu₁).1
    linarith only [(abs_lt.mp this).2]
  have hg1 := hg_bound α q hα hα_dg hq_ge u₁ hu₁
  have hg2 := hg_bound α q hα hα_dg hq_ge u₂ hu₂
  have hint₁ : Integrable (TF046Ann.ρ p q u₁) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq hα hα_bd hu₁
  have hint₂ : Integrable (TF046Ann.ρ p q u₂) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq hα hα_bd hu₂
  let v : TF049.X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
  let vp : TF049.X N → ℝ := fun x => max (v x) 0
  let vm : TF049.X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hzero : (fun x => |v x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hv_abs_int).mp hM0.symm
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · exfalso
    let _ : NeZero N := ⟨by omega⟩
    obtain ⟨e₀, he₀⟩ := exists_norm_eq (TF049.X N) zero_le_one
    obtain ⟨g₁₀, -, -, hg₁₀⟩ := TF049.actual_rho_antitone hN hp hp2 hq hu₁
    obtain ⟨g₂₀, -, -, hg₂₀⟩ := TF049.actual_rho_antitone hN hp hp2 hq hu₂
    let gr₁ : ℝ → ℝ := fun r => TF046Ann.ρ p q u₁ (r • e₀)
    let gr₂ : ℝ → ℝ := fun r => TF046Ann.ρ p q u₂ (r • e₀)
    let gp : ℝ → ℝ := fun r => max (gr₁ r - gr₂ r) 0
    let gm : ℝ → ℝ := fun r => max (-(gr₁ r - gr₂ r)) 0
    have hgr₁_cont : Continuous gr₁ :=
      (TF049.actual_rho_cont hN hp hp2 hq hu₁).comp (continuous_id.smul continuous_const)
    have hgr₂_cont : Continuous gr₂ :=
      (TF049.actual_rho_cont hN hp hp2 hq hu₂).comp (continuous_id.smul continuous_const)
    have hgp_meas : Measurable gp := ((hgr₁_cont.sub hgr₂_cont).max continuous_const).measurable
    have hgm_meas : Measurable gm := (((hgr₁_cont.sub hgr₂_cont).neg).max continuous_const).measurable
    have hgp_eq : ∀ x : TF049.X N, gp ‖x‖ = vp x := by
      intro x
      have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      have h1' : gr₁ ‖x‖ = TF046Ann.ρ p q u₁ x := by
        dsimp only [gr₁]; rw [hg₁₀ (‖x‖ • e₀), hg₁₀ x, hn]
      have h2' : gr₂ ‖x‖ = TF046Ann.ρ p q u₂ x := by
        dsimp only [gr₂]; rw [hg₂₀ (‖x‖ • e₀), hg₂₀ x, hn]
      simp only [gp, vp, v, h1', h2']
    have hgm_eq : ∀ x : TF049.X N, gm ‖x‖ = vm x := by
      intro x
      have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      have h1' : gr₁ ‖x‖ = TF046Ann.ρ p q u₁ x := by
        dsimp only [gr₁]; rw [hg₁₀ (‖x‖ • e₀), hg₁₀ x, hn]
      have h2' : gr₂ ‖x‖ = TF046Ann.ρ p q u₂ x := by
        dsimp only [gr₂]; rw [hg₂₀ (‖x‖ • e₀), hg₂₀ x, hn]
      simp only [gm, vm, v, h1', h2']
    have hgp_int : Integrable (fun x : TF049.X N => gp ‖x‖) volume := by
      simpa only [hgp_eq] using hv_int.pos_part
    have hgm_int : Integrable (fun x : TF049.X N => gm ‖x‖) volume := by
      simpa only [hgm_eq, vm, Pi.neg_apply] using hv_int.neg.pos_part
    have hup := uniform_lattice_upper hN hp hp2 hq hα hα_bd hαhalf hK_g hu₁ hu₂ hC2 hg1 hg2
    have hlo := hcollar α δ hα hα_dc hδ hδR gp gm hgp_meas hgm_meas
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hgp_int hgm_int
    have hlo' : ENNReal.ofReal (c₁ * α * δ ^ (α - 1) *
        (∫ x in TF049.collar N δ, vp x) * (∫ x in TF049.collar N δ, vm x)) ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * vm y * vp x) := by
      simpa only [hgp_eq, hgm_eq] using hlo
    have hchain := hlo'.trans hup
    have hreal : c₁ * α * δ ^ (α - 1) * (∫ x in TF049.collar N δ, vp x) *
        (∫ x in TF049.collar N δ, vm x) ≤ K₃ * α * M ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
    obtain ⟨hmp, hmm⟩ := hloc_δ α q hα hα_loc hq_ge u₁ u₂ hu₁ hu₂
    have hprod_le : (c₀ * M) * (c₀ * M) ≤
        (∫ x in TF049.collar N δ, vp x) * (∫ x in TF049.collar N δ, vm x) :=
      mul_le_mul hmp hmm (mul_nonneg hc₀.le hM_nn)
        (setIntegral_nonneg
          ((measurableSet_le measurable_const measurable_norm).inter
            (measurableSet_le measurable_norm measurable_const))
          fun _ _ => le_max_right _ _)
    have hlow_M : c₂ * α * δ ^ (α - 1) * M ^ 2 ≤ K₃ * α * M ^ 2 := by
      have hc1_nn : 0 ≤ c₁ * α * δ ^ (α - 1) := by positivity
      have h1' := mul_le_mul_of_nonneg_left hprod_le hc1_nn
      have h2' : c₂ * α * δ ^ (α - 1) * M ^ 2 =
          c₁ * α * δ ^ (α - 1) * ((c₀ * M) * (c₀ * M)) := by unfold c₂; ring
      have h3' : c₁ * α * δ ^ (α - 1) *
          ((∫ x in TF049.collar N δ, vp x) * (∫ x in TF049.collar N δ, vm x)) =
          c₁ * α * δ ^ (α - 1) * (∫ x in TF049.collar N δ, vp x) *
            (∫ x in TF049.collar N δ, vm x) := by ring
      linarith only [hreal, h1', h2', h3']
    have hcancel : c₂ * δ ^ (α - 1) ≤ K₃ := by
      have hpos : 0 < α * M ^ 2 := mul_pos hα (sq_pos_of_pos hMpos)
      have hrew1 : c₂ * α * δ ^ (α - 1) * M ^ 2 = (c₂ * δ ^ (α - 1)) * (α * M ^ 2) := by ring
      have hrew2 : K₃ * α * M ^ 2 = K₃ * (α * M ^ 2) := by ring
      rw [hrew1, hrew2] at hlow_M
      exact le_of_mul_le_mul_right hlow_M hpos
    have hpow_eq : δ ^ (α - 1) = δ ^ α / δ := by
      rw [Real.rpow_sub hδ, Real.rpow_one]
    rw [hpow_eq] at hcancel
    have hgt : 2 * K₃ < c₂ * (δ ^ α / δ) := by
      have h1' : (c₂ / δ) * (1 / 2) < (c₂ / δ) * δ ^ α :=
        mul_lt_mul_of_pos_left hδ_pow (div_pos hc₂ hδ)
      have h2' : 2 * K₃ ≤ (c₂ / δ) * (1 / 2) := by linarith only [hδ_ratio]
      have h3' : (c₂ / δ) * δ ^ α = c₂ * (δ ^ α / δ) := by ring
      linarith only [h1', h2', h3']
    linarith only [hcancel, hgt, hK₃]

end TF050
end

theorem Conjectures.Tfc.Tf050 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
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
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ (N : ℕ) (p q₀ : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q₀ → ∃ b : ℝ, 0 < b ∧ b < min 2 (min (N : ℝ) ((N : ℝ)*(p-1))) ∧ ∀ α q : ℝ, 0 < α → α < b → q₀ ≤ q → target N α p q) := by
  classical
  intro target N p q₀ hN hp hp2 hq₀
  obtain ⟨b, hb, hb_lt, huniq⟩ := TF050.actual_rho_eq_uniform_high_q hN hp hp2 hq₀
  refine ⟨b, hb, hb_lt, ?_⟩
  intro α q hα hα_b hq_ge
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hα_bd : α < TF049.bound N p := hα_b.trans hb_lt
  exact ⟨TF049.exists_targetGround hN hp hq hα hα_bd,
    TF049.ground_unique_of_actual_rho_eq hN hp hp2 hq hα hα_bd (huniq α q hα hα_b hq_ge)⟩
