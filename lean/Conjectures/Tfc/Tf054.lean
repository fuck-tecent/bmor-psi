import Conjectures.Tfc.Tf049
import Conjectures.Tfc.Tf050
import Conjectures.Tfc.Tf054.DecayingTest
import Conjectures.Tfc.Tf054.LargeTCapture
import Conjectures.Tfc.Tf054.WeightedSignTest

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049 TF050 TF054
open scoped ENNReal

noncomputable section
namespace TF054

private lemma large_t_sequence_contradiction {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hne : ∀ k, ¬ (TF046Ann.ρ p (q k) (u₁ k) =ᵐ[volume] TF046Ann.ρ p (q k) (u₂ k))) : False := by
  obtain ⟨hC_rate, hH₁, ⟨K_g₁, hKg₁, hg₁_ev⟩, hann₁⟩ :=
    large_t_sequence_capture hN hp hp2 hα_pos hα_bd hα_tend hδ_pos hδ_tend ht_tend hu₁
  obtain ⟨-, hH₂, ⟨K_g₂, hKg₂, hg₂_ev⟩, hann₂⟩ :=
    large_t_sequence_capture hN hp hp2 hα_pos hα_bd hα_tend hδ_pos hδ_tend ht_tend hu₂
  obtain ⟨c₀, hc₀, hloc⟩ :=
    weighted_sign_collar_masses hN hp hp2 hα_pos hα_bd hα_tend hδ_pos hδ_tend ht_tend
      hu₁ hu₂ hC_rate hH₁ hH₂ hann₁ hann₂
      (fun χ A L hA hL hc hnn hle hlip =>
        decaying_test_op_bound hN hp hp2 hA hL hc hnn hle hlip)
  obtain ⟨c₁, d_c, hc₁, hd_c, _, hcollar⟩ := TF049.collar_lower_bound hN
  obtain ⟨K_C, hKC, hC_ev⟩ := hC_rate
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith only [hp]
  let K_g : ℝ := max K_g₁ K_g₂
  have hK_g : 0 < K_g := lt_max_of_lt_left hKg₁
  let K₃ : ℝ := 8 * K_g ^ 2 / (N : ℝ)
  have hK₃ : 0 < K₃ := div_pos (by positivity) hNpos
  let c₂ : ℝ := c₁ * c₀ ^ 2
  have hc₂ : 0 < c₂ := mul_pos hc₁ (sq_pos_of_pos hc₀)
  have hRpos : 0 < TF046Ann.R N := TF049.R_pos N
  let ε : ℝ := min (TF046Ann.R N / 8) (c₂ / (4 * K₃))
  have hε : 0 < ε := lt_min (by positivity) (div_pos hc₂ (by positivity))
  have hεR : ε < TF046Ann.R N / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_ratio : 4 * K₃ ≤ c₂ / ε := by
    rw [le_div_iff₀ hε]
    have hle : ε ≤ c₂ / (4 * K₃) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * K₃ by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hloc_ev := hloc ε hε hεR
  have htend_pow : Tendsto (fun k : ℕ => ε ^ (α k)) atTop (𝓝 1) := by
    have hcont : Tendsto (fun t : ℝ => ε ^ t) (𝓝 0) (𝓝 1) := by
      simpa [Real.rpow_zero] using (Real.continuousAt_const_rpow hε.ne' (b := (0 : ℝ))).tendsto
    exact hcont.comp hα_tend
  have hpow_ev : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ε ^ (α k) :=
    htend_pow.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hα_N2_ev : ∀ᶠ k in atTop, α k < (N : ℝ) / 2 :=
    hα_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (N : ℝ) / 2))
  have hα_dc_ev : ∀ᶠ k in atTop, α k < d_c :=
    hα_tend.eventually (gt_mem_nhds hd_c)
  have hα_KC_ev : ∀ᶠ k in atTop, K_C * α k ≤ 1 := by
    have hmul : Tendsto (fun k => K_C * α k) atTop (𝓝 0) := by
      simpa using hα_tend.const_mul K_C
    exact hmul.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hall : ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k ∧
      K_C * α k ≤ 1 ∧
      TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u₁ k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u₁ k) 0) ^ (q k / p - 1) ≤ K_g₁ ∧
      TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u₂ k) 0) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u₂ k) 0) ^ (q k / p - 1) ≤ K_g₂ ∧
      α k < (N : ℝ) / 2 ∧
      α k < d_c ∧
      (1 / 2 : ℝ) < ε ^ (α k) ∧
      (let v := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
       let vp := fun x => max (v x) 0
       let vm := fun x => max (-v x) 0
       let M := ∫ x, |v x|
       c₀ * M ≤ (∫ x in TF049.collar N ε, vp x) ∧
       c₀ * M ≤ (∫ x in TF049.collar N ε, vm x)) := by
    filter_upwards [hC_ev, hα_KC_ev, hg₁_ev, hg₂_ev, hα_N2_ev, hα_dc_ev, hpow_ev, hloc_ev]
      with k h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨k, hC_k, hKC_k, hg1_k, hg2_k, hαN2_k, hαdc_k, hpow_k, hmp_k, hmm_k⟩ := hall.exists
  have hα_k : 0 < α k := hα_pos k
  have hαbd_k : α k < TF049.bound N p := hα_bd k
  have hq_k : 2 * p < q k := by
    have h1 := hδ_pos k
    have h2 : (2 : ℝ) < q k / p := by linarith only [h1]
    exact (lt_div_iff₀ hp0).mp h2
  have hαhalf_k : α k / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    linarith only [hαN2_k]
  have hC2_k : TF049.Cval N (α k) p (q k) (u₁ k) ≤ 2 := by
    have := (abs_le.mp hC_k).2
    linarith only [this, hKC_k]
  have hg1_K : TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u₁ k) 0) ^ (2 / p - 1) +
      (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u₁ k) 0) ^ (q k / p - 1) ≤ K_g :=
    hg1_k.trans (le_max_left _ _)
  have hg2_K : TF046Ann.θ N p (q k) (α k) * (TF046Ann.ρ p (q k) (u₂ k) 0) ^ (2 / p - 1) +
      (1 - TF046Ann.θ N p (q k) (α k)) * (TF046Ann.ρ p (q k) (u₂ k) 0) ^ (q k / p - 1) ≤ K_g :=
    hg2_k.trans (le_max_right _ _)
  have hint₁ : Integrable (TF046Ann.ρ p (q k) (u₁ k)) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq_k hα_k hαbd_k (hu₁ k)
  have hint₂ : Integrable (TF046Ann.ρ p (q k) (u₂ k)) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq_k hα_k hαbd_k (hu₂ k)
  let v : TF049.X N → ℝ := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
  let vp : TF049.X N → ℝ := fun x => max (v x) 0
  let vm : TF049.X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hMpos : 0 < M := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hpos
    · exfalso
      apply hne k
      have hzero : (fun x => |v x|) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hv_abs_int).mp hM0.symm
      filter_upwards [hzero] with x hx
      exact sub_eq_zero.mp (abs_eq_zero.mp hx)
    · exact hpos
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (TF049.X N) zero_le_one
  obtain ⟨g₁₀, -, -, hg₁₀⟩ := TF049.actual_rho_antitone hN hp hp2 hq_k (hu₁ k)
  obtain ⟨g₂₀, -, -, hg₂₀⟩ := TF049.actual_rho_antitone hN hp hp2 hq_k (hu₂ k)
  let gr₁ : ℝ → ℝ := fun r => TF046Ann.ρ p (q k) (u₁ k) (r • e₀)
  let gr₂ : ℝ → ℝ := fun r => TF046Ann.ρ p (q k) (u₂ k) (r • e₀)
  let gp : ℝ → ℝ := fun r => max (gr₁ r - gr₂ r) 0
  let gm : ℝ → ℝ := fun r => max (-(gr₁ r - gr₂ r)) 0
  have hgr₁_cont : Continuous gr₁ :=
    (TF049.actual_rho_cont hN hp hp2 hq_k (hu₁ k)).comp (continuous_id.smul continuous_const)
  have hgr₂_cont : Continuous gr₂ :=
    (TF049.actual_rho_cont hN hp hp2 hq_k (hu₂ k)).comp (continuous_id.smul continuous_const)
  have hgp_meas : Measurable gp := ((hgr₁_cont.sub hgr₂_cont).max continuous_const).measurable
  have hgm_meas : Measurable gm := (((hgr₁_cont.sub hgr₂_cont).neg).max continuous_const).measurable
  have hgp_eq : ∀ x : TF049.X N, gp ‖x‖ = vp x := by
    intro x
    have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    have h1' : gr₁ ‖x‖ = TF046Ann.ρ p (q k) (u₁ k) x := by
      dsimp only [gr₁]; rw [hg₁₀ (‖x‖ • e₀), hg₁₀ x, hn]
    have h2' : gr₂ ‖x‖ = TF046Ann.ρ p (q k) (u₂ k) x := by
      dsimp only [gr₂]; rw [hg₂₀ (‖x‖ • e₀), hg₂₀ x, hn]
    simp only [gp, vp, v, h1', h2']
  have hgm_eq : ∀ x : TF049.X N, gm ‖x‖ = vm x := by
    intro x
    have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    have h1' : gr₁ ‖x‖ = TF046Ann.ρ p (q k) (u₁ k) x := by
      dsimp only [gr₁]; rw [hg₁₀ (‖x‖ • e₀), hg₁₀ x, hn]
    have h2' : gr₂ ‖x‖ = TF046Ann.ρ p (q k) (u₂ k) x := by
      dsimp only [gr₂]; rw [hg₂₀ (‖x‖ • e₀), hg₂₀ x, hn]
    simp only [gm, vm, v, h1', h2']
  have hgp_int : Integrable (fun x : TF049.X N => gp ‖x‖) volume := by
    simpa only [hgp_eq] using hv_int.pos_part
  have hgm_int : Integrable (fun x : TF049.X N => gm ‖x‖) volume := by
    simpa only [hgm_eq, vm, Pi.neg_apply] using hv_int.neg.pos_part
  have hup := TF050.uniform_lattice_upper hN hp hp2 hq_k hα_k hαbd_k hαhalf_k hK_g
    (hu₁ k) (hu₂ k) hC2_k hg1_K hg2_K
  have hlo := hcollar (α k) ε hα_k hαdc_k hε hεR gp gm hgp_meas hgm_meas
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hgp_int hgm_int
  have hlo' : ENNReal.ofReal (c₁ * α k * ε ^ (α k - 1) *
      (∫ x in TF049.collar N ε, vp x) * (∫ x in TF049.collar N ε, vm x)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N (α k) (x - y) * vm y * vp x) := by
    simpa only [hgp_eq, hgm_eq] using hlo
  have hchain := hlo'.trans hup
  have hreal : c₁ * α k * ε ^ (α k - 1) * (∫ x in TF049.collar N ε, vp x) *
      (∫ x in TF049.collar N ε, vm x) ≤ K₃ * α k * M ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hprod_le : (c₀ * M) * (c₀ * M) ≤
      (∫ x in TF049.collar N ε, vp x) * (∫ x in TF049.collar N ε, vm x) :=
    mul_le_mul hmp_k hmm_k (mul_nonneg hc₀.le hM_nn)
      (setIntegral_nonneg
        ((measurableSet_le measurable_const measurable_norm).inter
          (measurableSet_le measurable_norm measurable_const))
        fun _ _ => le_max_right _ _)
  have hlow_M : c₂ * α k * ε ^ (α k - 1) * M ^ 2 ≤ K₃ * α k * M ^ 2 := by
    have hc1_nn : 0 ≤ c₁ * α k * ε ^ (α k - 1) := by positivity
    have h1' := mul_le_mul_of_nonneg_left hprod_le hc1_nn
    have h2' : c₂ * α k * ε ^ (α k - 1) * M ^ 2 =
        c₁ * α k * ε ^ (α k - 1) * ((c₀ * M) * (c₀ * M)) := by unfold c₂; ring
    have h3' : c₁ * α k * ε ^ (α k - 1) *
        ((∫ x in TF049.collar N ε, vp x) * (∫ x in TF049.collar N ε, vm x)) =
        c₁ * α k * ε ^ (α k - 1) * (∫ x in TF049.collar N ε, vp x) *
          (∫ x in TF049.collar N ε, vm x) := by ring
    linarith only [hreal, h1', h2', h3']
  have hcancel : c₂ * ε ^ (α k - 1) ≤ K₃ := by
    have hpos : 0 < α k * M ^ 2 := mul_pos hα_k (sq_pos_of_pos hMpos)
    have hrew1 : c₂ * α k * ε ^ (α k - 1) * M ^ 2 = (c₂ * ε ^ (α k - 1)) * (α k * M ^ 2) := by ring
    have hrew2 : K₃ * α k * M ^ 2 = K₃ * (α k * M ^ 2) := by ring
    rw [hrew1, hrew2] at hlow_M
    exact le_of_mul_le_mul_right hlow_M hpos
  have hpow_eq : ε ^ (α k - 1) = ε ^ (α k) / ε := by
    rw [Real.rpow_sub hε, Real.rpow_one]
  rw [hpow_eq] at hcancel
  have hgt : 2 * K₃ < c₂ * (ε ^ (α k) / ε) := by
    have h1' : (c₂ / ε) * (1 / 2) < (c₂ / ε) * ε ^ (α k) :=
      mul_lt_mul_of_pos_left hpow_k (div_pos hc₂ hε)
    have h2' : 2 * K₃ ≤ (c₂ / ε) * (1 / 2) := by linarith only [hε_ratio]
    have h3' : (c₂ / ε) * ε ^ (α k) = c₂ * (ε ^ (α k) / ε) := by ring
    linarith only [h1', h2', h3']
  linarith only [hcancel, hgt, hK₃]

end TF054
end

theorem Conjectures.Tfc.Tf054 : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (p : ℝ), 2 ≤ N → 1 < p → p < 2 → ∃ b T : ℝ, 0 < b ∧ b < min 2 (min (N : ℝ) ((N : ℝ)*(p-1))) ∧ 0 < T ∧ ∀ α q : ℝ, 0 < α → α < b → 2*p+p*T*α ≤ q → target N α p q) := by
  classical
  intro target N p hN hp hp2
  by_contra hneg
  have hbp : 0 < TF049.bound N p := TF049.bound_pos hN hp
  have hp0 : 0 < p := by linarith only [hp]
  have hstep : ∀ k : ℕ, ∃ α q : ℝ, 0 < α ∧ α < TF049.bound N p / ((k : ℝ) + 2) ∧
      2 * p + p * ((k : ℝ) + 1) * α ≤ q ∧ ¬ target N α p q := by
    intro k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hbk : 0 < TF049.bound N p / ((k : ℝ) + 2) := div_pos hbp hk2
    have hbk_lt : TF049.bound N p / ((k : ℝ) + 2) < TF049.bound N p := by
      rw [div_lt_iff₀ hk2]
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
      nlinarith only [hbp, hk1]
    have hTk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    by_contra hno
    apply hneg
    refine ⟨TF049.bound N p / ((k : ℝ) + 2), (k : ℝ) + 1, hbk, hbk_lt, hTk, ?_⟩
    intro α q hα hαb hq
    by_contra hnt
    exact hno ⟨α, q, hα, hαb, hq, hnt⟩
  choose α q hα_pos hα_lt hq_ge hntarget using hstep
  have hα_bd : ∀ k, α k < TF049.bound N p := fun k => by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hbk_lt : TF049.bound N p / ((k : ℝ) + 2) < TF049.bound N p := by
      rw [div_lt_iff₀ hk2]
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
      nlinarith only [hbp, hk1]
    exact (hα_lt k).trans hbk_lt
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ => TF049.bound N p / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    exact squeeze_zero (fun k => (hα_pos k).le) (fun k => (hα_lt k).le) htop
  have hδ_pos : ∀ k, 0 < q k / p - 2 := fun k => by
    have h1 := hq_ge k
    have h2 : (0 : ℝ) < p * ((k : ℝ) + 1) * α k := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact mul_pos (mul_pos hp0 hk) (hα_pos k)
    have h3 : 2 * p < q k := by linarith only [h1, h2]
    have h4 : (2 : ℝ) < q k / p := (lt_div_iff₀ hp0).mpr h3
    linarith only [h4]
  have ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine tendsto_atTop_mono (fun k => ?_) h1
    rw [le_div_iff₀ (hα_pos k)]
    have h1' := hq_ge k
    have h2 : 2 + ((k : ℝ) + 1) * α k ≤ q k / p := by
      rw [le_div_iff₀ hp0]
      linarith only [h1']
    linarith only [h2]
  have hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    have hq₀ : 2 * p < 2 * p + p * e := by nlinarith only [hp0, he]
    obtain ⟨b_e, hb_e, _, h50⟩ := Conjectures.Tfc.Tf050 N p (2 * p + p * e) hN hp hp2 hq₀
    have hev : ∀ᶠ k in atTop, α k < b_e := hα_tend.eventually (gt_mem_nhds hb_e)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K₀, hK₀⟩ := hev
    refine ⟨K₀, fun k hk => ?_⟩
    have hα_lt_e : α k < b_e := hK₀ k hk
    have hq_lt : q k < 2 * p + p * e := by
      by_contra hge
      push Not at hge
      exact hntarget k (h50 (α k) (q k) (hα_pos k) hα_lt_e hge).2
    have hδ_lt : q k / p - 2 < e := by
      have h1 : q k / p < 2 + e := by
        rw [div_lt_iff₀ hp0]
        linarith only [hq_lt]
      linarith only [h1]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)]
    exact hδ_lt
  have hpair : ∀ k : ℕ, ∃ u₁ u₂ : TF049.X N → ℝ,
      TF049.actual N (α k) p (q k) u₁ ∧ TF049.actual N (α k) p (q k) u₂ ∧
      ¬ (TF046Ann.ρ p (q k) u₁ =ᵐ[volume] TF046Ann.ρ p (q k) u₂) := by
    intro k
    have hq_k : 2 * p < q k := by
      have h1 : (2 : ℝ) < q k / p := by linarith only [hδ_pos k]
      exact (lt_div_iff₀ hp0).mp h1
    by_contra hno
    apply hntarget k
    refine TF049.ground_unique_of_actual_rho_eq hN hp hp2 hq_k (hα_pos k) (hα_bd k) ?_
    intro u₁ u₂ hu₁ hu₂
    by_contra hne
    exact hno ⟨u₁, u₂, hu₁, hu₂, hne⟩
  choose u₁ u₂ hu₁ hu₂ hne using hpair
  exact TF054.large_t_sequence_contradiction hN hp hp2 hα_pos hα_bd hα_tend
    hδ_pos hδ_tend ht_tend hu₁ hu₂ hne
