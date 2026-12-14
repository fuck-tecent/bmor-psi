import Conjectures.Tfc.Tf024.LimitInteraction
open TfcTf000 MeasureTheory Filter RadialBoundary PotentialRegularity SmallSetInteraction
open scoped Topology
namespace HardCap
theorem limit_density_tail {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) {u : Profile N} (hu : Continuous u)
    (hnn : ∀ x, 0≤u x) (hl : TendstoUniformly v u atTop) :
    Integrable (absPow p u) (lebesgue N) ∧
    Tendsto (potential ⟨N,α,p,0⟩ u) (cocompact (Space N)) (𝓝 0) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  obtain ⟨G,hG,hGv⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hbG := bound_limit_powers hp0 (ae_of_all _ fun x => hl.tendsto_at x) hGv
  have hi : Integrable (absPow p u) (lebesgue N) := hG.mono'
    ((hu.abs.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable)
    (hbG.mono fun x hx => by simpa only [absPow,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)] using hx.1)
  refine ⟨hi,densityPotential_tendsto_zero hn ha han hi ?_⟩
  obtain ⟨b,hpb,C,hC,hbound⟩ := ground_power_envelope hn ha han hp hp2 hq hg hw
  have hb : 0<b := pos_of_mul_pos_right (hn0.trans hpb) hp0.le
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hbound
  have hall := ae_all_iff.2 (fun j : ℕ => hJ (max j J) (le_max_right _ _))
  have ht : Tendsto (fun r : ℝ => (C*r^(-b))^p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using ((tendsto_rpow_neg_atTop hb).const_mul C).rpow_const (Or.inr hp0.le)
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hall] with x hx hr
  have hnorm : 0<‖x‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hux : u x≤C*‖x‖^(-b) := le_of_tendsto (hl.tendsto_at x) ((eventually_ge_atTop J).mono fun j hj =>
    by simpa only [max_eq_left hj] using hx j (norm_pos_iff.mp hnorm))
  change ‖|u x|^p‖≤ε
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hnn x)]
  exact (Real.rpow_le_rpow (hnn x) hux hp0.le).trans (hR _ ((le_max_right _ _).trans hr)).le
end HardCap
