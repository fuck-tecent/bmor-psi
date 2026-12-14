import Conjectures.Tfc.Tf022Part01.FrozenEnergyCeiling
import Conjectures.Tfc.Tf022Part01.ScaledNoLoss
import Conjectures.Tfc.Tf022Part01.DoubleStrong
import Conjectures.Tfc.Tf022Part01.SubsequenceCost
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_strong_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ),
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop ∧
        (∀ x, 0<W x) ∧
        Integrable (fun y => (W y)^(2*N/((N:ℝ)-α))) (lebesgue N) ∧
        (∀ x, W x=densityPotential N α (fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α))) x) ∧
        let r := 2*N*p/((N:ℝ)+α)
        let t := 2*N/((N:ℝ)+α)
        let b := fun x => (W x)^((r-p)⁻¹)
        let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
        Tendsto (fun n => eLpNorm (fun x => w n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => (w n x)^p-(b x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => (q (φ n)-r)*Real.log (M (φ n))) atTop (𝓝 0) := by
  intro M l
  obtain ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,hposW,hIW,hEq,hceil⟩ := frozen_energy_ceiling hn ha han hp hq hqr hg
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1

  obtain ⟨e,ψ,hψ,he⟩ := subsequence_cost (by linarith : 1<p) (fun n => ((hp.trans hpr).trans (hqr (φ n))).le) (fun n => hgs (φ n))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hcost := hceil σ e hσ he
  have reindex {F : ℕ → Profile N} {f : Profile N} (h : TendstoLocallyUniformly F f atTop) :
      TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
    intro U hU x
    obtain ⟨S,hS,h₁⟩ := h U hU x
    exact ⟨S,hS,hψ.tendsto_atTop.eventually h₁⟩
  refine ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,σ,hσ,h0,reindex hV,reindex hw,hposW,hIW,hEq,?_⟩
  let w := fun n x => v (σ n) (l (σ n) • x)/M (σ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (σ n)) (hv (σ n)).2.2.2.1 (hv (σ n)).2.2.2.2.2 (hl (σ n)) (ae_of_all _ (hcap _)) (hM (σ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    (reindex hw).tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hσ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (σ n)) hp (hvgs (σ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩

  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := (limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl).1
  have hbpos x : 0<b x := Real.rpow_pos_of_pos (hposW x) _
  have Jpos : 0<localLq r b := by
    letI : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpp x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hbpos x).ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro hh
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpp x).le) hbi).mp hh.symm).exists
    exact (hpp x).ne' hx
  have hm' n : AEStronglyMeasurable (w n) (lebesgue N) :=
    ((hvgs (σ n)).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl (σ n)).ne')).aemeasurable.div_const _ |>.aestronglyMeasurable
  have hi n : Integrable (absPow r (w n)) (lebesgue N) := by
    apply (H n).mono' ((hm' n).aemeasurable.abs.pow_const r).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hbw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hbw n x).1 (hbw n x).2 (by linarith) hpr.le
  have henergy j : energy (a j) (u j)=energy (a j) (v j) := by
    have htr : v j =ᵐ[lebesgue N] TfcTf000.translate (-(z j)) (u j) := by
      change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
      simpa only [sub_neg_eq_add] using (hv j).1
    exact ((energy_congr_ae (params:=a j) htr).trans (energy_translate _ _ _)).symm
  have hve : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) :=
    he.congr' (Eventually.of_forall fun n => henergy (σ n))
  obtain ⟨hmom,hlog⟩ := scaled_no_loss hn0 ha (by linarith : 1<p) (r:=r) rfl (hp.trans hpr)
    (fun n => hqr (σ n)) (fun n => hM (σ n)) (hMt.comp hσ.tendsto_atTop) (fun n => hvgs (σ n)) Jpos hbi hve hcost hi hwl
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  have ht : 1≤t := by dsimp [t]; rw [le_div_iff₀ hs]; linarith
  have hpt : p*t=r := by dsimp [t,r]; ring
  obtain ⟨h₁,h₂⟩ := double_strong (by linarith : 1≤r) ht (by linarith : 0<p) hpt hm' hbc.aestronglyMeasurable hi hbi
    (fun n x => (hbw n x).1) (fun x => (hbpos x).le) hwl hmom
  exact ⟨h₁,h₂,hlog⟩
end CriticalScale
