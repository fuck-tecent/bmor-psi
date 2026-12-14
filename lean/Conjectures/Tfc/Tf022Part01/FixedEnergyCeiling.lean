import Conjectures.Tfc.Tf022Part01.FixedProfileCompact
import Conjectures.Tfc.Tf022Part01.GroundLimitCost
import Conjectures.Tfc.Tf022Part01.LimitMoment
import Conjectures.Tfc.Tf022Part01.CriticalRowsIntegrable
import Conjectures.Tfc.Tf022Part01.FrozenProfileCompact
import Conjectures.Tfc.Tf022Part01.CriticalRowPassage
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem fixed_energy_ceiling {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α);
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
        (∀ (σ : ℕ → ℕ) (e : ℝ), StrictMono σ →
          Tendsto (fun n => energy ⟨N,α,p,q (σ n)⟩ (u (σ n))) atTop (𝓝 e) →
          e≤α/(2*N*p)*localLq (2*N*p/((N:ℝ)+α)) (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹))) := by
  intro M l
  obtain ⟨hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw⟩ := fixed_profile_compact hn ha han hp hq hqr hg z v R hwit
  refine ⟨hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,?_⟩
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
  let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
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
    (density_inputs (hvgs (φ n)) (hv (φ n)).2.2.2.1 (hv (φ n)).2.2.2.2.2 (hl (φ n)) (ae_of_all _ (hcap _)) (hM (φ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    hw.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hvl x : Tendsto (fun n => densityPotential N α (absPow p (w n)) x) atTop (𝓝 (W x)) :=
    hV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hnW x : 0≤W x := ge_of_tendsto (hvl x) (Eventually.of_forall fun n => integral_nonneg fun y =>
    mul_nonneg (rieszKernel_nonneg ha haN (x-y)) (Real.rpow_nonneg (abs_nonneg (w n y)) p))
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hφ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (φ n)) hp (hvgs (φ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩
  have hmw n {x y : Space N} (hy : ‖x‖≤‖y‖) : w n y≤w n x := by
    apply div_le_div_of_nonneg_right _ (hM _).le
    apply hm
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left hy (norm_nonneg (l (φ n)))
  have hE : (r-p)⁻¹*p=((N:ℝ)+α)/((N:ℝ)-α) := by
    have he : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
    rw [he]; field_simp [sub_ne_zero.mpr haN.ne',show p≠0 by linarith] <;> ring
  have heq : absPow p b=fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^p=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hE]
  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl
  have hEr : (r-p)⁻¹*r=2*N/((N:ℝ)-α) := by
    have hplus : (r-p)⁻¹*r=1+(r-p)⁻¹*p := by
      have he := inv_mul_cancel₀ (sub_pos.mpr hpr).ne'
      linear_combination he
    rw [hplus,hE]; field_simp [sub_ne_zero.mpr haN.ne']; ring
  have hcrit : absPow r b=fun y => (W y)^(2*N/((N:ℝ)-α)) := by
    funext y
    change |(W y)^((r-p)⁻¹)|^r=_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnW y) _),←Real.rpow_mul (hnW y),hEr]
  have hrow x := critical_row_passage hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have hInt x := critical_row_integrable hn ha haN (by linarith : 0<p) (r:=r) rfl hbw (fun n _ _ h => hmw n h) H hB hwl x
  have heqn x := tendsto_nhds_unique (hvl x) (hrow x)
  have hstrict (x : Space N) : 0<W x := by
    apply lt_of_le_of_ne (hnW x)
    intro hx
    have hz : densityPotential N α (absPow p b) x=0 := (heqn x).symm.trans hx.symm
    have hnn' y : 0≤rieszKernel N α (x-y)*absPow p b y :=
      mul_nonneg (rieszKernel_nonneg ha haN _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn') (hInt x)).1 hz
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    have hne : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
    have hbad : b =ᵐ[(volume : Measure (Space N))] fun _ => 0 := by
      filter_upwards [hzero,hne] with y hy hxy
      by_contra hny
      exact (mul_pos (rieszKernel_pos_of_ne_zero ha haN (sub_ne_zero.mpr hxy.symm))
        (Real.rpow_pos_of_pos (abs_pos.mpr hny) p)).ne' hy
    have hc := congrFun (Measure.eq_of_ae_eq hbad hbc continuous_const) 0
    simpa [b,h0] using hc
  refine ⟨hstrict,hcrit ▸ hbi.1,fun x => heq ▸ heqn x,?_⟩
  intro σ e hσ he
  have hb' x : 0<b x ∧ b x≤1 := ⟨Real.rpow_pos_of_pos (hstrict x) _,le_of_tendsto (hwl x) (Eventually.of_forall fun n => (hbw n x).2)⟩
  have hP x : W x=b x^(r-p) := (Real.rpow_inv_rpow (hnW x) (sub_pos.mpr hpr).ne').symm
  exact ground_limit_cost hn ha haN (by linarith : 0<p) (hp.trans hpr) rfl (hq.comp hσ.tendsto_atTop)
    (fun n => hqr (σ n)) (fun n => hgs (σ n)) he hbc hb' hbi.1 hInt heqn hP
end CriticalScale
