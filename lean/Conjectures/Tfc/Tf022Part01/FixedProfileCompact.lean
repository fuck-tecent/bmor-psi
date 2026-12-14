import Conjectures.Tfc.Tf022Part01.CenteredWitness
import Conjectures.Tfc.Tf022Part01.PointwiseInterior
import Conjectures.Tfc.Tf022Part01.ProfileRecovery
import Conjectures.Tfc.Tf022Part01.CenteredFloor
import Conjectures.Tfc.Tf022Part01.CenterFieldValue
import Conjectures.Tfc.Tf022Part01.GroundFieldCompact
import Conjectures.Tfc.Tf022Part01.FrozenRadius
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem fixed_profile_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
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
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop := by
  intro M l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  have hg' j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
  have ht (j : ℕ) := (hwit j).1
  have hr (j : ℕ) := (hwit j).2.1
  have hc (j : ℕ) := (hwit j).2.2.1
  have hR (j : ℕ) := (hwit j).2.2.2.1
  have hpos (j : ℕ) := (hwit j).2.2.2.2.1
  have htail (j : ℕ) := (hwit j).2.2.2.2.2.1
  have hgs (j : ℕ) := (hwit j).2.2.2.2.2.2.1
  have hM' (j : ℕ) := (hwit j).2.2.2.2.2.2.2.1
  have hbd (j : ℕ) := (hwit j).2.2.2.2.2.2.2.2.1
  have hfloor (j : ℕ) := (hwit j).2.2.2.2.2.2.2.2.2
  obtain ⟨hMt,hlt,hμ⟩ := frozen_three_limits hn ha han hp hq hqr hg
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hMt.eventually_ge_atTop 1)
  let k (n : ℕ) := J+n
  have hk (n : ℕ) : 1≤essSup (v (k n)) (lebesgue N) := by
    rw [hM' (k n)]
    exact hJ _ (Nat.le_add_right _ _)
  obtain ⟨W,ψ,hψ,hW⟩ := ground_field_compact hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
    (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk
  have hM j : 0<M j := (peak_ae_bound (hg' j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  let w := fun j (x : Space N) => v j (l j • x)/M j
  have hRad : Tendsto (fun j => R j/l j) atTop atTop := by
    let ρ := fun j => absPow p (w j)
    have hcap j : ∀ᵐ x ∂lebesgue N, v j x≤M j := by
      rw [show M j=essSup (v j) (lebesgue N) from (hM' j).symm]
      exact (peak_ae_bound (hgs j)).1
    have hdata j := density_inputs (a:=a j) (hgs j) (hR j) (htail j) (hl j) (hcap j) (hM j)
    have hpeak j : ∃ x, 1/2≤potential (a j) (w j) x := by
      have H := peak_field_floor (a:=a j) (hgs j)
      dsimp only at H
      rw [hM' j] at H; exact H
    letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    choose y hy using fun j => exists_norm_eq (Space N) (hR j).le
    let x := fun j => (l j)⁻¹ • y j
    have hx j : ‖x j‖=R j/l j := by
      simp only [x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hl j)).le,hy,div_eq_mul_inv,mul_comm]
    apply radius_diverges_of_edge hn ha haN (ρ:=ρ) (fun j => (hdata j).1) (fun j => (hdata j).2.1)
      hpeak (fun j => ae_of_all _ (hdata j).2.2) hx
    have hpr : p<2*N*p/((N:ℝ)+α) := by
      rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    apply (edge_field_tends_zero hp hpr hq hMt).congr'
    refine Eventually.of_forall fun j => ?_
    change _=potential (a j) (w j) (x j)
    rw [show potential (a j) (w j) (x j)=(M j)^(p-q j)*potential (a j) (v j) (l j • x j) from
      peak_scale_field (a j) (v j) (hM j) ha (x j)]
    have hxy : l j • x j=y j := by dsimp only [x]; rw [smul_smul,mul_inv_cancel₀ (hl j).ne',one_smul]
    rw [hxy,hbd j (y j) (hy j)]
  let V := fun n => densityPotential N α (scaledSource α p (q (k n)) (v (k n)))
  have hvcont (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr fun x₀ => by
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨d,hd,h⟩ := ground_field_rows hn ha haN hp rfl (fun n => q (k n)) (fun n => v (k n))
      (fun n => hqr (k n)) (fun n => hgs (k n)) (fun n => ⟨_,hR (k n),htail (k n)⟩) hk x₀ he
    exact ⟨d,hd,fun x hx => h x hx n⟩
  refine ⟨fun j => ⟨ht j,hr j,hc j,hR j,hpos j,htail j⟩,hMt,hlt,hμ,hRad,W,k ∘ ψ,
    (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ,?_,?_,?_⟩
  · have hv0 (n : ℕ) : V n 0=(M (k n))^(2-q (k n))+1 := by
      have h0 : v (k n) 0=essSup (v (k n)) (lebesgue N) := (hc (k n)).trans (hM' (k n)).symm
      have hh := center_field_value (hgs (k n)) h0 (hr (k n)) (hvcont n).continuousAt
      change V n 0=(essSup (v (k n)) (lebesgue N))^(2-q (k n))+1 at hh
      rw [hM' (k n)] at hh
      exact hh
    have hpoint : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (W 0)) :=
      hW.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : Space N))
    have hφ : StrictMono (k ∘ ψ) := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    have hlim : Tendsto (fun n => V (ψ n) 0) atTop (𝓝 (0+1 : ℝ)) := by
      simp_rw [hv0]
      exact (hμ.comp hφ.tendsto_atTop).add_const 1
    simpa only [zero_add] using tendsto_nhds_unique hpoint hlim
  · have heq (j : ℕ) : essSup (v j) (lebesgue N)=essSup (u j) (lebesgue N) := hM' j
    simpa only [Function.comp_def,scaledSource,heq,hM',M,l] using hW
  · let φ := k ∘ ψ
    have hφ : StrictMono φ := (show StrictMono k from fun a b h => Nat.add_lt_add_left h J).comp hψ
    let r := 2*N*p/((N:ℝ)+α)
    have hpr : p<r := by
      dsimp [r]; rw [lt_div_iff₀ (add_pos hn0 ha)]
      nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
    have hnon j x : 0≤w j x := by
      apply div_nonneg _ (hM j).le
      by_cases h : ‖l j • x‖<R j
      · exact (hpos j _ h).le
      · rw [htail j _ (le_of_not_gt h)]
    have hcmp n : ∀ x, ‖x‖<R (φ n)/l (φ n) → (w (φ n) x)^(q (φ n)-p)≤V (ψ n) x ∧
        V (ψ n) x≤(w (φ n) x)^(q (φ n)-p)+interiorError (M (φ n)) p (q (φ n)) := by
      let j := φ n
      have h0 : v j 0=essSup (v j) (lebesgue N) := (hc j).trans (hM' j).symm
      have h := interior_error (hgs j) hp (hR j) h0 (hr j) (hpos j) (htail j) (hfloor j) (hvcont (ψ n))
      have hEq : V (ψ n)=potential (a j) (w j) := by
        change densityPotential N α (scaledSource α p (q j) (v j))=_
        unfold scaledSource
        rw [hM' j]; rfl
      rw [hEq]
      dsimp only at h
      rw [hM' j] at h
      exact h
    exact recover_profile W.continuous hW (fun n => hnon (φ n)) ((hq.sub_const p).comp hφ.tendsto_atTop)
      (sub_pos.mpr hpr) (fun n => sub_pos.mpr (hpr.trans (hqr (φ n)))) (hRad.comp hφ.tendsto_atTop)
      ((error_tendsto hp hpr hq hMt).comp hφ.tendsto_atTop) hcmp
end CriticalScale
