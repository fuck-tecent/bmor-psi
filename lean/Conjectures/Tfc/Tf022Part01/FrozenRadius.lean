import Conjectures.Tfc.Tf022Part01.CenteredEdge
import Conjectures.Tfc.Tf022Part01.FieldPeak
import Conjectures.Tfc.Tf022Part01.EdgeLimit
import Conjectures.Tfc.Tf022Part01.RadiusDivergence
import Conjectures.Tfc.Tf022Part01.ScaledDensity
open TfcTf000 MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_radius {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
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
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop := by
  intro M l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  have hg' j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
  choose z v R ht hr hc hR hpos htail hgs hM' hbd using fun j => centered_ball_edge (hg' j) hp
  obtain ⟨hMt,hlt,hμ⟩ := frozen_three_limits hn ha han hp hq hqr hg
  refine ⟨z,v,R,fun j => ⟨ht j,hr j,hc j,hR j,hpos j,htail j⟩,hMt,hlt,hμ,?_⟩
  have hM j : 0<M j := (peak_ae_bound (hg' j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  let w := fun j (x : Space N) => v j (l j • x)/M j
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
end CriticalScale
