import Conjectures.Tfc.Tf024.CappedRecovery
open MeasureTheory Filter TfcTf000
open scoped Topology
namespace HardCap
theorem limit_minimality {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) {e : ℝ}
    (he : Tendsto (fun j => energy ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 e))
    {w : Profile N} (hw : MemLp w 2 (lebesgue N)) (hc : ∀ᵐ x ∂lebesgue N, |w x|≤1)
    (hnz : NonzeroAE w) (hbal : (N:ℝ)*massL2 w/2-((N:ℝ)+α)*interaction ⟨N,α,p,0⟩ w/(2*p)=0) :
    e ≤ massL2 w/2-interaction ⟨N,α,p,0⟩ w/(2*p) := by
  let D := interaction ⟨N,α,p,0⟩ w
  have hh := (hg 0).isAdmissible
  have hn : 0<(N:ℝ) := by exact_mod_cast hh.N_pos
  have ha : 0<α := hh.alpha_pos
  have hp : 0<p := hh.p_pos
  have hp' : 2*p≠0 := by positivity
  have hs := add_pos hn ha
  have had : AdmissibleFunction ⟨N,α,p,2⟩ w := ⟨hw,(capped_power hw hc (le_refl (2:ℝ))).1⟩
  have hA := had.massL2_pos hnz
  have hb : (N:ℝ)*massL2 w/2*(2*p)=((N:ℝ)+α)*D := (eq_div_iff hp').mp (sub_eq_zero.mp hbal)
  have hD : 0<D := pos_of_mul_pos_right (hb ▸ (mul_pos (div_pos (mul_pos hn hA) two_pos) (mul_pos two_pos hp))) hs.le
  have ht : Tendsto (fun j => localLq (q j) w/q j) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=massL2 w)).div_atTop hq)
    · filter_upwards [hq.eventually_ge_atTop 2] with j hj
      exact div_nonneg (localLq_nonneg _ _) (by linarith)
    · filter_upwards [hq.eventually_ge_atTop 2] with j hj
      exact div_le_div_of_nonneg_right (capped_power hw hc hj).2 (by linarith)
  have hl : Tendsto (fun j => localEnergy ⟨N,α,p,q j⟩ w) atTop (𝓝 (massL2 w/2)) := by
    simpa only [localEnergy,add_zero] using ht.const_add (massL2 w/2)
  apply le_of_tendsto_of_tendsto he (restored_limit hn ha hp hA hbal hl)
  filter_upwards [hq.eventually_ge_atTop 2] with j hj
  have hw' : AdmissibleFunction ⟨N,α,p,q j⟩ w := ⟨hw,(capped_power hw hc hj).1⟩
  exact ground_le_restored_energy (hg j) w hw' hnz (hw'.localEnergy_pos (hg j).isAdmissible hnz) hD
end HardCap
