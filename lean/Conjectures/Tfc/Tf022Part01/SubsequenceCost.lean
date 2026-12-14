import Conjectures.Tfc.Tf022Part01.GroundMassCost
open TfcTf000 HardCap MeasureTheory Filter Topology Set
namespace CriticalScale
theorem subsequence_cost {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hp : 1<p) (hq : ∀ n, 2≤q n) (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n)) :
    ∃ (e : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun n => energy ⟨N,α,p,q (ψ n)⟩ (u (ψ n))) atTop (𝓝 e) := by
  let E := fun n => energy ⟨N,α,p,q n⟩ (u n)
  have hmem (n : ℕ) : E n∈Icc 0 (trialBound N α p) := by
    have H := ground_mass_cost (hg n) hp (hq n)
    have HA := (hg n).isAdmissible
    have hfac : 0<2*p*N/α := div_pos (mul_pos (mul_pos two_pos HA.p_pos) HA.N_pos_real) HA.alpha_pos
    have hpos : 0 ≤ massL2 (u n)+localLq (q n) (u n) := by
      exact add_nonneg (integral_nonneg fun y => sq_nonneg _) (localLq_nonneg _ _)
    exact ⟨nonneg_of_mul_nonneg_right (H ▸ hpos) hfac,trial_energy_bound (hg n) (hq n)⟩
  obtain ⟨e,_,ψ,hψ,he⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨e,ψ,hψ,he⟩
end CriticalScale
