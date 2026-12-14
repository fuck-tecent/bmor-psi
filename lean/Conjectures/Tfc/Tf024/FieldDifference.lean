import Conjectures.Tfc.Tf001.PotentialRegularity
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem clipped_diff_bound {N : ℕ} {α δ : ℝ} (ha : 0<α) (han : α<N) (hd : 0<δ)
    {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N)) (x : Space N) :
    ‖clippedPotential N α δ f x-clippedPotential N α δ g x‖ ≤
      (rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  let K := rieszConstant N α*δ^(α-(N:ℝ))
  unfold clippedPotential
  rw [←integral_sub (clippedPotential_row_integrable ha han hd hf x)
    (clippedPotential_row_integrable ha han hd hg x), ←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => norm_nonneg _
  · exact (hf.sub hg).norm.const_mul K
  · apply ae_of_all
    intro y
    dsimp only
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha han hd _) (norm_nonneg _)
theorem field_diff_bound {N : ℕ} (hn : 1≤N) {α δ M : ℝ} (ha : 0<α) (han : α<N)
    (hd : 0<δ) (hM : 0≤M) {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖f y‖≤M ∧ ‖g y‖≤M) (x : Space N) :
    ‖densityPotential N α f x-densityPotential N α g x‖ ≤
      2*(M*δ^α*kernelMassOne N α)+(rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  have he {r : Profile N} (hr : Integrable r (lebesgue N)) (hb' : ∀ᵐ y ∂lebesgue N, ‖r y‖≤M) :=
    (densityPotential_clipped_error hn ha han hr (x0:=x) (R:=2*δ) (by positivity) hM
      (hb'.mono fun _ hy _ => hy) hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have h1 := he hf (hb.mono fun _ h => h.1)
  have h2 := he hg (hb.mono fun _ h => h.2)
  have h3 := clipped_diff_bound ha han hd hf hg x
  rw [←dist_eq_norm] at h1 h2 h3 ⊢
  linarith [dist_triangle (densityPotential N α f x) (clippedPotential N α δ f x) (densityPotential N α g x),
    dist_triangle_right (clippedPotential N α δ f x) (densityPotential N α g x) (clippedPotential N α δ g x)]
end HardCap
