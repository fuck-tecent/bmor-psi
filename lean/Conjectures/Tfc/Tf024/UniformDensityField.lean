import Conjectures.Tfc.Tf024.FieldDifference
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem density_field_uniform {N : ℕ} (hn : 1≤N) {α M : ℝ} (ha : 0<α) (han : α<N)
    (hM : 0≤M) {f : ℕ → Profile N} {g : Profile N} (hg : Integrable g (lebesgue N))
    (hf : ∀ᶠ j in atTop, Integrable (f j) (lebesgue N))
    (hb : ∀ᶠ j in atTop, ∀ᵐ y ∂lebesgue N, ‖f j y‖≤M ∧ ‖g y‖≤M)
    (hl : Tendsto (fun j => ∫ y, |f j y-g y| ∂lebesgue N) atTop (𝓝 0)) :
    TendstoUniformly (fun j => densityPotential N α (f j)) (densityPotential N α g) atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  let A := kernelMassOne N α
  have hcont : ContinuousAt (fun d : ℝ => 2*(M*d^α*A)) 0 :=
    ((((Real.continuous_rpow_const ha.le).const_mul M).mul_const A).const_mul 2).continuousAt
  obtain ⟨r,hr,hrε⟩ := Metric.continuousAt_iff.1 hcont (ε/2) (half_pos hε)
  let d := r/2
  have hd : 0<d := half_pos hr
  have hsmall := hrε (x:=d) (by rw [dist_zero_right,Real.norm_of_nonneg hd.le]; dsimp [d]; linarith)
  have hnear : 2*(M*d^α*A)<ε/2 := by
    simp only [Real.zero_rpow ha.ne',mul_zero,zero_mul,dist_zero_right,Real.norm_eq_abs] at hsmall
    exact (le_abs_self _).trans_lt hsmall
  let C := rieszConstant N α*d^(α-(N:ℝ))
  have hl' : Tendsto (fun j => C*(∫ y, |f j y-g y| ∂lebesgue N)) atTop (𝓝 0) := by simpa using hl.const_mul C
  filter_upwards [hf,hb,hl'.eventually_lt_const (half_pos hε)] with j hj hb' hjε x
  have hbound := field_diff_bound hn ha han hd hM hj hg hb' x
  rw [dist_comm,dist_eq_norm]
  exact hbound.trans_lt (by change 2*(M*d^α*A)+C*(∫ y, |f j y-g y| ∂lebesgue N)<ε; linarith)
end HardCap
