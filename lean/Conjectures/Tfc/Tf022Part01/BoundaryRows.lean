import Conjectures.Tfc.Tf022Part01.FieldDifference
open TfcTf000 MeasureTheory SmallSetInteraction PotentialRegularity Set Filter
open scoped Topology
namespace CriticalScale
theorem supported_row_lower {N : ℕ} (hn : 1≤N) {α K : ℝ} (ha : 0<α) (han : α<N)
    (hK : 0<K) {ρ : Profile N} (hi : Integrable ρ (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1)
    (hs : ∀ᵐ y ∂lebesgue N, K<‖y‖ → ρ y=0) {x : Space N} (hx : ‖x‖≤K) :
    rieszConstant N α*(2*K)^(α-(N:ℝ))*(∫ y, ρ y ∂lebesgue N)≤densityPotential N α ρ x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hrow := (densityPotential_clipped_error hn ha han hi (x0:=x) (R:=2) (by norm_num) zero_le_one
    (hb.mono fun y hy _ => by simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2)
    (δ:=1) zero_lt_one (by norm_num) (x:=x) (by simp)).1
  rw [←integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hrow
  have hnz : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
  filter_upwards [hs,hb,hnz] with y hy hb' hyx
  by_cases h : K<‖y‖
  · simp [hy h]
  apply mul_le_mul_of_nonneg_right _ hb'.1
  rw [rieszKernel_eq_of_ne_zero N α (sub_ne_zero.mpr hyx.symm)]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha han).le
  apply Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) _ (sub_nonpos.mpr han.le)
  linarith [norm_sub_le x y,le_of_not_gt h]

theorem peak_mass_floor {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N) :
    ∃ c : ℝ, 0<c ∧ ∀ (ρ : Profile N), Integrable ρ (lebesgue N) →
      (∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1) →
      (∃ x, 1/2 ≤ densityPotential N α ρ x) → c ≤ ∫ y, ρ y ∂lebesgue N := by
  let A := kernelMassOne N α
  let d := (1/(8*(A+1)))^(1/α)
  have hA : 0≤A := kernelMassOne_nonneg ha han
  have hden : 0<8*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (one_div_pos.mpr hden) _
  have hdα : d^α=1/(8*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (one_div_pos.mpr hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  let B := rieszConstant N α*d^(α-(N:ℝ))
  have hB : 0<B := mul_pos (rieszConstant_pos ha han) (Real.rpow_pos_of_pos hd _)
  refine ⟨(1/4)/B,div_pos (by norm_num) hB,?_⟩
  intro ρ hi hb hp
  obtain ⟨x,hx⟩ := hp
  have hnorm : ∀ᵐ y ∂lebesgue N, ‖ρ y‖≤1 ∧ ‖(0:ℝ)‖≤1 :=
    hb.mono fun y hy => by simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2
  have h := HardCap.field_diff_bound hn ha han hd zero_le_one hi (integrable_zero _ _ _) hnorm x
  have haz : (∫ y, |ρ y| ∂lebesgue N) = ∫ y, ρ y ∂lebesgue N :=
    integral_congr_ae (hb.mono fun y hy => abs_of_nonneg hy.1)
  simp only [Pi.zero_apply,sub_zero,densityPotential,mul_zero,integral_zero,Real.norm_eq_abs,hdα] at h
  have hs : 2*(1*(1/(8*(A+1)))*A)≤1/4 := by
    field_simp [hden.ne',show A+1≠0 by positivity]; linarith
  rw [haz] at h
  apply (div_le_iff₀ hB).2
  change 1/4 ≤ (∫ y, ρ y ∂lebesgue N)*B
  change |densityPotential N α ρ x|≤2*(1*(1/(8*(A+1)))*A)+B*(∫ y, ρ y ∂lebesgue N) at h
  nlinarith only [hs,h,hx,le_abs_self (densityPotential N α ρ x)]
end CriticalScale
