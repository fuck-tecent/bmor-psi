import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedWeightedMomentPlancherel.Fourier
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedWeightedMomentPlancherel.Profile

namespace WeightedMoment84
open MeasureTheory Finset FourierTransform Set
open scoped FourierTransform
noncomputable section

private theorem ft_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (θ : ℝ) :
    𝓕 (f-g) θ = 𝓕 f θ - 𝓕 g θ := by
  simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff θ).mpr hf)
    ((Real.fourierIntegral_convergent_iff θ).mpr hg)

def wj (ρ : ℝ) (j : ℕ) := (Nat.choose 64 j : ℝ)*ρ^(2*(j:ℝ)-64)

private theorem weights {ρ : ℝ} (hr : 0<ρ) (x : ℝ) :
    ∑ j ∈ range 65, wj ρ j * (x^j)^2 = ρ^(-64:ℝ)*(1+(ρ*x)^2)^64 := by
  rw [add_comm 1,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw : ρ^(2*(j:ℝ)-64) = (ρ^j)^2*ρ^(-64:ℝ) := by
    rw [sub_eq_add_neg,Real.rpow_add hr,mul_comm (2:ℝ),Real.rpow_mul hr.le,Real.rpow_natCast]
    norm_num
  simp only [wj,hw,one_pow,mul_one,mul_pow]
  ring

theorem energy {n η ρ : ℝ} (hn : 0<n) (he : 0≤η) (hr : 0<ρ)
    (b c : ℝ → ℂ) (hb : Measurable b) (hc : Measurable c)
    {k l : ℝ} (hb' : ∀ u>0, ‖b u‖≤k) (hc' : ∀ u>0, ‖c u‖≤l) :
    (∑ j ∈ range 65, wj ρ j*(∫ θ : ℝ, ‖moment n η b j θ-moment n η c j θ‖^2)) =
      ρ^(-64:ℝ)*(∫ x in Ioi (1/n), (1+(ρ*x)^2)^64*‖profile n η b x-profile n η c x‖^2) := by
  let f := fun j => coeff n (profile n η b) j - coeff n (profile n η c) j
  have hs (j : ℕ) : Integrable (f j) ∧ MemLp (f j) 2 := by
    have h₁ := spaces hn he b hb hb' j
    have h₂ := spaces hn he c hc hc' j
    exact ⟨h₁.1.sub h₂.1,h₁.2.sub h₂.2⟩
  have idj (j : ℕ) : (∫ θ : ℝ, ‖moment n η b j θ-moment n η c j θ‖^2) =
      ∫ x, ‖f j x‖^2 := by
    have hft (θ : ℝ) : moment n η b j θ-moment n η c j θ = 𝓕 (f j) (-θ) := by
      rw [transform hn,transform hn,ft_sub (spaces hn he b hb hb' j).1 (spaces hn he c hc hc' j).1]
    simp_rw [hft]
    exact (integral_neg_eq_self (fun θ : ℝ => ‖𝓕 (f j) θ‖^2) volume).trans
      (plancherel (hs j).1 (hs j).2).2
  simp_rw [idj,← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => ((hs j).2.norm.integrable_sq).const_mul (wj ρ j))]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioi (1/n)
  · simp only [Set.indicator_of_mem hx]
    have xp : 0<x := (one_div_pos.mpr hn).trans hx
    have hid (j : ℕ) : ‖f j x‖^2 =
        (x^j)^2 * ‖profile n η b x-profile n η c x‖^2 := by
      simp only [f,Pi.sub_apply,coeff,Set.indicator_of_mem hx,← mul_sub,norm_mul,
        norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,mul_pow]
    simp_rw [hid,← mul_assoc]
    rw [← Finset.sum_mul,weights hr]
  · simp only [f,Pi.sub_apply,coeff,Set.indicator_of_notMem hx,sub_self,norm_zero]
    simp
end
end WeightedMoment84
