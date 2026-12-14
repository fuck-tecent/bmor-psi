import Conjectures.Goldbach.Ogp12SmallPrimes.Rescale
import Conjectures.Goldbach.Ogp12SmallPrimes.Principal

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open scoped Classical nonZeroDivisors Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

lemma coarse {d : Ideal (𝓞 K)} (hd : d ≠ 0) {χ : MulChar (𝓞 K ⧸ d) ℂ}
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) (hξ : AngularRealizes χ ψ ξ)
    (hn : (∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) ∨ ¬ PrincipalAt d ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ DirBound ξ (saving K) C := by
  by_cases ht : χ ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1
  · obtain ⟨C,k,hC,hbound⟩ := angular_dir_bound K
    have hc := zero_le_one.trans hC
    have hl := zero_le_one.trans hψ.one_le
    exact ⟨C*L*(d.absNorm:ℝ)^k,by positivity,hbound d hd χ hψ ht ξ hξ⟩
  obtain ⟨hχ,hmode⟩ := not_or.mp ht
  have hnp := hn.resolve_left hmode
  have hr : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ := by
    intro a ha
    have hm : ψ (emb a) = 1 := not_ne_iff.mp fun h => hmode ⟨a,ha,h⟩
    rw [hξ a ha,hm,mul_one,not_ne_iff.mp hχ]
  obtain ⟨ρ,hρ⟩ := principal_descent hd hr
  have he (J : Ideal (𝓞 K)) (hj : J ≠ 0) : ξ J = if IsCoprime J d then idealTwist ρ J else 0 := by
    split
    · exact (hρ _ ((hr.support hj).mpr ‹_›)).symm
    · exact not_ne_iff.mp fun h => ‹¬ IsCoprime J d› ((hr.support hj).mp h)
  have hρ' : ρ ≠ 1 := by
    rintro rfl
    exact hnp fun J hj => by rw [he J hj,idealTwist_apply _ hj,MonoidHom.one_apply]
  obtain ⟨C,hC,hest⟩ := class_dir_bound K
  have hc := zero_le_one.trans hC
  exact ⟨C * (idealDivisors d).card,by positivity,dir_bound_restrict hd ((saving_bounds K).2.trans (by norm_num)) hc
    (norm_idealTwist ρ) (hest ρ hρ') he⟩

lemma ratio_zero {C : ℝ} (hC : 0 ≤ C) (hb : DirBound ξ (saving K) C) :
    Tendsto (smRatio ξ) atTop (𝓝 0) := by
  have hδ := saving_bounds K
  have ht := (tendsto_rpow_neg_atTop hδ.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : Tendsto (fun N : ℕ => C * (N : ℝ)^(-saving K)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht.const_mul C
  apply squeeze_zero_norm' _ ht'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm (n : ℕ) (h : n ∈ range N) : ‖qDirSum ξ n‖ ≤ C * (N : ℝ)^(1-saving K) := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · rw [qDirSum_eq_sum_qDirCoeff,Icc_eq_empty_of_lt (by decide),sum_empty,norm_zero]; positivity
    exact (hb n hp).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (mem_range.mp h).le) (by linarith [hδ.2])) hC)
  have hs := (norm_sum_le _ _).trans (sum_le_sum hterm)
  rw [← sm_partial,norm_mul,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul] at hs
  have hsm := (mul_le_mul_iff_right₀ hn).mp hs
  rw [smRatio,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  refine hsm.trans_eq ?_
  rw [mul_assoc,show 1 - saving K = -saving K + 1 by ring,Real.rpow_add hn,Real.rpow_one]

theorem sharpen {B : ℝ} (ht : Tendsto (smRatio ξ) atTop (𝓝 0))
    (hd : ∃ m : ℕ, 1 ≤ m ∧ ∀ a N : ℕ, 1 ≤ a → 1 ≤ N → m ∣ a - 1 →
      ‖smCount ξ (a^2*N) - (a : ℂ)^2 * smCount ξ N‖ ≤
        (a : ℝ)^2 * (B * (N : ℝ)^(3/4 : ℝ))) : SmError ξ (1/4) B 0 := by
  obtain ⟨m,hm,h⟩ := hd
  intro N hN
  let a := fun k : ℕ => m*k+1
  have ha (k : ℕ) : 1 ≤ a k := Nat.le_add_left 1 _
  have hinf : Tendsto (fun k => a k ^ 2 * N) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => k) ?_ tendsto_id
    intro k
    have hk : k ≤ a k := (Nat.le_mul_of_pos_left k hm).trans (Nat.le_add_right _ _)
    exact hk.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ hN))
  have hl := (((ht.comp hinf).mul_const (N : ℂ)).sub_const (smCount ξ N)).norm
  rw [zero_mul,zero_sub,norm_neg] at hl
  rw [mul_zero,sub_zero,show (1:ℝ)-1/4 = 3/4 by norm_num]
  apply le_of_tendsto hl
  filter_upwards with k
  have hap : 0 < a k := ha k
  have hN0 : 0 < N := hN
  have he : smRatio ξ (a k ^ 2 * N) * (N : ℂ) - smCount ξ N =
      (smCount ξ (a k ^ 2 * N) - (a k : ℂ)^2 * smCount ξ N) / (a k : ℂ)^2 := by
    rw [smRatio,Nat.cast_mul,Nat.cast_pow,← div_div,div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr hN0.ne'),sub_div,mul_div_cancel_left₀ _
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hap.ne'))]
  dsimp only [Function.comp_apply]
  rw [he,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ ((a k : ℝ)^2)]
  exact h _ N hap hN (by simp [a])

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
