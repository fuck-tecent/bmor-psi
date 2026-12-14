import Conjectures.Goldbach.Ogp12SmallPrimes.Sharp

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open scoped Classical nonZeroDivisors
noncomputable section

private def scaleFactor : ℝ := 4^3 * (936 * 6 * (2 * (4*2)^2)^3 * (4*2)^2)

private lemma cost_bound {T L : ℝ} {D q : ℕ} (ht : 1 ≤ T) (hd : (D : ℝ) ≤ T)
    (hq : (q : ℝ) ≤ T) (hl : 1 ≤ L) (hu : L ≤ 6*T) :
    (4 * D : ℝ)^3 * shiftCost D q L ≤ scaleFactor * T^36 := by
  have h0 := zero_lt_one.trans_le ht
  let S : ℝ := (4*T*T*(2*T))^2
  have hS : sizeBound D q ≤ S := by unfold sizeBound S;gcongr
  have hs : 0 ≤ sizeBound D q := by unfold sizeBound;positivity
  have hL := zero_lt_one.trans_le hl
  unfold shiftCost
  calc
    _ ≤ (4*T)^3 * (936 * T^2 * (6*T) * (2*T*(S*T))^3 * S) := by gcongr
    _ = _ := by unfold S scaleFactor; ring

theorem uniform_modes (k : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ (D : ℕ) [NeZero D], (D : ℝ) ≤ Real.log X^k →
      ∀ d : Ideal (𝓞 (ImagQuad D)), d ≠ 0 → (d.absNorm : ℝ) ≤ Real.log X^k →
      ∀ (χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ) (ψ : Arch (ImagQuad D) → ℂ) (L : ℝ),
        GoodMode ψ L → L ≤ 6 * Real.log X^k → ∀ ξ : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ,
        AngularRealizes χ ψ ξ → ((∃ a : 𝓞 (ImagQuad D), a ≠ 0 ∧ ψ (emb a) ≠ 1) ∨ ¬ PrincipalAt d ξ) →
        DirBound ξ (1/16) (Real.log X^(k*36+1)) := by
  obtain ⟨A,hA,hs⟩ := sharp_bound
  filter_upwards [log_large (8*scaleFactor+2*A),log_large 1] with X hX hl
  intro D _ hD d hd hq χ ψ L hψ hu ξ hξ hn
  obtain ⟨C,hC,hc⟩ := coarse hd hψ hξ hn
  have hh := sharpen (ratio_zero hC hc) (smooth_dilate hd hψ hξ)
  have hL := zero_le_one.trans hψ.one_le
  have hb : 0 ≤ (4 * D : ℝ)^3 * shiftCost D d.absNorm L := by
    unfold shiftCost sizeBound;positivity
  have hbound := hs _ (imagQuad_finrank D) ξ (hξ.norm_le hd hψ) _ hb hh
  have ht := one_le_pow₀ hl (n := k)
  have hk := cost_bound ht hD hq hψ.one_le hu
  intro N hN
  apply (hbound N hN).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ _ (k*36),pow_mul _ k 36]
  calc
    _ ≤ 8*(scaleFactor * (Real.log X^k)^36) + 2*A*(Real.log X^k)^36 := by
      apply add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 8))
      exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht)
    _ = (Real.log X^k)^36 * (8*scaleFactor+2*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

private theorem ray_envelope {K : Type} [Field K] [NumberField K]
    {d : Ideal (𝓞 K)} (hd : d ≠ 0) {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hξ : Realizes χ ξ) {P δ D : ℝ} (hp : 1 ≤ P) (hb : DirBound ξ (1/16) P)
    (hu : δ ≤ 1/16) (he : ∀ s : ℂ, 1-δ < s.re → ‖qLFunction ξ s‖ ≤ D * (‖s‖+2)) :
    Envelope ξ δ D := by
  refine ⟨qLFunction ξ, fun _ => 1, ?_,?_,?_⟩
  · intro s hs
    refine ⟨(one_mul _).symm,one_ne_zero,?_⟩
    rw [norm_one,inv_one]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  · intro s hs
    have h1 : 1 - 1/16 < s.re := by linarith
    exact ⟨qLFunction_analyticAt (by norm_num) (by norm_num) hp hb h1,
      Ray.nonzero hd hξ (by norm_num) (by norm_num) hp hb _ h1,analyticAt_const,norm_one.le⟩
  intro s hs _
  have h0 : 1 ≤ ‖s‖+2 := by linarith [norm_nonneg s]
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (he s hs)) (by linarith)
  exact (he s hs).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h0 (by decide)) hD)

lemma control_mono {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
    {C C' : ℕ → ℝ} {D D' : ℝ} (hc : ∀ i, 0 < C i) (hc' : ∀ i, C i ≤ C' i)
    (hd : 0 ≤ D) (hd' : D ≤ D') (h : InverseControl ξ C D) : InverseControl ξ C' D' := by
  obtain ⟨G,he,ha,hb⟩ := h
  refine ⟨G,he,ha,?_⟩
  intro n σ t hσ hu
  exact (hb n σ t hσ hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hc' n) hd' hd ((hc n).le.trans (hc' n))) (by positivity))

theorem inverse_family : InverseFamily := by
  intro k
  obtain ⟨A,η,hA,hη,hg⟩ := quad_growth (by norm_num : (0 : ℝ) < 1/16) (by norm_num)
    zero_lt_one le_rfl
  let δ := min η (1/16)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/16 := min_le_right ..
  have hu : δ ≤ 1/2 := by linarith
  obtain ⟨C,hC,hpair⟩ := pair_inverse (by norm_num : (0 : ℝ) < 1/16) (by norm_num)
  obtain ⟨C',hC',henv⟩ := envelope_control hδ hu
  refine ⟨1,k*36+1+1,fun n => max (C n) (C' n),fun n => (hC n).trans_le (le_max_left ..),?_⟩
  filter_upwards [uniform_modes k,log_large 4000,log_large A] with X hm hl hX
  intro D _ _ hD d hd hq χ m hm' ξ hξ
  let T := Real.log X ^ k
  let P := Real.log X ^ (k*36+1)
  have hl1 : 1 ≤ Real.log X := by linarith
  have ht : 1 ≤ T := one_le_pow₀ hl1
  have hp : 1 ≤ P := one_le_pow₀ hl1
  have hp2 : T^2 * Real.log X ≤ P := by
    unfold P
    rw [pow_succ _ (k*36),pow_mul _ k 36]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ (36 : ℕ))) (by linarith)
  have htp : T^2 ≤ P := (le_mul_of_one_le_right (sq_nonneg _) hl1).trans hp2
  have hdisc := (discriminant_le D).trans (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 4))
  have hdisc' : |(discr (ImagQuad D) : ℝ)| ≤ P := by
    apply hdisc.trans
    change 4*T ≤ P
    exact (mul_le_mul (by linarith : 4 ≤ Real.log X) (le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0))
      (zero_le_one.trans ht) (by linarith)).trans (by rw [mul_comm];exact hp2)
  have hpk : P ≤ P * Real.log X := le_mul_of_one_le_right (zero_le_one.trans hp) hl1
  have hk := imagQuad_finrank D
  have hψ := imagQuadMode_good D m
  have hn := hξ.norm_le hd hψ
  have hmodes := hm D hD d hd hq
  have hL : 1 + 2 * |(m : ℝ)| ≤ 6*T := by unfold T at *;linarith
  rw [pow_succ _ (k*36+1)]
  by_cases hzero : m = 0
  · apply control_mono hC' (fun n => le_max_right (C n) _) (zero_le_one.trans (hp.trans hpk)) le_rfl
    refine henv _ hk ξ hn (P * Real.log X) (hp.trans hpk) ?_
    by_cases hpr : PrincipalAt d ξ
    · apply principal_envelope hk hd hpr hu
      calc
        _ ≤ 6^2 * (4*T) * 3^3 * T := by gcongr
        _ = T^2 * 3888 := by ring
        _ ≤ P * Real.log X := mul_le_mul htp (by linarith) (by norm_num) (by linarith)
    have hb := hmodes χ _ _ hψ hL ξ hξ (.inr hpr)
    have hreal : Realizes χ ξ := by
      intro a ha
      simpa only [hzero,imagQuadMode,zpow_zero,mul_one] using hξ a ha
    refine ray_envelope hd hreal hp hb hδ' ?_
    intro s hs
    have h1 : 1 - η ≤ s.re := by linarith [show δ ≤ η from min_le_left ..]
    have he := hg _ hk ξ hn hp hb s h1
    rw [Real.rpow_one, ← mul_assoc, mul_comm A] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (zero_le_one.trans hp))
      (by positivity))
  obtain ⟨a,ha,hne⟩ := imagQuadMode_sq_ne_one D hzero
  have hnon : imagQuadMode D m (emb a) ≠ 1 := fun h => hne (by rw [h,one_pow])
  have hL' : 2*(1 + 2 * |(m : ℝ)|) ≤ 6*T := by
    change |(m : ℝ)| ≤ T at hm'
    linarith
  have hb := hmodes χ _ _ hψ hL ξ hξ (.inl ⟨a,ha,hnon⟩)
  have hb' := hmodes _ _ _ hψ.square hL' _ hξ.square (.inl ⟨a,ha,hne⟩)
  exact control_mono hC (fun n => le_max_left _ (C' n)) (zero_le_one.trans hp) hpk
    (hpair _ hk P hdisc' ξ (ξ*ξ) ⟨hp,hn,hξ.square.norm_le hd hψ.square,
      fun J _ => (sq (ξ J)).symm,hb,hb'⟩)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
