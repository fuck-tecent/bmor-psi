import Mathlib
open MeasureTheory Filter Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap ContDiff
namespace Positive101
noncomputable section
open Complex (I)
def ψ (v t : ℝ) := Complex.exp (I*((2*π*v*t:ℝ):ℂ))

lemma p_norm (v t : ℝ) : ‖ψ v t‖ = 1 := by simp [ψ, Complex.norm_exp]
lemma p_conj (v t : ℝ) : conj (ψ v t) = ψ (-v) t := by
  rw [ψ,ψ,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp [neg_mul,mul_neg]
lemma p_add (v w t : ℝ) : ψ (v+w) t = ψ v t * ψ w t := by
  rw [ψ,ψ,ψ,← Complex.exp_add,← mul_add,← Complex.ofReal_add]
  congr 3
  ring

lemma kernel : ∃ (W : 𝓢(ℝ,ℂ)) (K : 𝓢(ℝ,ℂ)),
    (∀ t, W t = (‖W t‖:ℂ)) ∧
    (∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v) ∧
    (∀ v : ℝ, 1 ≤ |v| → K v = 0) ∧
    0 < ‖∫ v : ℝ, K v‖ := by
  let b : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let f : ℝ → ℂ := fun t => (b t:ℂ)
  have hc : HasCompactSupport f := by
    apply b.hasCompactSupport.mono
    intro t ht h
    exact ht (by simp [f,h])
  have hd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  let g : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hd
  let K := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
  let W := 𝓕 K
  have eq (t : ℝ) : W t = (𝓕 f t) * (𝓕 f t) := by
    unfold W K
    rw [SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      SchwartzMap.fourier_coe]
    rfl
  refine ⟨W,K,?_,?_,?_,?_⟩
  · intro t
    have h : conj (𝓕 f t) = 𝓕 f t := by
      rw [Real.fourier_real_eq_integral_exp_smul,←integral_conj]
      conv_rhs => rw [←integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul,smul_eq_mul,map_mul,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
      simp [f,b.neg, mul_neg,neg_mul]
    rw [eq, norm_mul,← sq ‖𝓕 f t‖,←Complex.normSq_eq_norm_sq,← Complex.mul_conj,h]
  · intro v
    have hi : 𝓕⁻ W = K := by unfold W; simp
    conv_rhs => rw [←hi]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,mul_comm (W t),ψ,mul_comm I]
    congr 3
    ring
  · intro v hv
    unfold K
    rw [SchwartzMap.convolution_apply]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change f x * f (v-x) = 0
    have hn (t : ℝ) (ht : 1/4 ≤ |t|) : f t = 0 := by
      unfold f
      rw [b.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact ht)]
      simp
    rcases le_or_gt (1/4) |x| with h|h
    · rw [hn x h,zero_mul]
    · rw [hn (v-x) (by linarith [abs_sub_abs_le_abs_sub v x]),mul_zero]
  · have h : (∫ v : ℝ, K v) = W 0 := by
      unfold W
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
      simp
    have h₀ : 𝓕 f 0 = ((∫ t : ℝ, b t : ℝ):ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
      simp [f]
    have hp : 0 < ∫ t : ℝ, b t := b.integral_pos
    rw [h,eq,h₀]
    exact norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hp.ne') (by exact_mod_cast hp.ne'))

variable {n : ℕ}
def V (a : Fin n → ℂ) (w : Fin n → ℝ) (t : ℝ) := ∑ j, a j * ψ (w j) t

private lemma shift (K : 𝓢(ℝ,ℂ))
    (hK : ∀ v : ℝ, 1 ≤ |v| → K v = 0) (v : ℝ) (hv : 1 ≤ v) (hv' : v ≤ 2) :
    (∫ s in Set.Icc (-3:ℝ) 0, K (s+v)) = (∫ v : ℝ, K v) := by
  rw [←integral_add_right_eq_self (⇑K) v]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply hK
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with h|h
  · exact le_trans (by linarith : 1 ≤ -(t+v)) (neg_le_abs _)
  · exact le_trans (by linarith : 1 ≤ t+v) (le_abs_self _)

private lemma full_int (W : 𝓢(ℝ,ℂ)) (s : ℝ) :
    Integrable (fun t => W t * ψ s t) := by
  apply W.integrable.norm.mono' (Continuous.aestronglyMeasurable
    (W.continuous.mul (by unfold ψ; fun_prop)))
  filter_upwards with t
  simp [p_norm]

private lemma extract (W K : 𝓢(ℝ,ℂ))
    (hw : ∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v)
    (hk : ∀ v : ℝ, 1 ≤ |v| → K v = 0)
    (a : Fin n → ℂ) (w : Fin n → ℝ) (hf : ∀ j, 1 ≤ w j ∧ w j ≤ 2)
    (s : ℝ) (hs : s ≤ 0) :
    let L := fun t => W t * (2 * ((V a w t).re:ℂ)) * ψ s t
    Integrable L ∧ (∫ t, L t) = ∑ j, a j * K (s+w j) := by
  intro L
  let M := fun (j : Fin n) (t : ℝ) => a j * (W t * ψ (s+w j) t) +
    conj (a j) * (W t * ψ (s+ -w j) t)
  have hi (j : Fin n) : Integrable (M j) := ((full_int W _).const_mul _).add
    ((full_int W _).const_mul _)
  have e : L = fun t => ∑ j, M j t := by
    funext t
    have eh : 2*((V a w t).re:ℂ) = V a w t + conj (V a w t) := by
      rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    unfold L
    rw [eh]
    simp only [V, map_sum, map_mul, p_conj, ←Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold M
    rw [p_add,p_add]
    ring
  rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold M
  rw [integral_add ((full_int W _).const_mul _) ((full_int W _).const_mul _),
    integral_const_mul,integral_const_mul,hw,hw,hk (s+ -w j)
      (le_trans (by linarith [(hf j).1]) (neg_le_abs _)),mul_zero,add_zero]

private lemma moment (W K : 𝓢(ℝ,ℂ))
    (hw : ∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v)
    (hk : ∀ v : ℝ, 1 ≤ |v| → K v = 0)
    (a : Fin n → ℂ) (w : Fin n → ℝ) (hf : ∀ j, 1 ≤ w j ∧ w j ≤ 2)
    (s : ℝ) (hs : s ≤ 0)
    (hw' : ∀ t, W t = (‖W t‖ : ℂ))
    (H : ℝ → ℝ) (hH : Integrable H)
    (hb : ∀ t, 0 ≤ H t ∧ ‖W t‖ * (V a w t).re ≤ H t) :
    ‖∑ j, a j * K (s+w j)‖ ≤ 4 * ∫ t, H t := by
  let A := fun t => W t * (2*((V a w t).re:ℂ)) * ψ 0 t
  obtain ⟨hi,he⟩ := extract W K hw hk a w hf 0 le_rfl
  have hz : (∫ t, A t) = 0 := by
    refine he.trans (Finset.sum_eq_zero (fun j _ => ?_))
    rw [zero_add,hk _ ((hf j).1.trans (le_abs_self _)),mul_zero]
  have h₀ : (∫ t : ℝ, (A t).re) = 0 := by
    change (∫ t, RCLike.re (A t)) = _
    rw [integral_re hi, hz, map_zero]
  have hi' : Integrable (fun t => (A t).re) := hi.re
  obtain ⟨hj,he'⟩ := extract W K hw hk a w hf s hs
  rw [← he']
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t : ℝ, 4 * H t - (A t).re := by
      apply integral_mono hj.norm ((hH.const_mul _).sub hi')
      intro t
      change ‖W t * (2*((V a w t).re:ℂ)) * ψ s t‖ ≤ 4*H t - (A t).re
      have hA : (A t).re = ‖W t‖*(2*(V a w t).re) := by
        unfold A
        rw [hw' t]
        simp [ψ,Complex.mul_re]
      rw [hA,norm_mul,p_norm,mul_one,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_ofNat]
      rcases le_total 0 (V a w t).re with h|h
      · rw [abs_of_nonneg h]
        linarith [(hb t).2]
      · rw [abs_of_nonpos h]
        linarith [(hb t).1]
    _ = _ := by rw [integral_sub (hH.const_mul _) hi',h₀,sub_zero,integral_const_mul]

private lemma average (K : 𝓢(ℝ,ℂ))
    (hk : ∀ v : ℝ, 1 ≤ |v| → K v = 0)
    (a : Fin n → ℂ) (w : Fin n → ℝ) (hf : ∀ j, 1 ≤ w j ∧ w j ≤ 2)
    (D : ℝ) (h : ∀ s : ℝ, s ≤ 0 → ‖∑ j, a j * K (s+w j)‖ ≤ D) :
    ‖∑ j, a j‖ * ‖∫ v : ℝ, K v‖ ≤ D*3 := by
  have he : (∫ s in Set.Icc (-3:ℝ) 0, ∑ j, a j*K (s+w j)) = (∑ j, a j) * (∫ v : ℝ, K v) := by
    rw [integral_finsetSum _ (fun j _ => (show Continuous (fun t => a j * K (t+w j)) from
      (K.continuous.comp (show Continuous (fun t => t+w j) by fun_prop)).const_mul _
      ).continuousOn.integrableOn_compact isCompact_Icc),Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul,shift K hk _ (hf j).1 (hf j).2]
  rw [←norm_mul,←he]
  have hm := norm_setIntegral_le_of_norm_le_const
    (μ:=volume) (s:=Set.Icc (-3:ℝ) 0) (f:=fun s => ∑ j, a j * K (s+w j))
    isCompact_Icc.measure_lt_top (fun s hs => h s hs.2)
  simpa [Real.volume_real_Icc, show (0:ℝ) - -3=3 by ring] using hm

private lemma band (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (a : Fin n → ℂ) (w : Fin n → ℝ),
    (∀ j, 1 ≤ w j ∧ w j ≤ 2) →
    ∀ (R B : ℝ), 1 ≤ R → 0 ≤ B →
    (∀ t : ℝ, 2*π*|t| ≤ R → (V a w t).re ≤ B) →
    ‖∑ j, a j‖ ≤ C*(B+(∑ j, ‖a j‖)/R^m) := by
  obtain ⟨W,K,hw',hw,hk,hk'⟩ := kernel
  let S := fun t : ℝ => (2*π)^m * (‖t‖^m * ‖W t‖)
  have hi : Integrable S := (W.integrable_pow_mul volume m).const_mul _
  let A := |∫ t : ℝ, ‖W t‖| + |∫ t : ℝ, S t| + 1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨12*A/‖∫ v, K v‖, by positivity, ?_⟩
  intro n a w hf R B hR hB h
  let M := ∑ j, ‖a j‖
  let M' := M / R^m
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hm : 0 ≤ M' := by unfold M' M; positivity
  let H := fun t : ℝ => B * ‖W t‖ + M' * S t
  have H₀ : Integrable H := (W.integrable.norm.const_mul _).add (hi.const_mul _)
  have H₁ (t : ℝ) : 0 ≤ H t ∧ ‖W t‖ * (V a w t).re ≤ H t := by
    have ht : 0 ≤ S t := by unfold S; positivity
    unfold H
    refine ⟨by positivity,?_⟩
    by_cases hb : 2*π*|t| ≤ R
    · exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right (h t hb) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hm ht)))
    apply le_add_of_nonneg_of_le (by positivity)
    have he : (V a w t).re ≤ M := by
      apply (Complex.re_le_norm _).trans
      unfold V M
      apply (norm_sum_le _ _).trans
      simp [p_norm]
    have hr' : R^m ≤ (2*π*|t|)^m := pow_le_pow_left₀ hr.le (le_of_not_ge hb) _
    have hy : M ≤ M'*(2*π*|t|)^m := by
      calc
        _ = M'*R^m := (div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hr' hm
    apply (mul_le_mul_of_nonneg_left (he.trans hy) (norm_nonneg _)).trans_eq
    unfold S
    rw [Real.norm_eq_abs,mul_pow]
    ring
  have hK := average K hk a w hf _ (fun s hs => moment W K hw hk a w hf s hs hw' H H₀ H₁)
  have hH : (∫ t, H t) ≤ A*(B+M') := by
    have ha₁ : (∫ t, ‖W t‖) ≤ A := by
      unfold A
      linarith [le_abs_self (∫ t, ‖W t‖),abs_nonneg (∫ t, S t)]
    have ha₂ : (∫ t, S t) ≤ A := by
      unfold A
      linarith [le_abs_self (∫ t, S t),abs_nonneg (∫ t, ‖W t‖)]
    unfold H
    rw [integral_add (W.integrable.norm.const_mul _) (hi.const_mul _),
      integral_const_mul, integral_const_mul,mul_comm A,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha₁ hB) (mul_le_mul_of_nonneg_left ha₂ hm)
  change ‖∑ j, a j‖ ≤ 12*A/‖∫ v, K v‖*(B+M')
  rw [div_mul_eq_mul_div,le_div_iff₀ hk']
  exact hK.trans (by linarith)

theorem result (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    let e := fun u : ℝ => Complex.exp (I*u)
    ∀ (n : ℕ) (a : Fin n → ℂ) (w : Fin n → ℝ) (T : ℝ), 0 < T →
    (∀ j, T ≤ w j ∧ w j ≤ 2*T) →
    let F := fun t : ℝ => ∑ j, a j * e (w j*t)
    ∀ R B : ℝ, 1 ≤ R → 0 ≤ B →
    (∀ t : ℝ, |t| ≤ R/T → (F t).re ≤ B) →
    ‖F 0‖ ≤ C*(B+(∑ j, ‖a j‖)/R^m) := by
  obtain ⟨C,hC,hb⟩ := band m
  refine ⟨C,hC,?_⟩
  intro e n a w T ht hf F R B hr hB h
  have h₀ : F 0 = ∑ j, a j := by simp [F,e]
  rw [h₀]
  let v := fun j => w j/T
  have hv (j : Fin n) : 1 ≤ v j ∧ v j ≤ 2 :=
    ⟨(one_le_div ht).mpr (hf j).1,(div_le_iff₀ ht).mpr (hf j).2⟩
  apply hb n a v hv R B hr hB
  intro t h₁
  have h₂ : |2*π*t/T| ≤ R/T := by
    rw [abs_div,abs_of_pos ht,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact div_le_div_of_nonneg_right h₁ ht.le
  have eq : V a v t = F (2*π*t/T) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ψ,show 2*π*v j*t = w j*(2*π*t/T) by unfold v; ring]
  rw [eq]
  exact h _ h₂
end
 
end Positive101

theorem Conjectures.TriangleLogSaving.Am101 : (open MeasureTheory in
open scoped Classical in
∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ (n : ℕ) (a : Fin n → ℂ) (w : Fin n → ℝ) (T : ℝ), 0 < T →
 (∀ j, T ≤ w j ∧ w j ≤ 2*T) →
 let F := fun t : ℝ => ∑ j, a j * e (w j*t)

 ∀ R B : ℝ, 1 ≤ R → 0 ≤ B →
 (∀ t : ℝ, |t| ≤ R/T → (F t).re ≤ B) →
 ‖F 0‖ ≤ C*(B+(∑ j, ‖a j‖)/R^m)) := by
  exact Positive101.result
