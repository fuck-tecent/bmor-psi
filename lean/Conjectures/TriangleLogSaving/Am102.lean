import Mathlib
open MeasureTheory Filter Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap ContDiff Topology
namespace Peak102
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

private lemma base : ∃ G : 𝓢(ℝ,ℂ),
    (∀ t, 𝓕 G t = (‖𝓕 G t‖:ℂ)) ∧
    (∀ v : ℝ, 1 ≤ |v| → G v = 0) ∧
    (∀ v : ℝ, |v| ≤ 1/10 → 0 < (G v).re) ∧
    0 < ‖∫ v, G v‖ := by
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
  refine ⟨K,?_,?_,?_,?_⟩
  · intro t
    have h : conj (𝓕 f t) = 𝓕 f t := by
      rw [Real.fourier_real_eq_integral_exp_smul,←integral_conj]
      conv_rhs => rw [←integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul,smul_eq_mul,map_mul,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
      simp [f,b.neg, mul_neg,neg_mul]
    change W t = (‖W t‖:ℂ)
    rw [eq, norm_mul,← sq ‖𝓕 f t‖,←Complex.normSq_eq_norm_sq,← Complex.mul_conj,h]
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
  · intro v hv
    let r : ℝ → ℝ := fun x => b x * b (v-x)
    have hr : K v = ((∫ x : ℝ, r x : ℝ):ℂ) := by
      unfold K
      rw [SchwartzMap.convolution_apply, ←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with x
      change (b x : ℂ)*(b (v-x):ℂ)=((b x*b (v-x):ℝ):ℂ)
      rw [Complex.ofReal_mul]
    rw [hr,Complex.ofReal_re]
    have hh : Continuous r := b.continuous.mul (b.continuous.comp (show Continuous (fun x => v-x) by fun_prop))
    refine hh.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x:=0) ?_
      (fun x => mul_nonneg b.nonneg b.nonneg) ?_
    · exact b.hasCompactSupport.mul_right
    · have hb (y : ℝ) (hy : |y| ≤ 1/10) : b y ≠ 0 := by
        change y ∈ Function.support (⇑b)
        rw [b.support_eq, Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
        exact hy.trans_lt (by change (1:ℝ)/10 < 1/4; norm_num)
      unfold r
      rw [sub_zero]
      exact mul_ne_zero (hb 0 (by norm_num)) (hb _ hv)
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

def d : 𝓢(ℝ,ℂ) →L[ℂ] 𝓢(ℝ,ℂ) := SchwartzMap.derivCLM ℂ ℂ

private lemma dF (G : 𝓢(ℝ,ℂ)) (t : ℝ) : 𝓕 (d G) t = 2*π*I*(t:ℂ)* 𝓕 G t := by
  have h : ⇑(d G) = deriv G := by funext; exact SchwartzMap.derivCLM_apply ℂ _ _
  have hi : Integrable (deriv G) := by rw [← h]; exact (d G).integrable
  rw [SchwartzMap.fourier_coe,h,Real.fourier_deriv G.integrable G.differentiable hi,
    SchwartzMap.fourier_coe]
  rfl

private lemma dz (G : 𝓢(ℝ,ℂ)) (hg : ∀ v : ℝ, 1 ≤ |v| → G v = 0) (v : ℝ)
    (hv : 10 ≤ |v|) : d (d G) v = 0 := by
  have he : ⇑G =ᶠ[𝓝 v] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (by
      linarith : 1 < |v|))] with y hy
    exact hg y (le_of_lt hy)
  have he' : ⇑(d G) =ᶠ[𝓝 v] (fun _ => 0) := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    rw [d,SchwartzMap.derivCLM_apply,hy.deriv_eq,deriv_const']
  rw [d,SchwartzMap.derivCLM_apply]
  change deriv (⇑(d G)) v = 0
  rw [he'.deriv_eq,deriv_const']

private lemma weight (C : ℝ) (G : 𝓢(ℝ,ℂ)) (t : ℝ) :
    𝓕 ((C:ℂ) • G + d (d G)) t = ((C-(2*π*t)^2:ℝ):ℂ) * 𝓕 G t := by
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
  change (C:ℂ)*𝓕 G t + 𝓕 (d (d G)) t = _
  rw [dF,dF]
  push_cast
  linear_combination 4*(π:ℂ)^2*(t:ℂ)^2*(𝓕 G t)*Complex.I_sq

private lemma kernel : ∃ (R : ℝ) (W K : 𝓢(ℝ,ℂ)), 0 ≤ R ∧
    (∀ t : ℝ, R < |2*π*t| → (W t).re ≤ 0) ∧
    (∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v) ∧
    (∀ v : ℝ, 10 ≤ |v| → K v = 0) ∧
    (∀ v : ℝ, |v| ≤ 1/10 → 1 ≤ (K v).re) := by
  obtain ⟨G,hg,hz,hp,_⟩ := base
  let S := Set.Icc (-(1:ℝ)/10) (1/10)
  have hm : IsCompact S := isCompact_Icc
  obtain ⟨x,hx,hmn⟩ := hm.exists_isMinOn ⟨0,by constructor <;> norm_num⟩
    (show Continuous (fun t => (G t).re) by fun_prop).continuousOn
  have hp' : 0 < (G x).re := hp x (by
    rw [abs_le]; exact ⟨by linarith [hx.1],hx.2⟩)
  obtain ⟨D,hD⟩ := hm.exists_bound_of_continuousOn (d (d G)).continuous.continuousOn
  let A := (|D|+1)/(G x).re
  have ha : 0 < A := by unfold A; positivity
  let K := (A:ℂ) • G + d (d G)
  let W := 𝓕 K
  refine ⟨Real.sqrt A,W,K,Real.sqrt_nonneg _,?_,?_,?_,?_⟩
  · intro t ht
    have hh := pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt ha.le,sq_abs] at hh
    change (𝓕 ((A:ℂ) • G + d (d G)) t).re ≤ 0
    rw [weight,hg,←Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.le) (norm_nonneg _)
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
    simp [K,dz G hz v hv,hz v (by linarith)]
  · intro v hv
    have hv' : v ∈ S := by
      unfold S; rw [Set.mem_Icc,neg_div]; exact abs_le.mp hv
    have he : A * (G x).re = |D|+1 := div_mul_cancel₀ _ hp'.ne'
    have h1 : A * (G x).re ≤ A * (G v).re := mul_le_mul_of_nonneg_left (hmn hv') ha.le
    have h2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm (d (d G) v)).trans (hD v hv'))
    change 1 ≤ ((A:ℂ)*G v+d (d G) v).re
    simp only [
      Complex.add_re,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    linarith [le_abs_self D]

variable {n : ℕ}
def E (w b : Fin n → ℝ) := ∑ i, ∑ j, if |w i-w j| ≤ 1/10 then b i*b j else 0
def S (w : Fin n → ℝ) (a : Fin n → ℂ) (t : ℝ) := ∑ i, a i * ψ (w i) t

private lemma energy_eq (W K : 𝓢(ℝ,ℂ))
    (hw : ∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v)
    (w : Fin n → ℝ) (a : Fin n → ℂ) :
    let L := fun t => W t * (‖S w a t‖^2:ℝ)
    Integrable L ∧ (∫ t, L t) = ∑ i, ∑ j, a i * conj (a j) * K (w i-w j) := by
  intro L
  let M := fun (i j : Fin n) (t : ℝ) => a i * conj (a j) * (W t * ψ (w i-w j) t)
  have hi (i j : Fin n) : Integrable (M i j) := by
    apply Integrable.const_mul
    apply W.integrable.norm.mono' (Continuous.aestronglyMeasurable
      (W.continuous.mul (by unfold ψ; fun_prop)))
    filter_upwards with t
    simp [p_norm]
  have he : L = fun t => ∑ i, ∑ j, M i j t := by
    funext t
    unfold L
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold S
    simp only [map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,p_conj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold M
    rw [sub_eq_add_neg,p_add]
    ring
  have hj (i : Fin n) : Integrable (fun t => ∑ j, M i j t) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold M
  rw [integral_const_mul,hw]

private lemma energy_le (W K : 𝓢(ℝ,ℂ)) (R : ℝ)
    (hn : ∀ t : ℝ, R < |2*π*t| → (W t).re ≤ 0)
    (hw : ∀ v : ℝ, (∫ t : ℝ, W t * ψ v t) = K v)
    (hz : ∀ v : ℝ, 10 ≤ |v| → K v = 0)
    (hp : ∀ v : ℝ, |v| ≤ 1/10 → 1 ≤ (K v).re)
    (w b : Fin n → ℝ) (a : Fin n → ℂ) (hb : ∀ j, 0 ≤ b j)
    (hsep : ∀ i j, |w i-w j| ≤ 1/10 ∨ 10 ≤ |w i-w j|)
    (ha : ∀ i j, |w i-w j| ≤ 1/10 → a i * conj (a j) = (b i:ℂ)*b j)
    (M : ℝ) (hm : ∀ t, |2*π*t| ≤ R → ‖S w a t‖ ≤ M) :
    E w b ≤ (∫ t, ‖W t‖)*M^2 := by
  obtain ⟨hi,he⟩ := energy_eq W K hw w a
  have h : E w b ≤ (∑ i, ∑ j, a i * conj (a j) * K (w i-w j)).re := by
    unfold E
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    by_cases h : |w i-w j| ≤ 1/10
    · rw [ite_eq_left h,ha i j h,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      exact le_mul_of_one_le_right (mul_nonneg (hb _) (hb _)) (hp _ h)
    rw [ite_eq_right h,hz _ ((hsep i j).resolve_left h),mul_zero,Complex.zero_re]
  apply h.trans
  rw [← he,← integral_mul_const]
  change RCLike.re (∫ t, W t * (‖S w a t‖^2:ℝ)) ≤ _
  rw [← integral_re hi]
  apply integral_mono hi.re (W.integrable.norm.mul_const _)
  intro t
  change (W t * ((‖S w a t‖^2:ℝ):ℂ)).re ≤ ‖W t‖ * M^2
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rcases le_or_gt |2*π*t| R with hh|hh
  · exact mul_le_mul (Complex.re_le_norm _) (pow_le_pow_left₀ (norm_nonneg _) (hm _ hh) 2)
      (sq_nonneg _) (norm_nonneg _)
  exact (mul_nonpos_of_nonpos_of_nonneg (hn _ hh) (sq_nonneg _)).trans (by positivity)

private lemma nonneg (w b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) : 0 ≤ E w b := by
  unfold E
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split
  · exact mul_nonneg (hb _) (hb _)
  · exact le_rfl

private lemma mass (w b : Fin n → ℝ) (Y : ℝ) (hY : 1 ≤ Y)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, Y ≤ w i ∧ w i ≤ 2*Y)
    (hsep : ∀ i j, |w i-w j| ≤ 1/10 ∨ 10 ≤ |w i-w j|) :
    (∑ i, b i) ≤ 3*Y*Real.sqrt (E w b) := by
  let S := Finset.range (⌊2*Y⌋₊+1)
  let g := fun i => ⌊w i⌋₊
  have hg (i : Fin n) (_ : i ∈ Finset.univ) : g i ∈ S :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hw i).2))
  have h0 (i : Fin n) : 0 ≤ w i := (zero_le_one.trans hY).trans (hw i).1
  have hsub (i j : Fin n) (he : g i = g j) : |w i-w j| ≤ 1/10 := by
    rcases hsep i j with h|h
    · exact h
    have he' : (⌊w i⌋₊:ℝ) = ⌊w j⌋₊ := by exact_mod_cast he
    have hx : |w i-w j| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [Nat.floor_le (h0 i),Nat.floor_le (h0 j),
        Nat.lt_floor_add_one (w i),Nat.lt_floor_add_one (w j)]
    linarith
  rw [←Finset.sum_fiberwise_of_maps_to hg b]
  calc
    _ ≤ ∑ _ ∈ S, Real.sqrt (E w b) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      apply Real.le_sqrt_of_sq_le
      rw [sq,Finset.sum_mul_sum]
      unfold E
      simp only [Finset.sum_filter]
      refine Finset.sum_le_sum (fun i _ => ?_)
      split
      next hi =>
        refine Finset.sum_le_sum (fun j _ => ?_)
        split
        next hj => rw [ite_eq_left (hsub i j (hi.trans hj.symm))]
        next => split <;> first | exact mul_nonneg (hb _) (hb _) | exact le_rfl
      next =>
        refine Finset.sum_nonneg (fun j _ => ?_)
        split <;> first | exact mul_nonneg (hb _) (hb _) | exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp only [S,Finset.card_range,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ 2*Y by linarith)]

-- The one-sided band estimate is derived here, sharing the same window.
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
  obtain ⟨K,hw',hk,_,hk'⟩ := base
  let W := 𝓕 K
  have hw (v : ℝ) : (∫ t, W t * ψ v t) = K v := by
    have hi : 𝓕⁻ W = K := by unfold W; simp
    conv_rhs => rw [←hi]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,mul_comm (W t),ψ,mul_comm I]
    congr 3
    ring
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

private lemma local_band : ∃ A : ℝ, 0 < A ∧
    ∀ (n : ℕ) (w : Fin n → ℝ) (a : Fin n → ℂ) (Y D R B : ℝ),
    1 ≤ Y → 1 ≤ D → 0 ≤ B →
    (∀ j, Y ≤ w j ∧ w j ≤ 2*Y) →
    (∀ t : ℝ, |2*π*t| ≤ R+D → (S w a t).re ≤ B) →
    ∀ s, |2*π*s| ≤ R → ‖S w a s‖ ≤ A*(B + (∑ i, ‖a i‖)/(D*Y)) := by
  obtain ⟨A,ha,h⟩ := band 1
  refine ⟨A,ha,?_⟩
  intro n w a Y D R B hy hd hb hw hf s hs
  let z := fun i => a i * ψ (w i) s
  let v := fun i => w i/Y
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  have hv (i : Fin n) : 1 ≤ v i ∧ v i ≤ 2 :=
    ⟨(one_le_div hy').mpr (hw i).1,(div_le_iff₀ hy').mpr (hw i).2⟩
  have hp (t : ℝ) (ht : 2*π*|t| ≤ D*Y) : (V z v t).re ≤ B := by
    have he : V z v t = S w a (s+t/Y) := by
      unfold V S
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold z
      rw [mul_assoc,ψ,ψ,← Complex.exp_add,←mul_add,← Complex.ofReal_add,
        show 2*π*w i*s+2*π*v i*t = 2*π*w i*(s+t/Y) by unfold v; ring]
      rfl
    rw [he]
    apply hf
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add hs ?_)
    rw [← mul_div_assoc,abs_div,abs_of_pos hy', abs_mul,abs_of_pos (by positivity : 0<2*π)]
    exact (div_le_iff₀ hy').mpr ht
  have hh := h n z v hv (D*Y) B (one_le_mul_of_one_le_of_one_le hd hy) hb hp
  simp only [z, norm_mul, p_norm, mul_one, pow_one] at hh
  exact hh

private lemma peak : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ (n : ℕ) (w b : Fin n → ℝ) (a : Fin n → ℂ) (Y : ℝ),
    1 ≤ Y → (∀ j, Y ≤ w j ∧ w j ≤ 2*Y) → (∀ j, ‖a j‖ = b j) →
    (∀ i j, |w i-w j| ≤ 1/10 ∨ 10 ≤ |w i-w j|) →
    (∀ i j, |w i-w j| ≤ 1/10 → a i * conj (a j) = (b i:ℂ)*b j) →
    ∃ t, |2*π*t| ≤ C ∧ c*Real.sqrt (E w b) ≤ (S w a t).re := by
  obtain ⟨R,W,K,hR,hn,hw,hz,hp⟩ := kernel
  obtain ⟨A,hA,hband⟩ := local_band
  let L := ∫ t, ‖W t‖
  have hl : 0 ≤ L := integral_nonneg (fun t => norm_nonneg _)
  let c := 1/(4*A*(L+1))
  have hc : 0 < c := by unfold c; positivity
  let D := 1+3/c
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨c,R+D,hc,by linarith,?_⟩
  intro n w b a Y hy hwin hnorm hsep ha
  have hb (i : Fin n) : 0 ≤ b i := (norm_nonneg _).trans_eq (hnorm i)
  have hE := nonneg w b hb
  have hm := mass w b Y hy hb hwin hsep
  by_cases h0 : E w b = 0
  · have h : ‖S w a 0‖ ≤ 0 := by
      apply (norm_sum_le _ _).trans
      simp [p_norm,hnorm]
      simpa [h0] using hm
    rw [h0, Real.sqrt_zero,mul_zero]
    exact ⟨0, by simp; linarith, by rw [norm_le_zero_iff.mp h,Complex.zero_re]⟩
  by_contra! hh
  have hwb := hband n w a Y D R (c*Real.sqrt (E w b)) hy hd (by positivity)
    hwin (fun t ht => (hh t ht).le)
  have hy' := zero_lt_one.trans_le hy
  have hd' := zero_lt_one.trans_le hd
  have hrs : (∑ i, ‖a i‖)/(D*Y) ≤ c*Real.sqrt (E w b) := by
    simp_rw [hnorm]
    rw [div_le_iff₀ (by positivity)]
    apply hm.trans
    have hcd : 3 ≤ c*D := by unfold D; field_simp; linarith
    calc
      _ = 3 * (Y*Real.sqrt (E w b)) := by ring
      _ ≤ c*D*(Y*Real.sqrt (E w b)) := mul_le_mul_of_nonneg_right hcd (by positivity)
      _ = _ := by ring
  have hu (s : ℝ) (hs : |2*π*s| ≤ R) :
      ‖S w a s‖ ≤ Real.sqrt (E w b)/(2*(L+1)) := by
    apply (hwb s hs).trans
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hrs _) hA.le).trans_eq ?_
    unfold c
    field_simp
    ring
  have he := energy_le W K R hn hw hz hp w b a hb hsep ha _ hu
  change E w b ≤ L*(Real.sqrt (E w b)/(2*(L+1)))^2 at he
  rw [div_pow,Real.sq_sqrt hE,←mul_div_assoc,le_div_iff₀ (by positivity)] at he
  have hpos := lt_of_le_of_ne hE (Ne.symm h0)
  have hh' : L < (2*(L+1))^2 := by nlinarith [sq_nonneg L]
  nlinarith [mul_lt_mul_of_pos_left hh' hpos]

theorem result :
    let e := fun u : ℝ => Complex.exp (Complex.I*u)
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (n : ℕ) (T H : ℝ),
    0 < H → C*H ≤ T →
    ∀ (w b : Fin n → ℝ) (u : Fin n → ℂ),
    (∀ j, T ≤ w j ∧ w j ≤ 2*T ∧ 0 ≤ b j ∧ ‖u j‖ = 1) →
    (∀ i j, |w i-w j| ≤ H/10 ∨ 10*H ≤ |w i-w j|) →
    (∀ i j, |w i-w j| ≤ H/10 → u i = u j) →
    ∃ t : ℝ, |t| ≤ C/H ∧
    c*Real.sqrt (∑ i, ∑ j, if |w i-w j| ≤ H/10 then b i*b j else 0) ≤
    (∑ j, (b j:ℂ)*u j*e (w j*t)).re := by
  intro e
  obtain ⟨c,C,hc,hC,h⟩ := peak
  refine ⟨c,C,hc,hC,?_⟩
  intro n T H hH hT w b u hw hsep hu
  let v := fun j => w j/H
  let a := fun j => (b j:ℂ)*u j
  have hy : 1 ≤ T/H := hC.trans ((le_div_iff₀ hH).mpr hT)
  have hv (i : Fin n) : T/H ≤ v i ∧ v i ≤ 2*(T/H) := by
    rw [←mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (hw i).1 hH.le,div_le_div_of_nonneg_right (hw i).2.1 hH.le⟩
  have hn (i : Fin n) : ‖a i‖=b i := by
    rw [show a i=(b i:ℂ)*u i from rfl,norm_mul,(hw i).2.2.2,mul_one,
      Complex.norm_of_nonneg (hw i).2.2.1]
  have near (i j : Fin n) : |v i-v j| ≤ 1/10 ↔ |w i-w j| ≤ H/10 := by
    unfold v
    rw [←sub_div,abs_div,abs_of_pos hH,div_le_iff₀ hH,show 1/10*H=H/10 by ring]
  have hs (i j : Fin n) : |v i-v j| ≤ 1/10 ∨ 10 ≤ |v i-v j| := by
    rw [near]
    apply (hsep i j).imp_right
    unfold v
    rw [←sub_div,abs_div,abs_of_pos hH,le_div_iff₀ hH]
    exact id
  have ha (i j : Fin n) (hij : |v i-v j| ≤ 1/10) :
      a i * conj (a j) = (b i:ℂ)*b j := by
    have hz : u j * conj (u j) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,(hw j).2.2.2]
      norm_num
    unfold a
    rw [hu i j ((near _ _).mp hij),map_mul,Complex.conj_ofReal]
    linear_combination ((b i:ℂ)*b j)*hz
  obtain ⟨t,ht,he⟩ := h n v b a (T/H) hy hv hn hs ha
  refine ⟨2*π*t/H,by rw [abs_div,abs_of_pos hH]; exact div_le_div_of_nonneg_right ht hH.le,?_⟩
  have heq : S v a t = ∑ j, (b j:ℂ)*u j*e (w j*(2*π*t/H)) := by
    unfold S a
    apply Finset.sum_congr rfl
    intro j _
    rw [ψ,show 2*π*v j*t=w j*(2*π*t/H) by unfold v; ring]
  unfold E at he
  simp_rw [near] at he
  rwa [←heq]
end
 
end Peak102

theorem Conjectures.TriangleLogSaving.Am102 : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (n : ℕ) (T H : ℝ),
 0 < H → C*H ≤ T →
 ∀ (w b : Fin n → ℝ) (u : Fin n → ℂ),
 (∀ j, T ≤ w j ∧ w j ≤ 2*T ∧ 0 ≤ b j ∧ ‖u j‖ = 1) →
 (∀ i j, |w i-w j| ≤ H/10 ∨ 10*H ≤ |w i-w j|) →
 (∀ i j, |w i-w j| ≤ H/10 → u i = u j) →
 ∃ t : ℝ, |t| ≤ C/H ∧
 c*Real.sqrt (∑ i, ∑ j, if |w i-w j| ≤ H/10 then b i*b j else 0) ≤
 (∑ j, (b j:ℂ)*u j*e (w j*t)).re) := by
  exact Peak102.result
