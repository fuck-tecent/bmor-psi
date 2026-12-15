import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect

/- The analytic inputs are from the verified exponent 29 proof. Use the
   exact half-plane Schwarz map and retain the archimedean savings. -/
noncomputable section
namespace Fermat541.HalfPlane
open Complex Filter Metric Fermat529.HalfPlane
open scoped Topology Real

lemma harnackDisk {F : ℂ → ℂ} (h : Right F) {t : ℝ} (ht : F (11 / 10) = t) :
    ‖F 1‖ ≤ 6 / 5 * t := by
  have hp : 0 < t := by
    have h' := (h (11 / 10) (by norm_num)).2
    rwa [ht, ofReal_re] at h'
  let w := fun z : ℂ => 1/2 + 3/5 * ((1+z)/(1-z))
  let g := fun z => (F (w z) - t) / (F (w z) + t)
  have hne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1-z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,mem_ball,dist_zero_right,norm_one] at hz
    exact lt_irrefl _ hz
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 / 2 < (w z).re := by
    have hn := normSq_pos.mpr (hne hz)
    rw [mem_ball,dist_zero_right] at hz
    have h₂ := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [Complex.sq_norm,normSq_apply] at h₂
    have hp' : 0 < ((1+z)/(1-z)).re := by
      rw [div_re]
      simp only [add_re,sub_re,add_im,sub_im,one_re,one_im]
      rw [←add_div]
      apply div_pos _ hn
      nlinarith
    unfold w
    rw [add_re,mul_re]
    norm_num
    linarith
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    obtain ⟨hd,hp'⟩ := h (w z) (hball hz)
    have hn : F (w z) + t ≠ 0 := by
      intro he
      have := congrArg re he
      simp only [add_re, ofReal_re, zero_re] at this
      linarith
    have hw : DifferentiableAt ℂ w z := by
      have := hne hz
      unfold w
      fun_prop (disch := assumption)
    exact (((hd.comp z hw).sub_const _).div ((hd.comp z hw).add_const _) hn).differentiableWithinAt
  have hg : g 0 = 0 := by
    have hw : w 0 = 11 / 10 := by unfold w; norm_num
    simp [g,hw,ht]
  have hm : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro z hz
    rw [hg,mem_closedBall_zero_iff]
    dsimp [g]
    rw [norm_div]
    exact div_le_one_of_le₀ (cayley (h _ (hball hz)).2 hp) (norm_nonneg _)
  have he : dist (-1/11 : ℂ) 0 = 1/11 := by
    rw [dist_zero_right,norm_div,norm_neg,norm_one]
    norm_num
  have hb := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (-1/11 : ℂ) ∈ ball 0 1 by rw [mem_ball, he]; norm_num)
  rw [he, hg, dist_zero_right] at hb
  have hn : F 1 + t ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, ofReal_re, zero_re] at this
    linarith [(h 1 (by norm_num)).2]
  unfold g at hb
  rw [show w (-1/11) = 1 by unfold w; norm_num, norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  have ha := norm_sub_norm_le (F 1) (t:ℂ)
  have hc := norm_add_le (F 1) (t:ℂ)
  rw [Complex.norm_of_nonneg hp.le] at ha hc
  linarith

open NumberField InfinitePlace

lemma psi_shift {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x + ∑ k ∈ Finset.range 16, (x + k)⁻¹ ≤ Real.log (x+16) := by
  have hs : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m he
    have h := congrArg re he
    simp at h
    linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have he := Complex.digamma_apply_add_nat hs 16
  rw [digamma_def,←ofReal_natCast,←ofReal_add,gamma_real (by positivity),
    gamma_real hx] at he
  have ha : deriv (Real.log ∘ Real.Gamma) (x+(16:ℕ)) =
      deriv (Real.log ∘ Real.Gamma) x + ∑ k ∈ Finset.range 16, (x + k)⁻¹ := by
    apply ofReal_injective
    simpa only [ofReal_add,ofReal_sum,ofReal_inv,ofReal_natCast] using he
  rw [← ha,Nat.cast_ofNat]
  exact psi_le (by positivity)

lemma arch_saving {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) :
    archTerm w (11/10) ≤ -111/100 * (w.mult : ℝ) := by
  unfold archTerm
  split
  · rename_i hr
    rw [mult_isReal ⟨w,hr⟩]
    norm_num
    have hs := psi_shift (by norm_num : (0:ℝ) < 11/10/2)
    norm_num [Finset.sum_range_succ] at hs
    have h : Real.log (11/10/2+16) - Real.log π ≤ 2 := by
      rw [←Real.log_div (by norm_num) Real.pi_ne_zero, Real.log_le_iff_le_exp (by positivity),
        div_le_iff₀ Real.pi_pos,show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
      nlinarith [Real.exp_one_gt_d9,Real.pi_gt_three,
        mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2)
          Real.pi_gt_three.le (by norm_num) (sq_nonneg _)]
    norm_num at h
    linarith
  · rename_i hr
    rw [mult_isComplex ⟨w,not_isReal_iff_isComplex.mp hr⟩]
    norm_num
    have hs := psi_shift (by norm_num : (0:ℝ) < 11/10)
    norm_num [Finset.sum_range_succ] at hs
    have h : Real.log (11/10+16) - Real.log (2*π) ≤ 1+1/100 := by
      rw [← Real.log_div (by norm_num) (by positivity), Real.log_le_iff_le_exp (by positivity),
        div_le_iff₀ (by positivity), Real.exp_add]
      exact le_trans (by norm_num) (mul_le_mul (mul_le_mul Real.exp_one_gt_d9.le
        (Real.add_one_le_exp _) (by norm_num) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num))
        (by norm_num) (by positivity))
    norm_num at h
    linarith

lemma commonSaving {K : Type} [Field K] [NumberField K] (hd : Module.finrank ℚ K = 41) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 89/2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => arch_saving (K:=K) w)
  rw [←Finset.mul_sum,←Nat.cast_sum,sum_mult_eq,hd] at h
  unfold commonArch
  norm_num at h
  linarith

def kernel41 (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((z - 1) / z) * (F z - G z) - 1 / z) / ((F z + 100) * (G z + 100))

lemma shift41 {u : ℂ} (hu : 0 < u.re) : 100 ≤ ‖u + 100‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num
  linarith

lemma shift41_ne {u : ℂ} (hu : 0 < u.re) : u + 100 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 100).trans_le (shift41 hu))

lemma separation41 {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    100 * ‖u - v‖ ≤ ‖u + 100‖ * ‖v + 100‖ := by
  have ha : ‖u - 100‖ ≤ ‖u + 100‖ := by
    simpa using cayley hu (show (0 : ℝ) < 100 by norm_num)
  have hb : ‖v - 100‖ ≤ ‖v + 100‖ := by
    simpa using cayley hv (show (0 : ℝ) < 100 by norm_num)
  have he := norm_sub_le ((u-100)*(v+100)) ((v-100)*(u+100))
  rw [show (u-100)*(v+100)-(v-100)*(u+100) = 200*(u-v) by ring,
    norm_mul,norm_mul,norm_mul] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v+100)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (u+100))]

lemma blaschke41 {z : ℂ} (hz : 1 / 2 < z.re) : ‖(z - 1) / z‖ ≤ 1 := by
  rw [norm_div]
  apply div_le_one_of_le₀ _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im]
  nlinarith

lemma kernel41_bound {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : ‖kernel41 F G z‖ ≤ 102 / 10000 := by
  have hu := (hf z hz).2
  have hv := (hg z hz).2
  have hp := mul_le_mul (shift41 hu) (shift41 hv) (by norm_num) (norm_nonneg _)
  have h1 : ‖1 / z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have h := hz.trans_le (re_le_norm z)
    rw [div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  unfold kernel41
  rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h2 := mul_le_of_le_one_left (norm_nonneg (F z - G z)) (blaschke41 hz)
  linarith [separation41 hu hv]

lemma kernel41_diff {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ (kernel41 F G) z := by
  obtain ⟨hf',hu⟩ := hf z hz
  obtain ⟨hg',hv⟩ := hg z hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have he := mul_ne_zero (shift41_ne hu) (shift41_ne hv)
  unfold kernel41
  fun_prop (disch := assumption)


theorem pole {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : u + v ≤ 166)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 166464 * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 166464 * x) * ‖kernel41 F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernel41
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shift41 (hf x hz).2) (shift41 (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke41 hz))
  have hh := transfer (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 166464))
    (kernel41_diff hf hg) (kernel41_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by norm_num : (0:ℝ) < 166464)] at hh
  have hv' : ‖kernel41 F G 1‖ = 1 / (‖F 1 + 100‖ * ‖G 1 + 100‖) := by
    simp [kernel41]
  have hp := mul_le_mul (shift41 (hf 1 (by norm_num)).2)
    (shift41 (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh
  have hsum : ‖F 1 + 100‖ + ‖G 1 + 100‖ ≤ 3992/10 := by
    have ha := norm_add_le (F 1) 100
    have hb := norm_add_le (G 1) 100
    norm_num at ha hb
    linarith [harnackDisk hf hu, harnackDisk hg hv]
  have hprod : ‖F 1 + 100‖ * ‖G 1 + 100‖ ≤ 39841 := by
    nlinarith [sq_nonneg (‖F 1 + 100‖ - ‖G 1 + 100‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  have : (408 : ℝ) ≤ Real.sqrt 166464 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith


end Fermat541.HalfPlane
end
