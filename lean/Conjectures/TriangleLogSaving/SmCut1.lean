import Mathlib

section
open Filter
open scoped Topology
noncomputable section
namespace SM1

def C₀ (p:ℂ) : ℂ :=
  if p = 1 / 4 ∨ p = 3 / 4 then (1 / 2 : ℂ) else
    Complex.cos (2 * (Real.pi : ℂ) * (p ^ 2 - p - 1 / 16)) /
    Complex.cos (2 * (Real.pi : ℂ) * p)

private def numerator (z : ℂ) := Complex.cos (2 * (Real.pi : ℂ) * (z ^ 2 - z - 1 / 16))
private def denominator (z : ℂ) := Complex.cos (2 * (Real.pi : ℂ) * z)

private lemma zeros_of_den {p : ℂ} (hp : p.re ∈ Set.Icc (0:ℝ) 1 ∨ p.im ≠ 0)
    (h : denominator p = 0) : p = 1 / 4 ∨ p = 3 / 4 := by
  obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : p = (2*(k:ℂ)+1)/4 := by
    apply mul_left_cancel₀ (show (2:ℂ)*Real.pi ≠ 0 from mul_ne_zero (by norm_num) hπ)
    rw [hk]; ring
  have hi : p.im = 0 := by rw [hq]; norm_num [Complex.div_ofNat_im]
  have hr := hp.resolve_right (not_not.mpr hi)
  have hre : p.re = (2*(k:ℝ)+1)/4 := by rw [hq];norm_num [Complex.div_ofNat_re]
  have hk0 : 0 ≤ k := by
    by_contra! h'
    have h'' : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith [hr.1]
  have hk1 : k ≤ 1 := by
    by_contra! h'
    have h'' : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith [hr.2]
  rcases (show k = 0 ∨ k = 1 by omega) with h|h
  · left; rw [hq,h];norm_num
  · right;rw [hq,h];norm_num

private lemma calc_sing (p : ℂ) (hp : p = 1 / 4 ∨ p = 3 / 4) :
    numerator p = 0 ∧ denominator p = 0 ∧ deriv denominator p ≠ 0 ∧
    deriv numerator p / deriv denominator p = 1 / 2 := by
  have he : 2 * (Real.pi:ℂ) * (p^2-p-1/16) = -((Real.pi:ℂ)/2) := by
    rcases hp with h|h <;> rw [h] <;> ring
  have hN : HasDerivAt numerator (2*(Real.pi:ℂ)*(2*p-1)) p := by
    have h₁ := (((((hasDerivAt_id' p).pow 2).sub (hasDerivAt_id' p)).sub_const (1/16:ℂ)).const_mul
      (2*(Real.pi:ℂ))).ccos
    simp only [Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one, he,Complex.sin_neg,
      Complex.sin_pi_div_two,neg_neg,one_mul] at h₁
    exact h₁
  have hD : HasDerivAt denominator (-Complex.sin (2 * (Real.pi:ℂ) * p) * (2*(Real.pi:ℂ))) p := by
    have hd := ((hasDerivAt_id' p).const_mul (2*(Real.pi:ℂ))).ccos
    rw [mul_one] at hd
    exact hd
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨by rw [numerator,he,Complex.cos_neg,Complex.cos_pi_div_two],?_⟩
  rw [denominator,hN.deriv,hD.deriv]
  rcases hp with hp|hp
  · rw [hp,show 2*(Real.pi:ℂ)*(1/4)=(Real.pi:ℂ)/2 by ring,
      Complex.cos_pi_div_two,Complex.sin_pi_div_two]
    refine ⟨rfl,by simp [hπ],?_⟩
    field_simp
    ring
  · rw [hp,show 2*(Real.pi:ℂ)*(3/4)=(Real.pi:ℂ)/2+Real.pi by ring,
      Complex.cos_add_pi,Complex.sin_add_pi,Complex.cos_pi_div_two,Complex.sin_pi_div_two]
    refine ⟨neg_zero,by simp [hπ],?_⟩
    field_simp
    ring

private lemma avoid5 (p a : ℂ) : ∀ᶠ z in 𝓝 p, z = a → p = a := by
  by_cases h : p = a
  · exact Eventually.of_forall (fun _ _ => h)
  · filter_upwards [isOpen_ne.mem_nhds h] with z hz
    exact fun he => False.elim (hz he)

theorem analytic_C₀ (p : ℂ) (hp : p.re ∈ Set.Icc (0:ℝ) 1 ∨ p.im ≠ 0) :
    AnalyticAt ℂ C₀ p := by
  have hn : AnalyticAt ℂ numerator p :=
    (show Differentiable ℂ numerator by unfold numerator;fun_prop).analyticAt p
  have hd : AnalyticAt ℂ denominator p :=
    (show Differentiable ℂ denominator by unfold denominator;fun_prop).analyticAt p
  have hh : ∀ᶠ z in 𝓝 p, z ≠ p → C₀ z = numerator z / denominator z := by
    filter_upwards [avoid5 p (1/4),avoid5 p (3/4)] with z h₁ h₂ hz
    have hz' : ¬(z = 1 / 4 ∨ z = 3 / 4) := by
      rintro (h|h)
      · exact hz (h.trans (h₁ h).symm)
      · exact hz (h.trans (h₂ h).symm)
    exact ite_eq_right hz'
  by_cases h : p = 1/4 ∨ p = 3/4
  · obtain ⟨ha,hb,hc,he⟩ := calc_sing p h
    have hnz : dslope denominator p p ≠ 0 := by rwa [dslope_same]
    refine ((hn.dslope p).div (hd.dslope p) hnz).congr ?_
    filter_upwards [hh] with z hz
    change dslope numerator p z / dslope denominator p z = C₀ z
    by_cases hzp : z = p
    · subst z
      rw [dslope_same,dslope_same,he,C₀,ite_eq_left h]
    rw [dslope_of_ne _ hzp,dslope_of_ne _ hzp,slope_def_field,slope_def_field,ha,hb,
      sub_zero,sub_zero,hz hzp,div_div_div_cancel_right₀ (sub_ne_zero.mpr hzp)]
  · refine (hn.div hd (fun he => h (zeros_of_den hp he))).congr ?_
    filter_upwards [hh] with z hz
    by_cases hzp : z = p
    · subst z
      exact (ite_eq_right h).symm
    exact (hz hzp).symm

end SM1
end
end

section
namespace SM1

theorem root_box (K : ℕ) (z : ℂ) (hz : 0 < z.re)
    (hK : ⌊Real.sqrt (z.re / (2 * Real.pi))⌋₊ = K) :
    let p := (z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)
    p.re ∈ Set.Icc (0:ℝ) 1 ∨ p.im ≠ 0 := by
  intro p
  by_cases him : p.im = 0
  · left
    let y := z/(2*(Real.pi:ℂ))
    have ha : y.re = z.re / (2 * Real.pi) := by
      unfold y
      rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul, Complex.div_ofReal_re]
    have hu : 0 < y.re := by rw [ha]; positivity
    have h : (y^(1/2:ℂ)).im = 0 := by simpa [p,y] using him
    have hs : (y^(1/2:ℂ))^2 = y := by
      rw [← Complex.cpow_mul_nat]
      norm_num
    have hy : y.im = 0 := by
      have hp := congrArg Complex.im hs
      rw [sq,Complex.mul_im,h,zero_mul,mul_zero,zero_add] at hp
      exact hp.symm
    have he : y^(1/2:ℂ) = (Real.sqrt y.re:ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hu.le,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_ofNat,show (y.re:ℂ) = y from Complex.ext rfl (by simp [hy])]
    change (y^(1/2:ℂ)-(K:ℂ)).re ∈ _
    rw [he,Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,ha,← hK]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
      by linarith [Nat.lt_floor_add_one (Real.sqrt (z.re / (2*Real.pi)))]⟩
  · exact Or.inr him
end SM1
end

section
noncomputable section
namespace SM1

def e (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def F (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K + 1),
    (n.factorization p.val : ℝ) * (2 * Real.pi * x p)) * (n : ℂ) ^ (-1 / 2 - Complex.I * z)

theorem analytic_F (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) :
    AnalyticAt ℂ (F K x) z ∧ AnalyticAt ℂ (fun w => star (F K x (star w))) z := by
  have hf : Differentiable ℂ (F K x) := by
    intro w
    unfold F
    apply DifferentiableAt.fun_sum
    intro n hn
    have hn' : (n : ℂ) ≠ 0 := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)
    simp only [Complex.cpow_def_of_ne_zero hn']
    fun_prop
  refine ⟨hf.analyticAt z,?_⟩
  have hg : Differentiable ℂ (fun w => star (F K x (star w))) := by
    intro w
    have h := (hf (star w)).star_conj
    change DifferentiableAt ℂ (fun v => star (F K x (star v))) (star (star w)) at h
    rwa [star_star] at h
  exact hg.analyticAt z

end SM1
end
end

section
namespace SM1
open Set

theorem zeros (Y : ℂ → ℂ) (t l : ℝ) :
    let box : Set ℂ := {z : ℂ | z.re ∈ Set.Icc t (t+l) ∧ |z.im| ≤ 1}
    (∀ z ∈ box, AnalyticAt ℂ Y z) → (∃ z₀ ∈ box, Y z₀ ≠ 0) →
      ∃ A : Finset ℂ, (∀ z : ℂ, z ∈ A ↔ z ∈ box ∧ Y z = 0) ∧
        ∀ z ∈ A, 0 < analyticOrderNatAt Y z := by
  classical
  intro box hY hex
  obtain ⟨w,hw,hw'⟩ := hex
  have hb : box = Complex.equivRealProdCLM ⁻¹' (Icc t (t+l) ×ˢ Icc (-1:ℝ) 1) := by
    ext z
    simp [box,abs_le]
    tauto
  have hc : IsCompact box := by
    rw [hb]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hp : IsPreconnected box := by
    rw [hb]
    exact (((convex_Icc t (t+l)).prod (convex_Icc (-1:ℝ) 1)).linear_preimage
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap).isPreconnected
  have ha : AnalyticOnNhd ℂ Y box := hY
  have hf : {z : ℂ | z ∈ box ∧ Y z = 0}.Finite := by
    have h := hc.finite_sdiff_of_mem_codiscreteWithin
      (ha.preimage_zero_mem_codiscreteWithin hw' hw ⟨⟨w,hw⟩,hp⟩)
    exact h.subset fun z hz => ⟨hz.1,fun h' => h' hz.2⟩
  refine ⟨hf.toFinset,fun _ => hf.mem_toFinset,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := hf.mem_toFinset.mp hz
  have hzero : analyticOrderAt Y w = 0 := (ha _ hw).analyticOrderAt_eq_zero.mpr hw'
  have ht : analyticOrderAt Y z ≠ ⊤ :=
    ha.analyticOrderAt_ne_top_of_isPreconnected hp hw hz₁ (by simp [hzero])
  have hn := (ha _ hz₁).analyticOrderAt_ne_zero.mpr hz₂
  exact Nat.pos_of_ne_zero fun h => hn (by
    rw [← ENat.natCast_toNat ht]
    exact_mod_cast (show (analyticOrderAt Y z).toNat = 0 from h))

end SM1
end

section
namespace SM1
open Filter Topology
noncomputable section
lemma regular (z : ℂ) (hz : z ∈ Complex.slitPlane) : ∀ m : ℕ, z ≠ -(m:ℂ) := by
  intro m h
  subst z
  rw [Complex.mem_slitPlane_iff] at hz
  simp at hz
  exact (not_lt_of_ge (Nat.cast_nonneg m)) hz

lemma branch_regular (f : ℂ → ℂ) (hf : ContinuousOn f Complex.slitPlane)
    (he : Set.EqOn (Complex.exp ∘ f) Complex.Gamma Complex.slitPlane)
    (z : ℂ) (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ f z := by
  have hne := Complex.Gamma_ne_zero (regular z hz)
  have hγ := Complex.differentiableAt_Gamma z (regular z hz)
  have hq : Complex.Gamma z / Complex.Gamma z ∈ Complex.slitPlane := by
    rw [div_self hne,Complex.mem_slitPlane_iff];simp
  have hl := ((hγ.div_const (Complex.Gamma z)).clog hq).add_const (f z)
  apply hl.congr_of_eventuallyEq
  have hu := Complex.isOpen_slitPlane.mem_nhds hz
  have hc := (hf.continuousAt hu).sub_const (f z)
  have hlt : ‖f z - f z‖ < Real.pi := by simp [Real.pi_pos]
  filter_upwards [hu, hc.norm.eventually (gt_mem_nhds hlt)] with w hw h
  have hb := abs_lt.mp ((Complex.abs_im_le_norm (f w - f z)).trans_lt h)
  change f w = Complex.log (Complex.Gamma w/Complex.Gamma z) + f z
  rw [← show Complex.exp (f w) = Complex.Gamma w from he hw,
    ← show Complex.exp (f z) = Complex.Gamma z from he hz,← Complex.exp_sub,
    Complex.log_exp hb.1 hb.2.le,sub_add_cancel]

lemma gamma_point :
    Complex.exp ((Real.log ‖Complex.Gamma (1/4)‖:ℝ):ℂ) = Complex.Gamma (1/4) := by
  have h := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/4)
  rw [show (1/4 : ℂ) = ((1/4 : ℝ):ℂ) by norm_num, Complex.Gamma_ofReal,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,← Complex.ofReal_exp,Real.exp_log h]

open scoped ComplexOrder in
lemma gamma_branch : ∃ G : ℂ → ℂ, G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
    (∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) ∧
    AnalyticOnNhd ℂ G Complex.slitPlane := by
  have := (Complex.starConvex_slitPlane (by norm_num : (0:ℂ) < 1)).contractibleSpace
    ⟨_,Complex.one_mem_slitPlane⟩
  have hs : IsSimplyConnected Complex.slitPlane := by
    change SimplyConnectedSpace Complex.slitPlane
    infer_instance
  have hd : ContinuousOn Complex.Gamma Complex.slitPlane :=
    fun z hz => (Complex.differentiableAt_Gamma z (regular z hz)).continuousAt.continuousWithinAt
  have hn : 0 ∉ Complex.Gamma '' Complex.slitPlane := by
    rintro ⟨z,hz,he⟩
    exact Complex.Gamma_ne_zero (regular z hz) he
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs Complex.isOpen_slitPlane hd hn
  let y : ℂ := (Real.log ‖Complex.Gamma (1/4)‖ : ℂ)
  let G := fun z : ℂ => f z - f (1/4) + y
  have hG (z : ℂ) (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ G z :=
    ((branch_regular f hf he z hz).sub_const _).add_const _
  refine ⟨G, by simp [G,y], ?_, DifferentiableOn.analyticOnNhd
      (fun z hz => (hG z hz).differentiableWithinAt) Complex.isOpen_slitPlane⟩
  intro w hw
  have hw' := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  refine ⟨hG w hw',?_⟩
  have h0 : (1/4:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    norm_num
  rw [show G w = f w - f (1/4) + y from rfl,Complex.exp_add,Complex.exp_sub,
    show Complex.exp y = Complex.Gamma (1/4) from gamma_point,
    ← show Complex.exp (f (1/4)) = Complex.Gamma (1/4) from he h0,
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact he hw'

def θ (G : ℂ → ℂ) (z : ℂ) :=
  (G (1/4 + Complex.I*z/2) - G (1/4 - Complex.I*z/2))/(2*Complex.I) -
    z*(Real.log Real.pi:ℂ)/2

def R (K : ℕ) (z : ℂ) :=
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ) - (K:ℂ)
  (-1:ℂ)^(K-1) * y^(-1/4:ℂ) * C₀ p

def Y (G : ℂ → ℂ) (K : ℕ) (x : Fin (K + 1) → ℝ) (z : ℂ) :=
  let u := θ G z + (2 * (Real.pi : ℂ) * (x 0 : ℂ))
  R K z + Complex.exp (Complex.I * u) * F K x z + Complex.exp (-Complex.I * u) * star (F K x (star z))

lemma analytic_θ (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ (θ G) z := by
  have hp : 1/4 + Complex.I*z/2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [Complex.div_ofNat_im,hz.ne']
  have hm : 1/4 - Complex.I*z/2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [Complex.div_ofNat_im,hz.ne']
  have h1 : AnalyticAt ℂ (fun w : ℂ => 1/4 + Complex.I*w/2) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id).div_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => 1/4 - Complex.I*w/2) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id).div_const
  exact (((hG _ hp).comp (f := fun w : ℂ => 1/4 + Complex.I*w/2) (x := z) h1).sub ((hG _ hm).comp (f := fun w : ℂ => 1/4 - Complex.I*w/2) (x := z) h2)).div_const.sub
    (analyticAt_id.mul analyticAt_const).div_const

lemma analytic_R (K : ℕ) (z : ℂ) (hz : 0 < z.re)
    (hK : ⌊Real.sqrt (z.re / (2 * Real.pi))⌋₊ = K) : AnalyticAt ℂ (R K) z := by
  let f := fun z : ℂ => z/(2*(Real.pi:ℂ))
  have hf : AnalyticAt ℂ f z := analyticAt_id.div_const
  have hpos : f z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [show f z = z/((2*Real.pi:ℝ):ℂ) by simp [f],Complex.div_ofReal_re]
    positivity
  have hp : AnalyticAt ℂ (fun z : ℂ => (f z)^(1/2:ℂ) - (K:ℂ)) z :=
    (hf.cpow analyticAt_const hpos).sub analyticAt_const
  have hy : AnalyticAt ℂ (fun z : ℂ => (f z)^(-1/4:ℂ)) z :=
    hf.cpow analyticAt_const hpos
  exact (analyticAt_const.mul hy).mul ((analytic_C₀ _ (root_box K z hz hK)).comp (f := fun w : ℂ => f w ^ (1/2:ℂ) - (K:ℂ)) (x := z) hp)

lemma analytic_Y (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) (hz : 0 < z.re)
    (hK : ⌊Real.sqrt (z.re / (2 * Real.pi))⌋₊ = K) : AnalyticAt ℂ (Y G K x) z := by
  have hu : AnalyticAt ℂ (fun w => θ G w + (2 * (Real.pi : ℂ) * (x 0 : ℂ))) z :=
    (analytic_θ G hG z hz).add analyticAt_const
  obtain ⟨ha,hb⟩ := analytic_F K x z
  exact ((analytic_R K z hz hK).add ((analyticAt_const.mul hu).cexp.mul ha)).add
    ((analyticAt_const.mul hu).cexp.mul hb)

end
end SM1
end

theorem Conjectures.TriangleLogSaving.SmCut1 : (∃ G : ℂ → ℂ, G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
  (∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) ∧
  ∀ (K : ℕ) (t : ℝ), 2 ≤ K → 0 < t →
    let l := 2 * Real.sqrt t
    (∀ u ∈ Set.Icc t (t + l), ⌊Real.sqrt (u / (2 * Real.pi))⌋₊ = K) →
    let θ : ℂ → ℂ := fun z =>
      (G (1 / 4 + Complex.I * z / 2) - G (1 / 4 - Complex.I * z / 2)) / (2 * Complex.I) -
      z * (Real.log Real.pi : ℂ) / 2
    let R : ℂ → ℂ := fun z =>
      let y := z / (2 * (Real.pi : ℂ))
      let p := y ^ (1 / 2 : ℂ) - (K : ℂ)
      let C₀ := if p = 1 / 4 ∨ p = 3 / 4 then (1 / 2 : ℂ) else
        Complex.cos (2 * (Real.pi : ℂ) * (p ^ 2 - p - 1 / 16)) /
        Complex.cos (2 * (Real.pi : ℂ) * p)
      (-1 : ℂ) ^ (K - 1) * y ^ (-1 / 4 : ℂ) * C₀
    let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
    let F : (Fin (K + 1) → ℝ) → ℂ → ℂ := fun x z =>
      ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K + 1),
        (n.factorization p.val : ℝ) * (2 * Real.pi * x p)) * (n : ℂ) ^ (-1 / 2 - Complex.I * z)
    let Y : (Fin (K + 1) → ℝ) → ℂ → ℂ := fun x z =>
      let u := θ z + (2 * (Real.pi : ℂ) * (x 0 : ℂ))
      R z + Complex.exp (Complex.I * u) * F x z + Complex.exp (-Complex.I * u) * star (F x (star z))
    let box : Set ℂ := {z : ℂ | z.re ∈ Set.Icc t (t + l) ∧ |z.im| ≤ 1}
    ∀ x : Fin (K + 1) → ℝ,
      (∀ z ∈ box, AnalyticAt ℂ (Y x) z) ∧
      ((∃ z₀ ∈ box, Y x z₀ ≠ 0) →
        ∃ A : Finset ℂ, (∀ z : ℂ, z ∈ A ↔ z ∈ box ∧ Y x z = 0) ∧
          ∀ z ∈ A, 0 < analyticOrderNatAt (Y x) z)) := by
  obtain ⟨G,hG0,hGp,hG⟩ := SM1.gamma_branch
  refine ⟨G,hG0,hGp,?_⟩
  intro K t _ ht l hf θ R e F Y box x
  have hy (z : ℂ) (hz : z ∈ box) : AnalyticAt ℂ (Y x) z :=
    SM1.analytic_Y G hG K x z (ht.trans_le hz.1.1) (hf z.re hz.1)
  exact ⟨hy,SM1.zeros (Y x) t l hy⟩
