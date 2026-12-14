import Mathlib

open MeasureTheory Filter Topology Set
noncomputable section
private def Z (r t : ℝ) := (r : ℂ) + Complex.I * t
@[simp] private lemma Zr (r t : ℝ) : (Z r t).re = r := by simp [Z]
@[simp] private lemma Zi (r t : ℝ) : (Z r t).im = t := by simp [Z]
private lemma Zc (r : ℝ) : Continuous (Z r) := by unfold Z; fun_prop

private lemma lineInt (f : ℂ → ℂ) (r H : ℝ)
    (hf : ∀ z : ℂ, z.re = r → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ H * (1+z.im^2)⁻¹) :
    Integrable (fun x => f (Z r x)) := by
  have hc : Continuous (fun x => f (Z r x)) := continuous_iff_continuousAt.mpr fun x =>
    (hf (Z r x) (Zr _ _)).1.continuousAt.comp (Zc r).continuousAt
  exact (integrable_inv_one_add_sq.const_mul H).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using (hf (Z r x) (Zr _ _)).2)

private lemma moveLine {a b : ℝ} (hab : a ≤ b) (f : ℂ → ℂ) (H : ℝ)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ H * (1+z.im^2)⁻¹) :
    (∫ t : ℝ, f (Z a t)) = ∫ t : ℝ, f (Z b t) := by
  have hi (r : ℝ) (hr : r ∈ Icc a b) :=
    lineInt f r H (fun z hz => hf z (hz.symm ▸ hr.1) (hz.symm ▸ hr.2))
  let B := fun t => ∫ x in a..b, f (Z x t)
  let V := fun (r T : ℝ) => ∫ t in -T..T, f (Z r t)
  have hv (r : ℝ) (hr : r ∈ Icc a b) :
      Tendsto (V r) atTop (𝓝 (∫ t, f (Z r t))) :=
    intervalIntegral_tendsto_integral (hi r hr) tendsto_neg_atTop_atBot tendsto_id
  have hb (g : ℝ → ℝ) (hg : ∀ t, (g t)^2 = t^2) : Tendsto (fun t => B (g t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => (1+t^2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide))).inv_tendsto_atTop
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun t => norm_nonneg _) (g := fun t => H * (1+t^2)⁻¹ * |b-a|) ?_
      (by simpa using (ht.const_mul H).mul_const |b-a|)
    intro t
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa [hg] using (hf (Z x (g t)) (by simpa using hx.1.le) (by simpa using hx.2)).2
  have hh := (((hb (fun t => -t) (fun t => neg_sq t)).sub (hb id (fun _ => rfl))).add
    ((hv b ⟨hab,le_rfl⟩).const_smul Complex.I)).sub ((hv a ⟨le_rfl,hab⟩).const_smul Complex.I)
  have hrect (T : ℝ) :
      B (-T) - B T + Complex.I • V b T - Complex.I • V a T = 0 := by
    have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (Z a (-T)) (Z b T)
    rw [Zr, Zr, Zi, Zi] at hr
    have h := hr (fun z hz => by
      have hzr : z.re ∈ uIcc a b := hz.1
      rw [uIcc_of_le hab] at hzr
      exact (hf z hzr.1 hzr.2).1.differentiableWithinAt)
    simpa only [B,V,Z,mul_comm Complex.I] using h
  have he := tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun t => (hrect t).symm))
  simp only [sub_self,zero_add,sub_eq_zero,smul_eq_mul] at he
  exact (mul_left_cancel₀ Complex.I_ne_zero he).symm
private def wt (L τ : ℝ) (w : ℂ) :=
  (1 - Complex.exp (-w * Real.log 2)) *
    Complex.exp (w * L + (((2/L : ℝ) : ℂ) - w) * τ)
private def tw (L τ : ℝ) (F : ℂ → ℂ → ℂ) (s t : ℂ) := F s t * wt L τ (s+t-1)
private def en (L : ℝ) (F : ℂ → ℂ → ℂ) (a τ : ℝ) :=
  (∫ x : ℝ, ∫ y : ℝ, tw L τ F (Z a x) (Z a y)) / ((2 * Real.pi : ℂ)^2)

private lemma wt_bd (L τ : ℝ) (w : ℂ) (hw : 0 ≤ w.re) :
    ‖wt L τ w‖ ≤ 2 * Real.exp (w.re*L + (2/L-w.re)*τ) := by
  unfold wt
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,mul_zero,sub_zero]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw)
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)))]

private lemma normLine (f : ℝ → ℂ) (P : ℝ) (h : ∀ x, ‖f x‖ ≤ P*(1+x^2)⁻¹) :
    ‖∫ x, f x‖ ≤ P * Real.pi := by
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul P)
    (Eventually.of_forall h)).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

set_option maxHeartbeats 1600000 in
private lemma twobd {a c d L τ H P : ℝ} (F : ℂ → ℂ → ℂ)
    (hL : 0 < L) (ha : 1/2 ≤ a) (hc : a ≤ c) (hd : a ≤ d)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hf : Continuous (Function.uncurry F))
    (h : ∀ s t : ℂ, a ≤ s.re → s.re ≤ c → a ≤ t.re → t.re ≤ d →
      DifferentiableAt ℂ (fun w => F w t) s ∧
      (a = d ∨ DifferentiableAt ℂ (F s) t) ∧
      ‖F s t‖ ≤ H / ((1+s.im^2)*(1+t.im^2)))
    (he : ∀ x y, ‖F (Z c x) (Z d y)‖ ≤ P / ((1+x^2)*(1+y^2))) :
    ‖en L F a τ‖ ≤ P * Real.exp ((c+d-1)*L + (2/L-(c+d-1))*τ) := by
  let B := H * (2 * Real.exp ((c+d-1)*L + (2/L)*τ))
  let f := tw L τ F
  have bd (s t : ℂ) (hs : a ≤ s.re) (hs' : s.re ≤ c) (ht : a ≤ t.re) (ht' : t.re ≤ d) :
      ‖f s t‖ ≤ B * (1+s.im^2)⁻¹ * (1+t.im^2)⁻¹ := by
    have hw : 0 ≤ (s+t-1).re := by simp; linarith
    have h1 : (s+t-1).re ≤ c+d-1 := by simp; linarith
    unfold f tw
    rw [norm_mul]
    refine (mul_le_mul (h s t hs hs' ht ht').2.2 ((wt_bd L τ _ hw).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add (mul_le_mul_of_nonneg_right h1 hL.le)
          (mul_le_mul_of_nonneg_right (sub_le_self _ hw) hτ))) (by norm_num)))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold B
    rw [div_eq_mul_inv,mul_inv]
    ring
  have hy (x : ℝ) : (∫ y, f (Z a x) (Z a y)) = ∫ y, f (Z a x) (Z d y) := by
    by_cases had : a = d
    · rw [had]
    apply moveLine hd (f (Z a x)) (B * (1+x^2)⁻¹)
    intro t ht ht'
    have h0 := (h (Z a x) t (by simp) (by simpa) ht ht').2.1.resolve_left had
    refine ⟨h0.mul ?_, by simpa using bd (Z a x) t (by simp) (by simpa) ht ht'⟩
    unfold wt
    fun_prop
  have hx (y : ℝ) : (∫ x, f (Z a x) (Z d y)) = ∫ x, f (Z c x) (Z d y) := by
    apply moveLine hc (fun s => f s (Z d y)) (B * (1+y^2)⁻¹)
    intro s hs hs'
    have h0 := (h s (Z d y) hs hs' (by simpa) (by simp)).1
    refine ⟨h0.mul ?_, ?_⟩
    · unfold wt
      fun_prop
    · simpa [mul_right_comm] using bd s (Z d y) hs hs' (by simpa) (by simp)
  have hi : Integrable (Function.uncurry (fun x y => f (Z a x) (Z d y))) (volume.prod volume) := by
    have hcf : Continuous (fun p : ℝ × ℝ => F (Z a p.1) (Z d p.2)) :=
      hf.comp (((Zc a).comp continuous_fst).prodMk ((Zc d).comp continuous_snd))
    have hcc : Continuous (Function.uncurry (fun x y => f (Z a x) (Z d y))) := by
      unfold Function.uncurry f tw wt
      unfold Z at hcf ⊢
      exact hcf.mul (by fun_prop)
    apply ((integrable_inv_one_add_sq.const_mul B).mul_prod integrable_inv_one_add_sq).mono'
      hcc.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa [Function.uncurry] using bd (Z a p.1) (Z d p.2) (by simp) (by simpa) (by simpa) (by simp)
  let E := Real.exp ((c+d-1)*L + (2/L-(c+d-1))*τ)
  have hend (x y : ℝ) : ‖f (Z c x) (Z d y)‖ ≤
      (P * (2*E) * (1+y^2)⁻¹) * (1+x^2)⁻¹ := by
    unfold f tw
    rw [norm_mul]
    have h0 := wt_bd L τ (Z c x + Z d y - 1) (by simp; linarith)
    simp only [Complex.sub_re, Complex.add_re,Zr,Complex.one_re] at h0
    refine (mul_le_mul (he x y) h0 (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold E
    rw [div_eq_mul_inv,mul_inv]
    ring
  unfold en
  change ‖(∫ x, ∫ y, f (Z a x) (Z a y)) / _‖ ≤ _
  simp_rw [hy]
  rw [integral_integral_swap hi]
  simp_rw [hx]
  rw [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    show ‖(2:ℂ)‖ = 2 by norm_num, div_le_iff₀ (by positivity)]
  refine (normLine _ (P * (2*E) * Real.pi) (fun y => ?_)).trans ?_
  · exact (normLine _ _ (fun x => hend x y)).trans_eq (by ring)
  · change _ ≤ P * E * _
    nlinarith [show 0 ≤ P * E * Real.pi^2 by unfold E; positivity]
private lemma smeas {L a : ℝ} {F : ℂ → ℂ → ℂ} (hF : Continuous (Function.uncurry F)) :
    StronglyMeasurable (en L F a) := by
  let f := fun (p : (ℝ × ℝ) × ℝ) => tw L p.1.1 F (Z a p.1.2) (Z a p.2)
  have hc : Continuous f := by
    have hcf : Continuous (fun p : (ℝ × ℝ) × ℝ => F (Z a p.1.2) (Z a p.2)) :=
      hF.comp (((Zc a).comp (continuous_snd.comp continuous_fst)).prodMk ((Zc a).comp continuous_snd))
    unfold f tw wt
    unfold Z at hcf ⊢
    exact hcf.mul (by fun_prop)
  have h1 : StronglyMeasurable (fun p : ℝ × ℝ => ∫ y, f (p,y)) :=
    StronglyMeasurable.integral_prod_right (f := fun p y => f (p,y)) hc.stronglyMeasurable
  have h2 : StronglyMeasurable (fun t => ∫ x, ∫ y, f ((t,x),y)) :=
    StronglyMeasurable.integral_prod_right (f := fun t x => ∫ y, f ((t,x),y)) h1
  exact (h2.measurable.div_const ((2 * Real.pi : ℂ)^2)).stronglyMeasurable

private lemma energy {L D : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (hf : StronglyMeasurable f)
    (h : ∀ t, 0 ≤ t → ‖f t‖ ≤ D * Real.exp 4 * Real.exp (-2*t/L)) :
    IntegrableOn (fun t => ‖f t‖^2) (Ici (L^2)) ∧
    (∫ t in Ici (L^2), ‖f t‖^2) ≤ D^2 * Real.exp 8 * L/4 * Real.exp (-4*L) := by
  have hn : -4 / L < 0 := div_neg_of_neg_of_pos (by norm_num) hL
  have hi := (integrableOn_exp_mul_Ioi hn (L^2)).const_mul (D^2 * Real.exp 8)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (L^2)), ‖f t‖^2 ≤
      D^2 * Real.exp 8 * Real.exp (-4/L*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (pow_le_pow_left₀ (norm_nonneg _) (h t (le_trans (sq_nonneg L) ht.le)) 2).trans_eq ?_
    rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hj : IntegrableOn (fun t => ‖f t‖^2) (Ioi (L^2)) :=
    hi.mono' (hf.norm.pow 2).aestronglyMeasurable (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hb)
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hj, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  refine (integral_mono_ae hj hi hb).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi hn,show -4/L*L^2 = -4*L by field_simp]
  field_simp

end

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.FixedEvenRatiosShiftedTailEnergy : (by
  classical
  exact ∀ (N C D H : ℝ) (K G : ℂ → ℂ → ℂ),
    16 ≤ Real.log N → 0 < N → 0 ≤ C → 0 ≤ D → 0 ≤ H →
    let L := Real.log N
    let a := 1/2 + 1/L
    let b := 1/2 + 2/L
    let z := fun σ x : ℝ => (σ : ℂ) + Complex.I * x
    let major := fun (A : ℝ) (s t : ℂ) => A / ((1+s.im^2) * (1+t.im^2))
    (∀ s t : ℂ, a ≤ s.re → s.re ≤ 1.005 → t.re = a →
      DifferentiableAt ℂ (fun w => K w t) s ∧ ‖K s t‖ ≤ major H s t) →
    Continuous (Function.uncurry K) → Continuous (Function.uncurry G) →
    (∀ s t : ℂ, a ≤ s.re → s.re ≤ b → a ≤ t.re → t.re ≤ b →
      DifferentiableAt ℂ (fun w => G w t) s ∧ DifferentiableAt ℂ (G s) t ∧
      ‖G s t‖ ≤ major H s t) →
    (∀ x y : ℝ, ‖K (z 1.005 x) (z a y)‖ ≤ major (C/N) (z a x) (z a y)) →
    (∀ x y : ℝ, ‖G (z b x) (z b y)‖ ≤ major D (z b x) (z b y)) →
    let I := fun (F : ℂ → ℂ → ℂ) (τ : ℝ) =>
      (∫ x : ℝ, ∫ y : ℝ,
        let w := z a x + z a y - 1
        F (z a x) (z a y) * (1 - Complex.exp (-w * Real.log 2)) *
          Complex.exp (w * L + (((2/L : ℝ) : ℂ) - w) * τ)) / ((2 * Real.pi : ℂ)^2)
    (∀ τ : ℝ, 0 ≤ τ →
      ‖I K τ‖ ≤ C * Real.exp 1 * Real.rpow N (-0.495) ∧
      ‖I G τ‖ ≤ D * Real.exp 4 * Real.exp (-2*τ/L)) ∧
    MeasureTheory.IntegrableOn (fun τ => ‖I G τ‖^2) (Set.Ici (L^2)) ∧
    (∫ τ in Set.Ici (L^2), ‖I G τ‖^2) ≤ D^2 * Real.exp 8 * L/4 * Real.exp (-4*L)) := by
  intro N C D H K G hN hNp hC hD hH L a b z major hk ck cg hg ke ge I
  have hL : 16 ≤ L := hN
  have hl : 0 < L := by linarith
  have ha : 1/2 ≤ a := by unfold a; exact le_add_of_nonneg_right (by positivity)
  have hab : a ≤ b := by unfold a b; gcongr; norm_num
  have hac : a ≤ 1.005 := by
    unfold a
    have : 1/L ≤ (1:ℝ)/16 := by gcongr
    linarith
  have eI (F : ℂ → ℂ → ℂ) (τ : ℝ) : I F τ = en L F a τ := by
    unfold I en tw wt Z z
    simp only [mul_assoc]
  have hG (τ : ℝ) (hτ : 0 ≤ τ) :
      ‖en L G a τ‖ ≤ D * Real.exp 4 * Real.exp (-2*τ/L) := by
    have h := twobd G hl ha hab hab hH hD hτ cg
      (fun s t h1 h2 h3 h4 => by
        obtain ⟨p,q,r⟩ := hg s t h1 h2 h3 h4
        exact ⟨p,Or.inr q,r⟩)
      (fun x y => by simpa [major,z,Z] using ge x y)
    refine h.trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    unfold b
    field_simp
    <;> ring
  have hK (τ : ℝ) (hτ : 0 ≤ τ) :
      ‖en L K a τ‖ ≤ C * Real.exp 1 * Real.rpow N (-0.495) := by
    have h := twobd K hl ha hac le_rfl hH (div_nonneg hC hNp.le) hτ ck
      (fun s t h1 h2 h3 h4 => by
        obtain ⟨p,r⟩ := hk s t h1 h2 (le_antisymm h4 h3)
        exact ⟨p,Or.inl rfl,r⟩)
      (fun x y => by simpa [major,z,Z] using ke x y)
    refine h.trans ?_
    change _ ≤ C * Real.exp 1 * N ^ (-0.495 : ℝ)
    rw [Real.rpow_def_of_pos hNp,mul_assoc,← Real.exp_add,div_mul_eq_mul_div,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    conv_lhs => rhs; rw [← Real.exp_log hNp]
    rw [← Real.exp_sub, Real.exp_le_exp]
    change (1.005+a-1)*L + (2/L-(1.005+a-1))*τ - L ≤ 1 + L * (-0.495)
    have hn : 2/L - (1.005+a-1) ≤ 0 := by
      unfold a
      field_simp
      <;> linarith
    have he : (1.005+a-1)*L - L = 1 + L * (-0.495) := by
      unfold a
      field_simp
      <;> ring
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hτ]
  simp_rw [eI]
  exact ⟨fun τ hτ => ⟨hK τ hτ,hG τ hτ⟩,energy hl _ (smeas cg) hG⟩
