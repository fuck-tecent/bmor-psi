import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part013

section

variable {a Λ δ c : ℝ} {J r : ℕ} {b : ℕ → ℕ}

theorem SqCvPlan.low (p : SqCvPlan a Λ δ J b c) (ha : 0 ≤ a)
    (hr : a/3 ≤ (r : ℝ)) (x : ℝ) :
    a ≤ Real.pi^2 * ((r : ℝ)+4*SqCvExtra J b c (2*Real.pi*x)) := by
  have h := p.lower (2*Real.pi*x)
  have he : a/4 ≤ (r : ℝ)+4*SqCvExtra J b c (2*Real.pi*x) := by linarith
  have hp : (4 : ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  linarith only [mul_le_mul hp he (by positivity) (sq_nonneg Real.pi)]

theorem SqCvPlan.high (p : SqCvPlan a Λ δ J b c) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (r : ℕ) {x : ℝ} (hx : |x| ≤ 2*δ) :
    (1+2*Λ)*a ≤ Real.pi^2 * ((r : ℝ)+4*SqCvExtra J b c (2*Real.pi*x)) := by
  have he := p.upperGain x hx
  have h0 : 0 ≤ (1+2*Λ)*a := by positivity
  have h1 : (1+2*Λ)*a ≤ (r : ℝ)+4*SqCvExtra J b c (2*Real.pi*x) :=
    by linarith [Nat.cast_nonneg (α := ℝ) r]
  apply h1.trans
  exact le_mul_of_one_le_left (h0.trans h1) (by nlinarith [Real.pi_gt_three])

theorem SqCv_curv_to_gap (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    {S : Set ℝ} (hs : S ⊆ {x : ℝ | |x| < 1/2}) (hconv : Convex ℝ S)
    (hl : ∀ t ∈ S, a ≤ Real.pi^2 * ((r : ℝ)+4*SqCvExtra J b c (2*Real.pi*t)))
    {x y : ℝ} (hp : y+x ∈ S) (hm : y-x ∈ S) :
    a*x^2 ≤ 2*Real.log (SqCvKernel J b c r y) -
      Real.log (SqCvKernel J b c r (y+x)) - Real.log (SqCvKernel J b c r (y-x)) := by
  have hh := (SqCvPotential_curv hc hc').gap hs hconv hl hp hm
  have h1 : |y+x| < 1/2 := hs hp
  have h2 : |y-x| < 1/2 := hs hm
  rw [SqCvPotential_eq hc hc' h1, SqCvPotential_eq hc hc' h2,
    SqCvPotential_eq hc hc' (SqCv_inside_mid h1 h2)] at hh
  linarith only [hh]

theorem SqCvPlan.shape (p : SqCvPlan a Λ δ J b c) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hr : 0 < r) (hr' : a/3 ≤ (r : ℝ)) :
    SqCvShape a Λ δ (SqCvKernel J b c r) := by
  let D := {x : ℝ | |x| < 1/2}
  have hc : Convex ℝ D := by
    have he : D = Set.Ioo (-(1/2)) (1/2) := by
      ext x
      simp [D, abs_lt]
    rw [he]
    exact convex_Ioo _ _
  refine ⟨SqCvKernel_continuous, SqCvKernel_even, fun _ => SqCvKernel_pos p.nonneg p.half,
    fun _ => SqCvKernel_edge hr, ?_, ?_⟩
  · intro x y hp hm
    exact SqCv_curv_to_gap p.nonneg p.half (Set.Subset.refl D) hc
      (fun z _ => p.low ha hr' z) hp hm
  · intro x y hp hm hx hy
    apply SqCv_curv_to_gap p.nonneg p.half Set.inter_subset_left
      (hc.inter (convex_Icc (-(2*δ)) (2*δ))) (fun z hz => p.high ha hΛ r (abs_le.mpr hz.2))
    · exact ⟨hp, abs_le.mp ((abs_add_le y x).trans (by linarith))⟩
    · exact ⟨hm, abs_le.mp ((abs_sub y x).trans (by linarith))⟩

theorem SqCv_kernel_exists {h : ℕ} (p : SqCvPlan h Λ δ J b c)
    (hΛ : 0 < Λ) (hh : 6 ≤ h) (q : ℤ) :
    ∃ f, SqCvShape h Λ δ f ∧ SqCvBand q h f := by
  obtain ⟨r, hr, hr', hr4, hp⟩ := SqCv_base_parity h hh q
  have hd : 8 * SqCvDegree J b ≤ h := by
    have he : (8 : ℝ) * (SqCvDegree J b : ℝ) ≤ h := by linarith [p.degree]
    exact_mod_cast he
  exact ⟨_, p.shape (Nat.cast_nonneg _) hΛ hr hr',
    (SqCvKernel_band J b c r).widen (by omega) hp⟩

theorem SqCv_tail_threshold (hΛ : 0 < Λ) (hd : 0 < δ) :
    ∃ k : ℕ, ∀ h : ℕ, k ≤ h →
      2 * Real.exp ((h : ℝ)*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ) := by
  let r := δ^2/2 - (δ/8)^2
  have hr : 0 < r := by unfold r; nlinarith [sq_pos_of_pos hd]
  obtain ⟨k, hk⟩ := exists_nat_gt (8*Λ/r)
  refine ⟨k, fun h hh => ?_⟩
  have ht := (div_lt_iff₀ hr).mp (hk.trans_le (Nat.cast_le.mpr hh))
  rw [show (h : ℝ)*((δ/8)^2-δ^2/2) = -((h : ℝ)*r) by unfold r; ring,
    Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp ((h : ℝ)*r)]



theorem SqCv_kernels (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, ∀ h : ℕ, k ≤ h →
      (2 * Real.exp ((h : ℝ)*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ)) ∧
      ∀ q : ℤ, ∃ f, SqCvShape h Λ δ f ∧ SqCvBand q h f := by
  obtain ⟨δ, hd, m, hm⟩ := SqCv_plans Λ hΛ
  have hp : 0 < Λ := by linarith
  obtain ⟨k, hk⟩ := SqCv_tail_threshold hp hd
  refine ⟨δ, hd, max 6 (max k m), fun h hh => ?_⟩
  obtain ⟨J, b, c, p⟩ := hm h (by omega)
  exact ⟨hk h (by omega), SqCv_kernel_exists p hp (by omega)⟩

end




section
open MeasureTheory Finset

theorem SqCv_mid_reflect {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {f k : X → ℝ} (hf : SqCvNice f) (hk : SqCvNice k)
    (hmid : ∀ x y, f (x+y) * f (x-y) ≤ (k y)^2) :
    (∫ x, f x ∂μ) ≤ ∫ x, k x ∂μ := by
  have hg : SqCvNice (fun x => f (-x)) :=
    ⟨hf.1.comp continuous_neg, hf.2.1.comp_homeomorph (Homeomorph.neg X), fun _ => hf.2.2 _⟩
  have h := SqCv_midpoint μ _ _ _ hf hg hk (fun x y => by
    have h1 : (1/2 : ℝ) • (x-y) + (1/2 : ℝ) • (x+y) = x := by
      rw [← smul_add, show x-y+(x+y) = (2:ℝ) • x by rw [two_smul]; abel, smul_smul,
        show (1/2:ℝ)*2=1 by norm_num, one_smul]
    have h2 : (1/2 : ℝ) • (x-y) - (1/2 : ℝ) • (x+y) = -y := by
      rw [← smul_sub, show x-y-(x+y) = (2:ℝ) • (-y) by rw [two_smul]; abel, smul_smul,
        show (1/2:ℝ)*2=1 by norm_num, one_smul]
    simpa only [h1, h2] using hmid ((1/2 : ℝ) • (x-y)) ((1/2 : ℝ) • (x+y)))
  rw [integral_neg_eq_self, ← pow_two] at h
  exact le_of_sq_le_sq h (integral_nonneg hk.2.2)

noncomputable def SqCvTilt (a t x : ℝ) : ℝ := Real.exp (a*(t*x-t^2/2))

variable {a Λ δ : ℝ} {K : ℝ → ℝ}

theorem SqCv_tilt_zero (a x : ℝ) : SqCvTilt a 0 x = 1 := by simp [SqCvTilt]

theorem SqCvShape.tilt_pair (h : SqCvShape a Λ δ K) (ha : 0 ≤ a) (t x y : ℝ) :
    (SqCvCut K (x+y) * SqCvTilt a t (x+y)) *
      (SqCvCut K (x-y) * SqCvTilt a t (x-y)) ≤ (SqCvCut K y)^2 := by
  rw [mul_mul_mul_comm, show x-y = -(y-x) by ring, h.cut_even, add_comm x y]
  refine (mul_le_mul_of_nonneg_right (h.cut_gap x y) (by unfold SqCvTilt; positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_of_le_one_right (sq_nonneg _)
  unfold SqCvTilt
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [mul_nonneg ha (sq_nonneg (t-x))]

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ}

noncomputable def SqCvWeighted (F w : ι → ℝ → ℝ) (y : V) : ℝ :=
  SqCvShift F 0 y * ∏ i, w i (y.val i)

theorem SqCv_weighted_prod (F w : ι → ℝ → ℝ) (y : V) :
    SqCvWeighted F w y = ∏ i, (SqCvCut (F i) (y.val i) * w i (y.val i)) := by
  simp [SqCvWeighted, SqCvShift, prod_mul_distrib]

theorem SqCv_weighted_nice (h : ∀ i, SqCvShape a Λ δ (F i)) {w : ι → ℝ → ℝ}
    (hc : ∀ i, Continuous (w i)) (hp : ∀ i x, 0 ≤ w i x) :
    SqCvNice (SqCvWeighted (V := V) F w) := by
  have hn := SqCv_shift_nice (V := V) h 0
  refine ⟨hn.1.mul (continuous_finsetProd _ (fun i _ =>
    (hc i).comp ((continuous_apply i).comp continuous_subtype_val))),
    hn.2.1.mul_right (f' := fun y : V => ∏ i, w i (y.val i)),
    fun y => mul_nonneg (hn.2.2 y) (prod_nonneg fun i _ => hp i _)⟩

theorem SqCv_tilt_nice (h : ∀ i, SqCvShape a Λ δ (F i)) (t : ι → ℝ) :
    SqCvNice (SqCvWeighted (V := V) F (fun i => SqCvTilt a (t i))) :=
  SqCv_weighted_nice h (fun i => by unfold SqCvTilt; fun_prop) (fun _ _ => (Real.exp_pos _).le)

theorem SqCv_tilt_integral (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a)
    (μ : Measure V) [μ.IsAddHaarMeasure] (t : ι → ℝ) :
    (∫ y, SqCvWeighted F (fun i => SqCvTilt a (t i)) y ∂μ) ≤ ∫ y, SqCvShift F 0 y ∂μ := by
  apply SqCv_mid_reflect μ (SqCv_tilt_nice h t) (SqCv_shift_nice h 0)
  intro x y
  rw [SqCv_weighted_prod, SqCv_weighted_prod, ← prod_mul_distrib, SqCvShift, ← prod_pow]
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg ((h i).cut_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg ((h i).cut_nonneg _) (Real.exp_pos _).le)
  · intro i _
    simpa using (h i).tilt_pair ha (t i) (x.val i) (y.val i)



theorem SqCv_mixed_tilt {J : Type*} [Fintype J] (h : ∀ i, SqCvShape a Λ δ (F i))
    (ha : 0 ≤ a) (μ : Measure V) [μ.IsAddHaarMeasure] (c t : ι → J → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i, ∑ j, c i j ≤ 1) :
    (∫ y, SqCvWeighted F (fun i x => ∑ j, c i j * SqCvTilt a (t i j) x) y ∂μ)
      ≤ ∫ y, SqCvShift F 0 y ∂μ := by
  classical
  let d (s : ι → J) := ∏ i, c i (s i)
  let T (s : ι → J) := SqCvWeighted (V := V) F (fun i => SqCvTilt a (t i (s i)))
  have he (y : V) : SqCvWeighted F (fun i x => ∑ j, c i j * SqCvTilt a (t i j) x) y =
      ∑ s : ι → J, d s * T s y := by
    unfold SqCvWeighted
    rw [Fintype.prod_sum (fun i j => c i j * SqCvTilt a (t i j) (y.val i)), mul_sum]
    apply sum_congr rfl
    intro s _
    rw [prod_mul_distrib]
    dsimp [d, T, SqCvWeighted]
    ring
  have hd (s : ι → J) : 0 ≤ d s := prod_nonneg (fun _ _ => hc _ _)
  have hds : ∑ s : ι → J, d s ≤ 1 := by
    unfold d
    rw [← Fintype.prod_sum c]
    exact prod_le_one₀ (fun i _ => sum_nonneg (fun j _ => hc i j)) (fun i _ => hs i)
  simp_rw [he]
  have hi (s : ι → J) : Integrable (fun y => d s * T s y) μ :=
    ((SqCv_tilt_nice h (fun i => t i (s i))).integrable μ).const_mul _
  rw [integral_finsetSum _ (fun s _ => hi s)]
  calc
    _ ≤ ∑ s : ι → J, d s * (∫ y, SqCvShift F 0 y ∂μ) := by
      apply sum_le_sum
      intro s _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (SqCv_tilt_integral h ha μ (fun i => t i (s i))) (hd s)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (SqCv_shift_integral_pos h μ).le hds

end




section
open MeasureTheory Finset

noncomputable def SqCvTail (a δ b : ℝ) : ℝ :=
  (Real.exp (a*b^2) - 1) * Real.exp (-(a*δ^2/2))

noncomputable def SqCvMix (a Λ δ b y : ℝ) : ℝ :=
  Real.exp (-(a*b^2/(4*Λ))) *
    (1 + SqCvTail a δ b * (SqCvTilt a δ y + SqCvTilt a (-δ) y))

noncomputable def SqCvWeights (a Λ δ b : ℝ) : Fin 3 → ℝ :=
  fun i => Real.exp (-(a*b^2/(4*Λ))) * (if i = 0 then 1 else SqCvTail a δ b)

variable {a Λ δ b y u : ℝ}

theorem SqCv_tail_nonneg (ha : 0 ≤ a) (δ b : ℝ) : 0 ≤ SqCvTail a δ b :=
  mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (Real.exp_pos _).le

theorem SqCv_tail_upper (ha : 0 ≤ a) (hb : |b| ≤ u)
    (ht : 2 * Real.exp (a*(u^2-δ^2/2)) ≤ 1/(4*Λ)) :
    2 * SqCvTail a δ b ≤ a*b^2/(4*Λ) := by
  have he (r : ℝ) : Real.exp r - 1 ≤ r * Real.exp r := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have hu : b^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  calc
    _ ≤ 2 * (a*b^2 * Real.exp (a*b^2) * Real.exp (-(a*δ^2/2))) := by
      unfold SqCvTail
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (he _) (Real.exp_pos _).le)
        (by norm_num)
    _ = a*b^2 * (2 * Real.exp (a*(b^2-δ^2/2))) := by
      rw [mul_assoc (a*b^2), ← Real.exp_add, show a*b^2 + -(a*δ^2/2) = a*(b^2-δ^2/2) by ring]
      ring
    _ ≤ a*b^2 * (1/(4*Λ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ ht
      gcongr
    _ = _ := by ring

theorem SqCv_weights_nonneg (ha : 0 ≤ a) (Λ δ b : ℝ) (i : Fin 3) :
    0 ≤ SqCvWeights a Λ δ b i := by
  unfold SqCvWeights
  apply mul_nonneg (Real.exp_pos _).le
  split
  · exact zero_le_one
  · exact SqCv_tail_nonneg ha _ _

theorem SqCv_weights_sum (ha : 0 ≤ a) (hb : |b| ≤ u)
    (ht : 2 * Real.exp (a*(u^2-δ^2/2)) ≤ 1/(4*Λ)) :
    ∑ i, SqCvWeights a Λ δ b i ≤ 1 := by
  have hh : 1 + 2 * SqCvTail a δ b ≤ Real.exp (a*b^2/(4*Λ)) :=
    le_trans (by linarith [SqCv_tail_upper ha hb ht]) (Real.add_one_le_exp _)
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(a*b^2/(4*Λ)))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  norm_num [Fin.sum_univ_succ, SqCvWeights]
  linarith only [he]

theorem SqCv_mix_sum (a Λ δ b y : ℝ) :
    SqCvMix a Λ δ b y = ∑ i, SqCvWeights a Λ δ b i * SqCvTilt a (![0,δ,-δ] i) y := by
  norm_num [Fin.sum_univ_succ, SqCvMix, SqCvWeights, SqCv_tilt_zero]
  ring

theorem SqCv_mix_good (ha : 0 ≤ a) (Λ δ b y : ℝ) :
    Real.exp (-(a*b^2/(4*Λ))) ≤ SqCvMix a Λ δ b y := by
  unfold SqCvMix
  apply le_mul_of_one_le_right (Real.exp_pos _).le
  exact le_add_of_nonneg_right (mul_nonneg (SqCv_tail_nonneg ha _ _)
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

theorem SqCv_mix_bad (ha : 0 ≤ a) (hd : 0 ≤ δ) (hy : δ ≤ |y|) (Λ b : ℝ) :
    Real.exp (a*b^2-a*b^2/(4*Λ)) ≤ SqCvMix a Λ δ b y := by
  have ht : Real.exp (a*δ^2/2) ≤ SqCvTilt a δ y + SqCvTilt a (-δ) y := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hy
      apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy)]
    · rw [abs_of_nonpos h] at hy
      apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy)]
  unfold SqCvMix
  rw [sub_eq_neg_add, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hj := mul_le_mul_of_nonneg_left ht (SqCv_tail_nonneg ha δ b)
  unfold SqCvTail at hj ⊢
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hj
  linarith

theorem SqCv_mix_lower (ha : 0 ≤ a) (hd : 0 ≤ δ) (Λ b y : ℝ) :
    Real.exp ((if |y| ≤ δ then 0 else a*b^2) - a*b^2/(4*Λ)) ≤ SqCvMix a Λ δ b y := by
  split
  · rw [zero_sub]
    exact SqCv_mix_good ha _ _ _ _
  · rename_i h
    exact SqCv_mix_bad ha hd (not_le.mp h).le _ _

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ}

theorem SqCv_mix_nice (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a) (b : ι → ℝ) :
    SqCvNice (SqCvWeighted (V := V) F (fun i => SqCvMix a Λ δ (b i))) :=
  SqCv_weighted_nice h (fun i => by unfold SqCvMix SqCvTilt; fun_prop)
    (fun _ _ => (Real.exp_pos _).le.trans (SqCv_mix_good ha _ _ _ _))

theorem SqCv_mix_integral (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a)
    (μ : Measure V) [μ.IsAddHaarMeasure] {b : ι → ℝ} (hb : ∀ i, |b i| ≤ u)
    (ht : 2 * Real.exp (a*(u^2-δ^2/2)) ≤ 1/(4*Λ)) :
    (∫ y, SqCvWeighted F (fun i => SqCvMix a Λ δ (b i)) y ∂μ) ≤
      ∫ y, SqCvShift F 0 y ∂μ := by
  have he (i : ι) : SqCvMix a Λ δ (b i) =
      fun x => ∑ j, SqCvWeights a Λ δ (b i) j * SqCvTilt a (![0,δ,-δ] j) x :=
    funext (SqCv_mix_sum _ _ _ _)
  simp_rw [he]
  exact SqCv_mixed_tilt h ha μ (fun i => SqCvWeights a Λ δ (b i)) (fun _ => ![0,δ,-δ])
    (fun _ => SqCv_weights_nonneg ha _ _ _) (fun i => SqCv_weights_sum ha (hb i) ht)

end




section
open MeasureTheory Finset

variable {a Λ δ x y b : ℝ} {K : ℝ → ℝ}

theorem SqCvShape.refined_gap (h : SqCvShape a Λ δ K) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hb : |b| ≤ δ/8) (hp : |y+x| < 1/2) (hm : |y-x| < 1/2) :
    2 * a * (x^2/4 + (b*x-b^2/(2*Λ))) -
        2 * ((if |y| ≤ δ then 0 else a*b^2) - a*b^2/(4*Λ)) ≤
      2*Real.log (K y) - Real.log (K (y+x)) - Real.log (K (y-x)) := by
  have he : 2*a*(x^2/4+(b*x-b^2/(2*Λ))) + 2*(a*b^2/(4*Λ)) =
      a*(x^2/2 + 2*b*x - b^2/(2*Λ)) := by ring
  have hb0 : 0 ≤ b^2/(2*Λ) := by positivity
  split
  · rename_i hy
    rw [zero_sub, mul_neg, sub_neg_eq_add, he]
    rcases le_total |x| δ with hx | hx
    · apply le_trans _ (h.gain x y hp hm hx hy)
      have hh : 2*b*x - b^2/(2*Λ) ≤ 2*Λ*x^2 := by
        field_simp
        nlinarith [sq_nonneg (2*Λ*x - b)]
      rw [mul_comm (1+2*Λ) a, mul_assoc a]
      apply mul_le_mul_of_nonneg_left _ ha
      nlinarith [sq_nonneg x]
    · apply le_trans _ (h.gap x y hp hm)
      have hh : b*x ≤ x^2/4 := by
        have h1 := mul_le_mul_of_nonneg_right (show |b| ≤ |x|/4 by linarith [abs_nonneg x])
          (abs_nonneg x)
        have h2 := le_abs_self (b*x)
        rw [abs_mul] at h2
        nlinarith [sq_abs x]
      exact mul_le_mul_of_nonneg_left (by linarith) ha
  · apply le_trans _ (h.gap x y hp hm)
    rw [mul_sub, sub_sub_eq_add_sub, he]
    have h1 : x^2/2 + 2*b*x - b^2/(2*Λ) - 2*b^2 ≤ x^2 := by
      nlinarith [sq_nonneg (x-2*b)]
    linarith [mul_le_mul_of_nonneg_left h1 ha]

theorem SqCvShape.refined_pair (h : SqCvShape a Λ δ K) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ) (hb : |b| ≤ δ/8) (hp : |y+x| < 1/2) (hm : |y-x| < 1/2) :
    SqCvCut K (y+x) * SqCvCut K (y-x) ≤
      (Real.exp (-a*(x^2/4+(b*x-b^2/(2*Λ)))) * (SqCvCut K y * SqCvMix a Λ δ b y))^2 := by
  refine (h.exp_bound hp hm (h.refined_gap ha hΛ hb hp hm)).trans ?_
  have h1 := SqCv_mix_lower ha hd Λ b y
  let c := (if |y| ≤ δ then 0 else a*b^2) - a*b^2/(4*Λ)
  let d := -a*(x^2/4+(b*x-b^2/(2*Λ)))
  have he : -(2*a*(x^2/4+(b*x-b^2/(2*Λ))) - 2*c) = d+d+(c+c) := by
    unfold d
    ring
  change (SqCvCut K y)^2 * Real.exp (-(2*a*(x^2/4+(b*x-b^2/(2*Λ))) - 2*c)) ≤
    (Real.exp d * (SqCvCut K y * SqCvMix a Λ δ b y))^2
  rw [he, Real.exp_add, Real.exp_add, Real.exp_add, ← pow_two, ← pow_two, mul_pow, mul_pow,
    mul_left_comm ((SqCvCut K y)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ} {n : ι → ℤ} {E : ℝ}

theorem SqCv_pair_prod (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ) {b : ι → ℝ} (hb : ∀ i, |b i| ≤ δ/8)
    (x y : ι → ℝ) (hp : ∀ i, |y i + x i| < 1/2) (hm : ∀ i, |y i - x i| < 1/2)
    (hE : E ≤ ∑ i, ((x i)^2/4 + (b i*x i - (b i)^2/(2*Λ)))) :
    (∏ i, SqCvCut (F i) (y i+x i)) * (∏ i, SqCvCut (F i) (y i-x i)) ≤
      (Real.exp (-a*E) * ∏ i, (SqCvCut (F i) (y i) * SqCvMix a Λ δ (b i) (y i)))^2 := by
  have h1 := prod_le_prod₀ (s := univ)
    (fun i _ => mul_nonneg ((h i).cut_nonneg (y i+x i)) ((h i).cut_nonneg (y i-x i)))
    (fun i _ => (h i).refined_pair ha hΛ hd (hb i) (hp i) (hm i))
  rw [prod_mul_distrib, prod_pow, prod_mul_distrib, ← Real.exp_sum, ← mul_sum] at h1
  refine h1.trans ?_
  rw [mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr ha))) 2

theorem SqCv_pair_shift (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ) {b : ι → ℝ} (hb : ∀ i, |b i| ≤ δ/8)
    (hE : ∀ x ∈ SqCvCell V n, E ≤ ∑ i, ((x i)^2/4 + (b i*x i - (b i)^2/(2*Λ))))
    (x y : V) :
    SqCvShift F (fun i => (n i : ℝ)) (x+y) * SqCvShift F (fun i => (n i : ℝ)) (x-y) ≤
      (Real.exp (-a*E) * SqCvWeighted F (fun i => SqCvMix a Λ δ (b i)) y)^2 := by
  let z := fun i => (n i : ℝ)
  let d := fun i => x.val i - z i
  have hp : SqCvShift F z (x+y) = ∏ i, SqCvCut (F i) (y.val i + d i) := by
    apply prod_congr rfl
    intro i _
    change SqCvCut (F i) (x.val i + y.val i - z i) = _
    rw [show x.val i + y.val i - z i = y.val i + d i by dsimp [d]; ring]
  have hm : SqCvShift F z (x-y) = ∏ i, SqCvCut (F i) (y.val i - d i) := by
    apply prod_congr rfl
    intro i _
    change SqCvCut (F i) (x.val i - y.val i - z i) = _
    rw [show x.val i - y.val i - z i = -(y.val i - d i) by dsimp [d]; ring, (h i).cut_even]
  rw [hp, hm, SqCv_weighted_prod]
  by_cases hp' : (∏ i, SqCvCut (F i) (y.val i + d i)) = 0
  · rw [hp', zero_mul]
    exact sq_nonneg _
  by_cases hm' : (∏ i, SqCvCut (F i) (y.val i - d i)) = 0
  · rw [hm', mul_zero]
    exact sq_nonneg _
  have hp'' (i : ι) := (h i).cut_ne (prod_ne_zero_iff.mp hp' i (mem_univ i))
  have hm'' (i : ι) := (h i).cut_ne (prod_ne_zero_iff.mp hm' i (mem_univ i))
  apply SqCv_pair_prod h ha hΛ hd hb d y.val hp'' hm''
  apply hE d
  constructor
  · simp [d, z]
  · intro i
    have h1 : |d i + y.val i| < 1/2 := by rw [add_comm]; exact hp'' i
    have h2 : |d i - y.val i| < 1/2 := by rw [abs_sub_comm]; exact hm'' i
    exact (SqCv_inside_mid h1 h2).le



theorem SqCv_compare (h : ∀ i, SqCvShape a Λ δ (F i)) (ha : 0 ≤ a)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ)
    (ht : 2 * Real.exp (a*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ))
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (hE : ∀ x ∈ SqCvCell V n, E ≤ ∑ i, SqCvH Λ (δ/8) (x i)) :
    (∫ y : V, SqCvShift F (fun i => (n i : ℝ)) y ∂μ) ≤
      Real.exp (-a*E) * ∫ y : V, SqCvShift F 0 y ∂μ := by
  obtain ⟨b, hb, he⟩ := SqCv_support hΛ (by positivity) hE
  have hm := SqCv_mid_reflect μ (SqCv_shift_nice h _) ((SqCv_mix_nice h ha b).scale
    (Real.exp_pos (-a*E)).le) (SqCv_pair_shift h ha hΛ hd hb he)
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (SqCv_mix_integral h ha μ hb ht) (Real.exp_pos _).le)

end





section
open MeasureTheory Finset
open scoped ENNReal Pointwise

variable {ι κ : Type*}

def SqCvLattice (V : Submodule ℝ (ι → ℝ)) : Submodule ℤ V := {
  carrier := {d | ∀ i, ∃ n : ℤ, (n : ℝ) = d.val i}
  zero_mem' := fun _ => ⟨0, by simp⟩, add_mem' := by
    intro x y hx hy i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m+n, by simp [hm, hn]⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨c*m, by simp [hm]⟩ }

theorem SqCv_lattice_int {V : Submodule ℝ (ι → ℝ)} (d : SqCvLattice V) :
    ∃ n : ι → ℤ, ∀ i, (n i : ℝ) = d.val.val i := by
  choose n hn using (show ∀ i, ∃ m : ℤ, (m : ℝ) = d.val.val i from d.property)
  exact ⟨n, hn⟩

theorem SqCv_lattice_small {V : Submodule ℝ (ι → ℝ)} (d : SqCvLattice V)
    (h : ∀ i, |d.val.val i| < 1) : d = 0 := by
  obtain ⟨n, hn⟩ := SqCv_lattice_int d
  apply Subtype.ext
  apply Subtype.ext
  ext i
  have he : |(n i : ℝ)| < 1 := (hn i).symm ▸ h i
  have hz : |n i| < 1 := by exact_mod_cast he
  rw [← hn i, Int.abs_lt_one_iff.mp hz, Int.cast_zero]
  rfl

variable [Fintype ι]

theorem SqCv_lattice_discrete (V : Submodule ℝ (ι → ℝ)) :
    DiscreteTopology (SqCvLattice V) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have he : ({0} : Set (SqCvLattice V)) = Metric.ball 0 1 := by
    ext d
    rw [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro rfl
      simp
    · intro hd
      apply SqCv_lattice_small
      intro i
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt (norm_le_pi_norm d.val.val i) hd
  rw [he]
  exact Metric.isOpen_ball

variable [Fintype κ]

omit [Fintype ι] in
theorem SqCv_column (v : ι → κ → ℤ) (j : κ) :
    (fun i => (v i j : ℝ)) ∈ SqCvSpace v := by
  classical
  refine ⟨Pi.single j 1, ?_⟩
  ext i
  simp [SqCvEval, Pi.single_apply, mul_ite]

omit [Fintype ι] in
theorem SqCv_lattice_span (v : ι → κ → ℤ) :
    Submodule.span ℝ (SqCvLattice (SqCvSpace v) : Set (SqCvSpace v)) = ⊤ := by
  let c (j : κ) : SqCvSpace v := ⟨_, SqCv_column v j⟩
  have hc (j : κ) : c j ∈ SqCvLattice (SqCvSpace v) := fun i => ⟨v i j, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨θ, he⟩ := x.property
  have hx : x = ∑ j, θ j • c j := by
    apply Subtype.ext
    rw [← he, Submodule.coe_sum]
    ext i
    simp [SqCvEval, Finset.sum_apply, c, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (hc j)))

theorem SqCv_domain (v : ι → κ → ℤ) (μ : Measure (SqCvSpace v)) :
    ∃ s : Set (SqCvSpace v), IsAddFundamentalDomain (SqCvLattice (SqCvSpace v)) s μ ∧
      Bornology.IsBounded s ∧ Countable (SqCvLattice (SqCvSpace v)) := by
  have := SqCv_lattice_discrete (SqCvSpace v)
  have : IsZLattice ℝ (SqCvLattice (SqCvSpace v)) := ⟨SqCv_lattice_span v⟩
  let b := Module.Free.chooseBasis ℤ (SqCvLattice (SqCvSpace v))
  exact ⟨_, ZLattice.isAddFundamentalDomain b μ,
    ZSpan.fundamentalDomain_isBounded _, inferInstance⟩

variable {V : Submodule ℝ (ι → ℝ)}

theorem SqCv_vadd (μ : Measure V) [μ.IsAddHaarMeasure] :
    VAddInvariantMeasure (SqCvLattice V) V μ :=
  ⟨fun d s _ => measure_preimage_add μ d.val s⟩



theorem SqCv_periodization [Countable (SqCvLattice V)] {μ : Measure V} [μ.IsAddHaarMeasure]
    {s : Set V} (hs : IsAddFundamentalDomain (SqCvLattice V) s μ) {f : V → ℝ}
    (hc : Continuous f) (hi : Integrable f μ) :
    IntegrableOn (fun y : V => ∑' d : SqCvLattice V, f (d.val + y)) s μ ∧
    (∫ y in s, ∑' d : SqCvLattice V, f (d.val + y) ∂μ) = ∫ y, f y ∂μ := by
  have := SqCv_vadd μ
  have hm (d : SqCvLattice V) : Measurable (fun y : V => f (d.val + y)) :=
    (hc.comp (continuous_const.add continuous_id)).measurable
  have hnorm : (∑' d : SqCvLattice V, ∫⁻ y in s, ‖f (d.val+y)‖ₑ ∂μ) < ∞ := by
    have he := hs.lintegral_eq_tsum'' (fun y => ‖f y‖ₑ)
    exact lt_of_eq_of_lt he.symm hi.2
  constructor
  · refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
    change (∫⁻ y in s, ‖∑' d : SqCvLattice V, f (d.val+y)‖ₑ ∂μ) < ∞
    refine lt_of_le_of_lt (lintegral_mono (fun y => enorm_tsum_le_tsum_enorm)) ?_
    rw [lintegral_tsum (fun d => (hm d).enorm.aemeasurable)]
    exact hnorm
  · rw [integral_tsum (fun d => (hm d).aestronglyMeasurable) hnorm.ne]
    exact (hs.integral_eq_tsum'' _ hi).symm

end




section
open MeasureTheory Finset
open scoped Pointwise

variable {ι κ : Type*} [Fintype ι]

noncomputable def SqCvAll (F : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ := ∏ i, F i (x i)

noncomputable def SqCvDot (e : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, (e i : ℝ) * x i

theorem SqCvDot_add (e : ι → ℤ) (x y : ι → ℝ) :
    SqCvDot e (x+y) = SqCvDot e x + SqCvDot e y := by
  simp [SqCvDot, mul_add, sum_add_distrib]

theorem SqCvDot_smul (e : ι → ℤ) (t : ℝ) (x : ι → ℝ) :
    SqCvDot e (t • x) = t * SqCvDot e x := by
  simp [SqCvDot, mul_sum, mul_left_comm]

theorem SqCvDot_cast (e n : ι → ℤ) :
    SqCvDot e (fun i => (n i : ℝ)) = ((∑ i, e i*n i : ℤ) : ℝ) := by
  simp [SqCvDot]

theorem SqCvDot_continuous (e : ι → ℤ) : Continuous (SqCvDot e) := by
  unfold SqCvDot
  fun_prop

theorem SqCvAll_shift {F : ι → ℝ → ℝ} {h : ℕ} {q : ι → ℤ} (hf : ∀ i, SqCvBand (q i) h (F i))
    (x : ι → ℝ) (n : ι → ℤ) :
    (SqCvAll F (fun i => x i + n i) : ℂ) =
      (SqCvAll F x : ℂ) * SqCvWave (SqCvDot q (fun i => (n i : ℝ))) := by
  unfold SqCvAll SqCvDot
  rw [Complex.ofReal_prod, Complex.ofReal_prod, SqCvWave_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa only [Int.cast_mul] using (hf i).shift (x i) (n i)

theorem SqCvAll_abs_shift {F : ι → ℝ → ℝ} {h : ℕ} {q : ι → ℤ}
    (hf : ∀ i, SqCvBand (q i) h (F i)) (x : ι → ℝ) (n : ι → ℤ) :
    |SqCvAll F (fun i => x i + n i)| = |SqCvAll F x| := by
  unfold SqCvAll
  rw [Finset.abs_prod, Finset.abs_prod]
  exact prod_congr rfl (fun i _ => (hf i).abs_shift (x i) (n i))

theorem SqCv_character_period {V : Submodule ℝ (ι → ℝ)} {q e : ι → ℤ}
    (hq : ∀ x ∈ V, SqCvDot q x = 0) (he : ∀ i, (2 : ℤ) ∣ q i-e i)
    (d : SqCvLattice V) : SqCvWave (SqCvDot e d.val.val) = 1 := by
  obtain ⟨n, hn⟩ := SqCv_lattice_int d
  have hv : d.val.val = (fun i => (n i : ℝ)) := (funext hn).symm
  have hh : (2 : ℤ) ∣ (∑ i, q i*n i) - ∑ i, e i*n i := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (he i) _
  have hx := hq d.val.val d.val.property
  rw [hv, SqCvDot_cast] at hx ⊢
  rw [← SqCvWave_eq hh, hx, SqCvWave_zero]

variable [Fintype κ] {v : ι → κ → ℤ}

theorem SqCv_relation_orth {q : ι → ℤ} (hq : ∀ j, ∑ i, q i * v i j = 0) :
    ∀ x ∈ SqCvSpace v, SqCvDot q x = 0 := by
  rintro _ ⟨θ, rfl⟩
  change (∑ i, (q i : ℝ) * ∑ j, (v i j : ℝ) * θ j) = 0
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_mul]
  have hj : ∑ i, (q i : ℝ) * (v i j : ℝ) = 0 := by exact_mod_cast hq j
  rw [hj, zero_mul]

theorem SqCv_nonrelation {e : ι → ℤ} (hn : ¬∀ j, ∑ i, e i * v i j = 0) :
    ∃ t : SqCvSpace v, SqCvDot e t.val = 1 := by
  obtain ⟨j, hj⟩ := not_forall.mp hn
  let c : SqCvSpace v := ⟨_, SqCv_column v j⟩
  have h : SqCvDot e c.val ≠ 0 := by
    rw [show c.val = (fun i => (v i j : ℝ)) from rfl, SqCvDot_cast]
    exact_mod_cast hj
  refine ⟨(SqCvDot e c.val)⁻¹ • c, ?_⟩
  change SqCvDot e ((SqCvDot e c.val)⁻¹ • c.val) = 1
  rw [SqCvDot_smul, inv_mul_cancel₀ h]

variable {V : Submodule ℝ (ι → ℝ)}

theorem SqCv_translate_integral [Countable (SqCvLattice V)]
    {μ : Measure V} [μ.IsAddHaarMeasure] {s : Set V}
    (hs : IsAddFundamentalDomain (SqCvLattice V) s μ) (t : V) {f : V → ℂ}
    (hf : ∀ (d : SqCvLattice V) y, f (d.val + y) = f y) :
    (∫ y in s, f y ∂μ) = ∫ y in s, f (t+y) ∂μ := by
  have := SqCv_vadd μ
  have hcomm : VAddCommClass (SqCvLattice V) V V := ⟨fun d z y => add_left_comm d.val z y⟩
  have ht := hs.vadd_of_comm t
  exact (hs.setIntegral_eq ht hf).trans
    ((measurePreserving_add_left μ t).setIntegral_image_emb
      (MeasurableEquiv.addLeft t).measurableEmbedding f s)

theorem SqCv_orthogonality [Countable (SqCvLattice (SqCvSpace v))]
    {μ : Measure (SqCvSpace v)} [μ.IsAddHaarMeasure] {s : Set (SqCvSpace v)}
    (hs : IsAddFundamentalDomain (SqCvLattice (SqCvSpace v)) s μ)
    {q e : ι → ℤ} (hq : ∀ j, ∑ i, q i * v i j = 0) (he : ∀ i, (2 : ℤ) ∣ q i-e i)
    (hn : ¬∀ j, ∑ i, e i * v i j = 0) :
    (∫ y in s, SqCvWave (SqCvDot e y.val) ∂μ) = 0 := by
  obtain ⟨t, ht⟩ := SqCv_nonrelation hn
  have hp := SqCv_character_period (SqCv_relation_orth hq) he
  have hi := SqCv_translate_integral hs t (f := fun y => SqCvWave (SqCvDot e y.val))
    (fun d y => by
      change SqCvWave (SqCvDot e (d.val.val + y.val)) = _
      rw [SqCvDot_add, SqCvWave_add, hp d, one_mul])
  have heq (y : SqCvSpace v) : SqCvWave (SqCvDot e (t+y).val) =
      -SqCvWave (SqCvDot e y.val) := by
    change SqCvWave (SqCvDot e (t.val+y.val)) = _
    rw [SqCvDot_add, SqCvWave_add, ht, SqCvWave_one, neg_one_mul]
  simp_rw [heq, integral_neg] at hi
  linear_combination hi / 2

end





section
open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ} {a Λ δ : ℝ} {q : ι → ℤ} {h : ℕ}

noncomputable def SqCvMass (F : ι → ℝ → ℝ) (n : ι → ℤ) (y : V) : ℝ :=
  ∑' d : SqCvLattice V, SqCvShift F (fun i => (n i : ℝ)) (d.val+y)

theorem SqCv_mass_nonneg (hs : ∀ i, SqCvShape a Λ δ (F i)) (n : ι → ℤ) (y : V) :
    0 ≤ SqCvMass F n y := by
  apply tsum_nonneg
  intro d
  exact prod_nonneg (fun i _ => (hs i).cut_nonneg _)

theorem SqCv_mass_at (hs : ∀ i, SqCvShape a Λ δ (F i)) (n : ι → ℤ)
    (y : V) (d : SqCvLattice V)
    (hd : ∀ i, |d.val.val i + y.val i - n i| < 1/2) :
    SqCvMass F n y = SqCvAll F (fun i => d.val.val i + y.val i - n i) := by
  unfold SqCvMass
  rw [tsum_eq_single d]
  · exact prod_congr rfl fun i _ => SqCvCut_inside (F i) (hd i)
  · intro w hw
    by_contra hn
    have hh := SqCv_shift_ne hs hn
    apply hw
    apply sub_eq_zero.mp
    apply SqCv_lattice_small
    intro i
    have h1 : |w.val.val i + y.val i - (n i : ℝ)| < 1/2 := hh i
    obtain ⟨hl, hr⟩ := abs_lt.mp h1
    obtain ⟨hl', hr'⟩ := abs_lt.mp (hd i)
    change |w.val.val i - d.val.val i| < 1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem SqCv_mass_central (hs : ∀ i, SqCvShape a Λ δ (F i))
    (hf : ∀ i, SqCvBand (q i) h (F i)) (hq : ∀ x ∈ V, SqCvDot q x = 0)
    (y : V) (hn : SqCvMass F 0 y ≠ 0) : SqCvMass F 0 y = SqCvAll F y.val := by
  obtain ⟨d, hd⟩ : ∃ d : SqCvLattice V,
      SqCvShift F (fun i => ((0 : ι → ℤ) i : ℝ)) (d.val+y) ≠ 0 := by
    by_contra! h0
    exact hn (by unfold SqCvMass; simp_rw [h0, tsum_zero])
  have he := SqCv_mass_at hs 0 y d (fun i => SqCv_shift_ne hs hd i)
  obtain ⟨n, hdn⟩ := SqCv_lattice_int d
  have ht := SqCvAll_shift hf y.val n
  have hz : SqCvDot q (fun i => (n i : ℝ)) = 0 := by
    rw [show (fun i => (n i : ℝ)) = d.val.val from funext hdn]
    exact hq _ d.val.property
  rw [hz, SqCvWave_zero, mul_one, Complex.ofReal_inj] at ht
  rw [he]
  simpa only [hdn, add_comm, Pi.zero_apply, Int.cast_zero, sub_zero] using ht

theorem SqCv_mass_same (hs : ∀ i, SqCvShape a Λ δ (F i))
    (hf : ∀ i, SqCvBand (q i) h (F i)) (y : V) (n m : ι → ℤ)
    (hn : ∀ i, |y.val i - (n i : ℝ)| < 1/2) (hm : SqCvSame V n m) :
    SqCvMass F m y = |SqCvAll F y.val| := by
  have hv : (fun i => (m i : ℝ) - n i) ∈ V := by
    simpa only [Pi.neg_def, neg_sub] using V.neg_mem hm
  let d : SqCvLattice V := ⟨⟨_, hv⟩, fun i => ⟨m i-n i, by simp⟩⟩
  have hd (i : ι) : d.val.val i + y.val i - m i = y.val i - n i := by
    change (m i : ℝ) - n i + y.val i - m i = _
    ring
  have he := SqCv_mass_at hs m y d (fun i => by rw [hd]; exact hn i)
  simp_rw [hd] at he
  rw [← abs_of_nonneg (SqCv_mass_nonneg hs m y), he]
  simpa only [Pi.neg_apply, Int.cast_neg, sub_eq_add_neg] using SqCvAll_abs_shift hf y.val (-n)

theorem SqCv_open_nearest (hs : ∀ i, SqCvShape a Λ δ (F i))
    (hf : ∀ i, SqCvBand (q i) h (F i)) {x : ι → ℝ} (hx : SqCvAll F x ≠ 0) :
    ∀ i, |x i - (round (x i) : ℝ)| < 1/2 := by
  intro i
  apply lt_of_le_of_ne (abs_sub_round _)
  intro he
  have h0 := (hs i).edge _ he
  have hh := (hf i).abs_shift (x i - round (x i)) (round (x i))
  rw [sub_add_cancel, h0, abs_zero, abs_eq_zero] at hh
  exact (prod_ne_zero_iff.mp hx i (mem_univ i)) hh

theorem SqCv_pointwise (hs : ∀ i, SqCvShape a Λ δ (F i))
    (hf : ∀ i, SqCvBand (q i) h (F i)) (hq : ∀ x ∈ V, SqCvDot q x = 0)
    {S : Finset (ι → ℤ)} (hc : SqCvCover V S) (y : V) :
    SqCvMass F 0 y - (∑ m ∈ S, SqCvMass F m y) ≤ SqCvAll F y.val := by
  have hn := sum_nonneg (s := S) (fun m _ => SqCv_mass_nonneg hs m y)
  by_cases h0 : SqCvMass F 0 y = 0
  · rw [h0]
    rcases le_or_gt 0 (SqCvAll F y.val) with hp | hp
    · exact (sub_nonpos.mpr hn).trans hp
    let n : ι → ℤ := fun i => round (y.val i)
    have hnear := SqCv_open_nearest hs hf hp.ne
    rcases hc n ⟨y.val, y.property, hnear⟩ with hh | ⟨m, hm, hh⟩
    · have he := SqCv_mass_same hs hf y n 0 hnear hh
      rw [h0, abs_of_neg hp] at he
      linarith
    · have hle : SqCvMass F m y ≤ ∑ j ∈ S, SqCvMass F j y :=
        single_le_sum (fun j _ => SqCv_mass_nonneg hs j y) hm
      rw [SqCv_mass_same hs hf y n m hnear hh, abs_of_neg hp] at hle
      linarith
  · rw [SqCv_mass_central hs hf hq y h0]
    exact sub_le_self _ hn

end




section
open MeasureTheory Finset

variable {ι κ : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {h : ℕ} {q : ι → ℤ}

theorem SqCvAll_decomp [DecidableEq ι] (hf : ∀ i, SqCvBand (q i) h (F i)) :
    ∃ (m : ι → ℕ) (c : ((i : ι) → Fin (m i)) → ℂ)
      (e : ((i : ι) → Fin (m i)) → ι → ℤ),
      (∀ j i, |e j i| ≤ (h : ℤ) ∧ (2 : ℤ) ∣ q i-e j i) ∧
      ∀ x, (SqCvAll F x : ℂ) = ∑ j, c j * SqCvWave (SqCvDot (e j) x) := by
  classical
  unfold SqCvBand at hf
  choose m c e he hx using hf
  refine ⟨m, (fun j => ∏ i, c i (j i)), (fun j i => e i (j i)), fun j i => he i (j i), ?_⟩
  intro x
  unfold SqCvAll SqCvDot
  rw [Complex.ofReal_prod]
  simp_rw [hx, SqCvWave_sum]
  rw [Fintype.prod_sum (fun i j => c i j * SqCvWave ((e i j : ℝ) * x i))]
  simp only [prod_mul_distrib]

theorem SqCv_bounded_integrable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [μ.IsAddHaarMeasure] {s : Set X}
    (hs : Bornology.IsBounded s) {f : X → E} (hf : Continuous f) :
    IntegrableOn f s μ :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

variable [Fintype κ] {v : ι → κ → ℤ}

theorem SqCv_fourier_witness [Countable (SqCvLattice (SqCvSpace v))]
    {μ : Measure (SqCvSpace v)} [μ.IsAddHaarMeasure] {s : Set (SqCvSpace v)}
    (hs : IsAddFundamentalDomain (SqCvLattice (SqCvSpace v)) s μ)
    (hb : Bornology.IsBounded s) (hq : ∀ j, ∑ i, q i * v i j = 0)
    (hf : ∀ i, SqCvBand (q i) h (F i))
    (hne : (∫ y in s, SqCvAll F y.val ∂μ) ≠ 0) :
    ∃ e : ι → ℤ, (∀ j, ∑ i, e i * v i j = 0) ∧
      (∀ i, |e i| ≤ (h : ℤ)) ∧ ∀ i, (2 : ℤ) ∣ q i - e i := by
  classical
  obtain ⟨m, c, e, he, hx⟩ := SqCvAll_decomp hf
  by_contra hn
  have hn' (j : (i : ι) → Fin (m i)) : ¬∀ k, ∑ i, e j i * v i k = 0 :=
    fun h0 => hn ⟨e j, h0, fun i => (he j i).1, fun i => (he j i).2⟩
  have hi (j : (i : ι) → Fin (m i)) :
      IntegrableOn (fun y : SqCvSpace v => c j * SqCvWave (SqCvDot (e j) y.val)) s μ :=
    SqCv_bounded_integrable hb (continuous_const.mul
      (SqCvWave_continuous.comp ((SqCvDot_continuous _).comp continuous_subtype_val)))
  apply hne
  rw [← Complex.ofReal_eq_zero, ← integral_complex_ofReal]
  simp_rw [hx]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply sum_eq_zero
  intro j _
  rw [integral_const_mul, SqCv_orthogonality hs hq (fun i => (he j i).2) (hn' j), mul_zero]

end





section
open MeasureTheory Finset

variable {ι κ : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ} {Λ δ : ℝ} {q : ι → ℤ} {h : ℕ}
  {S : Finset (ι → ℤ)} {E : (ι → ℤ) → ℝ}

theorem SqCv_central_positive [Countable (SqCvLattice V)] {μ : Measure V} [μ.IsAddHaarMeasure]
    {s : Set V} (hs : IsAddFundamentalDomain (SqCvLattice V) s μ) (hb : Bornology.IsBounded s)
    (hc : ∀ i, SqCvShape h Λ δ (F i)) (hf : ∀ i, SqCvBand (q i) h (F i))
    (hq : ∀ x ∈ V, SqCvDot q x = 0)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ)
    (ht : 2 * Real.exp ((h : ℝ)*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ))
    (htest : SqCvTest V Λ (δ/8) h S E) :
    0 < ∫ y in s, SqCvAll F y.val ∂μ := by
  obtain ⟨hcover, hE, hsmall⟩ := htest
  have hp (n : ι → ℤ) :
      Integrable (SqCvMass F n) (μ.restrict s) ∧
        (∫ y in s, SqCvMass F n y ∂μ) =
          ∫ y : V, SqCvShift F (fun i => (n i : ℝ)) y ∂μ := by
    have hn := SqCv_shift_nice (V := V) hc (fun i => (n i : ℝ))
    exact SqCv_periodization hs hn.1 (hn.integrable μ)
  have h0 : (∫ y in s, SqCvMass F 0 y ∂μ) = ∫ y, SqCvShift F 0 y ∂μ := by
    simpa only [Pi.zero_apply, Int.cast_zero] using! (hp 0).2
  have hi : IntegrableOn (fun y : V => SqCvAll F y.val) s μ := by
    apply SqCv_bounded_integrable hb
    exact continuous_finsetProd _ fun i _ =>
      (hc i).cont.comp ((continuous_apply i).comp continuous_subtype_val)
  have hleft := integrable_finsetSum S (fun n _ => (hp n).1)
  have hle := integral_mono ((hp 0).1.sub hleft) hi (fun y => SqCv_pointwise hc hf hq hcover y)
  apply lt_of_lt_of_le _ hle
  simp only [Pi.sub_apply]
  rw [integral_sub (hp 0).1 hleft, h0, integral_finsetSum S (fun n _ => (hp n).1)]
  apply sub_pos.mpr
  calc
    _ ≤ ∑ n ∈ S, Real.exp (-(h : ℝ) * E n) * (∫ y, SqCvShift F 0 y ∂μ) := by
      apply sum_le_sum
      intro n hn
      rw [(hp n).2]
      exact SqCv_compare hc (Nat.cast_nonneg _) hΛ hd ht μ (hE n hn)
    _ < _ := by
      rw [← sum_mul]
      exact mul_lt_of_lt_one_left (SqCv_shift_integral_pos hc μ) hsmall

variable [Fintype κ] {v : ι → κ → ℤ}


theorem SqCv_parity_test (hk : ∀ q : ℤ, ∃ f, SqCvShape h Λ δ f ∧ SqCvBand q h f)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ)
    (ht : 2 * Real.exp ((h : ℝ)*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ))
    (htest : SqCvTest (SqCvSpace v) Λ (δ/8) h S E) : SqCvParity v h := by
  let μ : Measure (SqCvSpace v) := Measure.addHaar
  obtain ⟨s, hs, hb, hcount⟩ := SqCv_domain v μ
  intro q hq
  choose F hc hf using fun i => hk (q i)
  have hpos := SqCv_central_positive hs hb hc hf (SqCv_relation_orth hq) hΛ hd ht htest
  exact SqCv_fourier_witness hs hb hq hf hpos.ne'

theorem SqCv_round_test (hk : ∀ q : ℤ, ∃ f, SqCvShape h Λ δ f ∧ SqCvBand q h f)
    (hΛ : 0 < Λ) (hd : 0 ≤ δ)
    (ht : 2 * Real.exp ((h : ℝ)*((δ/8)^2-δ^2/2)) ≤ 1/(4*Λ))
    (htest : SqCvTest (SqCvSpace v) Λ (δ/8) h S E) : SqCvRound v h :=
  (SqCv_parity_test hk hΛ hd ht htest).round

end





section



theorem SqCvParity.compatible {ι κ : Type*} [Fintype ι] {v : ι → κ → ℤ}
    {h : ℕ} (hp : SqCvParity v h) (a : ι → ℤ)
    (ha : ∃ b : ι → ℤ, ∀ j, ∑ i, a i * v i j = 2 * ∑ i, b i * v i j) :
    ∃ e : ι → ℤ, (∀ j, ∑ i, e i * v i j = 0) ∧
      (∀ i, |e i| ≤ (h : ℤ)) ∧ ∀ i, (2 : ℤ) ∣ a i - e i := by
  obtain ⟨b, hb⟩ := ha
  have hh (j : κ) : ∑ i, (a i - 2*b i) * v i j = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hb, sub_self]
  obtain ⟨e, he, heh, hd⟩ := hp (fun i => a i - 2*b i) hh
  refine ⟨e, he, heh, fun i => ?_⟩
  have := hd i
  omega



theorem SqCv_parity_criterion (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ u : ℝ, 0 < u ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → κ → ℤ)
        (S : Finset (ι → ℤ)) (E : (ι → ℤ) → ℝ),
        SqCvTest (SqCvSpace v) Λ u h S E → SqCvParity v h := by
  obtain ⟨δ, hd, k, hk⟩ := SqCv_kernels Λ hΛ
  refine ⟨δ/8, by positivity, k, fun h hh => ?_⟩
  intro ι κ _ _ v S E htest
  exact SqCv_parity_test (hk h hh).2 (by linarith) hd.le (hk h hh).1 htest



theorem SqCv_criterion (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ u : ℝ, 0 < u ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → κ → ℤ)
        (S : Finset (ι → ℤ)) (E : (ι → ℤ) → ℝ),
        SqCvTest (SqCvSpace v) Λ u h S E → SqCvRound v h := by
  obtain ⟨u, hu, k, hk⟩ := SqCv_parity_criterion Λ hΛ
  refine ⟨u, hu, k, fun h hh => ?_⟩
  intro ι κ _ _ v S E htest
  exact (hk h hh v S E htest).round

end





section
open Finset

variable {ι κ Γ E : Type*} [AddCommGroup Γ] {w : ι → Γ}
  {v : ι → κ → ℤ} {h : ℕ}


def SqCvFull (w : ι → Γ) (A : E → Γ →+ ℝ) : Prop :=
  ∀ f : Γ →+ ℝ, ∃ p : E, ∀ i, f (w i) = A p (w i)

theorem SqCvFull.space {A : E → Γ →+ ℝ} (ha : SqCvFull w A)
    {V : Submodule ℝ (ι → ℝ)}
    (hv : ∀ x, x ∈ V ↔ ∃ p : E, ∀ i, x i = A p (w i)) :
    V = SqCvGroupSpace w := by
  ext x
  rw [hv, SqCvGroupSpace_mem]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨A p,hp⟩
  · rintro ⟨f,hf⟩
    obtain ⟨p,hp⟩ := ha f
    exact ⟨p,fun i => (hf i).trans (hp i)⟩

variable [Fintype ι]


def SqCvGroupRound (w : ι → Γ) (h : ℕ) : Prop :=
  ∀ z ∈ AddSubgroup.closure (Set.range w),
    (∃ x : ι → ℝ, (∀ f : Γ →+ ℝ, ∑ i, x i * f (w i) = f z) ∧ ∀ i, |x i| ≤ (h : ℝ)) →
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (h : ℤ)

theorem SqCvGroupRound.model (hr : SqCvGroupRound w h)
    {A : E → Γ →+ ℝ} (ha : SqCvFull w A)
    (z : Γ) (hz : z ∈ AddSubgroup.closure (Set.range w))
    (x : ι → ℝ) (hx : ∀ p : E, ∑ i, x i * A p (w i) = A p z) (hb : ∀ i, |x i| ≤ (h : ℝ)) :
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (h : ℤ) := by
  refine hr z hz ⟨x, fun f => ?_, hb⟩
  obtain ⟨p, hp⟩ := ha f
  obtain ⟨a, he⟩ := (SqCv_lattice_rep _ _).mp hz
  simp_rw [hp, hx p, ← he, map_sum, map_zsmul, hp]

theorem SqCvRound.toGroup [Fintype κ] (hr : SqCvRound v h)
    (hv : SqCvSpace v = SqCvGroupSpace w)
    (hrel : ∀ a : ι → ℤ, (∀ j, ∑ i, a i * v i j = 0) ↔ ∑ i, a i • w i = 0) :
    SqCvGroupRound w h := by
  rintro z hz ⟨x,hx,hb⟩
  obtain ⟨b,he⟩ := (SqCv_lattice_rep _ _).mp hz
  let t (j : κ) := ∑ i, b i * v i j
  have ht (j : κ) : ∑ i, x i * (v i j : ℝ) = (t j : ℝ) := by
    have hc := SqCv_column v j
    rw [hv, SqCvGroupSpace_mem] at hc
    obtain ⟨f, hf⟩ := hc
    simp only [t, Int.cast_sum, Int.cast_mul, hf, hx f, ← he, map_sum, map_zsmul, zsmul_eq_mul]
  obtain ⟨e,he',hh⟩ := hr t ⟨b, fun _ => rfl⟩ ⟨x, ht, hb⟩
  refine ⟨e, ?_, hh⟩
  have hz' : ∑ i, (e i - b i) • w i = 0 := by
    apply (hrel (fun i => e i - b i)).mp
    intro j
    simp only [sub_mul, sum_sub_distrib, he', t, sub_self]
  simpa only [sub_smul, sum_sub_distrib, he, sub_eq_zero] using hz'

theorem SqCv_group_criterion (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ u : ℝ, 0 < u ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∀ {I G : Type*} [Fintype I] [AddCommGroup G] [IsAddTorsionFree G]
        (r : I → G) (S : Finset (I → ℤ)) (E : (I → ℤ) → ℝ),
        SqCvTest (SqCvGroupSpace r) Λ u h S E → SqCvGroupRound r h := by
  obtain ⟨u,hu,k,hk⟩ := SqCv_criterion Λ hΛ
  refine ⟨u,hu,k,fun a ha => ?_⟩
  intro I G _ _ _ r S E ht
  obtain ⟨_,v,hv,hr⟩ := SqCv_coordinates r
  exact (hk a ha v S E (hv.symm ▸ ht)).toGroup hv hr

end





section
open Finset

variable {ι E Γ : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {L : E →ₗ[ℝ] ℝ} {c R : ℝ}


theorem SqCv_polar_scale (hR : 0 ≤ R) (hc : 0 ≤ c)
    (h : ∀ p : E, R * (∑ i, |F p i|) ≤ 1 → L p ≤ c) (p : E) :
    L p ≤ c * (R * ∑ i, |F p i|) := by
  let B := R * ∑ i, |F p i|
  have hb : 0 ≤ B := by unfold B; positivity
  have he (t : ℝ) (ht : 0 ≤ t) : R * (∑ i, |F (t • p) i|) = t * B := by
    simp only [B, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      ← mul_sum]
    ring
  change L p ≤ c * B
  rcases hb.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    by_contra! hpos
    have hu := h (((c+1)/L p) • p) (by
      rw [he _ (by positivity), ← hz, mul_zero]; exact zero_le_one)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hu
    linarith
  · have hu := h (B⁻¹ • p) (by rw [he _ (by positivity), inv_mul_cancel₀ hp.ne'])
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at hu
    exact (div_le_iff₀ hp).mp hu

theorem SqCv_polar_weights (hR : 0 ≤ R) (hc : 0 ≤ c)
    (h : ∀ p : E, R * (∑ i, |F p i|) ≤ 1 → L p ≤ c) :
    ∃ x : ι → ℝ, (∀ p : E, ∑ i, x i * F p i = L p) ∧ ∀ i, |x i| ≤ c * R :=
  SqCv_weights_const (F := F) (L := L) (mul_nonneg hc hR)
    (fun p => by rw [mul_assoc]; exact SqCv_polar_scale hR hc h p)

theorem SqCv_shifted_box (hR : 0 ≤ R) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ R/2)
    (h : ∀ p : E, R * (∑ i, |F p i|) ≤ 1 → L p - ∑ i, x i * F p i ≤ 1/2) :
    ∃ y : ι → ℝ, (∀ p : E, ∑ i, y i * F p i = L p) ∧ ∀ i, |y i| ≤ R := by
  let D : E →ₗ[ℝ] ℝ :=
    { toFun := fun p => L p - ∑ i, x i * F p i
      map_add' := by
        intro p q
        simp only [map_add, Pi.add_apply, mul_add, sum_add_distrib]
        ring
      map_smul' := by
        intro c p
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum, mul_left_comm, RingHom.id_apply] }
  obtain ⟨d,hd,hb⟩ := SqCv_polar_weights (F := F) (L := D) hR (by norm_num : (0:ℝ) ≤ 1/2) h
  refine ⟨fun i => x i + d i, fun p => ?_, fun i => ?_⟩
  · simp only [add_mul, sum_add_distrib, hd p]
    exact add_sub_cancel _ _
  · exact (abs_add_le _ _).trans (by linarith [hb i, hx i])

variable [AddCommGroup Γ] {w : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {a : ℕ}

noncomputable def SqCvAt (z : Γ) : (Γ →+ ℝ) →ₗ[ℝ] ℝ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem SqCvGroupRound.polar (hp : SqCvGroupRound w a) (hf : SqCvFull w A)
    (z : Γ) (hz : z ∈ AddSubgroup.closure (Set.range w))
    (h : ∀ p : E, (a : ℝ) * (∑ i, |A p (w i)|) ≤ 1 → A p z ≤ 1) :
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (a : ℤ) := by
  obtain ⟨x,hx,hb⟩ := SqCv_polar_weights (F := (SqCvAllEval w).comp A)
    (L := (SqCvAt z).comp A) (Nat.cast_nonneg a) zero_le_one h
  exact hp.model hf z hz x hx (by simpa using hb)

theorem SqCvGroupRound.shift (hp : SqCvGroupRound w a) (hf : SqCvFull w A)
    (z : Γ) (hz : z ∈ AddSubgroup.closure (Set.range w))
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (h : ∀ p : E, (a : ℝ) * (∑ i, |A p (w i)|) ≤ 1 →
      A p z - ∑ i, x i * A p (w i) ≤ 1/2) :
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (a : ℤ) := by
  obtain ⟨y,hy,hb⟩ := SqCv_shifted_box (F := (SqCvAllEval w).comp A)
    (L := (SqCvAt z).comp A) (Nat.cast_nonneg a) x hx h
  exact hp.model hf z hz y hy hb

end





section
open Finset
open scoped RealInnerProductSpace

variable {ι E Γ : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : E →ₗ[ℝ] (ι → ℝ)} {R L B ρ c : ℝ} {n : ℕ} {v : Fin n → E}

theorem SqCvNet.test (hn : SqCvNet (SqCvFamily F R) ρ B v)
    {D : E →ₗ[ℝ] ℝ} (hk : LinearMap.ker F ≤ LinearMap.ker D)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hd : ∀ p, D p ≤ L * ‖p‖)
    (hv : ∀ j, |D (v j)| ≤ c)
    (p : E) (hp : R * ∑ i, |F p i| ≤ 1) :
    D p ≤ L*ρ + B*c := by
  obtain ⟨q,hq,he⟩ := SqCvFamily.rep (F := F) (R := R) hp
  have he' : D q = D p := by
    have hh := LinearMap.mem_ker.mp (hk (LinearMap.mem_ker.mpr
      (show F (q-p) = 0 by rw [map_sub,he,sub_self])))
    rwa [map_sub,sub_eq_zero] at hh
  obtain ⟨d,hb,hr⟩ := hn.2 q hq
  have h₁ := (hd _).trans (mul_le_mul_of_nonneg_left hr hL)
  have h₂ : D (∑ j, d j • v j) ≤ B*c := by
    rw [map_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hc)
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [map_smul, smul_eq_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  rw [map_sub, he'] at h₁
  linarith only [h₁,h₂]



theorem SqCvNet.weights (hn : SqCvNet (SqCvFamily F R) ρ B v)
    {D : E →ₗ[ℝ] ℝ} (hk : LinearMap.ker F ≤ LinearMap.ker D)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hd : ∀ p, D p ≤ L * ‖p‖)
    (hv : ∀ j, |D (v j)| ≤ c)
    {s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hcost : L*ρ + B*c ≤ s) :
    ∃ x : ι → ℝ, (∀ p : E, ∑ i, x i * F p i = D p) ∧ ∀ i, |x i| ≤ s * R :=
  SqCv_polar_weights hR hs (fun p hp => (hn.test hk hL hc hd hv p hp).trans hcost)

variable [AddCommGroup Γ] {w : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {a : ℕ} {z : Γ}


noncomputable def SqCvResidual (A : E →ₗ[ℝ] (Γ →+ ℝ)) (w : ι → Γ) (z : Γ) (x : ι → ℝ) :
    E →ₗ[ℝ] ℝ where
  toFun p := A p z - ∑ i, x i * A p (w i)
  map_add' p q := by
    simp only [map_add, AddMonoidHom.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t p := by
    simp only [map_smul, AddMonoidHom.smul_apply, smul_eq_mul, mul_sub, mul_sum, mul_left_comm,
      RingHom.id_apply]

omit [FiniteDimensional ℝ E] in
theorem SqCvResidual.ker (A : E →ₗ[ℝ] (Γ →+ ℝ)) (x : ι → ℝ)
    (hz : z ∈ AddSubgroup.closure (Set.range w)) :
    LinearMap.ker ((SqCvAllEval w).comp A) ≤ LinearMap.ker (SqCvResidual A w z x) := by
  intro p hp
  have he (i : ι) : A p (w i) = 0 := congrFun (LinearMap.mem_ker.mp hp) i
  obtain ⟨b,hb⟩ := (SqCv_lattice_rep _ _).mp hz
  rw [LinearMap.mem_ker]
  change A p z - ∑ i, x i * A p (w i) = 0
  simp only [← hb,map_sum,map_zsmul,he,smul_zero,mul_zero,sum_const_zero,sub_zero]

theorem SqCvNet.shift (hn : SqCvNet (SqCvFamily ((SqCvAllEval w).comp A) a) ρ B v)
    (hz : z ∈ AddSubgroup.closure (Set.range w)) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hd : ∀ p, A p z - ∑ i, x i * A p (w i) ≤ L * ‖p‖)
    (hv : ∀ j, |A (v j) z - ∑ i, x i * A (v j) (w i)| ≤ c)
    (hcost : L*ρ + B*c ≤ 1/2) :
    ∃ y : ι → ℝ, (∀ p, ∑ i, y i * A p (w i) = A p z) ∧ ∀ i, |y i| ≤ (a:ℝ) :=
  SqCv_shifted_box (F := (SqCvAllEval w).comp A) (L := (SqCvAt z).comp A)
    (Nat.cast_nonneg a) x hx
    (fun p hp => (hn.test (SqCvResidual.ker A x hz) hL hc hd hv p hp).trans hcost)


theorem SqCvGroupRound.finite (hr : SqCvGroupRound w a) (hf : SqCvFull w A)
    (hn : SqCvNet (SqCvFamily ((SqCvAllEval w).comp A) a) ρ B v)
    (hz : z ∈ AddSubgroup.closure (Set.range w)) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hd : ∀ p, A p z - ∑ i, x i * A p (w i) ≤ L * ‖p‖)
    (hv : ∀ j, |A (v j) z - ∑ i, x i * A (v j) (w i)| ≤ c)
    (hcost : L*ρ + B*c ≤ 1/2) :
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (a:ℤ) := by
  obtain ⟨y,hy,hb⟩ := hn.shift hz x hx hL hc hd hv hcost
  exact hr.model hf z hz y hy hb

end





section
open Finset
open scoped RealInnerProductSpace

variable {ι E E' : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {R M ρ : ℝ} {m n : ℕ}

theorem SqCvSize.sum_le (F : E →ₗ[ℝ] (ι → ℝ)) (hR : 0 ≤ R)
    (u : Fin n → E) (d : Fin n → ℝ) :
    SqCvSize F R (∑ j, d j • u j) ≤ ∑ j, |d j| * SqCvSize F R (u j) := by
  simp_rw [← SqCvSize.smul F R]
  unfold SqCvSize
  rw [← mul_sum, sum_comm (f := fun j i => |F (d j • u j) i|)]
  apply mul_le_mul_of_nonneg_left _ hR
  apply sum_le_sum
  intro i _
  rw [map_sum, Finset.sum_apply]
  exact abs_sum_le_sum_abs _ _

theorem SqCvSize.span (hR : 0 ≤ R) (hρ : 0 ≤ ρ) {u : Fin n → E} (hu : Orthonormal ℝ u)
    (hb : ∀ i, ρ * SqCvSize F R (u i) ≤ M) {p : E}
    (hp : p ∈ Submodule.span ℝ (Set.range u)) (hn : ‖p‖ = 1) :
    ρ * SqCvSize F R p ≤ n*M := by
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  have hd (j : Fin n) : |d j| ≤ 1 := by
    rw [← hu.inner_right_sum d (mem_univ j)]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hu.1 j,hn,one_mul])
  apply (mul_le_mul_of_nonneg_left (SqCvSize.sum_le F hR u d) hρ).trans
  rw [mul_sum]
  have hsum : ∑ _j : Fin n, M = n*M := by simp
  rw [← hsum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (SqCvSize.nonneg F hR _) (hd i)) hρ).trans (hb i)

variable [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']

theorem SqCvFrame.restrict {W : Submodule ℝ E} (h : SqCvFrame F R ρ M W n)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (T : E →ₗ[ℝ] E')
    (hd : m + Module.finrank ℝ E' ≤ n) :
    SqCvFrame F R ρ (n*M) (LinearMap.ker T) m := by
  obtain ⟨u,hu,_,hb⟩ := h
  let P := Submodule.span ℝ (Set.range u)
  have : Module.Finite ℝ P := Module.Finite.span_of_finite ℝ (Set.finite_range u)
  have hP : Module.finrank ℝ P = n := by
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  let S := LinearMap.ker (T.domRestrict P)
  have hs : m ≤ Module.finrank ℝ S := by
    have hh := (T.domRestrict P).finrank_range_add_finrank_ker
    have hr := (LinearMap.range (T.domRestrict P)).finrank_le
    unfold S
    omega
  let b := stdOrthonormalBasis ℝ S
  let r (i : Fin m) : S := b (Fin.castLE hs i)
  let v (i : Fin m) := (r i).val.val
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪b (Fin.castLE hs i), b (Fin.castLE hs j)⟫ = _
    simp only [orthonormal_iff_ite.mp b.orthonormal, (Fin.castLE_injective hs).eq_iff]
  exact ⟨v,hv,fun i => (r i).property,fun i =>
    SqCvSize.span hR hρ hu hb (r i).val.property (hv.1 i)⟩



theorem SqCvFamily.restrict [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E')
    (hR : 0 < R) (hρ : 0 ≤ ρ) {k : ℕ} (hd : m + Module.finrank ℝ E' ≤ k+1)
    (he : ¬ SqCvFrame F R ρ (((k+1:ℕ):ℝ)*2^k) (LinearMap.ker T) m) :
    ∃ n ≤ k, ∃ v : Fin n → E, SqCvNet (SqCvFamily F R) ρ (2^k-1) v :=
  (SqCvFamily.compress F hR hρ k).resolve_right (fun hs => he (hs.restrict hR.le hρ T hd))

end





section
open Finset
open scoped RealInnerProductSpace

variable {ι E Γ E' : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup Γ] {w : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {a k n : ℕ} {ρ : ℝ} {v : Fin n → E}



def SqCvFiniteTests (w : ι → Γ) (A : E →ₗ[ℝ] (Γ →+ ℝ)) (a k : ℕ)
    (ρ : ℝ) (v : Fin n → E) : Prop :=
  (∀ j, v j ∈ SqCvFamily ((SqCvAllEval w).comp A) a) ∧
  ∀ z ∈ AddSubgroup.closure (Set.range w), ∀ x : ι → ℝ, (∀ i, |x i| ≤ (a:ℝ)/2) →
    (∀ p : E, A p z - ∑ i, x i * A p (w i) ≤ (1/(4*ρ)) * ‖p‖) →
    (∀ j, |A (v j) z - ∑ i, x i * A (v j) (w i)| ≤ 1/(4*(2:ℝ)^k)) →
    ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (a:ℤ)

variable [FiniteDimensional ℝ E]

theorem SqCv_cost (hρ : 0 < ρ) (k : ℕ) :
    1/(4*ρ) * ρ + ((2:ℝ)^k-1) * (1/(4*2^k)) ≤ 1/2 := by
  field_simp
  linarith

theorem SqCvNet.tests (hn : SqCvNet (SqCvFamily ((SqCvAllEval w).comp A) a) ρ (2^k-1) v)
    (hρ : 0 < ρ) (hp : SqCvGroupRound w a) (hf : SqCvFull w A) :
    SqCvFiniteTests w A a k ρ v :=
  ⟨hn.1,fun _ hz x hx hd hv => hp.finite hf hn hz x hx
    (by positivity) (by positivity) hd hv (SqCv_cost hρ k)⟩



theorem SqCvGroupRound.tests [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']
    (hp : SqCvGroupRound w a) (hf : SqCvFull w A) (ha : 0 < a) (hρ : 0 < ρ)
    (T : E →ₗ[ℝ] E') {m : ℕ} (hd : m + Module.finrank ℝ E' ≤ k+1)
    (he : ¬ SqCvFrame ((SqCvAllEval w).comp A) a ρ (((k+1:ℕ):ℝ)*2^k) (LinearMap.ker T) m) :
    ∃ n ≤ k, ∃ v : Fin n → E, SqCvFiniteTests w A a k ρ v := by
  obtain ⟨n,hn,v,hv⟩ := SqCvFamily.restrict T (Nat.cast_pos.mpr ha) hρ.le hd he
  exact ⟨n,hn,v,hv.tests hρ hp hf⟩

omit [FiniteDimensional ℝ E] in

theorem SqCvFiniteTests.separate (ht : SqCvFiniteTests w A a k ρ v)
    {z : Γ} (hz : z ∈ AddSubgroup.closure (Set.range w)) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hd : ∀ p : E, A p z - ∑ i, x i * A p (w i) ≤ (1/(4*ρ)) * ‖p‖)
    (hbad : ¬ ∃ e : ι → ℤ, ∑ i, e i • w i = z ∧ ∀ i, |e i| ≤ 2 * (a:ℤ)) :
    ∃ j, 1/(4*(2:ℝ)^k) < |A (v j) z - ∑ i, x i * A (v j) (w i)| := by
  by_contra! h
  exact hbad (ht.2 z hz x hx hd h)

end




section
open Finset

variable {ι κ σ Γ E F : Type*} [AddCommGroup Γ] {w : ι → Γ}
  {A : E → Γ →+ ℝ}

theorem SqCvFull.reindex (ha : SqCvFull w A) (f : κ → ι) :
    SqCvFull (fun i => w (f i)) A := by
  intro g
  obtain ⟨p,hp⟩ := ha g
  exact ⟨p,fun i => hp (f i)⟩

theorem SqCv_attach_closure (w : ι → Γ) (S : Finset ι) :
    AddSubgroup.closure (w '' (S : Set ι)) =
      AddSubgroup.closure (Set.range (fun i : S => w i)) := by
  apply congrArg AddSubgroup.closure
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.property,rfl⟩

variable [Fintype σ]

theorem SqCv_tag_form (g : Γ × (σ → ℤ) →+ ℝ) :
    ∃ (f : Γ →+ ℝ) (z : σ → ℝ), ∀ (x : Γ) (n : σ → ℤ),
      g (x,n) = f x + ∑ j, z j * (n j : ℝ) := by
  classical
  let e (j : σ) : Γ × (σ → ℤ) := (0, Pi.single j 1)
  let f : Γ →+ ℝ := g.comp (AddMonoidHom.inl Γ (σ → ℤ))
  refine ⟨f, fun j => g (e j), fun x n => ?_⟩
  have he : (x,n) = (x,0) + ∑ j, n j • e j := by
    ext i
    · simp [e, Prod.fst_sum]
    · simp [e, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [he, map_add, map_sum]
  change f x + _ = _
  apply congrArg (f x + ·)
  exact sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem SqCvFull.shear (ha : SqCvFull w A) (n : ι → σ → ℤ)
    (B : F → (Γ × (σ → ℤ) →+ ℝ))
    (hb : ∀ (p : E) (z : σ → ℝ), ∃ q : F, ∀ i,
      B q (w i,n i) = A p (w i) + ∑ j, z j * (n i j : ℝ)) :
    SqCvFull (fun i => (w i,n i)) B := by
  intro g
  obtain ⟨f,z,hf⟩ := SqCv_tag_form g
  obtain ⟨p,hp⟩ := ha f
  obtain ⟨q,hq⟩ := hb p z
  exact ⟨q, fun i => by rw [hf, hp, hq]⟩

end





section
open Finset


def SqAmAdmissible (S : Finset ℤ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, B.Nonempty → A.Nonempty →
    (∑ a ∈ A, a) = (∑ a ∈ B, a) → A.card = B.card


lemma SqAmAdmissible_all {S A B : Finset ℤ} (hs : SqAmAdmissible S)
    (hp : ∀ a ∈ S, 0 < a) (ha : A ⊆ S) (hb : B ⊆ S)
    (he : (∑ a ∈ A, a) = (∑ a ∈ B, a)) : A.card = B.card := by
  have pos (U : Finset ℤ) (hu : U ⊆ S) (hne : U.Nonempty) : 0 < ∑ a ∈ U, a :=
    sum_pos (fun i hi => hp _ (hu hi)) hne
  rcases A.eq_empty_or_nonempty with h|h <;> rcases B.eq_empty_or_nonempty with k|k
  · rw [h,k]
  · have := pos B hb k
    rw [← he,h,sum_empty] at this
    exact (lt_irrefl _ this).elim
  · have := pos A ha h
    rw [he,k,sum_empty] at this
    exact (lt_irrefl _ this).elim
  · exact hs A ha B hb k h he

section
variable {ι G : Type*} [AddCommGroup G]
variable {T U V : Finset ι} {a : ι → ℤ} {h : ℕ} {p q : ℤ}

def SqAmCharged (a : ι → ℤ) (i : ι) : ℤ × ℤ := (a i, 1)

lemma SqAmCharged_sum (a : ι → ℤ) (S : Finset ι) :
    S.sum (SqAmCharged a) = (S.sum a, (S.card:ℤ)) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, SqAmCharged]

lemma SqAmCharged_rep :
    SqAmRep (SqAmCharged a) U h (p,q) ↔
      ∃ c : ι → ℤ, (∀ i ∈ U, |c i| ≤ (h:ℤ)) ∧
        ∑ i ∈ U, c i * a i = p ∧ ∑ i ∈ U, c i = q := by
  unfold SqAmRep
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  simp [SqAmCharged]

lemma SqAmRep_map (π : G →+ ℤ) (r : G →+ ℤ) {w : ι → G} {x : G}
    (hπ : ∀ i ∈ U, π (w i) = a i) (hr : ∀ i ∈ U, r (w i) = 1)
    (hx : SqAmRep w U h x) : SqAmRep (SqAmCharged a) U h (π x, r x) := by
  obtain ⟨c,hc,rfl⟩ := hx
  refine SqAmCharged_rep.mpr ⟨c,hc,?_,?_⟩
  · rw [map_sum]
    exact sum_congr rfl fun i hi => by simp [map_zsmul, hπ i hi]
  · rw [map_sum]
    exact sum_congr rfl fun i hi => by simp [map_zsmul, hr i hi]

lemma SqAmCharged_one :
    SqAmRep (SqAmCharged a) T 1 (p,q) ↔
      ∃ A ⊆ T, ∃ B ⊆ T, A.sum a - B.sum a = p ∧ (A.card:ℤ) - B.card = q := by
  rw [SqAmRep_one_iff]
  simp only [SqAmCharged_sum, Prod.mk_sub_mk, Prod.mk.injEq]



theorem SqAm_physical (ht : SqAmCovers (SqAmCharged a) T U h)
    (hi : Set.InjOn a (↑T)) (hv : V ⊆ U)
    (hx : SqAmRep (SqAmCharged a) V h (p,q)) :
    ∃ A ⊆ T.image a, ∃ B ⊆ T.image a, (∑ z ∈ A, z) - (∑ z ∈ B, z) = p ∧
      (A.card:ℤ) - B.card = q := by
  obtain ⟨A,hA,B,hB,he,hc⟩ := SqAmCharged_one.mp (ht.2 _ (SqAmRep_mono hv hx))
  have ia : Set.InjOn a (↑A) := hi.mono hA
  have ib : Set.InjOn a (↑B) := hi.mono hB
  refine ⟨A.image a,image_subset_image hA,B.image a,image_subset_image hB,?_,?_⟩
  · rw [sum_image ia, sum_image ib]
    exact he
  · rwa [card_image_of_injOn ia, card_image_of_injOn ib]


theorem SqAm_zero_charge (ht : SqAmCovers (SqAmCharged a) T U h)
    (hi : Set.InjOn a (↑T)) (hp : ∀ i ∈ T, 0 < a i)
    (hs : SqAmAdmissible (T.image a)) (hv : V ⊆ U)
    (hx : SqAmRep (SqAmCharged a) V h (0,q)) : q = 0 := by
  obtain ⟨A,hA,B,hB,he,hc⟩ := SqAm_physical ht hi hv hx
  have hh := SqAmAdmissible_all hs (forall_mem_image.mpr hp)
    hA hB (sub_eq_zero.mp he)
  rw [← hc,hh,sub_self]



theorem SqAm_deeper (ht : SqAmCovers (SqAmCharged a) T U h)
    (hi : Set.InjOn a (↑T)) (hp : ∀ i ∈ T, 0 < a i)
    (hb : 0 < p) (hne : p ∉ T.image a) (hv : V ⊆ U)
    (hx : SqAmRep (SqAmCharged a) V h (p,0)) :
    ¬ SqAmAdmissible (insert p (T.image a)) := by
  intro hs
  obtain ⟨A,hA,B,hB,he,hc⟩ := SqAm_physical ht hi hv hx
  have hn : p ∉ B := fun h => hne (hB h)
  have he' : (∑ z ∈ A, z) = ∑ z ∈ insert p B, z := by
    rw [sum_insert hn]
    exact sub_eq_iff_eq_add.mp he
  have hpos : ∀ z ∈ insert p (T.image a), (0:ℤ) < z :=
    by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hb
      · exact (forall_mem_image.mpr hp) z hz
  have h := SqAmAdmissible_all hs hpos (hA.trans (subset_insert _ _))
    (insert_subset_insert p hB) he'
  rw [card_insert_of_notMem hn] at h
  omega


theorem SqAm_admissible_iff (S : Finset ℤ) (hp : ∀ z ∈ S, 0 < z) :
    SqAmAdmissible S ↔ ∀ q, SqAmRep (SqAmCharged id) S 1 (0,q) → q = 0 := by
  constructor
  · intro hs q hx
    obtain ⟨A,hA,B,hB,he,hc⟩ := SqAmCharged_one.mp hx
    have hh := SqAmAdmissible_all hs hp hA hB (sub_eq_zero.mp he)
    rw [← hc,hh,sub_self]
  · intro hz A hA B hB _ _ he
    have h := hz ((A.card:ℤ) - B.card) (SqAmCharged_one.mpr
      ⟨A,hA,B,hB,sub_eq_zero.mpr he,rfl⟩)
    omega



theorem SqAm_rounded (ht : SqAmCovers (SqAmCharged a) T U h)
    (hi : Set.InjOn a (↑T)) (hp : ∀ i ∈ T, 0 < a i)
    (hs : SqAmAdmissible (T.image a)) (hv : V ⊆ U)
    (π r : G →+ ℤ) (w : ι → G) (hπ : ∀ i ∈ V, π (w i) = a i)
    (hr : ∀ i ∈ V, r (w i) = 1) (L Z : Set G)
    (hround : ∀ x ∈ L ∩ Z, SqAmRep w V h x) :
    (∀ x ∈ L ∩ Z, π x = 0 → r x = 0) ∧
    (∀ x ∈ L ∩ Z, 0 < π x → π x ∉ T.image a → r x = 0 →
      ¬ SqAmAdmissible (insert (π x) (T.image a))) := by
  constructor
  · intro x hx hzero
    have h := SqAmRep_map π r hπ hr (hround x hx)
    rw [hzero] at h
    exact SqAm_zero_charge ht hi hp hs hv h
  · intro x hx hb hn hg
    have h := SqAmRep_map π r hπ hr (hround x hx)
    rw [hg] at h
    exact SqAm_deeper ht hi hp hb hn hv h

lemma SqAmSumset_mem {v : ι → G} {x : G} :
    x ∈ SqAmSumset v T ↔ ∃ U ⊆ T, U.sum v = x := by
  classical
  simp only [SqAmSumset, mem_image, mem_powerset]


theorem SqAm_tag_card (a : ι → ℤ) (T : Finset ι)
    (hi : Set.InjOn a (↑T)) (hp : ∀ i ∈ T, 0 < a i)
    (hs : SqAmAdmissible (T.image a)) :
    (SqAmSumset (SqAmCharged a) T).card = (SqAmSumset a T).card := by
  classical
  have proj : (SqAmSumset (SqAmCharged a) T).image Prod.fst = SqAmSumset a T := by
    ext x
    rw [mem_image, SqAmSumset_mem]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨A,hA,rfl⟩ := SqAmSumset_mem.mp hz
      exact ⟨A,hA,by rw [SqAmCharged_sum]⟩
    · rintro ⟨A,hA,rfl⟩
      exact ⟨_,SqAmSumset_mem.mpr ⟨A,hA,rfl⟩,by rw [SqAmCharged_sum]⟩
  rw [← proj, card_image_of_injOn]
  intro x hx y hy he
  obtain ⟨A,hA,rfl⟩ := SqAmSumset_mem.mp hx
  obtain ⟨B,hB,rfl⟩ := SqAmSumset_mem.mp hy
  rw [SqAmCharged_sum, SqAmCharged_sum] at he ⊢
  have ia : Set.InjOn a (↑A) := hi.mono hA
  have ib : Set.InjOn a (↑B) := hi.mono hB
  have hh := SqAmAdmissible_all hs (forall_mem_image.mpr hp)
    (image_subset_image hA) (image_subset_image hB)
    (by rw [sum_image ia, sum_image ib]; exact he)
  rw [card_image_of_injOn ia, card_image_of_injOn ib] at hh
  exact Prod.ext he (congrArg (Nat.cast : ℕ → ℤ) hh)

end
end





section
open Finset

variable {ι Γ E : Type*} [AddCommGroup Γ] {w : ι → Γ}
  {S T U : Finset ι} {h a : ℕ} {z : Γ}



theorem SqCv_rep (ha : 2*a ≤ h) (e : S → ℤ)
    (he : ∑ i : S, e i • w i = z) (hb : ∀ i, |e i| ≤ 2 * (a : ℤ)) :
    SqAmRep w S h z := by
  classical
  let c (i : ι) := if hi : i ∈ S then e ⟨i, hi⟩ else 0
  refine ⟨c,fun i hi => ?_,?_⟩
  · rw [show c i = e ⟨i,hi⟩ by simp [c, hi]]
    exact (hb _).trans (by exact_mod_cast ha)
  · rw [← sum_attach S]
    simpa [c, univ_eq_attach] using he

def SqCvZone (w : ι → Γ) (S : Finset ι) (A : E → Γ →+ ℝ) (a : ℕ) : Set Γ :=
  {z | ∃ x : S → ℝ, (∀ p : E, ∑ i : S, x i * A p (w i) = A p z) ∧ ∀ i, |x i| ≤ (a:ℝ)}

variable {A : E → Γ →+ ℝ}

theorem SqCvGroupRound.rep (hp : SqCvGroupRound (fun i : S => w i) a)
    (hf : SqCvFull (fun i : S => w i) A) (ha : 2*a ≤ h)
    (z : Γ) (hz : z ∈ (AddSubgroup.closure (w '' (S : Set ι)) : Set Γ) ∩ SqCvZone w S A a) :
    SqAmRep w S h z := by
  obtain ⟨hz,x,hx,hb⟩ := hz
  rw [SqCv_attach_closure] at hz
  obtain ⟨e,he,hb'⟩ := hp.model hf z hz x hx hb
  exact SqCv_rep ha e he hb'

theorem SqCvGroupRound.charged (hp : SqCvGroupRound (fun i : S => w i) a)
    (hf : SqCvFull (fun i : S => w i) A) (ha : 2*a ≤ h)
    {b : ι → ℤ} (ht : SqAmCovers (SqAmCharged b) T U h)
    (hi : Set.InjOn b (↑T)) (hb : ∀ i ∈ T, 0 < b i)
    (hs : SqAmAdmissible (T.image b)) (hu : S ⊆ U)
    (π r : Γ →+ ℤ) (hπ : ∀ i ∈ S, π (w i) = b i) (hr : ∀ i ∈ S, r (w i) = 1) :
    let D := (AddSubgroup.closure (w '' (S : Set ι)) : Set Γ) ∩ SqCvZone w S A a
    (∀ y ∈ D, π y = 0 → r y = 0) ∧
    (∀ y ∈ D, 0 < π y → π y ∉ T.image b → r y = 0 →
      ¬ SqAmAdmissible (insert (π y) (T.image b))) :=
  SqAm_rounded ht hi hb hs hu π r w hπ hr _ _ (hp.rep hf ha)

variable [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] (Γ →+ ℝ)}

theorem SqCvZone.shift (x : S → ℝ) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (h : ∀ p : E, (a : ℝ) * (∑ i : S, |B p (w i)|) ≤ 1 →
      B p z - ∑ i : S, x i * B p (w i) ≤ 1/2) :
    z ∈ SqCvZone w S B a :=
  SqCv_shifted_box (F := (SqCvAllEval (fun i : S => w i)).comp B)
    (L := (SqCvAt z).comp B) (Nat.cast_nonneg a) x hx h

theorem SqCvZone.polar (h : ∀ p : E, (a : ℝ) * (∑ i : S, |B p (w i)|) ≤ 1 → B p z ≤ 1) :
    z ∈ SqCvZone w S B a := by
  obtain ⟨x,hx,hb⟩ := SqCv_polar_weights (F := (SqCvAllEval (fun i : S => w i)).comp B)
    (L := (SqCvAt z).comp B) (Nat.cast_nonneg a) zero_le_one h
  exact ⟨x,hx,by simpa using hb⟩

end





section
open Finset

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S T U : Finset ι}
  {a h k n : ℕ} {ρ : ℝ} {v : Fin n → E} {b : ι → ℤ}


def SqCvExcluded (π grade : Γ →+ ℤ) (J : Finset ℤ) (z : Γ) : Prop :=
  (π z = 0 ∧ grade z ≠ 0) ∨
    (0 < π z ∧ π z ∉ J ∧ grade z = 0 ∧ SqAmAdmissible (insert (π z) J))



theorem SqCvFiniteTests.outside
    (hp : SqCvFiniteTests (fun i : S => w i) A a k ρ v) (ha : 2*a ≤ h)
    (ht : SqAmCovers (SqAmCharged b) T U h)
    (hi : Set.InjOn b (↑T)) (hb : ∀ i ∈ T, 0 < b i)
    (hs : SqAmAdmissible (T.image b)) (hu : S ⊆ U)
    (π grade : Γ →+ ℤ) (hπ : ∀ i ∈ S, π (w i) = b i) (hg : ∀ i ∈ S, grade (w i) = 1)
    (z y : Γ) (hz : SqCvExcluded π grade (T.image b) z) (hy : π y = 0) (hr : grade y = 0)
    (hl : z-y ∈ AddSubgroup.closure (w '' (S : Set ι)))
    (x : S → ℝ) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hd : ∀ p : E, A p z - ∑ i : S, x i * A p (w i) - A p y ≤ (1/(4*ρ)) * ‖p‖) :
    ∃ j, 1/(4*(2:ℝ)^k) <
      |A (v j) z - ∑ i : S, x i * A (v j) (w i) - A (v j) y| := by
  rw [SqCv_attach_closure] at hl
  have he (p : E) : A p (z-y) - ∑ i : S, x i * A p (w i) =
      A p z - ∑ i : S, x i * A p (w i) - A p y := by
    rw [map_sub,sub_right_comm]
  have hbad : ¬ ∃ e : S → ℤ, ∑ i : S, e i • w i = z-y ∧ ∀ i, |e i| ≤ 2 * (a:ℤ) := by
    rintro ⟨e,he',hc⟩
    have hh := SqAmRep_map π grade hπ hg (SqCv_rep (w := w) ha e he' hc)
    rw [map_sub,map_sub,hy,hr,sub_zero,sub_zero] at hh
    rcases hz with ⟨hz,hne⟩ | ⟨hpos,hnew,hzero,had⟩
    · rw [hz] at hh
      exact hne (SqAm_zero_charge ht hi hb hs hu hh)
    · rw [hzero] at hh
      exact SqAm_deeper ht hi hb hpos hnew hu hh had
  obtain ⟨j,hj⟩ := hp.separate hl x hx (fun p => (he p).trans_le (hd p)) hbad
  exact ⟨j,by rwa [← he]⟩

end





section
open Finset
open scoped Classical Pointwise

variable {ι G E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : ι → G} {S : Finset ι} {b : ι → ℤ} {π grade : G →+ ℤ}
    {A : E →ₗ[ℝ] (G →+ ℝ)} {a h k N m d M : ℕ} {ρ D U ε : ℝ} {v : Fin m → E}
    {Z K : Finset G} {z : G} {x : S → ℝ} {s : SqTrSpectrum G S}

def SqTrCoset (w : ι → G) (S : Finset ι) : G →+ G ⧸ SqTgSpan w S :=
  QuotientAddGroup.mk' _

lemma SqTrCoset_zero (w : ι → G) (S : Finset ι) (z : G) :
    SqTrCoset w S z = 0 ↔ z ∈ AddSubgroup.closure (Set.range fun i : S => w i) := by
  rw [← SqCv_attach_closure]
  exact QuotientAddGroup.eq_zero_iff z

def SqTrCenter (w : ι → G) (S : Finset ι) (A : E →ₗ[ℝ] (G →+ ℝ))
    (D : ℝ) (z : G) (x : S → ℝ) : Prop :=
  ∀ p : E, |A p z - ∑ i : S, x i * A p (w i)| ≤ D * ‖p‖

lemma SqTrCenter.zero (w : ι → G) (S : Finset ι) (hz : SqTrShort A D z) :
    SqTrCenter w S A D z 0 := by
  intro p
  simpa using hz p

lemma SqTrCenter.mono (hz : SqTrCenter w S A D z x) (hD : D ≤ U) :
    SqTrCenter w S A U z x :=
  fun p => (hz p).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg p))

lemma SqTr_map_diffs {f : G →+ ℤ} (hf : ∀ y ∈ K, f y = 0) {y : G}
    (hy : y ∈ N • K - N • K) : f y = 0 := by
  have hall (z : G) (hz : z ∈ N • K) : f z = 0 := by
    obtain ⟨l,hl,rfl⟩ := SqTr_sumset.mp hz
    rw [map_sum]
    exact sum_eq_zero fun i _ => hf _ (hl i)
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_sub.mp hy
  rw [map_sub,hall _ hz,hall _ ht,sub_zero]

lemma SqTr_polar_l1 (hp : SqCvFiniteTests (fun i : S => w i) A a k ρ v)
    (ha : 0 < a) (j : Fin m) : ∑ i : S, |A (v j) (w i)| ≤ 1 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  exact (le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) ha').trans (hp.1 j).2

lemma SqTr_separate (hp : SqCvFiniteTests (fun i : S => w i) A a k ρ v) (ha : 2*a ≤ h)
    (hπ : ∀ i ∈ S, π (w i) = b i) (hg : ∀ i ∈ S, grade (w i) = 1)
    (hkπ : ∀ y ∈ K, π y = 0) (hkg : ∀ y ∈ K, grade y = 0)
    (hk : ∀ y ∈ K, SqTrShort A U y) (hD : D + 2*N*U ≤ 1/(4*ρ))
    (hz : ¬ SqAmRep (SqAmCharged b) S h (π z, grade z)) (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hd : SqTrCenter w S A D z x) :
    SqTrSeparated (SqTrCoset w S) (fun j => A (v j)) (fun i : S => w i) K N k z x := by
  intro y hy he
  have hbad : ¬ ∃ e : S → ℤ, ∑ i : S, e i • w i = z-y ∧ ∀ i, |e i| ≤ 2*(a:ℤ) := by
    rintro ⟨e,he',hc⟩
    have hh := SqAmRep_map π grade hπ hg (SqCv_rep (w := w) ha e he' hc)
    rw [map_sub,map_sub,SqTr_map_diffs hkπ hy,SqTr_map_diffs hkg hy,
      sub_zero,sub_zero] at hh
    exact hz hh
  have hm (p : E) : A p (z-y) - ∑ i : S, x i*A p (w i) ≤ (1/(4*ρ))*‖p‖ := by
    rw [map_sub,sub_right_comm]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    refine (add_le_add (hd p) (SqTrShort.differences hk hy p)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg p)
  obtain ⟨j,hj⟩ := hp.separate ((SqTrCoset_zero w S _).mp he) x hx hm hbad
  rw [map_sub,sub_right_comm] at hj
  exact ⟨j,hj⟩

def SqTrSupport (s : SqTrSpectrum G S) (w : ι → G) (A : E →ₗ[ℝ] (G →+ ℝ))
    (b : ι → ℤ) (π grade : G →+ ℤ) (a h : ℕ) (D : ℝ) (Z : Finset G) : Prop :=
  ∀ z ∈ Z, ¬ SqAmRep (SqAmCharged b) S h (π z,grade z) →
    ∀ x : S → ℝ, (∀ i, |x i| ≤ (a:ℝ)/2) → SqTrCenter w S A D z x → s.Zero z x

lemma SqTrSupport.moment (hs : SqTrSupport s w A b π grade a h D Z)
    (hz : z ∈ Z) (hn : ¬ SqAmRep (SqAmCharged b) S h (π z,grade z)) (hd : SqTrShort A D z) :
    s.law.moment (fun i => s.theta i z) = 0 :=
  (hs z hz hn 0 (fun _ => by rw [Pi.zero_apply,abs_zero]; positivity) (SqTrCenter.zero w S hd)).unshifted

theorem SqTrSupport.represent (hs : SqTrSupport s w A b π grade a h D Z)
    (hm : 3/4 ≤ s.law.prob s.law.good) (hz : z ∈ Z)
    (hx : ∀ i, |x i| ≤ (a:ℝ)/2) (hd : SqTrCenter w S A D z x)
    (ht : ∀ r ∈ s.law.good,
      ‖s.theta r z - (↑(∑ i, x i * s.lift r i) : UnitAddCircle)‖ ≤ 1/32) :
    SqAmRep (SqAmCharged b) S h (π z,grade z) := by
  by_contra hn
  exact (hs z hz hn x hx hd).contradiction hm ht

noncomputable def SqTrImage {X Y : Type*} (f : X → Y) (F : Finset X) : Finset Y := F.image f

lemma SqTrImage_coe {X Y : Type*} (f : X → Y) (F : Finset X) :
    (SqTrImage f F : Set Y) = f '' (F : Set X) := coe_image



theorem SqTr_supported [Module.Finite ℤ G] [IsAddTorsionFree G]
    (hp : SqCvFiniteTests (fun i : S => w i) A a k ρ v) (hm : m ≤ k)
    (ha : 0 < a) (hh : 2*a ≤ h)
    (hπ : ∀ i ∈ S, π (w i) = b i) (hg : ∀ i ∈ S, grade (w i) = 1)
    (hkπ : ∀ y ∈ K, π y = 0) (hkg : ∀ y ∈ K, grade y = 0)
    (hk : ∀ y ∈ K, SqTrShort A U y) (hD : D + 2*N*U ≤ 1/(4*ρ)) (h0 : 0 ∈ K)
    (hcard : (SqTrImage (SqTrCoset w S) (N • K)).card ≤ d)
    (hn : ∀ y ∈ N • K, ∀ j, |A (v j) y| ≤ M)
    (hc : SqTrBudget k N d M ε) (Z : Finset G) :
    ∃ s : SqTrSpectrum G S, s.Accurate (fun i : S => w i) ε (SqTrCost k N) ∧
      (∀ r ∈ s.law.good, ∀ y ∈ K, ‖s.theta r y‖ ≤ 1/1000) ∧
      SqTrSupport s w A b π grade a h D Z := by
  have hz (i : S) : SqTrCoset w S (w i) = 0 :=
    (SqTrCoset_zero w S _).mpr (AddSubgroup.subset_closure ⟨i,rfl⟩)
  obtain ⟨s,hs,ht,he⟩ := SqTr_grid_law (SqTrCoset w S) (fun j => A (v j))
    (fun i : S => w i) Z K a hz (by simpa using hm) (SqTr_polar_l1 hp ha) h0 hcard hn hc
  exact ⟨s,hs,ht,fun z hz hbad x hx hd =>
    he z hz x hx (SqTr_separate hp hh hπ hg hkπ hkg hk hD hbad hx hd)⟩

end





section
open Finset
open scoped Pointwise Classical RealInnerProductSpace

noncomputable def SqTrSums {G : Type*} [AddCommGroup G] (n : ℕ) (B : Finset G) :=
  n • B

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S R : Finset ι} {u : ι → Γ}
    {r t l d C m a k N : ℕ} {n : Fin r → ι → ℤ} {v : Fin r → E} {p : SqTgParams}
    {ρ D : ℝ} {ν : Fin m → SqTgDual E r} {K : Finset (SqTgGroup Γ r)}

theorem SqTr_polar_bound (hs : SqTgScaleInput p t l d C)
    (q : SqTgChosen p (SqTgSchedule p t l d C) A u R S n v)
    (hp : SqCvFiniteTests (fun i : S => SqTgRows u n i) (SqTgAdj A v) a k ρ ν)
    (ha : 0 < a) (j : Fin m) : ‖ν j‖ ≤ (t:ℝ)^(150+SqTgColorExp d C) := by
  have ht := hs.order
  have hl := hs.scale
  have he : ν j ∈ (LinearMap.ker (SqTgOn (SqTgAdj A v) (SqTgRows u n) S))ᗮ := (hp.1 j).1
  have hb : ∑ i ∈ S, |SqTgAdj A v (ν j) (SqTgRows u n i)| ≤ 1 := by
    rw [← sum_attach S]
    simpa only [univ_eq_attach] using SqTr_polar_l1 hp ha j
  refine (SqTgGap_inverse (d:=d) (C:=C) (t:=t) (by omega) zero_le_one ?_).trans_eq
    (mul_one _)
  refine (SqTgChosen_minimal q (SqTgSchedule_valid hs).gap.le (ν j) he).trans ?_
  exact (SqTgEnergy_l1 _ _).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hb 2)

theorem SqTr_polar_values (hs : SqTgScaleInput p t l d C)
    (q : SqTgChosen p (SqTgSchedule p t l d C) A u R S n v)
    (hp : SqCvFiniteTests (fun i : S => SqTgRows u n i) (SqTgAdj A v) a k ρ ν)
    (ha : 0 < a) (hk : ∀ y ∈ K, SqTrShort (SqTgAdj A v) D y) (hD : N*D ≤ (t:ℝ)^2) :
    ∀ y ∈ SqTrSums N K, ∀ j, |SqTgAdj A v (ν j) y| ≤ ((t^(152+SqTgColorExp d C):ℕ):ℝ) := by
  intro y hy j
  refine ((SqTrShort.sums hk hy).mono hD (ν j)).trans
    ((mul_le_mul_of_nonneg_left (SqTr_polar_bound hs q hp ha j) (sq_nonneg _)).trans_eq ?_)
  rw [← pow_add,Nat.cast_pow,← add_assoc]

theorem SqTr_quotient_card (hs : SqTgScaleInput p t l d C)
    (hi : SqTgInputs p A u R) (q : SqTgChosen p (SqTgSchedule p t l d C) A u R S n v)
    (hk : ∀ y ∈ K, SqTrShort (SqTgAdj A v) D y) (hD : N*D ≤ (t:ℝ)^2) :
    (SqTrImage (SqTrCoset (SqTgRows u n) S) (SqTrSums N K)).card ≤ 4*t^SqTgColorExp d C := by
  obtain ⟨U,hu,hc⟩ := SqTgChosen_projection hs hi q ((SqTrSums N K : Finset _) : Set _)
    (fun x _ hy => (SqTrShort.sums hk hy).mono hD x)
  have he : SqTrImage (SqTrCoset (SqTgRows u n) S) (SqTrSums N K) = U := by
    apply coe_injective
    rw [SqTrImage_coe,hu]
    rfl
  rwa [he]

def SqTrPriceOK (t d C k N : ℕ) (ε : ℝ) : Prop :=
  SqTrBudget k N (4*t^SqTgColorExp d C) (t^(152+SqTgColorExp d C)) ε

end





section
open Finset

variable {Γ E J : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {A : E →ₗ[ℝ] (Γ →+ ℝ)} {r P H : ℕ} {v : Fin r → E} {κ : J → Γ}

noncomputable def SqTrResid (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (η : Fin r → ℝ) (y : SqTgGroup Γ r) : ℝ :=
  ∑ j, η j * ((y.2 j:ℝ) - A (v j) y.1)

lemma SqTrResid_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (η : Fin r → ℝ) (y : SqTgGroup Γ r) :
    SqTrResid A v η y = SqTrPair η y.2 - A (∑ j, η j • v j) y.1 := by
  simp only [SqTrResid, SqTrPair, SqTgSum_eval, mul_sub, sum_sub_distrib]

lemma SqTrResid_le {η : Fin r → ℝ} {M D : ℝ} (hη : ∀ j, |η j| ≤ M)
    {y : SqTgGroup Γ r} (hy : ∀ j, |(y.2 j:ℝ) - A (v j) y.1| ≤ D) :
    |SqTrResid A v η y| ≤ (r:ℝ) * (M * D) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : Fin r) : |η j * ((y.2 j:ℝ) - A (v j) y.1)| ≤ M * D := by
    rw [abs_mul]
    exact mul_le_mul (hη j) (hy j) (abs_nonneg _) ((abs_nonneg _).trans (hη j))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => h j)

lemma SqTrResid_round {η : Fin r → ℝ} {M : ℝ} (hη : ∀ j, |η j| ≤ M) (g : Γ) :
    |SqTrResid A v η (SqTgRounded A v g)| ≤ (r:ℝ)*(M / 2) := by
  rw [← mul_one_div M]
  exact SqTrResid_le hη (SqTgRounded_coord A v g)

noncomputable def SqTrStrip (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (θ : SqTgGroup Γ r →+ UnitAddCircle) (η : Fin r → ℝ) : Γ →+ UnitAddCircle :=
  θ.comp (AddMonoidHom.inl Γ (Fin r → ℤ)) + SqTrMod.comp (A (∑ j, η j • v j))

lemma SqTrStrip_eq (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (θ : SqTgGroup Γ r →+ UnitAddCircle) {η : Fin r → ℝ}
    (ht : ∀ z, θ (0,z) = (SqTrPair η z : UnitAddCircle)) (y : SqTgGroup Γ r) :
    θ y = SqTrStrip A v θ η y.1 + (SqTrResid A v η y : UnitAddCircle) := by
  have he : θ y = θ (y.1,0) + θ (0,y.2) := by
    rw [← map_add]
    simp
  rw [he, ht, SqTrResid_apply, AddCircle.coe_sub]
  change _ = θ (y.1,0) + (↑(A (∑ j, η j • v j) y.1) : UnitAddCircle) + _
  abel

theorem SqTr_strip {θ : SqTgGroup Γ r →+ UnitAddCircle}
    (hH : 1 ≤ H) (hr : r ≤ H) (ht : ∀ y ∈ SqTrSeeds A v κ P H, ‖θ y‖ ≤ 1/1000) :
    ∃ (η : Fin r → ℝ) (b : Γ →+ UnitAddCircle), (∀ j, |η j| ≤ 1 / (1000*H)) ∧
      (∀ y : SqTgGroup Γ r, θ y = b y.1 + (SqTrResid A v η y : UnitAddCircle)) ∧
      ∀ n : J → ℤ, SqTrIntSq n ≤ (P:ℝ)^2 → ‖∑ j, n j • b (κ j)‖ ≤ 1/50 := by
  obtain ⟨η, hη, he⟩ := SqTr_axes (b := 1/1000) (by norm_num) hH
    (θ.comp (AddMonoidHom.inr Γ (Fin r → ℤ)))
    (fun j m hm => ht _ (SqTrSeeds_mem.mpr (.inr ⟨j,m,hm,rfl⟩)))
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hη' (j : Fin r) : |η j| ≤ 1 / (1000*(H:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hη j]
  have hb := SqTrStrip_eq A v θ he
  refine ⟨η, SqTrStrip A v θ η, hη', hb, fun n hn => ?_⟩
  let g := ∑ j, n j • κ j
  have hg := ht (SqTgRounded A v g) (SqTrSeeds_mem.mpr (.inl ⟨n,hn,rfl⟩))
  have hs : |SqTrResid A v η (SqTgRounded A v g)| ≤ 1/1000 := by
    refine (SqTrResid_round hη' g).trans ?_
    have hr' : (r:ℝ) ≤ H := by exact_mod_cast hr
    field_simp
    linarith
  rw [hb] at hg
  have hne := (SqTr_mod_le _).trans hs
  have hsum : ∑ j, n j • SqTrStrip A v θ η (κ j) = SqTrStrip A v θ η g := by
    simp [g, map_sum]
  rw [hsum]
  let z := (SqTrResid A v η (SqTgRounded A v g) : UnitAddCircle)
  change ‖SqTrStrip A v θ η g + z‖ ≤ _ at hg
  change ‖z‖ ≤ _ at hne
  have hd := norm_sub_le (SqTrStrip A v θ η g + z) z
  rw [add_sub_cancel_right] at hd
  linarith only [hd, hg, hne]

end
