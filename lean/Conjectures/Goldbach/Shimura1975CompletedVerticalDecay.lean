import Mathlib
open Complex Filter Set Topology Asymptotics
open scoped Real BigOperators ComplexConjugate
noncomputable section
namespace CV
lemma quad (u : ℂ) (b : ℝ) (hb : -2 ≤ b) (r : ℝ) (hr : ‖u‖ = r) (hs : r ≤ 1/4) :
    ‖1 - (b : ℂ) * r + (r : ℂ)^2‖ ≤ (1 + 32*r) * ‖1 - (b : ℂ)*u + u^2‖ := by
  have hp : 0 ≤ r := hr ▸ norm_nonneg _
  have hx : u.re ≤ r := (re_le_norm u).trans_eq hr
  by_cases h : 1 ≤ b
  · apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hu : u.re^2 + u.im^2 = r^2 := by rw [← hr,← normSq_eq_norm_sq, normSq_apply];ring
    have he : normSq (1 - (b : ℂ)*u + u^2) - normSq (1 - (b : ℂ)*r + (r : ℂ)^2) =
        2*(r-u.re)*(b*(1+r^2)-2*(u.re+r)) := by
      simp only [normSq_apply, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
        ofReal_re, ofReal_im, one_re, one_im]
      linear_combination (b^2 - 2*b*u.re + u.re^2 + u.im^2 + r^2 - 2) * hu
    exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ 2*(r-u.re)*(b*(1+r^2)-2*(u.re+r)) from
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg r)])))
  · have bound : ∀ z : ℂ, ‖z‖ = r → ‖(b:ℂ)*z-z^2‖ ≤ 3*r := by
      intro z hz
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow,hz,norm_real,Real.norm_eq_abs]
      nlinarith [(abs_le.mpr (show -2 ≤ b ∧ b ≤ 2 from ⟨hb,by linarith⟩))]
    have a := bound r (by simp [abs_of_nonneg hp])
    have c := bound u hr
    have key (x y : ℂ) : 1-x+y = 1-(x-y) := by ring
    rw [key,key]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    have d := norm_sub_norm_le (1:ℂ) ((b:ℂ)*u-u^2)
    rw [norm_one] at d
    nlinarith
def factor (b : ℕ → ℝ) (s : ℂ) (p : ℕ) :=
  if p.Prime then
    let u := (p:ℂ)^(-s)
    ((1-u)*(1-(b p:ℂ)*u+u^2))⁻¹
  else (1:ℂ)
def err (p : ℕ) : ℝ := 40 * (1 / (p:ℝ)^2)

lemma cmp (b : ℕ → ℝ) (hb : ∀ p, -2 ≤ b p) (s : ℂ) (hs : 2 ≤ s.re)
    (p : ℕ) (hne : factor b s.re p ≠ 0) :
    ‖factor b s p‖ ≤ Real.exp (err p) * ‖factor b s.re p‖ := by
  have he : 1 ≤ Real.exp (err p) := Real.one_le_exp (by unfold err; positivity)
  unfold factor at *
  split_ifs at * with hp
  · let r := (p:ℝ)^(-s.re)
    let u := (p:ℂ)^(-s)
    have hr : ‖u‖ = r := norm_natCast_cpow_of_pos hp.pos _
    have hq : (p:ℝ) ≥ 2 := by exact_mod_cast hp.two_le
    have hr' : r ≤ 1/(p:ℝ)^2 := by
      rw [one_div,← Real.rpow_two,← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hs' : r ≤ 1/4 := hr'.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    have hn : 0 ≤ r := hr ▸ norm_nonneg _
    have ha : (p:ℂ)^(-(s.re:ℂ)) = (r:ℂ) := by
      rw [← ofReal_neg,← ofReal_natCast,← ofReal_cpow (by positivity)]
    dsimp only at *
    rw [ha] at hne ⊢
    rw [norm_inv,norm_inv]
    let d := (1-u)*(1-(b p:ℂ)*u+u^2)
    let D := (1-(r:ℂ))*(1-(b p:ℂ)*r+(r:ℂ)^2)
    change ‖d‖⁻¹ ≤ _ * ‖D‖⁻¹
    by_cases hz : d = 0
    · rw [hz,norm_zero,inv_zero];positivity
    have hD : D ≠ 0 := fun e => hne (by rw [show (1-(r:ℂ))*(1-(b p:ℂ)*r+(r:ℂ)^2) = 0 from e,inv_zero])
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hD),one_mul]
    have h1 : ‖1-(r:ℂ)‖ ≤ ‖1-u‖ := by
      have hh := norm_sub_norm_le (1:ℂ) u
      rw [norm_one,hr] at hh
      rwa [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have h2 : 1+32*r ≤ Real.exp (err p) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold err;linarith
    unfold D d
    rw [norm_mul,norm_mul,mul_left_comm]
    exact mul_le_mul h1 ((quad u _ (hb p) r hr hs').trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
  · simpa using he
lemma right (b : ℕ → ℝ) (hb : ∀ p, -2 ≤ b p) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (prod : ∀ s : ℂ, 1 < s.re → HasProd (factor b s) (L s)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M := by
  let K := Real.exp (∑' p, err p)
  have comp (s : ℂ) (hs : 2 ≤ s.re) (hn : L s.re ≠ 0) : ‖L s‖ ≤ K * ‖L s.re‖ := by
    have h := prod s (by linarith)
    have h' := prod s.re (by rw [ofReal_re];linarith)
    have hu : Summable err := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 40
    have hk : Tendsto (fun n => Real.exp (∑ p ∈ Finset.range n, err p)) atTop (𝓝 K) :=
      Real.continuous_exp.continuousAt.tendsto.comp hu.hasSum.tendsto_sum_nat
    refine le_of_tendsto_of_tendsto' h.norm.tendsto_prod_nat (hk.mul h'.norm.tendsto_prod_nat) ?_
    intro i
    rw [Real.exp_sum,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => cmp b hb s hs p ?_)
    intro e
    exact hn (h'.tprod_eq.symm.trans (tprod_of_exists_eq_zero ⟨p,e⟩))
  let a : ℝ := 5/2
  refine ⟨max 1 (K * ‖L a‖),le_max_left _ _,?_⟩
  intro s hs
  have ha : AnalyticOnNhd ℂ L univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  rcases (ha (a:ℂ) (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have he : L = fun _ => 0 := ha.eq_of_eventuallyEq analyticOnNhd_const h
    rw [he,norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
  have t : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝 (a:ℂ)) :=
    continuous_ofReal.continuousWithinAt
  have tn : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨t,by filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_injective.ne (ne_of_gt (show a < x from hx))⟩
  have ts : Tendsto (fun x : ℝ => (x:ℂ) + (s - a)) (𝓝[>] a) (𝓝 s) := by
    simpa using t.add_const (s - a)
  apply le_trans _ (le_max_right _ _)
  refine le_of_tendsto_of_tendsto (hL.continuous.continuousAt.tendsto.comp ts).norm
    (tendsto_const_nhds.mul (hL.continuous.continuousAt.tendsto.comp t).norm) ?_
  filter_upwards [tn.eventually h, self_mem_nhdsWithin] with x hx hxa
  have he : ((x:ℂ) + (s-a)).re = x := by simp [hs,a]
  change ‖L (↑x + (s-a))‖ ≤ K * ‖L x‖
  simpa only [he] using comp ((x:ℂ) + (s-a))
    (by rw [he];change 5/2 < x at hxa;linarith) (by rwa [he])
def G (s : ℂ) := Gammaℝ (s+1) * Gammaℝ (s+11) * Gammaℝ (s+12)
lemma gpos {s : ℂ} (hs : 0 < s.re) : G s ≠ 0 := by
  unfold G
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  all_goals apply Gammaℝ_ne_zero_of_re_pos; simp;linarith

lemma extend (L H : ℂ → ℂ) (hL : Differentiable ℂ L) (hH : Differentiable ℂ H)
    (hr : ∀ s : ℂ, 1 < s.re → H s = G s * L s) :
    ∀ s, L s = H s * (G s)⁻¹ := by
  have hh (a : ℂ) : Differentiable ℂ (fun z => (Gammaℝ (z+a))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)
  have hg : Differentiable ℂ (fun z => (G z)⁻¹) := by
    simp only [G,mul_inv]
    exact ((hh 1).mul (hh 11)).mul (hh 12)
  suffices L = (fun z => H z * (G z)⁻¹) from congrFun this
  apply (hL.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((hH.mul hg).differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2)
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
  change 1 < z.re at hz
  change L z = H z * (G z)⁻¹
  rw [hr z hz,mul_comm (G z),mul_inv_cancel_right₀ (gpos (by linarith : 0 < z.re))]

lemma shiftLe (z : ℂ) (hz : -3/2 ≤ z.re) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 20) :
    ‖z + a‖ ≤ ‖z + 20‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ 20-a) (by linarith : 0 ≤ 2*z.re+20+a)]

lemma gammaShift (z : ℂ) (hz : z.re = -3/2) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 18)
    (hn : z + a ≠ 0) :
    ‖Gammaℝ (z+a+2)‖ ≤ ‖Gammaℝ (z+a)‖ * ‖z+20‖ := by
  rw [Gammaℝ_add_two hn,norm_div,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_ofNat]
  apply le_trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ π))
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_left (shiftLe z hz.ge a ha (by linarith)) (norm_nonneg _))

lemma gammaBound (z : ℂ) (hz : z.re = -3/2) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 16)
    (hne : a ≠ 3/2) :
    ‖Gammaℝ (1-z+a)‖ ≤ ‖Gammaℝ (z+a)‖ * ‖z+20‖^2 := by
  have he : 1-z+(a:ℂ) = conj (z+a+2+2) := by apply Complex.ext <;> simp; linarith
  have ne : z + a ≠ 0 := by intro h; apply hne;have := congrArg re h;simp at this;linarith
  have nu : z + ((a+2:ℝ):ℂ) ≠ 0 := by intro h;have := congrArg re h;simp at this;linarith
  have h := gammaShift z hz (a+2) (by linarith) (by linarith) nu
  rw [ofReal_add,ofReal_ofNat,← add_assoc] at h
  rw [he,Gammaℝ_conj,RCLike.norm_conj]
  exact h.trans ((mul_le_mul_of_nonneg_right (gammaShift z hz a ha (by linarith) ne)
    (norm_nonneg _)).trans_eq (by ring))
lemma left (L H : ℂ → ℂ) (he : ∀ s, L s = H s * (G s)⁻¹)
    (hr : ∀ s : ℂ, 1 < s.re → H s = G s * L s) (hf : ∀ s, H (1-s) = H s)
    (M : ℝ) (hm : 1 ≤ M) (hM : ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M)
    (z : ℂ) (hz : z.re = -3/2) : ‖L z‖ ≤ M * ‖z+20‖^6 := by
  have h1 := gammaBound z hz 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := gammaBound z hz 11 (by norm_num) (by norm_num) (by norm_num)
  have h3 := gammaBound z hz 12 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ofReal_one,ofReal_ofNat] at h1 h2 h3
  have h : ‖G (1-z)‖ ≤ ‖G z‖ * ‖z+20‖^6 := by
    unfold G
    simp only [norm_mul]
    exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)).trans_eq (by ring)
  have ht : (1-z).re = 5/2 := by simp [hz];norm_num
  have hm0 : 0 ≤ M := by linarith
  rw [he z,← hf z,hr _ (by linarith),norm_mul,norm_mul,norm_inv]
  by_cases hn : G z = 0
  · rw [hn,norm_zero,inv_zero,mul_zero];positivity
  calc
    _ ≤ ‖G z‖ * ‖z+20‖^6 * M * ‖G z‖⁻¹ := by gcongr;exact hM _ ht
    _ = _ := by field_simp

lemma den (z : ℂ) (hz : -3/2 ≤ z.re) : 1 ≤ ‖z+20‖ := by
  apply le_trans _ (re_le_norm _)
  simp;linarith

lemma stripBound (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖L z‖ ≤ Real.exp (B * (1 + ‖z‖)^3))
    (M : ℝ) (_hm : 1 ≤ M) (hM : ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M)
    (hl : ∀ z : ℂ, z.re = -3/2 → ‖L z‖ ≤ M * ‖z+20‖^6)
    (z : ℂ) (ha : -1 ≤ z.re) (hb : z.re ≤ 2) :
    ‖L z‖ ≤ M * ‖z+20‖^6 := by
  let f : ℂ → ℂ := fun w => L w / (w+20)^6
  let S : Set ℂ := re ⁻¹' Ioo (-3/2) (5/2)
  have close : closure S ⊆ re ⁻¹' Icc (-3/2) (5/2) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have hd : DiffContOnCl ℂ f S := by
    apply DifferentiableOn.diffContOnCl
    apply hL.differentiableOn.div ((differentiable_id.add_const (20:ℂ)).pow 6).differentiableOn
    intro w hw
    exact pow_ne_zero 6 (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (den w (close hw).1)))
  have bd (w : ℂ) (hw : -3/2 ≤ w.re) : ‖f w‖ ≤ ‖L w‖ := by
    unfold f
    rw [norm_div,norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (den w hw))
  have hz := den z (by linarith)
  rw [← div_le_iff₀ (show 0 < ‖z+20‖^6 from pow_pos (by linarith) _),← norm_pow,← norm_div]
  refine PhragmenLindelof.vertical_strip (z := z) (f := f) (a := -3/2) (b := 5/2) hd ?_ ?_ ?_ (by linarith) (by linarith)
  · obtain ⟨B,hB,hg⟩ := hg
    refine ⟨1/2,by linarith [Real.pi_gt_three],B*384,IsBigO.of_bound 1 ?_⟩
    rw [eventually_inf_principal,eventually_comap]
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx w hw hw'
    change |w.im| = x at hw
    subst x
    change -3/2 < w.re ∧ w.re < 5/2 at hw'
    rw [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (bd w hw'.1.le).trans
    apply (hg w).trans
    rw [Real.exp_le_exp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    have h1 : 1 + ‖w‖ ≤ 2 * |w.im| := by
      have hr : |w.re| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [norm_le_abs_re_add_abs_im w]
    apply (pow_le_pow_left₀ (by positivity) h1 3).trans
    have hh := Real.pow_div_factorial_le_exp (1/2*|w.im|) (by positivity) 3
    norm_num [Nat.factorial] at hh
    linarith
  · intro w hw
    unfold f
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (den w hw.ge)) _)]
    exact hl _ hw
  · intro w hw
    exact (bd w (by linarith)).trans (hM w hw)
open MeasureTheory
lemma gammaReal (z : ℂ) (h : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral h,Complex.GammaIntegral,Real.Gamma_eq_integral h]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]

lemma baseGamma (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ b → ‖Gammaℝ z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc (1/2) b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply DifferentiableAt.continuousAt (𝕜 := ℝ)
    apply Real.differentiableAt_Gamma
    intro m
    have := hx.1
    exact ne_of_gt (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro z hl hu
  have hh : (z/2).re = z.re/2 := by simp
  have hp : 0 < (z/2).re := by linarith
  rw [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  · exact (gammaReal _ hp).trans ((hC ⟨_,show (z/2).re ∈ Icc (1/2) b from
      ⟨by linarith,by linarith⟩,rfl⟩).trans (le_max_right _ _))
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by rw [neg_div,neg_re];linarith)
lemma decay (k : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ b →
    ‖Gammaℝ z‖ * (1 + |z.im|)^k ≤ C := by
  induction k generalizing b with
  | zero => simpa using baseGamma b
  | succ k ih =>
    obtain ⟨C,hc,hC⟩ := ih (b+2)
    refine ⟨C*(4*π),by positivity,?_⟩
    intro z hz hb
    have hn : z ≠ 0 := by intro e; norm_num [e] at hz
    have h := hC (z+2) (by simp;linarith) (by simp;linarith)
    have hu := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*π)
    rw [Gammaℝ_add_two hn,norm_div,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_ofNat,add_im,im_ofNat,add_zero] at hu
    have hs : 1+|z.im| ≤ 2*‖z‖ := by linarith [re_le_norm z,abs_im_le_norm z]
    rw [pow_succ,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
    apply le_trans _ hu
    exact le_of_eq (by field_simp; ring)

lemma decayG : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 2 →
    ‖G z‖ * (1+|z.im|)^8 ≤ C := by
  obtain ⟨C,hc,hC⟩ := decay 8 3
  obtain ⟨D,hd,hD⟩ := baseGamma 14
  refine ⟨C*D*D, by positivity,?_⟩
  intro z hl hu
  have h1 := hC (z+1) (by simp;linarith) (by simp;linarith)
  have h2 := hD (z+11) (by simp;linarith) (by simp;linarith)
  have h3 := hD (z+12) (by simp;linarith) (by simp;linarith)
  rw [add_im,one_im,add_zero] at h1
  unfold G
  rw [norm_mul,norm_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul (mul_le_mul h1 h2
    (by positivity) hc) h3 (by positivity) (by positivity))
lemma conclude (L H : ℂ → ℂ) (he : ∀ s, L s = H s * (G s)⁻¹)
    (hf : ∀ s, H (1-s) = H s)
    (M : ℝ) (hm : 1 ≤ M)
    (h : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖L z‖ ≤ M * ‖z+20‖^6) :
    (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹) := by
  let K := M * 22^6
  have hp : 0 ≤ M := by linarith
  have hk : 0 ≤ K := by unfold K; positivity
  have poly (s : ℂ) (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) :
      ‖L s‖ ≤ K * (1+|s.im|)^6 := by
    have hh : ‖s+20‖ ≤ 22 * (1+|s.im|) := by
      apply (norm_le_abs_re_add_abs_im _).trans
      rw [add_re,re_ofNat,add_im,im_ofNat,add_zero,abs_of_nonneg (by linarith : (0:ℝ) ≤ s.re+20)]
      linarith [abs_nonneg s.im]
    apply (h s h1 h2).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 6) hp).trans_eq
      (by unfold K;ring)
  constructor
  · refine ⟨max K 6, by have := le_max_right K 6;linarith,?_⟩
    intro s h1 h2
    apply (poly s h1 h2).trans
    apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
    norm_num
  · obtain ⟨C,hc,hC⟩ := decayG
    refine ⟨C*K,by positivity,?_⟩
    have aux (s : ℂ) (h1 : 0 < s.re) (h2 : s.re ≤ 2) :
        ‖H s‖ ≤ C*K * (1+s.im^2)⁻¹ := by
      have eq : H s = G s * L s := by
        rw [he s,mul_comm (H s),← mul_assoc,mul_inv_cancel₀ (gpos h1),one_mul]
      rw [eq,norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      have ht : 1+s.im^2 ≤ (1+|s.im|)^2 := by nlinarith [sq_abs s.im,abs_nonneg s.im]
      calc
        _ ≤ ‖G s‖ * (K * (1+|s.im|)^6) * (1+|s.im|)^2 := by
          gcongr;exact poly s (by linarith) h2
        _ = ‖G s‖ * (1+|s.im|)^8 * K := by ring
        _ ≤ C*K := mul_le_mul_of_nonneg_right (hC s h1 h2) hk
    intro s h1 h2
    by_cases hs : 0 < s.re
    · exact aux s hs h2
    simpa [hf] using aux (1-s) (by simp;linarith) (by simp;linarith)

end CV
end

theorem Conjectures.Goldbach.Shimura1975CompletedVerticalDecay : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∀ L H : ℂ → ℂ, Differentiable ℂ L → Differentiable ℂ H →
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) →
      (∀ s : ℂ, H (1-s) = H s) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) →
      (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) := by
  classical
  intro tau fac G L H hL hH prod hf hg
  let b : ℕ → ℝ := fun p => (tau p : ℝ)^2 / (p:ℝ)^11 - 2
  have hb (p : ℕ) : -2 ≤ b p := by
    unfold b
    have : 0 ≤ (tau p:ℝ)^2 / (p:ℝ)^11 := by positivity
    linarith
  have hfac : ∀ s : ℂ, 1 < s.re → HasProd (CV.factor b s) (L s) := by
    intro s hs
    have eq : CV.factor b s = fac s := by
      funext p
      simp [CV.factor,fac,b]
    rw [eq]
    exact (prod s hs).1
  obtain ⟨M,hm,hM⟩ := CV.right b hb L hL hfac
  have hr : ∀ s : ℂ, 1 < s.re → H s = CV.G s * L s := fun s hs => (prod s hs).2
  have he := CV.extend L H hL hH hr
  have hl := CV.left L H he hr hf M hm hM
  exact CV.conclude L H he hf M hm (CV.stripBound L hL hg M hm hM hl)
