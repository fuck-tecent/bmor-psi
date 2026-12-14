import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

/- Conditional reduction of Ogp04BoxesMain. Based on B2 and B3, wave 06.
   The only open hypothesis of boxes_of_annular is B2.Annular. -/
section
section
open MeasureTheory Set
namespace B3
noncomputable section
abbrev g:=GaussianInt.toComplex
abbrev G:=GaussianInt
def ball (r:ℝ):Finset G :=
  (((Finset.Icc (-⌈r⌉) ⌈r⌉) ×ˢ (Finset.Icc (-⌈r⌉) ⌈r⌉)).image
    (fun p => (⟨p.1, p.2⟩:G))).filter (fun z => ‖g z‖≤r)
@[simp] theorem mem_ball {z:G} {r:ℝ}:z∈ball r ↔ ‖g z‖≤r:=by
  unfold ball
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hI (n:ℤ) (hn:|(n:ℝ)|≤r):n∈Finset.Icc (-⌈r⌉) ⌈r⌉:=by
    have hc:=Int.le_ceil r
    have hL: -(↑⌈r⌉:ℝ)≤(n:ℝ):=by linarith [(abs_le.mp hn).1]
    have hR:(n:ℝ)≤(↑⌈r⌉:ℝ):=by linarith [(abs_le.mp hn).2]
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hL, by exact_mod_cast hR⟩
  apply Finset.mem_image.2
  refine ⟨(z.re, z.im), Finset.mem_product.2 ⟨hI _ ?_, hI _ ?_⟩, rfl⟩
  · simpa [g] using (Complex.abs_re_le_norm (g z)).trans h
  · simpa [g] using (Complex.abs_im_le_norm (g z)).trans h
theorem normG (z:G):(Zsqrtd.norm z:ℝ) = ‖g z‖^2 :=
  (GaussianInt.intCast_real_norm z).trans (Complex.normSq_eq_norm_sq _)
theorem one_le_g {z:G} (hz:z≠0):1≤‖g z‖:=by
  have h:(1:ℤ)≤Zsqrtd.norm z:=GaussianInt.norm_pos.mpr hz
  have hh:(1:ℝ)≤Zsqrtd.norm z:=by exact_mod_cast h
  rw [normG] at hh
  nlinarith [norm_nonneg (g z)]
theorem card_sep (s:Finset G) {r d:ℝ} (hr:d≤r) (hd:0<d)
    (hb:∀ z∈s, ‖g z‖≤r)
    (hsep:∀ z∈s, ∀ w∈s, z≠w → d≤‖g z - g w‖) :
    (s.card:ℝ)≤16*(r/d)^2:=by
  let B (z:G):=Metric.ball (g z) (d/2)
  have hpd:(↑s:Set G).PairwiseDisjoint B:=by
    intro z hz w hw h
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact hsep _ hz _ hw h
  have sub:(⋃ z∈s, B z) ⊆ Metric.ball (0:ℂ) (2*r):=by
    intro x hx
    obtain ⟨z, hz, hxz⟩:=Set.mem_iUnion₂.mp hx
    have ht:=dist_triangle x (g z) 0
    rw [dist_zero_right] at ht
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Metric.mem_ball.mp hxz, hb z hz, dist_zero_right (g z)]
  have hr0:0<r:=hd.trans_le hr
  have h:=measureReal_mono (μ:=volume) sub
  rw [measureReal_biUnion_finset hpd (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)] at h
  simp only [B, Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity:0≤d/2),
    ENNReal.toReal_ofReal (by positivity:0≤2*r), ENNReal.coe_toReal, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [← mul_assoc] at h
  have h':=le_of_mul_le_mul_right h (show 0<(NNReal.pi:ℝ) from Real.pi_pos)
  field_simp
  nlinarith
theorem card_ball {r:ℝ} (hr:1≤r):((ball r).card:ℝ)≤16*r^2:=by
  simpa only [div_one] using card_sep (ball r) hr zero_lt_one
    (fun _ hz => mem_ball.mp hz) (fun z _ w _ hne => by
      rw [← map_sub]
      exact one_le_g (sub_ne_zero.mpr hne))
end
end B3
open scoped NNReal
open Set MeasureTheory
namespace B3
private theorem geo_cross {U:Set ℂ} {x a:ℂ}
    (h:(x∈U ∧ x + a ∉ U) ∨ (x + a∈U ∧ x ∉ U)) :
    ∃ y∈frontier U, y∈Metric.closedBall x ‖a‖:=by
  let S:=Metric.closedBall x ‖a‖
  have hS:IsPreconnected S:=(convex_closedBall x ‖a‖).isPreconnected
  have hx:x∈S:=Metric.mem_closedBall_self (norm_nonneg _)
  have ha:x + a∈S:=by simp [S, Metric.mem_closedBall, dist_eq_norm]
  by_contra nh
  push Not at nh
  have hsub:S ⊆ interior U ∪ (closure U)ᶜ:=by
    intro y hy
    by_cases hyc:y∈closure U
    · left
      by_contra hyn
      exact nh y (show y∈frontier U from ⟨hyc, hyn⟩) hy
    · exact Or.inr hyc
  have hleft (y:ℂ) (hy:y∈S) (hyU:y∈U):(S ∩ interior U).Nonempty:=by
    refine ⟨y, hy, ?_⟩
    rcases hsub hy with h' | h'
    · exact h'
    · exact (h' (subset_closure hyU)).elim
  have hright (y:ℂ) (hy:y∈S) (hyU:y ∉ U):(S ∩ (closure U)ᶜ).Nonempty:=by
    refine ⟨y, hy, ?_⟩
    rcases hsub hy with h' | h'
    · exact (hyU (interior_subset h')).elim
    · exact h'
  have hi:(S ∩ interior U).Nonempty ∧ (S ∩ (closure U)ᶜ).Nonempty:=by
    rcases h with h | h
    · exact ⟨hleft x hx h.1, hright (x+a) ha h.2⟩
    · exact ⟨hleft (x+a) ha h.1, hright x hx h.2⟩
  obtain ⟨y, _, hyi, hyc⟩:=hS _ _ isOpen_interior isClosed_closure.isOpen_compl hsub hi.1 hi.2
  exact hyc (subset_closure (interior_subset hyi))
def Boundary (U:Set ℂ):Prop :=
  ∃ s:Finset (ℝ → ℂ), (∀ f∈s, ∃ k, LipschitzWith k f) ∧
    frontier U ⊆ ⋃ f∈s, f '' Set.Icc 0 1
theorem geo (U:Set ℂ) (hfr:Boundary U) :
    ∃ K:ℝ, 1≤K ∧ ∀ a:ℂ, ‖a‖≤1 →
      volume.real ((U \ ((fun x => x+a) ⁻¹' U)) ∪ (((fun x => x+a) ⁻¹' U) \ U))≤K*‖a‖:=by
  classical
  obtain ⟨s, hLip, hcov⟩:=hfr
  let l (f:↥s):ℝ≥0:=Classical.choose (hLip f.1 f.2)
  let k:ℝ≥0:=∑ f:↥s, l f
  let C:ℝ:=((k:ℝ) + 2)^2*(NNReal.pi:ℝ)
  refine ⟨max 1 ((s.card:ℝ)*3*C), le_max_left _ _, ?_⟩
  intro a ha
  by_cases ha0:a = 0
  · subst a
    simp
  let δ:ℝ:=‖a‖
  have hδ:0<δ:=norm_pos_iff.mpr ha0
  let n:ℕ:=⌈1/δ⌉₊
  have hn₁:1/δ≤(n:ℝ):=Nat.le_ceil _
  have hn:0<(n:ℝ):=(one_div_pos.mpr hδ).trans_le hn₁
  have hn₂:(n:ℝ)<1/δ + 1:=Nat.ceil_lt_add_one (by positivity)
  have hnδ:1≤(n:ℝ)*δ:=(div_le_iff₀ hδ).mp hn₁
  have hnδ₃:((n:ℝ) + 1)*δ≤3:=by
    have h:=mul_lt_mul_of_pos_right hn₂ hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
    change δ≤1 at ha
    linarith
  let I:=↥s × Fin (n+1)
  let R:=((k:ℝ) + 2)*δ
  have hR:0≤R:=by dsimp [R]; positivity
  let B (p:I):Set ℂ:=Metric.closedBall (p.1.1 ((p.2.val:ℝ)/(n:ℝ))) R
  let D:=(U \ ((fun x => x+a) ⁻¹' U)) ∪ (((fun x => x+a) ⁻¹' U) \ U)
  have hs:D ⊆ ⋃ p, B p:=by
    intro x hx
    obtain ⟨y, hyf, hy⟩:=geo_cross (U:=U) (x:=x) (a:=a) hx
    rcases Set.mem_iUnion.mp (hcov hyf) with ⟨f, hh⟩
    rcases Set.mem_iUnion.mp hh with ⟨hf, himg⟩
    rcases himg with ⟨t, ht, rfl⟩
    let F:↥s:=⟨f,hf⟩
    let j:=⌊t*(n:ℝ)⌋₊
    have hj:(j:ℝ)≤t*(n:ℝ):=Nat.floor_le (mul_nonneg ht.1 hn.le)
    have hjN:j≤n:=by exact_mod_cast hj.trans (mul_le_of_le_one_left hn.le ht.2)
    let i:Fin (n+1):=⟨j, Nat.lt_succ_of_le hjN⟩
    have hjlo:(j:ℝ)/(n:ℝ)≤t:=(div_le_iff₀ hn).2 hj
    have hjhi:t*(n:ℝ)<(j:ℝ) + 1:=Nat.lt_floor_add_one _
    have htδ:dist t ((j:ℝ)/(n:ℝ))≤δ:=by
      have hdiv:t - (j:ℝ)/(n:ℝ)<1/(n:ℝ):=by
        rw [sub_lt_iff_lt_add, ← add_div]
        apply (lt_div_iff₀ hn).2
        linarith
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hjlo)]
      exact hdiv.le.trans ((div_le_iff₀ hn).mpr (by simpa [mul_comm] using hnδ))
    have hlk:l F≤k:=Finset.single_le_sum (fun g _ => (show 0≤l g from zero_le)) (Finset.mem_univ F)
    have hlk':(l F:ℝ)≤(k:ℝ):=by exact_mod_cast hlk
    have hLipF:LipschitzWith (l F) f:=Classical.choose_spec (hLip F.1 F.2)
    have hfd:dist (f t) (f ((j:ℝ)/(n:ℝ)))≤(k:ℝ)*δ :=
      (hLipF.dist_le_mul _ _).trans (mul_le_mul hlk' htδ dist_nonneg (by positivity))
    have hxy:dist x (f t)≤δ:=by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    refine Set.mem_iUnion.mpr ⟨(F,i), Metric.mem_closedBall.mpr ?_⟩
    change dist x (f ((j:ℝ)/(n:ℝ)))≤R
    calc
      _≤δ + (k:ℝ)*δ:=(dist_triangle _ (f t) _).trans (add_le_add hxy hfd)
      _≤R:=by dsimp [R]; linarith
  have hcompact:IsCompact (⋃ p, B p):=isCompact_iUnion (fun p => isCompact_closedBall _ _)
  have hval (p:I):volume.real (B p) = C*δ^2:=by
    simp only [B, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.coe_toReal]
    dsimp [R,C]
    ring
  calc
    volume.real D≤volume.real (⋃ p, B p):=measureReal_mono hs hcompact.measure_lt_top.ne
    _≤∑ p, volume.real (B p):=measureReal_iUnion_fintype_le B
    _ = (s.card:ℝ)*((n:ℝ) + 1)*(C*δ^2):=by
      simp only [hval, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp [I]
    _ = ((s.card:ℝ)*(C*δ))*(((n:ℝ)+1)*δ):=by ring
    _≤((s.card:ℝ)*(C*δ))*3 :=
      mul_le_mul_of_nonneg_left hnδ₃ (by dsimp [C]; positivity)
    _ = ((s.card:ℝ)*3*C)*‖a‖:=by change _ = _*δ; ring
    _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
end B3
end
section
namespace B3
open MeasureTheory Set
noncomputable section
def win (U:Set ℂ) (Y:ℝ) (a:ℂ):Set ℂ :=
  (fun v => (a-v)/(Y:ℂ)) ⁻¹' U
theorem win_meas {U:Set ℂ} (hm:MeasurableSet U) (Y:ℝ) (a:ℂ) :
    MeasurableSet (win U Y a):=hm.preimage (by fun_prop:Measurable (fun v:ℂ => (a-v)/(Y:ℂ)))
theorem win_vol (U:Set ℂ) {Y:ℝ} (hY:0<Y) (a:ℂ) :
    volume (win U Y a) = ENNReal.ofReal (Y^2)*volume U:=by
  have e:win U Y a = Neg.neg ⁻¹' ((fun v => a + v) ⁻¹'
      ((fun x:ℂ => Y⁻¹ • x) ⁻¹' U)):=by
    ext v
    simp only [win, Set.mem_preimage, sub_eq_add_neg, Complex.real_smul,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [e, Measure.measure_preimage_neg, measure_preimage_add,
    Measure.addHaar_preimage_smul _ (inv_ne_zero hY.ne'), Complex.finrank_real_complex,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg Y)]
def wt (U:Set ℂ) (Y:ℝ) (b:ℂ → ℂ) (a:ℂ):ℂ :=
  (∫ v in win U Y a, b v)/(Y:ℂ)^2
theorem wt_le {U:Set ℂ} {Y:ℝ} (hY:0<Y) (hv:volume U = 1)
    {b:ℂ → ℂ} (hb:∀ v, ‖b v‖≤1) (a:ℂ):‖wt U Y b a‖≤1:=by
  have ht:volume (win U Y a)<⊤:=by rw [win_vol U hY, hv, mul_one]; finiteness
  have h:=norm_setIntegral_le_of_norm_le_const ht (fun x _ => hb x)
  rw [Measure.real, win_vol U hY, hv, mul_one, ENNReal.toReal_ofReal (sq_nonneg Y)] at h
  rw [wt, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hY.le,
    div_le_iff₀ (by positivity:0<Y^2)]
  exact h
theorem wt_diff {U:Set ℂ} {Y K:ℝ} (hY:0<Y)
    (hm:MeasurableSet U) (hv:volume U = 1)
    (hk:∀ t:ℂ, ‖t‖≤1 →
      volume.real ((U \ ((fun x => x+t) ⁻¹' U)) ∪ (((fun x => x+t) ⁻¹' U) \ U))≤K*‖t‖)
    {b:ℂ → ℂ} (hb:∀ v, ‖b v‖≤1) (hi:Integrable b) (a u:ℂ) (hu:‖u‖≤Y) :
    ‖wt U Y b (a+u) - wt U Y b a‖≤K*(‖u‖/Y):=by
  classical
  let t:=u/(Y:ℂ)
  have ht:‖t‖ = ‖u‖/Y:=by
    rw [show t = _ from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le]
  have ht1:‖t‖≤1:=by rw [ht, div_le_iff₀ hY, one_mul]; exact hu
  let S:=win U Y a
  let T:=win U Y (a+u)
  let E:=(S \ T) ∪ (T \ S)
  have hs:=win_meas hm Y a
  have hj:=win_meas hm Y (a+u)
  have he:MeasurableSet E:=(hs.diff hj).union (hj.diff hs)
  have hf (x:ℂ):volume (win U Y x)<⊤:=by
    rw [win_vol U hY, hv, mul_one]; finiteness
  have he':volume E<⊤:=(measure_mono (show E ⊆ S ∪ T by
    exact union_subset_union sdiff_subset sdiff_subset)).trans_lt (measure_union_lt_top (hf a) (hf (a+u)))
  let D:=(U \ ((fun x => x+t) ⁻¹' U)) ∪ (((fun x => x+t) ⁻¹' U) \ U)
  have ee:E = win D Y a:=by
    ext x
    have e:(a+u-x)/(Y:ℂ) = (a-x)/(Y:ℂ)+t:=by unfold t; ring
    simp only [E,S,T,D,win, mem_union, mem_sdiff, mem_preimage, e]
  let F:=fun v => T.indicator b v - S.indicator b v
  have heq:E.indicator F = F:=by
    ext1 x
    by_cases hx:x∈E
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [E, mem_union, mem_sdiff, not_or, not_and, not_not] at hx
      by_cases hsx:x∈S
      · simp [F, hsx, hx.1 hsx]
      · simp [F, hsx, mt hx.2 hsx]
  have hF:∀ x∈E, ‖F x‖≤1:=by
    intro x hx
    rcases hx with h | h
    · simp only [F, indicator_of_mem h.1, indicator_of_notMem h.2, zero_sub, norm_neg]; exact hb _
    · simp only [F, indicator_of_mem h.1, indicator_of_notMem h.2, sub_zero]; exact hb _
  have h:=norm_setIntegral_le_of_norm_le_const he' hF
  rw [← integral_indicator he, heq, Measure.real, ee, win_vol D hY, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg Y), one_mul] at h
  change ‖(∫ x, T.indicator b x - S.indicator b x)‖≤Y^2*volume.real D at h
  rw [integral_sub (hi.indicator hj) (hi.indicator hs), integral_indicator hj, integral_indicator hs] at h
  rw [wt, wt, ← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hY.le,
    div_le_iff₀ (by positivity:0<Y^2), mul_comm (K*_), ← ht]
  exact h.trans (mul_le_mul_of_nonneg_left (hk t ht1) (sq_nonneg Y))
def phase (x:ℝ):=Complex.exp (2*Real.pi*Complex.I*x)
theorem nphase (x:ℝ):‖phase x‖ = 1:=by
  simp [phase, Complex.norm_exp]
theorem phase_add (x y:ℝ):phase (x+y) = phase x*phase y:=by
  rw [phase, phase, phase, Complex.ofReal_add, mul_add, Complex.exp_add]
def regular (R Y K:ℝ) (V:G → ℂ):Prop :=
  (∀ z, ‖V z‖≤1) ∧ (∀ z, K*R<‖g z‖ → V z = 0) ∧
  ∀ z h, ‖g h‖≤Y → ‖V (z+h) - V z‖≤K*(‖g h‖/Y)
def box (U:Set ℂ) (R Y:ℝ) (c:G → ℂ):ℝ:=by
  classical
  exact ∫ v in Metric.closedBall (0:ℂ) R,
    ‖(∑' z:G, if (g z-v)/(Y:ℂ)∈U then c z else 0)/(Y:ℂ)^2‖
def unitDual (z:ℂ):ℂ:=(starRingEnd ℂ) z/(‖z‖:ℂ)
theorem unitDual_le (z:ℂ):‖unitDual z‖≤1:=by
  by_cases hz:z = 0
  · simp [unitDual,hz]
  rw [unitDual, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
theorem unitDual_mul (z:ℂ):z*unitDual z = (‖z‖:ℂ):=by
  by_cases hz:z = 0
  · simp [unitDual,hz]
  rw [unitDual, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
theorem dual (U:Set ℂ) (hb:Bornology.IsBounded U) (hm:MeasurableSet U)
    (hv:volume U = 1) (hfr:Boundary U) :
    ∃ K:ℝ, 1≤K ∧ ∀ R Y:ℝ, 0<Y → Y≤R → ∀ c:G → ℂ,
    ∃ V:ℂ → ℂ, (∀ z, ‖V z‖≤1) ∧ (∀ z, K*R<‖z‖ → V z = 0) ∧
    (∀ z w, ‖V z - V w‖≤(K+2)/Y*‖z-w‖) ∧
    box U R Y c = ‖∑' z:G, c z*V (g z)‖:=by
  classical
  obtain ⟨r, hr⟩:=hb.subset_closedBall 0
  obtain ⟨k, hk, hgeo⟩:=geo U hfr
  let K:=max k (r+1)
  have hkK:k≤K:=le_max_left _ _
  have hkr:r+1≤K:=le_max_right _ _
  refine ⟨K, hk.trans hkK, ?_⟩
  intro R Y hY hYR c
  let D:=Metric.closedBall (0:ℂ) R
  have hD:MeasurableSet D:=measurableSet_closedBall
  have hw (z:ℂ) (x:ℂ) (hx:x∈D) (hz:x∈win U Y z):‖z‖≤K*R:=by
    have hu:=Metric.mem_closedBall.mp (hr hz)
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
      div_le_iff₀ hY] at hu
    have hx':=Metric.mem_closedBall.mp hx
    rw [dist_zero_right] at hx'
    have hk0:0≤K-1:=by linarith
    calc
      _≤‖z-x‖ + ‖x‖:=norm_le_norm_sub_add _ _
      _≤(K-1)*R + R:=add_le_add (hu.trans
        (mul_le_mul (by linarith) hYR hY.le hk0)) hx'
      _ = _:=by ring
  let S:=ball (K*R)
  let W:=fun z:G => win U Y (g z)
  let A:=fun x => (∑ z∈S, (W z).indicator (fun _ => c z) x)/(Y:ℂ)^2
  have hA:Measurable A :=
    (Finset.measurable_fun_sum S (fun z _ => measurable_const.indicator (win_meas hm Y (g z)))).div_const _
  have he:box U R Y c = ∫ x in D, ‖A x‖:=by
    apply setIntegral_congr_fun hD
    intro x hx
    dsimp only [A]
    rw [tsum_eq_sum (s:=S) (f:=fun z:G => if (g z-x)/(Y:ℂ)∈U then c z else 0) (fun z hz => ite_eq_right (fun ht => hz (mem_ball.mpr (hw (g z) x hx ht))))]
    congr 2
  let b:=D.indicator (fun x => unitDual (A x))
  have hble (x:ℂ):‖b x‖≤1:=by
    by_cases hx:x∈D
    · unfold b; rw [indicator_of_mem hx]; exact unitDual_le _
    · simp [b,hx]
  have hi:Integrable b:=by
    apply IntegrableOn.integrable_indicator _ hD
    have h1:IntegrableOn (fun _:ℂ => (1:ℝ)) D:=integrableOn_const measure_closedBall_lt_top.ne
    have h2:Measurable (fun x => unitDual (A x)) :=
      (Complex.continuous_conj.measurable.comp hA).div (Complex.measurable_ofReal.comp hA.norm)
    exact Integrable.mono' h1 h2.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => unitDual_le _)
  let V:=wt U Y b
  have hV:∀ z, ‖V z‖≤1:=wt_le hY hv hble
  have hsupp (z:ℂ) (hz:K*R<‖z‖):V z = 0:=by
    unfold V wt
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx =>
      indicator_of_notMem (show x ∉ D from fun h => hz.not_ge (hw z x h hx)) _), zero_div]
  refine ⟨V,hV,hsupp,?_,?_⟩
  · intro z w
    rw [div_mul_eq_mul_div, mul_div_assoc]
    by_cases h:‖z-w‖≤Y
    · have hd:=wt_diff hY hm hv hgeo hble hi w (z-w) h
      rw [add_sub_cancel] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hd:1≤‖z-w‖/Y:=(one_le_div hY).mpr (le_of_not_ge h)
      exact (norm_sub_le _ _).trans ((add_le_add (hV z) (hV w)).trans
        (le_trans (by linarith:1 + 1≤K + 2) (le_mul_of_one_le_right (by linarith) hd)))
  · rw [tsum_eq_sum (s:=S) (fun z hz => by rw [hsupp _ (lt_of_not_ge (mt mem_ball.mpr hz)),mul_zero])]
    have eq:((∫ x in D, ‖A x‖:ℝ):ℂ) = ∑ z∈S, c z*V (g z):=by
      rw [← integral_complex_ofReal, ← integral_indicator hD]
      have e1:D.indicator (fun x => (‖A x‖:ℂ)) = fun x => A x*b x:=by
        funext x
        by_cases hx:x∈D <;> simp [b,hx,unitDual_mul]
      let F (z:G) (x:ℂ):=c z*(W z).indicator b x/(Y:ℂ)^2
      have e2:(fun x => A x*b x) = fun x => ∑ z∈S, F z x:=by
        funext x
        dsimp only [A,F]
        rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx:x∈W z <;> simp [hx]
      rw [e1, e2, integral_finsetSum S (fun z _ =>
        ((hi.indicator (win_meas hm Y (g z))).const_mul _).div_const _)]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F,V,wt,W]
      rw [integral_div, integral_const_mul, integral_indicator (win_meas hm Y _), mul_div_assoc]
    rw [he, show (∑ z∈ball (K*R), c z*V (g z)) = _ from eq.symm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
end
end B3
end
section
namespace B3
open MeasureTheory Set
noncomputable section
theorem chord (x:ℝ):4*|x - round x|≤‖phase x - 1‖:=by
  let t:=x - round x
  have ht:|t|≤1/2:=abs_sub_round _
  have he:phase x = Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ)):=by
    have h:phase (round x) = 1:=by
      rw [phase, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    calc
      _ = phase (t + (round x:ℝ)):=by simp [t]
      _ = phase t:=by rw [phase_add,h,mul_one]
      _ = _:=by unfold phase; push_cast; ring_nf
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*Real.pi*t/2 = Real.pi*t by ring, abs_mul, abs_of_pos (by norm_num:(0:ℝ)<2)]
  have hl:=Real.le_sin_mul (by positivity:0≤2*|t|) (by linarith)
  rw [show Real.pi/2*(2*|t|) = Real.pi*|t| by ring] at hl
  change 4*|t|≤_
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at hl ⊢
    linarith [le_abs_self (Real.sin (Real.pi*t))]
  · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.sin_neg] at hl
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.sin (Real.pi*t))]
def near (z:ℂ):G:=⟨round z.re, -round (-z.im)⟩
def gap (z:ℂ):=‖z - g (near z)‖
theorem detect (z:ℂ) :
    ∃ u:G, ‖g u‖ = 1 ∧ gap z≤‖phase (z*g u).re - 1‖:=by
  let i:G:=⟨0,1⟩
  have gi:g i = Complex.I:=by simp [i,g,GaussianInt.toComplex_def']
  have h:gap z≤|z.re - round z.re| + |(-z.im) - round (-z.im)|:=by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [show -z.im - (round (-z.im):ℝ) = -(z.im - (-↑(round (-z.im)))) by ring, abs_neg]
    simp [near,g,GaussianInt.toComplex_def']
  rcases le_total |z.re - round z.re| |(-z.im) - round (-z.im)| with e | e
  · refine ⟨i, by rw [gi, Complex.norm_I], ?_⟩
    rw [gi,Complex.mul_I_re]
    linarith [chord (-z.im), abs_nonneg (-z.im - (round (-z.im):ℝ))]
  · refine ⟨1, by simp, ?_⟩
    rw [map_one, mul_one]
    linarith [chord z.re, abs_nonneg (z.re - (round z.re:ℝ))]
def twisted (γ:ℂ) (V:G → ℂ) (z:G):ℂ:=phase (γ*g z).re*V z
theorem shift {W D:ℝ} {F:G → ℂ} {γ:ℂ}
    (hW:1≤W) (hD:0≤D) (hs:∀ z, W<‖g z‖ → F z = 0)
    (q:G) (hq:‖g q‖≤W) (hd:∀ z, ‖F (z+q) - F z‖≤D) :
    ‖phase (γ*g q).re - 1‖*‖∑ z∈ball W, twisted γ F z‖≤64*W^2*D:=by
  let S:=ball (2*W)
  let T:=twisted γ F
  have hs' (z:G) (hz:W<‖g z‖):T z = 0:=by simp [T,twisted,hs _ hz]
  have e1:∑ z∈ball W, twisted γ F z = ∑' z:G, T z :=
    (tsum_eq_sum (s:=ball W) (f:=T) (fun z hz =>
      hs' z (lt_of_not_ge (mt mem_ball.mpr hz)))).symm
  have e2:∑' z:G, T z = ∑ z∈S, T z:=by
    apply tsum_eq_sum
    intro z hz
    have h:2*W<‖g z‖:=lt_of_not_ge (mt mem_ball.mpr hz)
    exact hs' _ (by linarith)
  have e3:∑' z:G, T z = ∑ z∈S, T (z+q):=by
    rw [← (Equiv.addRight q).tsum_eq T]
    apply tsum_eq_sum
    intro z hz
    have h:2*W<‖g z‖:=lt_of_not_ge (mt mem_ball.mpr hz)
    apply hs'
    change W<‖g (z+q)‖
    have ht:=norm_sub_le (g (z+q)) (g q)
    rw [← map_sub, add_sub_cancel_right] at ht
    linarith
  let p:=phase (γ*g q).re
  have e4:(p-1)*(∑' z:G, T z) = ∑ z∈S, (p*T z - T (z+q)):=by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← e2, ← e3, sub_mul, one_mul]
  rw [e1, ← norm_mul, e4]
  have each (z:G):‖p*T z - T (z+q)‖≤D:=by
    have eq:p*T z - T (z+q) = phase (γ*g (z+q)).re*(F z - F (z+q)):=by
      simp only [p,T,twisted,map_add,mul_add,Complex.add_re,phase_add]
      ring
    rw [eq,norm_mul,nphase,one_mul,norm_sub_rev]
    exact hd _
  calc
    _≤∑ _z∈S, D:=norm_sum_le_of_le S (fun z _ => each z)
    _≤_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hD
      exact (card_ball (by linarith:1≤2*W)).trans (by linarith)
def minor (L Y:ℝ) (γ:ℂ):Prop :=
  ∀ a q:G, 1≤(Zsqrtd.norm q:ℝ) → (Zsqrtd.norm q:ℝ)≤L^4 →
    L^4/Y<‖γ-g a/g q‖
theorem gap_lower {L Y:ℝ} {γ:ℂ} (hm:minor L Y γ) {q:G}
    (hq:q≠0) (hL:‖g q‖≤L^2) :
    L^4/Y*‖g q‖<gap (γ*g q):=by
  have h:=one_le_g hq
  have hq':0<‖g q‖:=by linarith
  have h1:1≤(Zsqrtd.norm q:ℝ):=by rw [normG]; nlinarith
  have h2:(Zsqrtd.norm q:ℝ)≤L^4:=by
    rw [normG, show L^4 = (L^2)^2 by ring]
    exact pow_le_pow_left₀ hq'.le hL 2
  have e:=hm (near (γ*g q)) q h1 h2
  rw [sub_div' (norm_pos_iff.mp hq'), norm_div] at e
  exact (lt_div_iff₀ hq').mp e
end
end B3
end
section
namespace B3
open Finset
noncomputable section
theorem reciprocal_aux (n:ℕ) (r:ℝ) (h0:0<r) (hn:r≤n) :
    ∑ z∈ball r, (‖g z‖)⁻¹≤64*r:=by
  induction n generalizing r with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases hr:r<1
    · have e:∑ z∈ball r, (‖g z‖)⁻¹ = 0:=by
        apply sum_eq_zero
        intro z hz
        by_cases he:z = 0
        · simp [he]
        · exact False.elim (hr.not_ge ((one_le_g he).trans (mem_ball.mp hz)))
      rw [e]; positivity
    have hr1:=le_of_not_gt hr
    have hlo:∑ z∈ball (r/2), (‖g z‖)⁻¹≤64*(r/2):=by
      by_cases h:n = 0
      · subst n
        norm_num at hn
        have e:∑ z∈ball (r/2), (‖g z‖)⁻¹ = 0:=by
          apply sum_eq_zero
          intro z hz
          by_cases he:z = 0
          · simp [he]
          · linarith [one_le_g he,mem_ball.mp hz]
        rw [e]; positivity
      have hn1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      push_cast at hn
      exact ih _ (by positivity) (by linarith)
    have hsub:ball (r/2) ⊆ ball r:=fun z hz =>
      mem_ball.mpr ((mem_ball.mp hz).trans (by linarith))
    rw [← sum_sdiff hsub]
    have hhi:∑ z∈ball r \ ball (r/2), (‖g z‖)⁻¹≤32*r:=by
      calc
        _≤∑ _z∈ball r \ ball (r/2), (r/2)⁻¹:=by
          apply sum_le_sum
          intro z hz
          rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity:0<r/2)
            (lt_of_not_ge (mt mem_ball.mpr (mem_sdiff.mp hz).2)).le |>.trans_eq (one_div _)
        _≤_:=by
          rw [sum_const,nsmul_eq_mul]
          have h:((ball r \ ball (r/2)).card:ℝ)≤16*r^2 :=
            (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (card_ball hr1)
          calc
            _≤16*r^2*(r/2)⁻¹:=by gcongr
            _ = _:=by field_simp; ring
    linarith
theorem resonance {r D:ℝ} {γ:ℂ} (hD:0<D) (_hr:0<r)
    (hsmall:4*D*r<1) {z w h:G}
    (hz:‖g z‖≤r) (hw:‖g w‖≤r) (hh:‖g h‖≤r)
    (ez:gap (γ*g z)≤D) (ew:gap (γ*g w)≤D) (eh:gap (γ*g h)≤D) :
    (γ*g (z-w) - g (near (γ*g z) - near (γ*g w)))*g h =
    (γ*g h - g (near (γ*g h)))*g (z-w):=by
  let a:=near (γ*g z) - near (γ*g w)
  let b:=near (γ*g h)
  have hq:‖g (z-w)‖≤2*r:=by
    rw [map_sub]
    linarith [norm_sub_le (g z) (g w)]
  have he:‖γ*g (z-w) - g a‖≤2*D:=by
    have e:γ*g (z-w) - g a =
        (γ*g z-g (near (γ*g z))) - (γ*g w-g (near (γ*g w))):=by
      unfold a; rw [map_sub,map_sub]; ring
    rw [e]
    exact (norm_sub_le _ _).trans ((add_le_add ez ew).trans (by linarith))
  have e:(γ*g (z-w) - g a)*g h - (γ*g h - g b)*g (z-w) =
      g (b*(z-w) - a*h):=by rw [map_sub g (b*_) _,map_mul,map_mul]; ring
  have heq:b*(z-w) - a*h = 0:=by
    by_contra hne
    have ht:=one_le_g hne
    rw [← e] at ht
    have ht':=ht.trans (norm_sub_le _ _)
    rw [norm_mul,norm_mul] at ht'
    have h1:=mul_le_mul he hh (norm_nonneg _) (by positivity)
    have h2:=mul_le_mul eh hq (norm_nonneg _) hD.le
    change ‖γ*g h-g b‖*‖g (z-w)‖≤_ at h2
    linarith
  rw [heq,map_zero] at e
  exact sub_eq_zero.mp e
theorem weyl {r L Y:ℝ} {γ:ℂ} (hL:1≤L) (hY:0<Y)
    (hr:L^2≤r) (hy:4*(r*L^4/Y)*r<1) (hm:minor L Y γ)
    (F:G → ℝ) (hf:∀ h, 0≤F h) (hb:∀ h∈ball r, F h≤1)
    (hc:∀ h∈ball r, gap (γ*g h)*F h≤r/Y) :
    ∑ h∈ball r, F h≤100*r^2/L^4:=by
  classical
  have hL0:0<L:=by linarith
  have hr1:1≤r:=by nlinarith
  have hr0:0<r:=by linarith
  let D:=r*L^4/Y
  have hD:0<D:=by unfold D; positivity
  let S:=(ball r).filter (fun h => gap (γ*g h)≤D)
  have hS:S ⊆ ball r:=filter_subset _ _
  have hfar:∑ h∈ball r \ S, F h≤16*r^2/L^4:=by
    calc
      _≤∑ _h∈ball r, 1/L^4:=by
        apply le_trans (b:=∑ _h∈ball r \ S, 1/L^4)
        · apply sum_le_sum
          intro h hh
          obtain ⟨hh, hn⟩:=mem_sdiff.mp hh
          have hgt:D<gap (γ*g h):=lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hh,he⟩))
          apply le_of_mul_le_mul_left _ hD
          exact (mul_le_mul_of_nonneg_right hgt.le (hf h)).trans
            ((hc h hh).trans (by unfold D; exact le_of_eq (by field_simp)))
        · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      _≤_:=by
        rw [sum_const,nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (card_ball hr1) (by positivity)
  have hnear:∑ h∈S, F h≤65*r^2/L^4:=by
    by_cases sep:∀ z∈S, ∀ w∈S, z≠w → L^2≤‖g z-g w‖
    · have he:=card_sep S hr (by positivity) (fun z hz => mem_ball.mp (hS hz)) sep
      calc
        _≤∑ _z∈S, (1:ℝ):=sum_le_sum fun z hz => hb z (hS hz)
        _≤_:=by
          rw [sum_const,nsmul_eq_mul,mul_one]
          refine he.trans ?_
          field_simp
          nlinarith [sq_nonneg r]
    push Not at sep
    obtain ⟨z,hz,w,hw,hn,hq⟩:=sep
    let q:=z-w
    let a:=near (γ*g z) - near (γ*g w)
    have hq0:=one_le_g (sub_ne_zero.mpr hn)
    have hp:0<‖g q‖:=zero_lt_one.trans_le hq0
    have hq2:‖g q‖<L^2:=by unfold q; rw [map_sub]; exact hq
    have ha:=hm a q (by rw [normG]; nlinarith [show 1≤‖g q‖ from hq0])
      (by rw [normG]; nlinarith [sq_le_sq₀ hp.le (sq_nonneg L) |>.mpr hq2.le])
    rw [sub_div' (norm_pos_iff.mp hp),norm_div,lt_div_iff₀ hp] at ha
    have each (h:G) (hh:h∈S.erase 0):F h≤r/L^4*(‖g h‖)⁻¹:=by
      obtain ⟨hnz, hh⟩:=mem_erase.mp hh
      have hhp:=zero_lt_one.trans_le (one_le_g hnz)
      have e:=resonance hD hr0 hy (mem_ball.mp (hS hz)) (mem_ball.mp (hS hw))
        (mem_ball.mp (hS hh)) (mem_filter.mp hz).2 (mem_filter.mp hw).2 (mem_filter.mp hh).2
      have ex:=congrArg norm e
      rw [norm_mul,norm_mul] at ex
      have hd:L^4/Y*‖g h‖≤gap (γ*g h):=by
        apply le_of_mul_le_mul_right _ hp
        rw [mul_right_comm]
        exact (mul_le_mul_of_nonneg_right ha.le hhp.le).trans_eq ex
      apply le_of_mul_le_mul_left _ (by positivity:0<L^4/Y*‖g h‖)
      exact (mul_le_mul_of_nonneg_right hd (hf h)).trans
        ((hc h (hS hh)).trans (le_of_eq (by field_simp)))
    have hzero:(0:G)∈S:=by
      simp [S,gap,near,g,GaussianInt.toComplex_def',hr0.le,hD.le]
    rw [← add_sum_erase S F hzero]
    have hs:∑ h∈S.erase 0, F h≤r/L^4*(64*r):=by
      refine (sum_le_sum each).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans hS)
        (by intros; positivity)).trans (reciprocal_aux _ r hr0 (Nat.le_ceil _))
    have ht:1≤r^2/L^4:=by
      rw [le_div_iff₀ (by positivity),one_mul,show L^4 = (L^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg L) hr 2
    calc
      _≤r^2/L^4 + r/L^4*(64*r):=add_le_add ((hb 0 (hS hzero)).trans ht) hs
      _ = _:=by ring
  rw [← sum_sdiff hS]
  refine (add_le_add hfar hnear).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) (by positivity)
end
end B3
end
section
namespace B3
open Finset
noncomputable section
private abbrev cj : ℂ →+* ℂ := starRingEnd ℂ
theorem phase_sub (x y:ℝ):phase x*cj (phase y) = phase (x-y):=by
  rw [sub_eq_add_neg,phase_add]
  congr 1
  simp [phase,← Complex.exp_conj, map_ofNat]
def pairV (V:G → ℂ) (p q w:G):=V (p*w)*cj (V (q*w))
theorem pair_shift {V:G → ℂ} {R Y K P:ℝ} (hK:1≤K) (hP:0<P)
    (hY:2*P≤Y) (hv:regular R Y K V) {p q u:G}
    (hp:‖g p‖≤2*P) (hq:‖g q‖≤2*P) (hu:‖g u‖ = 1) (z:G) :
    ‖pairV V p q (z+u) - pairV V p q z‖≤K*(4*P/Y):=by
  have hk0:0≤K:=by linarith
  have hy0:0<Y:=by linarith
  have hs (b:G) (hb:‖g b‖≤2*P) :
      ‖V (b*(z+u)) - V (b*z)‖≤K*(2*P/Y):=by
    have he:‖g (b*u)‖ = ‖g b‖:=by rw [map_mul,norm_mul,hu,mul_one]
    rw [mul_add]
    refine (hv.2.2 _ _ (he.le.trans (hb.trans hY))).trans ?_
    rw [he]
    gcongr
  have e:pairV V p q (z+u) - pairV V p q z =
      (V (p*(z+u)) - V (p*z))*cj (V (q*(z+u))) +
        V (p*z)*cj (V (q*(z+u)) - V (q*z)):=by
    unfold pairV; rw [map_sub]; ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine (add_le_add (mul_le_mul (hs p hp) (hv.1 _) (norm_nonneg _) (by positivity))
    (mul_le_mul (hv.1 _) (hs q hq) (norm_nonneg _) zero_le_one)).trans ?_
  exact le_of_eq (by ring)
def corr (γ:ℂ) (V:G → ℂ) (W:ℝ) (p q:G) :=
  ‖∑ w∈ball W, twisted (γ*g (p-q)) (pairV V p q) w‖
theorem corr_sum {L P K Y R W:ℝ} {γ:ℂ} {V:G → ℂ}
    (hL:1≤L) (hK:1≤K) (hP:L^2≤P) (hY:2*P≤Y)
    (hy:4*(4*P*L^4/Y)*(4*P)<1) (hW:1≤W) (he:K*R = P*W)
    (hm:minor L Y γ) (hv:regular R Y K V)
    (s:Finset G) (hs:∀ p∈s, P≤‖g p‖ ∧ ‖g p‖≤2*P) (p:G) (hp:p∈s) :
    ∑ q∈s, corr γ V W p q≤(64*W^2*K)*(100*(4*P)^2/L^4):=by
  classical
  have hP1:1≤P:=by nlinarith
  have hp0:0<P:=by linarith
  have hk0:0<K:=by linarith
  have hy0:0<Y:=by linarith
  have hw0:0<W:=by linarith
  let M:=64*W^2*K
  have hM:0<M:=by unfold M; positivity
  let F (h:G):=if p-h∈s then corr γ V W p (p-h)/M else 0
  have hf (h:G):0≤F h:=by unfold F corr; split <;> positivity
  have hb (h:G) (_:h∈ball (4*P)):F h≤1:=by
    unfold F
    split
    · rw [div_le_iff₀ hM,one_mul]
      unfold corr
      calc
        _≤∑ _w∈ball W, (1:ℝ):=by
          apply norm_sum_le_of_le
          intro w _
          simp only [twisted, pairV, norm_mul, nphase, Complex.norm_conj, one_mul]
          exact (mul_le_mul (hv.1 _) (hv.1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _≤M:=by
          rw [sum_const,nsmul_eq_mul,mul_one]
          refine (card_ball hW).trans ?_
          unfold M
          nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg W)]
    · exact zero_le_one
  have hc (h:G) (_:h∈ball (4*P)):gap (γ*g h)*F h≤4*P/Y:=by
    unfold F
    split
    next hq =>
      obtain ⟨u,hu,hdet⟩:=detect (γ*g h)
      have hsup (z:G) (hz:W<‖g z‖):pairV V p (p-h) z = 0:=by
        have hz':K*R<‖g (p*z)‖:=by
          rw [he,map_mul,norm_mul]
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hs p hp).1 hz hw0.le
            (hp0.trans_le (hs p hp).1)
        rw [pairV,hv.2.1 _ hz', zero_mul]
      have ht:=shift (γ:=γ*g h) hW (by positivity:0≤K*(4*P/Y)) hsup u
        (hu.le.trans hW) (pair_shift hK hp0 hY hv (hs p hp).2 (hs _ hq).2 hu)
      rw [← mul_div_assoc,div_le_iff₀ hM]
      unfold corr
      rw [sub_sub_cancel]
      exact (mul_le_mul_of_nonneg_right hdet (norm_nonneg _)).trans
        (ht.trans_eq (by unfold M; ring))
    next => rw [mul_zero]; positivity
  have ht:=weyl hL hy0 (by linarith:L^2≤4*P) hy hm F hf hb hc
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hM.le)
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun q => p-q) (fun _ _ _ _ e => sub_right_injective e) ?_ ?_
    (fun h _ _ => mul_nonneg hM.le (hf h))
  · intro h hh
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hh
    rw [mem_ball,map_sub]
    linarith [norm_sub_le (g p) (g q),(hs p hp).2,(hs q hq).2]
  · intro q hq
    simp [F,hq,mul_div_cancel₀ _ hM.ne']
end
end B3
end
section
namespace B3
open Finset
noncomputable section

theorem bilinear_aux (s t:Finset G) (A:G → G → ℂ) (b:G → ℂ)
    (hb:∀ w, ‖b w‖≤1) :
    ‖∑ w∈t, b w*∑ p∈s, A p w‖^2 ≤
      (t.card:ℝ)*∑ p∈s, ∑ q∈s, ‖∑ w∈t, A p w*cj (A q w)‖:=by
  have e:((∑ w∈t, ‖∑ p∈s, A p w‖^2:ℝ):ℂ) =
      ∑ p∈s, ∑ q∈s, ∑ w∈t, A p w*cj (A q w):=by
    rw [Complex.ofReal_sum]
    simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
  have h:‖∑ w∈t, b w*∑ p∈s, A p w‖≤∑ w∈t, ‖∑ p∈s, A p w‖:=by
    apply norm_sum_le_of_le
    intro w _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ‖((∑ w∈t, ‖∑ p∈s, A p w‖^2:ℝ):ℂ)‖:=by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    _≤_:=by
      rw [e]
      exact norm_sum_le_of_le s (fun p _ => norm_sum_le _ _)
theorem corr_bd (γ:ℂ) (V a:G → ℂ) (ha:∀ p, ‖a p‖≤1) (W:ℝ) (p q:G) :
    ‖∑ w∈ball W, (a p*twisted γ V (p*w))*cj (a q*twisted γ V (q*w))‖ ≤
    corr γ V W p q:=by
  have eq (w:G):(a p*twisted γ V (p*w))*cj (a q*twisted γ V (q*w)) =
      (a p*cj (a q))*twisted (γ*g (p-q)) (pairV V p q) w:=by
    have e:(γ*g (p-q)*g w).re = (γ*g (p*w)).re - (γ*g (q*w)).re:=by
      rw [← Complex.sub_re,map_sub,map_mul,map_mul,mul_sub,sub_mul,mul_assoc,mul_assoc]
    simp only [twisted, pairV, map_mul (starRingEnd ℂ), e, ← phase_sub]
    ring
  simp_rw [eq]
  rw [← mul_sum,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem bilinear {L P K Y R W:ℝ} {γ:ℂ} {V:G → ℂ}
    (hL:1≤L) (hK:1≤K) (hP:L^2≤P) (hY:2*P≤Y)
    (hy:4*(4*P*L^4/Y)*(4*P)<1) (hW:1≤W) (he:K*R = P*W)
    (hm:minor L Y γ) (hv:regular R Y K V)
    (s:Finset G) (hs:∀ p∈s, P≤‖g p‖ ∧ ‖g p‖≤2*P)
    (a b:G → ℂ) (ha:∀ p, ‖a p‖≤1) (hb:∀ w, ‖b w‖≤1) :
    ‖∑ w∈ball W, b w*∑ p∈s, a p*twisted γ V (p*w)‖ ≤
      20000*K*(K*R)^2/L^2:=by
  have hp1:1≤P:=by nlinarith
  have hL0:0<L:=by linarith
  have hK0:0<K:=by linarith
  have hP0:0<P:=by linarith
  have hW0:0<W:=by linarith
  have hcard:(s.card:ℝ)≤16*(2*P)^2 :=
    (Nat.cast_le.mpr (card_le_card (show s ⊆ ball (2*P) from
      fun p hp => mem_ball.mpr (hs p hp).2))).trans (card_ball (by linarith))
  have h:=bilinear_aux s (ball W) (fun p w => a p*twisted γ V (p*w)) b hb
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine h.trans ?_
  have hbnd:∑ p∈s, ∑ q∈s, corr γ V W p q ≤
      16*(2*P)^2*(64*W^2*K*(100*(4*P)^2/L^4)):=by
    have e:=sum_le_card_nsmul s _ _ (corr_sum hL hK hP hY hy hW he hm hv s hs)
    rw [nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine (mul_le_mul (card_ball hW)
    ((sum_le_sum fun p _ => sum_le_sum fun q _ => corr_bd γ V a ha W p q).trans hbnd)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = 104857600*K*(P*W)^4/L^4:=by ring
    _≤20000^2*K^2*(P*W)^4/L^4:=by
      gcongr
      all_goals nlinarith
    _ = _:=by ring
end
end B3
end
section
namespace B3
open Finset
open scoped Classical
noncomputable section
def good (f:G → ℂ):=f 0 = 0 ∧ (∀ z, ‖f z‖≤1) ∧
      ∀ x y, x≠0 → y≠0 → IsCoprime x y → f (x*y) = f x*f y
def primeSet (s:Finset G):Prop :=
  (∀ p∈s, Prime p) ∧ ∀ p∈s, ∀ q∈s, q ∣ p → q = p
def hits (s:Finset G) (z:G):=s.filter (fun p => p ∣ z)
def rough (s:Finset G) (B:ℝ):=(ball B).filter (fun z => hits s z = ∅)
def co (s:Finset G) (f:G → ℂ) (w:G):=f w/((hits s w).card+1:ℂ)
def share (s:Finset G) (f:G → ℂ) (z:G):=f z/((hits s z).card:ℂ)
def partSum (s:Finset G) (f:G → ℂ) (B:ℝ) (T:G → ℂ) (p:G) :=
  ∑ z∈(ball B).filter (fun z => p ∣ z), share s f z*T z
theorem split_bound (s:Finset G) {f T:G → ℂ} (hf:good f) (ht:∀ z, ‖T z‖≤1) (B:ℝ) :
    ‖∑ z∈ball B, f z*T z‖≤((rough s B).card:ℝ) + ‖∑ p∈s, partSum s f B T p‖:=by
  classical
  have eq:∑ z∈ball B, f z*T z =
      (∑ z∈rough s B, f z*T z) + ∑ p∈s, partSum s f B T p:=by
    unfold partSum rough
    simp_rw [sum_filter]
    rw [sum_comm (s:=s), ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    simp only [← show hits s z = s.filter (fun p => p ∣ z) from rfl]
    by_cases hz:hits s z = ∅
    · simp [hz]
    · have h:(↑(hits s z).card:ℂ)≠0:=by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      rw [ite_eq_right hz,zero_add,share,← mul_assoc,mul_div_cancel₀ _ h]
  rw [eq]
  apply (norm_add_le _ _).trans
  refine add_le_add_left ?_ _
  calc
    _≤∑ _z∈rough s B, (1:ℝ):=by
      apply norm_sum_le_of_le
      intro z _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _)).trans (ht _)
    _ = _:=by simp
theorem co_le (s:Finset G) {f:G → ℂ} (hf:good f) (w:G):‖co s f w‖≤1:=by
  have h:1≤(↑(hits s w).card:ℝ)+1:=by simp
  have e:(↑(hits s w).card:ℂ)+1 = ((↑(hits s w).card+1:ℝ):ℂ):=by push_cast; rfl
  rw [co,norm_div,e,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),one_mul]
  exact (hf.2.1 w).trans h
theorem share_mul {s:Finset G} {f:G → ℂ} (hs:primeSet s) (hf:good f)
    {p:G} (hp:p∈s) {w:G} (hw:¬ p ∣ w) :
    share s f (p*w) = co s f w*f p:=by
  have e:hits s (p*w) = insert p (hits s w):=by
    ext q
    simp only [hits,mem_filter,mem_insert]
    constructor
    · rintro ⟨hq,hd⟩
      rcases (hs.1 q hq).dvd_mul.mp hd with h | h
      · exact Or.inl (hs.2 p hp q hq h)
      · exact Or.inr ⟨hq,h⟩
    · rintro (rfl | ⟨hq,hd⟩)
      · exact ⟨hp,dvd_mul_right _ _⟩
      · exact ⟨hq,dvd_mul_of_dvd_right hd _⟩
  have h:p ∉ hits s w:=fun hh => hw (mem_filter.mp hh).2
  rw [share,e,card_insert_of_notMem h,hf.2.2 p w (hs.1 _ hp).ne_zero
    (fun he => hw (he ▸ dvd_zero _)) ((hs.1 _ hp).coprime_iff_not_dvd.mpr hw),co]
  push_cast
  ring
theorem part_reindex {s:Finset G} {f T:G → ℂ} {B P W:ℝ}
    (ht:∀ z, B<‖g z‖ → T z = 0)
    (he:B = P*W) (hp0:0<P) {p:G} (hp:P≤‖g p‖) :
    partSum s f B T p = ∑ w∈ball W, share s f (p*w)*T (p*w):=by
  have hn:p≠0:=by intro e; simp [e] at hp; linarith
  have hc (w:G) (h:p*w∈ball B):w∈ball W:=by
    rw [mem_ball,map_mul,norm_mul,he] at h
    exact mem_ball.mpr (le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans h) hp0)
  symm
  apply sum_bij_ne_zero (fun w _ _ => p*w)
  · intro w _ h
    exact mem_filter.mpr ⟨mem_ball.mpr (le_of_not_gt fun he =>
      h (by rw [ht _ he, mul_zero])),dvd_mul_right _ _⟩
  · intro w _ _ u _ _ e
    exact mul_left_cancel₀ hn e
  · intro z hz h
    obtain ⟨hz, w,rfl⟩:=mem_filter.mp hz
    exact ⟨w,hc w hz,h,rfl⟩
  · intros; rfl
theorem mult_count {W P:ℝ} (hW:P≤W) (hp0:0<P) {p:G} (hp:P≤‖g p‖) :
    (((ball W).filter (fun w => p ∣ w)).card:ℝ)≤16*(W/P)^2:=by
  apply card_sep _ hW hp0 (fun z hz => mem_ball.mp (mem_filter.mp hz).1)
  intro z hz w hw hne
  obtain ⟨k,hk⟩:=dvd_sub (mem_filter.mp hz).2 (mem_filter.mp hw).2
  have hn:k≠0:=by
    intro he; rw [he,mul_zero] at hk; exact hne (sub_eq_zero.mp hk)
  rw [← map_sub,hk,map_mul,norm_mul]
  exact hp.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_g hn))
theorem part_error {s:Finset G} {f T:G → ℂ} {B P W:ℝ}
    (hs:primeSet s) (hf:good f) (ht:∀ z, ‖T z‖≤1)
    (ht':∀ z, B<‖g z‖ → T z = 0)
    (he:B = P*W) (hp0:0<P) (hW:P≤W) {p:G} (hp:p∈s) (h:P≤‖g p‖) :
    ‖partSum s f B T p - ∑ w∈ball W, co s f w*(f p*T (p*w))‖≤32*(W/P)^2:=by
  rw [part_reindex ht' he hp0 h, ← sum_sub_distrib]
  calc
    _≤∑ w∈ball W, if p ∣ w then (2:ℝ) else 0:=by
      apply norm_sum_le_of_le
      intro w _
      by_cases hwp:p ∣ w
      · rw [ite_eq_left hwp]
        have hc:0<(hits s (p*w)).card :=
          card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,dvd_mul_right _ _⟩⟩
        have hc':1≤((hits s (p*w)).card:ℝ):=by exact_mod_cast hc
        have hh:‖share s f (p*w)‖≤1:=by
          rw [share,norm_div,Complex.norm_natCast,div_le_iff₀ (by linarith),one_mul]
          exact (hf.2.1 _).trans hc'
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        have h1:=(mul_le_of_le_one_left (norm_nonneg (T (p*w))) hh).trans (ht _)
        have h2:=(mul_le_of_le_one_left (norm_nonneg (T (p*w))) (hf.2.1 p)).trans (ht _)
        have h3:=mul_le_mul (co_le s hf w) h2 (by positivity) zero_le_one
        linarith
      · rw [ite_eq_right hwp,share_mul hs hf hp hwp,mul_assoc,sub_self,norm_zero]
    _≤_:=by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      linarith [mult_count hW hp0 h]
end
end B3
namespace B3
open Finset
open scoped Classical
noncomputable section
theorem block_bound {L P K Y R:ℝ} {γ:ℂ} {V:G → ℂ}
    (hL:1≤L) (hK:1≤K) (hP:L^2≤P) (hYR:Y≤R)
    (hy:64*P^2*L^4<Y) (hm:minor L Y γ) (hv:regular R Y K V)
    (s:Finset G) (hs:∀ p∈s, P≤‖g p‖ ∧ ‖g p‖≤2*P)
    {S:Finset G} (hS:primeSet S) (hsub:s ⊆ S) {f:G → ℂ} (hf:good f) :
    ‖∑ p∈s, partSum S f (K*R) (twisted γ V) p‖ ≤
      23000*K*(K*R)^2/L^2:=by
  have hP1:1≤P:=by nlinarith
  have hL0:0<L:=by linarith
  have hp0:0<P:=by linarith
  have hK0:0<K:=by linarith
  have hP2:64*P^2<Y:=lt_of_le_of_lt
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)) hy
  have hY:2*P≤Y:=by nlinarith
  have hy0:0<Y:=by linarith
  have hr0:0<R:=by linarith
  let W:=K*R/P
  have he:K*R = P*W:=(mul_div_cancel₀ _ hp0.ne').symm
  have hw:P≤W:=(le_div_iff₀ hp0).mpr (by nlinarith [le_mul_of_one_le_left hr0.le hK])
  have hW:=hP1.trans hw
  have hW0:=zero_lt_one.trans_le hW
  have hy':4*(4*P*L^4/Y)*(4*P)<1:=by
    field_simp
    linarith
  let T:=twisted γ V
  have ht (z:G):‖T z‖≤1:=by rw [show T = twisted γ V from rfl,twisted,norm_mul,nphase,one_mul]; exact hv.1 _
  have ht' (z:G) (hz:K*R<‖g z‖):T z = 0:=by simp [T,twisted,hv.2.1 _ hz]
  let A (p:G):=partSum S f (K*R) T p
  let B (p:G):=∑ w∈ball W, co S f w*(f p*T (p*w))
  have h1:‖∑ p∈s, B p‖≤20000*K*(K*R)^2/L^2:=by
    unfold B
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact bilinear hL hK hP hY hy' hW he hm hv s hs f _ hf.2.1 (co_le S hf)
  have h2:‖(∑ p∈s, A p) - ∑ p∈s, B p‖≤2048*K*(K*R)^2/L^2:=by
    rw [← sum_sub_distrib]
    have hcard:(s.card:ℝ)≤16*(2*P)^2 :=
      (Nat.cast_le.mpr (card_le_card (show s ⊆ ball (2*P) from
        fun p hp => mem_ball.mpr (hs p hp).2))).trans (card_ball (by linarith))
    calc
      _≤∑ _p∈s, 32*(W/P)^2:=norm_sum_le_of_le s
        (fun p hp => part_error hS hf ht ht' he hp0 hw (hsub hp) (hs _ hp).1)
      _≤16*(2*P)^2*(32*(W/P)^2):=by rw [sum_const,nsmul_eq_mul]; gcongr
      _ = 2048*W^2:=by field_simp; ring
      _≤_:=by
        rw [le_div_iff₀ (by positivity),he]
        have hlp:L^2≤K*P^2:=hP.trans ((show P≤P^2 by nlinarith).trans
          (le_mul_of_one_le_left (sq_nonneg _) hK))
        exact (mul_le_mul_of_nonneg_left hlp (by positivity:0≤2048*W^2)).trans_eq (by ring)
  calc
    _≤_:=(norm_le_norm_sub_add (∑ p∈s, A p) (∑ p∈s, B p)).trans (add_le_add h2 h1)
    _≤_:=by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg L)
      have h:0≤K*(K*R)^2:=by positivity
      linarith
end
end B3
end
section
namespace B3
open Finset
open scoped Classical
noncomputable section
def nband (L:ℝ):=⌊L^(0.99:ℝ)⌋₊
def width (L:ℝ) (n:ℕ):=L^2*2^n
theorem sum_blocks {L K Y R:ℝ} {γ:ℂ} {V:G → ℂ}
    (hL:1≤L) (hK:1≤K) (hYR:Y≤R) (hm:minor L Y γ) (hv:regular R Y K V)
    {S:Finset G} (hS:primeSet S) {f:G → ℂ} (hf:good f)
    (n:ℕ) (hy:64*(width L n)^2*L^4<Y)
    (s:Finset G) (hsub:s ⊆ S) (hs:∀ p∈s, L^2≤‖g p‖ ∧ ‖g p‖<width L n) :
    ‖∑ p∈s, partSum S f (K*R) (twisted γ V) p‖ ≤
      n*(23000*K*(K*R)^2/L^2):=by
  induction n generalizing s with
  | zero =>
    have h:s = ∅:=eq_empty_of_forall_notMem fun p hp => by
      have e:=hs p hp
      simp [width] at e
      exact e.2.not_ge e.1
    simp [h]
  | succ n ih =>
    have hp:L^2≤width L n:=le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by norm_num))
    have e:width L (n+1) = 2*width L n:=by unfold width; rw [pow_succ]; ring
    have he:64*(width L n)^2*L^4<Y:=by
      apply lt_of_le_of_lt _ hy
      have h0:=(sq_nonneg L).trans hp
      have hl:width L n≤width L (n+1):=by rw [e]; linarith
      gcongr
    let a:=s.filter (fun p => ‖g p‖<width L n)
    let b:=s.filter (fun p => ¬ ‖g p‖<width L n)
    have ha:=ih he a ((filter_subset _ _).trans hsub)
      (fun p h => ⟨(hs _ (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
    have hb (p:G) (h:p∈b):width L n≤‖g p‖ ∧ ‖g p‖≤2*width L n:=by
      rw [← e]
      exact ⟨le_of_not_gt (mem_filter.mp h).2, (hs _ (mem_filter.mp h).1).2.le⟩
    have h:=block_bound hL hK hp hYR he hm hv b hb hS ((filter_subset _ _).trans hsub) hf
    rw [← sum_filter_add_sum_filter_not s (fun p => ‖g p‖<width L n), Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ha h)
theorem size_ok {L H:ℝ} (hL:Real.exp 100000≤L)
    (hh:Real.exp (L^(0.995:ℝ))≤H) :
    64*(width L (nband L))^2*L^4<Real.sqrt H:=by
  have h0:0<L:=(Real.exp_pos _).trans_le hL
  have h1:1≤L:=(Real.one_le_exp_iff.mpr (by norm_num:(0:ℝ)≤100000)).trans hL
  have hlg:=Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at hlg
  have ha:500≤L^(0.005:ℝ):=by
    rw [Real.rpow_def_of_pos h0]
    linarith [Real.add_one_le_exp (Real.log L*0.005)]
  have hb:1≤L^(0.99:ℝ):=Real.one_le_rpow h1 (by norm_num)
  have hc:=mul_le_mul_of_nonneg_left ha (show 0≤L^(0.99:ℝ) by positivity)
  rw [← Real.rpow_add h0,show (0.99:ℝ)+0.005 = 0.995 by norm_num] at hc
  have hd:=Real.log_le_rpow_div h0.le (by norm_num:(0:ℝ)<0.99)
  have he:=Real.log_le_self (by norm_num:(0:ℝ)≤64)
  have hn:(nband L:ℝ)*Real.log 2≤L^(0.99:ℝ) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])).trans
      (Nat.floor_le (by positivity))
  apply Real.lt_sqrt_of_sq_lt
  refine lt_of_lt_of_le ?_ hh
  unfold width
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_pow]
  push_cast
  rw [le_div_iff₀ (by norm_num:(0:ℝ)<0.99)] at hd
  linarith
theorem finite_bound {X L H K:ℝ} {γ:ℂ} {V:G → ℂ}
    (hL:Real.exp 100000≤L) (hK:1≤K) (hh:Real.exp (L^(0.995:ℝ))≤H)
    (hx:H≤X) (hm:minor L (Real.sqrt H) γ)
    (hv:regular (Real.sqrt X) (Real.sqrt H) K V)
    {S:Finset G} (hS:primeSet S) {f:G → ℂ} (hf:good f)
    (hs:∀ p∈S, L^2≤‖g p‖ ∧ ‖g p‖<width L (nband L)) :
    ‖∑ z∈ball (K*Real.sqrt X), f z*phase (γ*g z).re*V z‖ ≤
    ((rough S (K*Real.sqrt X)).card:ℝ) + 23000*K^3*X/L:=by
  have h0:0<L:=(Real.exp_pos _).trans_le hL
  have h1:1≤L:=(Real.one_le_exp_iff.mpr (by norm_num:(0:ℝ)≤100000)).trans hL
  have hn:(nband L:ℝ)≤L:=(Nat.floor_le (by positivity:0≤L^(0.99:ℝ))).trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num:(0.99:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have ht (z:G):‖twisted γ V z‖≤1:=by
    rw [twisted,norm_mul,nphase,one_mul]; exact hv.1 _
  have h:=sum_blocks h1 hK (Real.sqrt_le_sqrt hx) hm hv hS hf (nband L) (size_ok hL hh)
    S (by rfl) hs
  simp_rw [mul_assoc (f _) (phase _) (V _)]
  refine (split_bound S hf ht _).trans (add_le_add le_rfl (h.trans ?_))
  have hk0:0<K:=by linarith
  have hX:0<X:=((Real.exp_pos _).trans_le hh).trans_le hx
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hX.le]
  field_simp
end
end B3
end
def B3.Sieve:Prop :=
  ∀ K:ℝ, 1≤K → ∃ C L₀:ℝ, 0<C ∧ ∀ X L:ℝ,
  3≤X → L₀≤L → L≤Real.log X^(1/100000:ℝ) →
  ∃ S:Finset B3.G, B3.primeSet S ∧
    (∀ p∈S, L^2≤‖B3.g p‖ ∧ ‖B3.g p‖<B3.width L (B3.nband L)) ∧
    ((B3.rough S (K*Real.sqrt X)).card:ℝ)≤C*X*L^(-0.99:ℝ)*Real.log L
end
section
namespace B2
noncomputable section
open scoped Classical
private abbrev ι : GaussianInt →+* ℂ := GaussianInt.toComplex
def wave (γ z:ℂ):ℂ :=
  Complex.exp (2*Real.pi*Complex.I*(γ*z).re)
lemma wave_norm (γ z:ℂ):‖wave γ z‖ = 1:=by
  simp [wave, Complex.norm_exp]
lemma wave_add (γ β z:ℂ):wave (γ + β) z = wave γ z*wave β z:=by
  simp only [wave, add_mul, Complex.add_re, Complex.ofReal_add, mul_add, Complex.exp_add]
lemma wave_sub (γ z w:ℂ):wave γ (z - w)*wave γ w = wave γ z:=by
  simp only [wave, mul_sub, Complex.sub_re, Complex.ofReal_sub, ← Complex.exp_add]
  ring_nf
lemma wave_lip (γ z w:ℂ) :
    ‖wave γ z - wave γ w‖≤2*Real.pi*‖γ‖*‖z-w‖:=by
  have h:wave γ z - wave γ w = (wave γ (z - w) - 1)*wave γ w:=by
    rw [sub_mul, wave_sub, one_mul]
  rw [h, norm_mul, wave_norm, mul_one]
  let x:ℝ:=2*Real.pi*(γ*(z-w)).re
  have hx:wave γ (z-w) = Complex.exp (Complex.I*(x:ℂ)):=by
    unfold wave x
    push_cast
    congr 1
    ring
  rw [hx]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  unfold x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0<2*Real.pi by positivity),
    mul_assoc (2*Real.pi)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_mul _ _).le) (by positivity)
def Test (B K R:ℝ) (V:ℂ → ℂ):Prop :=
  (∀ z, ‖V z‖≤1) ∧ (∀ z, B*R<‖z‖ → V z = 0) ∧
  (∀ z w, ‖V z - V w‖≤K*‖z - w‖)
lemma absorb {B K R L Y:ℝ} {V:ℂ → ℂ} {β:ℂ}
    (h:Test B (K/Y) R V) (hk:0<K) (hy:0<Y)
    (hl:1≤L) (hβ:‖β‖≤L^4/Y) :
    Test B ((K + 2*Real.pi)*L^4/Y) R (fun z => wave β z*V z):=by
  refine ⟨fun z => ?_, fun z hz => ?_, fun z w => ?_⟩
  · rw [norm_mul, wave_norm, one_mul]
    exact h.1 z
  · simp only [h.2.1 z hz, mul_zero]
  · rw [show wave β z*V z - wave β w*V w =
        wave β z*(V z - V w) + (wave β z - wave β w)*V w by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, wave_norm, one_mul, norm_mul]
    calc
      _≤K/Y*‖z-w‖ + 2*Real.pi*‖β‖*‖z-w‖*1 := add_le_add (h.2.2 z w) (mul_le_mul (wave_lip β z w) (h.1 w) (norm_nonneg _) (by positivity))
      _≤K*L^4/Y*‖z-w‖ + 2*Real.pi*(L^4/Y)*‖z-w‖*1:=by
        have h4:1≤L^4:=one_le_pow₀ hl
        have hK:K≤K*L^4:=le_mul_of_one_le_right hk.le h4
        gcongr
      _ = _:=by ring
def Wsum (f:GaussianInt → ℂ) (γ:ℂ) (V:ℂ → ℂ):ℂ :=
  ∑' z:GaussianInt, f z*wave γ (ι z)*V (ι z)
lemma Wsum_shift (f:GaussianInt → ℂ) (γ δ:ℂ) (V:ℂ → ℂ) :
    Wsum f γ V = Wsum f δ (fun z => wave (γ - δ) z*V z):=by
  apply tsum_congr
  intro z
  have hh:wave δ (ι z)*wave (γ - δ) (ι z) = wave γ (ι z):=by
    rw [← wave_add, add_sub_cancel]
  rw [← hh]
  ring
end
end B2
namespace B2
noncomputable section
open scoped Classical

def N (z:GaussianInt):ℝ:=Zsqrtd.norm z
def Mult (f:GaussianInt → ℂ):Prop:=f 0 = 0 ∧ (∀ z, ‖f z‖≤1) ∧
  ∀ x y, x≠0 → y≠0 → IsCoprime x y → f (x*y) = f x*f y
def UnitsOK (f:GaussianInt → ℂ) (j:ℕ):Prop :=
  (f = 0 ∧ j = 0) ∨ (j<4 ∧ ∀ u, IsUnit u → f u = ι u^j)
def twistLoss (X:ℝ) (f:GaussianInt → ℂ) (j:ℕ)
    (χ:GaussianInt → ℂ) (m:ℤ) (t:ℝ):ℝ :=
  (∑' z:GaussianInt, if Prime z ∧ N z≤X then
       (1-(f z*star (χ z)*Complex.exp (-Complex.I*(((j:ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4
def twists (q:GaussianInt) (M:ℝ) (χ:GaussianInt → ℂ) (m:ℤ) (t:ℝ):Prop :=
  (|m|:ℝ)≤M ∧ |t|≤M ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a*χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u*ι u^m = 1)
def D (X Q M:ℝ) (f:GaussianInt → ℂ) (j:ℕ):ℝ :=
  sInf {s:ℝ | ∃ (q:GaussianInt) (χ:GaussianInt → ℂ) (m:ℤ) (t:ℝ),
      1≤N q ∧ N q≤Q ∧ (|m|:ℝ)≤M ∧ |t|≤M ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a*χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u*ι u^m = 1) ∧
      s = twistLoss X f j χ m t}
def TestAt (X L M:ℝ) (f:GaussianInt → ℂ) (j:ℕ) (q:GaussianInt):Prop :=
  ∀ χ m t, twists q M χ m t → 40*Real.log L≤twistLoss X f j χ m t
lemma test_of_dist {X L Q M:ℝ} {f:GaussianInt → ℂ} {j:ℕ} {q:GaussianInt}
    (hL:1<L) (hd:40*Real.log L≤D X Q M f j)
    (hq:1≤N q) (hq':N q≤Q):TestAt X L M f j q:=by
  intro χ m t hh
  obtain ⟨hm,ht,hp,hχ,hz,hu⟩:=hh
  refine hd.trans (csInf_le ?_ ⟨q, χ, m, t, hq, hq', hm, ht, hp, hχ, hz, hu, rfl⟩)
  by_contra hn
  unfold D at hd
  rw [Real.sInf_of_not_bddBelow hn] at hd
  exact (not_lt.mpr hd) (mul_pos (by norm_num) (Real.log_pos hL))
def bandwidth (X L H:ℝ):ℝ :=
  2*L^30*Real.sqrt X/Real.sqrt H+10*Real.log X
def Scales (X L H:ℝ):Prop :=
  3≤X ∧ L≤Real.log X^(1/100000:ℝ) ∧
    Real.exp (L^(0.995:ℝ))≤H ∧ H≤X
def Away (L Y:ℝ) (γ:ℂ):Prop :=
  ∀ a q:GaussianInt, 1≤N q → N q≤L^4 → L^4/Y<‖γ - ι a/ι q‖
def RationalBound:Prop :=
  ∀ B K:ℝ, 1≤B → 0<K → ∃ C L₀:ℝ, 0<C ∧ 2≤L₀ ∧
    ∀ (X L H:ℝ) (f:GaussianInt → ℂ) (j:ℕ) (a q:GaussianInt) (V:ℂ → ℂ),
    Scales X L H → Mult f → UnitsOK f j → L₀≤L →
    1≤N q → N q≤L^4 → TestAt X L (bandwidth X L H) f j q →
    Test B (K*L^4/Real.sqrt H) (Real.sqrt X) V →
    ‖Wsum f (ι a/ι q) V‖≤Real.pi*X*C*L^(-0.91:ℝ)
def AwayBound:Prop :=
  ∀ B K:ℝ, 1≤B → 0<K → ∃ C L₀:ℝ, 0<C ∧ 2≤L₀ ∧
    ∀ (X L H:ℝ) (f:GaussianInt → ℂ) (γ:ℂ) (V:ℂ → ℂ),
    Scales X L H → Mult f → L₀≤L → Away L (Real.sqrt H) γ →
    Test B (K/Real.sqrt H) (Real.sqrt X) V →
    ‖Wsum f γ V‖≤Real.pi*X*C*L^(-0.91:ℝ)
lemma choose_arc {L Y:ℝ} (γ:ℂ) (hL:1≤L) (hy:0<Y) :
    Away L Y γ ∨
    ∃ a q:GaussianInt, 1≤N q ∧ N q≤L^4 ∧
      N q≤(if γ = 0 then 1 else L^4) ∧ ‖γ - ι a/ι q‖≤L^4/Y:=by
  have h4:1≤L^4:=one_le_pow₀ hL
  by_cases hγ:γ = 0
  · subst γ
    right
    refine ⟨0, 1, ?_⟩
    simp [N, Zsqrtd.norm_one, h4, div_nonneg (zero_le_one.trans h4) hy.le]
  · by_cases h:Away L Y γ
    · exact .inl h
    unfold Away at h
    push Not at h
    obtain ⟨a,q,hq,hq',ha⟩:=h
    exact .inr ⟨a,q,hq,hq',by simpa [hγ] using hq',ha⟩
end
end B2
end
section
namespace B2S
open GaussianChen Finset
open scoped Classical
theorem disk (T:ℕ) (P:Finset GaussianInt) (z D α:ℝ) (hz:1≤z) (hD:1<D)
    (ha:0≤α) (hp:∀ p∈P, IsPrimaryPrime p ∧ (gnorm p:ℝ)≤z) :
    let A:=∑ p∈P, (1:ℝ)/(gnorm p:ℝ)
    (((gBall T).filter (fun x => ∀ p∈P, ¬ p ∣ x)).card:ℝ) ≤
    Real.pi*T*(Real.exp (-A) + ((z^2/D)^α)*Real.exp (z^α*A)) +
      1000*D*(Real.sqrt T + 1):=by
  let L:=sortPrimaryPrimes P
  let ω (d:GaussianInt):=(1:ℝ)/gnorm d
  let X:=Real.pi*T
  let I:=gBall T
  let r (d:GaussianInt):=((I.filter (fun x => d ∣ x)).card:ℝ) - X*ω d
  have hL:∀ p∈L, IsPrimaryPrime p:=fun p h => (hp p ((sortPrimaryPrimes_mem P).mp h)).1
  have ht (p) (h:p∈P):1≤(gnorm p:ℝ):=by
    exact_mod_cast (gnorm_pos_iff p).mpr (hp p h).1.2.ne_zero
  have hω (p) (h:p∈P):ω p≤1:=by
    have ht':=ht p h
    exact (div_le_iff₀ (by linarith:(0:ℝ)<gnorm p)).mpr (by simpa using ht')
  have hd:∀ p∈L, p ∉ gPrimeFactors 1:=fun _ _ => by simp [gPrimeFactors_one]
  have hn:=sortPrimaryPrimes_nodup P
  have hmul (d p) (_:IsPrimary d) (_:IsPrimaryPrime p) (_:p ∉ gPrimeFactors d) :
      ω (primary (d*p)) = ω d*ω p:=by
    simp [ω, gnorm_primary, gnorm_mul, mul_comm]
  have hs:=(sieveUpperLower_sift_bounds I (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
    id D 1 isPrimary_one L hL hn hd).1
  have he:(fun d => ∑ x∈I.filter (fun x => d ∣ id x), (1:ℝ)) = fun d => X*ω d + r d:=by
    ext d; simp [r]
  rw [he, (sieveUpperLower_linear X ω r D 1 L).1,
    (sieveUpperLower_eq_mul_G ω hmul D 1 isPrimary_one L hL hn hd).1,
    show ω 1 = 1 by simp [ω,gnorm_one], one_mul] at hs
  simp only [one_dvd, true_and, id_eq, L, sortPrimaryPrimes_mem, sum_const, nsmul_eq_mul, mul_one] at hs
  apply hs.trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [X]; positivity)) ?_
  · have hr:=(sieveAPlus_AMinus_rankin ω z α hz ha L
      (fun p _ => by unfold ω; positivity)
      (fun p h => hω p ((sortPrimaryPrimes_mem P).mp h))
      (fun p h => ⟨(gnorm_pos_iff p).mpr (hL p h).2.ne_zero,
        (hp p ((sortPrimaryPrimes_mem P).mp h)).2⟩) D (by linarith)).1
    unfold sieveAPlus at hr
    rw [show L = sortPrimaryPrimes P from rfl, sieveV_sortPrimaryPrimes,
      ((sortPrimaryPrimes_perm P).map _).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe,
      Finset.coe_toList] at hr
    apply (sub_le_iff_le_add'.mp hr).trans
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun p h => sub_nonneg.mpr (hω p h)) fun p _ => ?_
      simpa only [neg_add_eq_sub, ω] using Real.add_one_le_exp (-ω p)
    · change (∏ p∈P, (1 + ω p*(gnorm p:ℝ)^α))≤_
      rw [mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun p _ => by unfold ω; positivity) fun p h => ?_
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [add_comm, mul_comm (z^α)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hp p h).2 ha) (by unfold ω; positivity)) _
  · have hr:=(abs_sieveUpperLower_le r D hD 1 isPrimary_one L hL hn hd).1
    rw [gnorm_one, Nat.cast_one, one_mul] at hr
    have hds:(subProds 1 L).filter (fun d => (gnorm d:ℝ)<D) ⊆ gPrimaryBall ⌊D⌋₊:=by
      intro d hd'
      obtain ⟨hm, he'⟩:=mem_filter.mp hd'
      exact mem_gPrimaryBall.mpr ⟨(mem_subProds_iff 1 isPrimary_one L hL d hm).1, Nat.le_floor he'.le⟩
    refine (le_abs_self _).trans (hr.trans ((sum_le_sum_of_subset_of_nonneg hds
      (fun _ _ _ => abs_nonneg _)).trans ?_))
    have hb (d) (h:d∈gPrimaryBall ⌊D⌋₊):|r d|≤50*(Real.sqrt T + 1):=by
      have h0:=isPrimary_ne_zero (mem_gPrimaryBall.mp h).1
      have h1:(1:ℝ)≤gnorm d:=by exact_mod_cast (gnorm_pos_iff d).mpr h0
      have hm:=congruence_disk_card T h0 0
      simp only [sub_zero] at hm
      dsimp [r,I,X,ω]
      rw [← mul_div_assoc, mul_one]
      exact hm.trans (by linarith [Real.sqrt_nonneg (T:ℝ), Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg T) h1)])
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc:=card_gPrimaryBall_le_twenty (Nat.floor_pos.mpr hD.le)
    calc
      _≤20*D*(50*(Real.sqrt T + 1)):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hc.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
      _ = _:=by ring
end B2S
end
section
namespace B2S
open GaussianChen Finset Real
open scoped Classical
lemma level {X L:ℝ} (hx:3≤X) (hl:100≤L)
    (h:L≤log X^(1/100000:ℝ)):exp (L^3)*L≤√X:=by
  have hx0:0<X:=by linarith
  have hl0:0<L:=by linarith
  have ht:=Real.rpow_le_rpow hl0.le h (show (0:ℝ)≤100000 by norm_num)
  rw [← Real.rpow_mul (Real.log_nonneg (by linarith:1≤X)),
      show (1:ℝ)/100000*100000 = 1 by norm_num, Real.rpow_one] at ht
  have hl4:L^4≤log X:=by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith:1≤L) (by norm_num)).trans ht
  apply Real.le_sqrt_of_sq_le
  rw [← Real.log_le_log_iff (by positivity) hx0, log_pow, log_mul (by positivity) hl0.ne',
    log_exp, Nat.cast_ofNat]
  have h2:L≤L^3:=le_self_pow₀ (by linarith) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 3), Real.log_le_self hl0.le]
lemma rankin {L z A:ℝ} (hl:100≤L) (hz:1≤z) (hZ:log z≤L)
    (hA:A≤L + 1) :
    (z^2/exp (L^3))^(1/L)*exp (z^(1/L)*A)≤1/L:=by
  have hl0:0<L:=by linarith
  have hz0:0<z:=by linarith
  have ht:z^(1/L)≤3:=by
    rw [Real.rpow_def_of_pos hz0, ← mul_div_assoc, mul_one]
    exact (exp_le_exp.mpr ((div_le_one hl0).mpr hZ)).trans (by linarith [Real.exp_one_lt_d9])
  have he:z^(1/L)*A≤3*(L+1) :=
    mul_le_mul_of_nonneg_left hA (by positivity:0≤z^(1/L)) |>.trans
      (mul_le_mul_of_nonneg_right ht (by linarith))
  rw [Real.rpow_def_of_pos (by positivity:0<z^2/exp (L^3)), ← exp_add,
    log_div (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
  refine (exp_le_exp.mpr (show _≤-L from ?_)).trans ?_
  · rw [← mul_div_assoc, mul_one, ← le_sub_iff_add_le, div_le_iff₀ hl0]
    have hi:100*L≤L^2:=by nlinarith
    linarith [mul_le_mul_of_nonneg_right he hl0.le, mul_le_mul_of_nonneg_right hi hl0.le]
  · rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) hl0).mpr (by linarith [Real.add_one_le_exp L])
lemma density {L w z A:ℝ} (hl:100≤L) (hz:1≤z)
    (hw:1≤log w) (hwz:log w≤log z) (hZ:log z≤L)
    (hA:|A - log (log z/log w)|≤1) :
    exp (-A) + (z^2/exp (L^3))^(1/L)*exp (z^(1/L)*A)≤4*(log w/log z):=by
  have h1:0<log w:=by linarith
  have h2:0<log z:=by linarith
  have h3:=div_pos h2 h1
  have hx:=abs_le.mp hA
  have ha:A≤L+1:=by linarith [log_le_self h3.le, div_le_self h2.le hw]
  have hb:exp (-A)≤3*(log w/log z):=by
    refine (exp_le_exp.mpr (show -A≤1 + -log (log z/log w) by linarith)).trans ?_
    rw [exp_add, exp_neg, exp_log h3, inv_div]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  have hc:1/L≤log w/log z:=by gcongr
  linarith [rankin hl hz hZ ha]
lemma sift {X L K:ℝ} (hx:3≤X) (hl:100≤L) (h:L≤log X^(1/100000:ℝ))
    (hk:1≤K) {w z:ℕ} (hw:1≤log w) (hz:1≤(z:ℝ))
    (hwz:log w≤log z) (hZ:log z≤L)
    (hA:|(∑ p∈gPrimeAnnulus w z, (1:ℝ)/gnorm p) - log (log z/log w)|≤1) :
    ((B3.rough (gPrimeAnnulus w z) (K*√X)).card:ℝ) ≤
      (4*Real.pi*K^2 + 1000*(K+1))*X*(log w/log z):=by
  have hL:0<L:=by linarith
  have hK:0<K:=by linarith
  have hX:0<X:=by linarith
  let T:=⌊(K*√X)^2⌋₊
  have ht:(T:ℝ)≤(K*√X)^2:=Nat.floor_le (by positivity)
  have h1:0<log (z:ℝ):=by linarith
  have h2:0<log (w:ℝ):=by linarith
  have hp (p) (hp:p∈gPrimeAnnulus w z):IsPrimaryPrime p ∧ (gnorm p:ℝ)≤z:=by
    have hs:=mem_gPrimaryPrimes.mp (mem_filter.mp hp).1
    exact ⟨hs.1, by exact_mod_cast (hs.2.trans (Nat.sub_le _ _))⟩
  have hsub:B3.rough (gPrimeAnnulus w z) (K*√X) ⊆
      (gBall T).filter (fun x => ∀ p∈gPrimeAnnulus w z, ¬ p ∣ x):=by
    intro x hx'
    obtain ⟨ha,hb⟩:=mem_filter.mp hx'
    refine mem_filter.mpr ⟨mem_gBall.mpr (Nat.le_floor ?_), fun p hpi hpx => ?_⟩
    · rw [← Int.cast_natCast, gnorm_coe_int, B3.normG]
      exact pow_le_pow_left₀ (norm_nonneg _) (B3.mem_ball.mp ha) _
    · have hmem:p∈B3.hits (gPrimeAnnulus w z) x:=mem_filter.mpr ⟨hpi,hpx⟩
      simp [hb] at hmem
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  refine (disk T _ z (exp (L^3)) (1/L) hz (one_lt_exp_iff.mpr (by positivity))
    (by positivity) hp).trans ?_
  have hmain:=density hl hz hw hwz hZ hA
  have hR:√(T:ℝ) + 1≤(K+1)*√X:=by
    have hb:=sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity)] at hb
    linarith [Real.one_le_sqrt (x:=X) |>.mpr (by linarith)]
  have hd:exp (L^3)≤√X*(log w/log z):=by
    have he:1/L≤log w/log z:=by gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sqrt_nonneg X))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hL]
    exact level hx hl h
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left ht Real.pi_pos.le) hmain (by positivity)
        (by positivity)).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hX.le]
    ring
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num:(0:ℝ)≤1000)) hR
        (by positivity) (by positivity)).trans_eq ?_
    rw [show 1000*(√X*(log w/log z))*((K+1)*√X) =
      1000*(K+1)*(√X)^2*(log w/log z) by ring, Real.sq_sqrt hX.le]
end B2S
end
section
namespace B2S
open GaussianChen Finset Real B3
open scoped Classical
noncomputable def cost (K:ℝ):=4*Real.pi*K^2 + 1000*(K+1)
lemma cost_pos {K:ℝ} (hk:1≤K):0<cost K:=by
  have:0<K:=by linarith
  unfold cost
  positivity
theorem annuli:∃ M:ℝ, 100000≤M ∧ ∀ {X L K:ℝ}, 3≤X → 100≤L →
    L≤log X^(1/100000:ℝ) → 1≤K → ∀ {w z:ℕ}, 2≤w → M≤log w →
    log w≤log z → log z≤L →
    ((rough (gPrimeAnnulus w z) (K*√X)).card:ℝ)≤cost K*X*(log w/log z):=by
  obtain ⟨C,_,hm⟩:=gMertens_sum_inv_error
  refine ⟨max 100000 C,le_max_left _ _,?_⟩
  intro X L K hx hl h hk w z hw hw' hwz hz
  have hw1:1≤log w:=by linarith [(le_max_left _ _).trans hw']
  have hw0:(0:ℝ)<w:=by exact_mod_cast (by omega:0<w)
  have hz0:(0:ℝ)<z:=by
    by_contra! hn
    have he:(z:ℝ) = 0:=le_antisymm hn (by positivity)
    rw [he,log_zero] at hwz
    linarith
  have hle:w≤z:=Nat.cast_le.mp ((Real.log_le_log_iff hw0 hz0).mp hwz)
  exact sift hx hl h hk hw1 (by exact_mod_cast (by omega:1≤z)) hwz hz
    ((hm w z hw hle).trans ((div_le_one (by linarith:0<log w)).mpr ((le_max_right _ _).trans hw')))
lemma norm_g (p:G):(gnorm p:ℝ) = ‖g p‖^2:=by
  rw [← Int.cast_natCast,gnorm_coe_int,normG]
lemma window {L:ℝ} (hl:100000≤log L) (h0:0<L) :
    let w:=⌈L^4⌉₊
    let z:=2^nband L
    2≤w ∧ log L≤log w ∧ log w≤5*log L ∧
      log w≤log (z:ℕ) ∧ L^(0.99:ℝ)/4≤log z ∧ log z≤L:=by
  have hL:100000≤L:=hl.trans (Real.log_le_self h0.le)
  have h1:1≤L:=by linarith
  have h4:L≤L^4:=le_self_pow₀ h1 (by norm_num)
  have hw:=Nat.le_ceil (L^4)
  have hw':=Nat.ceil_lt_add_one (by positivity:0≤L^4)
  have hu:(⌈L^4⌉₊:ℝ)≤L^5:=by
    rw [pow_succ L 4]
    nlinarith [show 2*L^4≤L^4*L from by nlinarith]
  have hv:=log_le_log (h0.trans_le (h4.trans hw)) hu
  rw [log_pow, Nat.cast_ofNat] at hv
  have he:20*log L≤L^(0.99:ℝ):=by
    have hh:50≤L^(0.5:ℝ):=by
      rw [rpow_def_of_pos h0]; linarith [Real.add_one_le_exp (log L*0.5)]
    have hj:=Real.log_le_rpow_div h0.le (by norm_num:(0:ℝ)<0.49)
    rw [le_div_iff₀ (by norm_num:(0:ℝ)<0.49)] at hj
    have hi:=mul_le_mul_of_nonneg_left hh (show 0≤L^(0.49:ℝ) by positivity)
    rw [← Real.rpow_add h0,show (0.49:ℝ)+0.5 = 0.99 by norm_num] at hi
    linarith
  have hf:L^(0.99:ℝ)<(nband L:ℝ) + 1:=Nat.lt_floor_add_one _
  have hf':(nband L:ℝ)≤L^(0.99:ℝ):=Nat.floor_le (by positivity)
  have hz:log ((↑((2:ℕ)^nband L)):ℝ) = (nband L:ℝ)*log 2:=by
    push_cast
    rw [log_pow]
  have hb:L^(0.99:ℝ)/4≤(nband L:ℝ)*log 2:=by
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (nband L))]
  have hc:(nband L:ℝ)*log 2≤L :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])).trans
      (hf'.trans ((Real.rpow_le_rpow_of_exponent_le h1
        (by norm_num:(0.99:ℝ)≤1)).trans_eq (Real.rpow_one _)))
  dsimp only
  rw [hz]
  refine ⟨?_, log_le_log h0 (h4.trans hw), hv, by linarith, hb, hc⟩
  exact_mod_cast (show (2:ℝ)≤(⌈L^4⌉₊:ℝ) by linarith)
theorem sieve:B3.Sieve:=by
  intro K hk
  obtain ⟨M,hM,ha⟩:=annuli
  have hC:=cost_pos hk
  refine ⟨cost K*20, exp M, by positivity, ?_⟩
  intro X L hx hl hl'
  have h0:=(Real.exp_pos _).trans_le hl
  have hg:=Real.log_le_log (exp_pos _) hl
  rw [Real.log_exp] at hg
  have hL:100≤L:=by linarith [log_le_self h0.le]
  let w:=⌈L^4⌉₊
  let z:=(2:ℕ)^nband L
  obtain ⟨hw,hw1,hw2,hwz,hz,hz'⟩:=window (hM.trans hg) h0
  have hh (p) (hp:p∈gPrimeAnnulus w z) :
      IsPrimaryPrime p ∧ w≤gnorm p ∧ gnorm p<z:=by
    obtain ⟨hp',hlow⟩:=mem_filter.mp hp
    obtain ⟨hpr,hup⟩:=mem_gPrimaryPrimes.mp hp'
    have:0<z:=by dsimp [z]; positivity
    exact ⟨hpr,hlow,by omega⟩
  refine ⟨gPrimeAnnulus w z,
    ⟨fun p h => (hh p h).1.2, fun p h q hq hd => by
      by_contra hn
      exact primaryPrime_not_dvd_of_ne (hh q hq).1 (hh p h).1 hn hd⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨_,hlo,hup⟩:=hh p hp
    have hb:L^4≤‖g p‖^2:=(Nat.le_ceil _).trans
      ((Nat.cast_le.mpr hlo).trans_eq (norm_g _))
    have hc:‖g p‖^2<(z:ℝ):=(norm_g p).symm.trans_lt (Nat.cast_lt.mpr hup)
    have hz1:(1:ℝ)≤z:=by exact_mod_cast (show 0<z by dsimp [z]; positivity)
    have hz2:(z:ℝ)≤width L (nband L):=by
      dsimp [width,z]; push_cast
      exact le_mul_of_one_le_left (by positivity) (by nlinarith)
    constructor
    · nlinarith [norm_nonneg (g p)]
    · nlinarith
  · have hx0:0<X:=by linarith
    apply (ha hx hL hl' hk hw (hg.trans hw1) hwz hz').trans
    have hz0:0<L^(0.99:ℝ)/4:=by positivity
    have hw0:0≤log (w:ℝ):=by linarith
    have hr:log w/log z≤5*log L/(L^(0.99:ℝ)/4):=by gcongr; linarith
    refine (mul_le_mul_of_nonneg_left hr (by positivity:0≤cost K*X)).trans_eq ?_
    rw [show (-0.99:ℝ) = -(0.99:ℝ) by norm_num,Real.rpow_neg h0.le]
    ring
end B2S
namespace B2
open B3 Real
lemma sum_ball {f:G → ℂ} {γ:ℂ} {V:ℂ → ℂ} {K B R W:ℝ}
    (h:Test B W R V) (hk:B≤K) (hr:0≤R) :
    Wsum f γ V = ∑ z∈B3.ball (K*R), f z*phase (γ*g z).re*V (g z):=by
  unfold Wsum
  apply tsum_eq_sum
  intro x hx
  have h':=lt_of_not_ge (mt B3.mem_ball.mpr hx)
  rw [h.2.1 _ ((mul_le_mul_of_nonneg_right hk hr).trans_lt h'), mul_zero]
theorem away:AwayBound:=by
  intro B K hB hK
  let T:=B + K
  have hT:1≤T:=by dsimp [T]; linarith
  have hT':0<T:=by linarith
  obtain ⟨C,M,hC,hm⟩:=B2S.sieve T hT
  refine ⟨(13*C + 23000*T^3)/Real.pi, max M (exp 100000), by positivity,
    le_max_of_le_right (by linarith [Real.add_one_le_exp 100000]), ?_⟩
  intro X L H f γ V hsc hf hL ha hv
  obtain ⟨hx,hl,hh,hX⟩:=hsc
  obtain ⟨hmL,he⟩:=max_le_iff.mp hL
  obtain ⟨S,hS,hp,hr⟩:=hm X L hx hmL hl
  have hx0:0<X:=by linarith
  have h0:=(Real.exp_pos _).trans_le he
  have h1:1≤L:=by linarith [Real.add_one_le_exp 100000]
  have hH:=(Real.exp_pos _).trans_le hh
  have hY:=Real.sqrt_pos.mpr hH
  have hBT:B≤T:=by dsimp [T]; linarith
  have hkt:K≤T:=by dsimp [T]; linarith
  have hV:regular (√X) (√H) T (fun z => V (g z)):=by
    refine ⟨fun z => hv.1 _, fun z hz => hv.2.1 _ ((mul_le_mul_of_nonneg_right hBT
      (sqrt_nonneg X)).trans_lt hz), ?_⟩
    intro z h _
    apply (hv.2.2 _ _).trans
    rw [map_add, add_sub_cancel_left, div_mul_eq_mul_div, ← mul_div_assoc]
    gcongr
  rw [sum_ball hv hBT (sqrt_nonneg X)]
  apply (finite_bound he hT hh hX ha hV hS hf hp).trans
  have hd:L⁻¹≤L^(-0.91:ℝ):=by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num:(-1:ℝ)≤-0.91)
  have hb:L^(-0.99:ℝ)*log L≤13*L^(-0.91:ℝ):=by
    have hlg:=Real.log_le_rpow_div h0.le (by norm_num:(0:ℝ)<0.08)
    rw [le_div_iff₀ (by norm_num:(0:ℝ)<0.08)] at hlg
    have hlg':log L≤13*L^(0.08:ℝ):=by linarith [log_nonneg h1]
    apply (mul_le_mul_of_nonneg_left hlg' (by positivity:0≤L^(-0.99:ℝ))).trans_eq
    rw [mul_left_comm, ← Real.rpow_add h0, show (-0.99:ℝ)+0.08 = -0.91 by norm_num]
  rw [div_eq_mul_inv (23000*T^3*X)]
  rw [mul_assoc (C*X)] at hr
  refine (add_le_add (hr.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (mul_le_mul_of_nonneg_left hd (by positivity:0≤23000*T^3*X))).trans_eq ?_
  have hpi:=Real.pi_pos
  field_simp
end B2
end
section
namespace B2
open GaussianChen B3 Finset
open scoped Classical
noncomputable section
def parts (q:G) (R:ℝ) :=
  (B3.ball R).filter (fun s => IsPrimary s ∧ ∃ n:ℕ, s ∣ q^n)
lemma factor {z q:G} (hz:z≠0) (hq:q≠0) :
    ∃ s w:G, IsPrimary s ∧ (∃ n:ℕ, s ∣ q^n) ∧ IsCoprime w q ∧ s*w = z:=by
  induction he:gnorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases h:IsCoprime z q
    · exact ⟨1,z,isPrimary_one,⟨0,one_dvd _⟩,h,one_mul _⟩
    have ht:¬Disjoint (gPrimeFactors z) (gPrimeFactors q) :=
      fun e => h ((gCoprime_iff_isCoprime hz hq).mp ⟨hz,hq,e⟩)
    obtain ⟨p,hp,hpq⟩:=not_disjoint_iff.mp ht
    obtain ⟨_,hp',w,rfl⟩:=mem_gPrimeFactors.mp hp
    have hw:=right_ne_zero_of_mul hz
    have hl:gnorm w<n:=by
      rw [← he,gnorm_mul]
      exact lt_mul_of_one_lt_left (gnorm_pos_iff w |>.mpr hw) (gnorm_prime_ge_two hp'.2)
    obtain ⟨s,v,hs,⟨m,hd⟩,hv,rfl⟩:=ih _ hl hw rfl
    have hu:=primaryUnit_isUnit (p*s)
    obtain ⟨u,he'⟩:=hu.exists_right_inv
    refine ⟨primary (p*s),u*v,isPrimary_primary (mul_ne_zero hp'.2.ne_zero (isPrimary_ne_zero hs)),
      ⟨m+1,?_⟩,?_,?_⟩
    · rw [pow_succ']
      exact (primary_associated _).dvd.trans (mul_dvd_mul (mem_gPrimeFactors.mp hpq).2.2 hd)
    · exact IsCoprime.mul_left ⟨primaryUnit (p*s),0, by simpa using he'⟩ hv
    · unfold primary
      rw [show primaryUnit (p*s)*(p*s)*(u*v) = primaryUnit (p*s)*u*(p*(s*v)) by ring,
        he',one_mul]
lemma mass (R:ℝ) {q:G} (hq:q≠0) :
    ∑ s∈parts q R, ‖g s‖⁻¹≤(gnorm q:ℝ)^2:=by
  induction he:gnorm q using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hu:IsUnit q
    · have hs:parts q R ⊆ {1}:=by
        intro s h
        obtain ⟨_,hs,m,hd⟩:=mem_filter.mp h
        rw [mem_singleton, ← primary_eq_self hs, primary_eq_one_iff_isUnit]
        exact isUnit_of_dvd_unit hd (hu.pow m)
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
      simp [← he,gnorm_unit hu,g]
    obtain ⟨p,hp,d,rfl⟩:=exists_prime_and_dvd_of_not_isUnit hq hu
    have hd:=right_ne_zero_of_mul hq
    have hp2:=gnorm_prime_ge_two hp
    have hlt:gnorm d<n:=by
      rw [← he,gnorm_mul]
      exact lt_mul_of_one_lt_left ((gnorm_pos_iff d).mpr hd) hp2
    have hb:4/3≤‖g p‖:=by
      have hh:(2:ℝ)≤gnorm p:=by exact_mod_cast hp2
      rw [B2S.norm_g] at hh
      nlinarith [norm_nonneg (g p)]
    let A:=parts (p*d) R
    let F (s:G):=‖g s‖⁻¹
    have h1:∑ s∈A.filter (fun s => p ∣ s), F s≤3/4*∑ s∈A, F s:=by
      let e (s:G):=primary (s/p)
      have hi (s) (h:s∈A.filter (fun t => p ∣ t)) :
          e s∈A ∧ primary (p*e s) = s ∧ ‖g s‖ = ‖g p‖*‖g (e s)‖:=by
        obtain ⟨ha,hdiv⟩:=mem_filter.mp h
        obtain ⟨hs,hs',k,hk⟩:=mem_filter.mp ha
        have heq:=EuclideanDomain.mul_div_cancel' hp.ne_zero hdiv
        have hdv:=(primary_associated (s/p)).dvd.trans (show s/p ∣ s from ⟨p,by rw [mul_comm,heq]⟩)
        have hn:s/p≠0:=right_ne_zero_of_mul (heq.symm ▸ isPrimary_ne_zero hs':p*(s/p)≠0)
        have hle:‖g (e s)‖≤‖g s‖:=by
          have h:(gnorm (e s):ℝ)≤gnorm s:=Nat.cast_le.mpr (gnorm_le_of_dvd (isPrimary_ne_zero hs') hdv)
          rw [B2S.norm_g,B2S.norm_g] at h
          nlinarith [norm_nonneg (g s)]
        refine ⟨mem_filter.mpr ⟨mem_ball.mpr (hle.trans (mem_ball.mp hs)), isPrimary_primary hn,
          k,hdv.trans hk⟩, by dsimp only [e]; rw [ primary_mul_primary_right,heq,primary_eq_self hs'], ?_⟩
        have ht:‖g (e s)‖ = ‖g (s/p)‖:=by
          have h:=congrArg (fun m:ℕ => (m:ℝ)) (gnorm_primary (s/p))
          change (gnorm (e s):ℝ) = gnorm (s/p) at h
          rw [B2S.norm_g,B2S.norm_g] at h
          nlinarith [norm_nonneg (g (e s)),norm_nonneg (g (s/p))]
        rw [ht,← norm_mul,← map_mul,heq]
      rw [mul_sum]
      refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => by unfold F; positivity)
      · intro s hs t ht h
        rw [← (hi s hs).2.1,h,(hi t ht).2.1]
      · exact image_subset_iff.mpr fun s h => (hi s h).1
      · intro s hs
        unfold F
        rw [(hi s hs).2.2, mul_inv]
        exact mul_le_mul_of_nonneg_right (by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith)
          (by positivity)
    have hsub:A.filter (fun s => ¬ p ∣ s) ⊆ parts d R:=by
      intro s hs
      obtain ⟨ha,hn⟩:=mem_filter.mp hs
      obtain ⟨h,hs',m,hm⟩:=mem_filter.mp ha
      rw [mul_pow] at hm
      exact mem_filter.mpr ⟨h,hs',m,(hp.coprime_iff_not_dvd.mpr hn).symm.pow_right.dvd_of_dvd_mul_left hm⟩
    have h2:=(sum_le_sum_of_subset_of_nonneg hsub (f:=F) (fun _ _ _ => by unfold F; positivity)).trans
      (ih _ hlt hd rfl)
    rw [← he,gnorm_mul,Nat.cast_mul,mul_pow]
    change ∑ s∈A, F s≤_
    have h3:4≤(gnorm p:ℝ)^2:=by nlinarith [show (2:ℝ)≤gnorm p by exact_mod_cast hp2]
    linarith only [h1,h2,sum_filter_add_sum_filter_not A (fun s => p ∣ s) F,
      mul_le_mul_of_nonneg_right h3 (sq_nonneg (gnorm d:ℝ))]
end
end B2
end
section
namespace B2
open GaussianChen B3 Finset
open scoped Classical
lemma transfer {q:G} (hq:q≠0) (S:Finset G) (F:G → ℂ) (β:GMod q → ℂ)
    (hβ:∀ u, ‖β u‖≤1) {B:ℝ}
    (hh:∀ χ:GaussianChar q, ‖∑ w∈S, gCharEval χ w*F w‖≤B) :
    ‖∑ w∈S.filter (fun w => IsCoprime w q), β (gModMk q w)*F w‖≤gnorm q*B:=by
  let:=fintypeGMod hq
  let:=fintypeGaussianChar hq
  let:Fintype (GMod q)ˣ:=Fintype.ofFinite _
  let c (u:(GMod q)ˣ) (χ:GaussianChar q):=β u*χ⁻¹ u
  have he (w:G) :
      (if IsCoprime w q then β (gModMk q w)*F w else 0)*(gPhi q:ℂ) =
      ∑ u:(GMod q)ˣ, ∑ χ:GaussianChar q, c u χ*(gCharEval χ w*F w):=by
    have hu (u:(GMod q)ˣ) :
        (∑ χ:GaussianChar q, c u χ*(gCharEval χ w*F w)) =
          β u*F w*(if (u:GMod q) = gModMk q w then (gPhi q:ℂ) else 0):=by
      rw [← sum_gaussianChar_inv_mul hq u.isUnit, mul_sum]
      apply sum_congr rfl; intro χ _
      unfold c gCharEval
      ring
    simp_rw [hu]
    split
    · rename_i h
      obtain ⟨u,e⟩:=isUnit_gModMk_iff.mpr h
      rw [← e, sum_eq_single u]
      · simp
      · intro v _ hv; simp [show (v:GMod q)≠u from fun h' => hv (Units.ext h')]
      · simp
    · rename_i h
      have hn (u:(GMod q)ˣ):(u:GMod q)≠gModMk q w :=
        fun e => h (isUnit_gModMk_iff.mp (e ▸ u.isUnit))
      simp [hn]
  have hφ:(0:ℝ)<gPhi q:=by exact_mod_cast gPhi_pos hq
  apply le_of_mul_le_mul_right _ hφ
  rw [sum_filter, ← Complex.norm_natCast (gPhi q), ← norm_mul, sum_mul]
  simp_rw [he]
  rw [sum_comm]
  have hb (u:(GMod q)ˣ):‖∑ w∈S, ∑ χ:GaussianChar q,
      c u χ*(gCharEval χ w*F w)‖≤(gPhi q:ℝ)*B:=by
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have hv (χ:GaussianChar q):‖∑ w∈S, c u χ*(gCharEval χ w*F w)‖≤B:=by
      rw [← mul_sum,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hh χ)
      unfold c
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hβ _)).trans (norm_gChar_le_one hq _ _)
    exact (sum_le_sum (fun χ _ => hv χ)).trans_eq (by simp [card_gaussianChar hq])
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => hb u).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, card_gMod_units hq, Complex.norm_natCast, mul_comm (gPhi q:ℝ) B, mul_assoc]
  have hB:=(norm_nonneg _).trans (hh 1)
  gcongr
  exact gPhi_le_gnorm _
end B2
end
section
namespace B2
open GaussianChen B3 Finset
open scoped Classical
noncomputable section
def active (P:Finset G) (R:ℝ):=(B3.ball R).filter (fun w => hits P w≠∅)
lemma split_q {q:G} (hq:q≠0) {P:Finset G}
    (hp:∀ p∈P, Prime p ∧ gnorm q<gnorm p) (R:ℝ)
    {F:G → ℂ} (hF:∀ z, R<‖g z‖ → F z = 0) (h0:F 0 = 0) :
    ∑ z∈active P R, F z =
      ∑ s∈parts q R, ∑ w∈(active P R).filter (fun w => IsCoprime w q), F (s*w):=by
  have he (s w:G) (hs:∃ n:ℕ, s ∣ q^n):hits P (s*w) = hits P w:=by
    obtain ⟨n,hs⟩:=hs
    apply filter_congr
    intro p h
    refine ⟨fun hd => ((hp p h).1.dvd_or_dvd hd).resolve_left (fun e => ?_),
      fun hd => dvd_mul_of_dvd_right hd _⟩
    exact (hp p h).2.not_ge (gnorm_le_of_dvd hq ((hp p h).1.dvd_of_dvd_pow (e.trans hs)))
  symm
  rw [← sum_product']
  apply sum_bij_ne_zero (fun i _ _ => i.1*i.2)
  · rintro ⟨s,w⟩ hi hn
    obtain ⟨hs,hw⟩:=mem_product.mp hi
    exact mem_filter.mpr ⟨mem_ball.mpr (le_of_not_gt (fun h => hn (hF _ h))),
      by rw [he s w (mem_filter.mp hs).2.2]; exact (mem_filter.mp (mem_filter.mp hw).1).2⟩
  · rintro ⟨s,w⟩ hi _ ⟨t,v⟩ hj _ h
    obtain ⟨hs,hw⟩:=mem_product.mp hi
    obtain ⟨ht,hv⟩:=mem_product.mp hj
    obtain ⟨_,hs',k,hsd⟩:=mem_filter.mp hs
    obtain ⟨_,ht',m,htd⟩:=mem_filter.mp ht
    change s*w = t*v at h
    have hst:s ∣ t:=((mem_filter.mp hv).2.pow_right.of_isCoprime_of_dvd_right hsd).symm.dvd_of_dvd_mul_right
      (h ▸ dvd_mul_right s w)
    have hts:t ∣ s:=((mem_filter.mp hw).2.pow_right.of_isCoprime_of_dvd_right htd).symm.dvd_of_dvd_mul_right
      (h.symm ▸ dvd_mul_right t v)
    obtain rfl:=primary_unique hs' ht' (associated_of_dvd_dvd hst hts)
    exact Prod.ext rfl (mul_left_cancel₀ (isPrimary_ne_zero hs') h)
  · intro z hz hn
    have hnz:z≠0:=fun e => hn (e.symm ▸ h0)
    obtain ⟨s,w,hs,hd,hw,rfl⟩:=factor hnz hq
    obtain ⟨h,hz'⟩:=mem_filter.mp hz
    rw [mem_ball,map_mul,norm_mul] at h
    rw [he s w hd] at hz'
    have hs1:=one_le_g (isPrimary_ne_zero hs)
    have hw1:=one_le_g (right_ne_zero_of_mul hnz)
    refine ⟨(s,w),mem_product.mpr ⟨mem_filter.mpr ⟨mem_ball.mpr ?_,hs,hd⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ball.mpr ?_,hz'⟩,hw⟩⟩,hn,rfl⟩
    · exact (le_mul_of_one_le_right (norm_nonneg _) hw1).trans h
    · exact (le_mul_of_one_le_left (norm_nonneg _) hs1).trans h
  · intros; rfl
lemma major {q:G} (hq:q≠0) {P:Finset G}
    (hp:∀ p∈P, Prime p ∧ gnorm q<gnorm p) (R:ℝ)
    (a:G) {f:G → ℂ} (hf:Mult f) {V:ℂ → ℂ} (hv:∀ z, R<‖z‖ → V z = 0)
    {D:ℝ} (hD:0≤D)
    (h:∀ s∈parts q R, ∀ χ:GaussianChar q, ‖∑ w∈active P R,
      gCharEval χ w*(f w*V (g (s*w)))‖≤D*‖g s‖⁻¹) :
    ‖∑ z∈active P R, f z*wave (g a/g q) (g z)*V (g z)‖≤(gnorm q:ℝ)^3*D:=by
  rw [split_q hq hp R (fun z hz => by rw [hv _ hz,mul_zero]) (by rw [hf.1,zero_mul,zero_mul])]
  have hb (s) (hs:s∈parts q R) :
      ‖∑ w∈(active P R).filter (fun w => IsCoprime w q),
        f (s*w)*wave (g a/g q) (g (s*w))*V (g (s*w))‖ ≤
          (gnorm q:ℝ)*D*‖g s‖⁻¹:=by
    let β (u:GMod q):=gAddChar q (gModMk q (a*s)*u)
    have he (w:G):β (gModMk q w) = wave (g a/g q) (g (s*w)):=by
      unfold β
      rw [← map_mul,gAddChar_mk]
      change gE (g (a*s*w)/g q) = gE (g a/g q*g (s*w))
      congr 1
      simp only [map_mul]
      ring
    have hβ (u:GMod q):‖β u‖≤1:=by
      obtain ⟨w,rfl⟩:=gModMk_surjective q u
      rw [he,wave_norm]
    have ht:=transfer hq (active P R) (fun w => f w*V (g (s*w))) β hβ (h s hs)
    rw [mul_assoc (gnorm q:ℝ) D]
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 s)).trans ht)
    rw [← norm_mul,mul_sum]
    apply congrArg norm
    apply sum_congr rfl
    intro w hw
    obtain ⟨_,hs',n,hd⟩:=mem_filter.mp hs
    have hc:=((mem_filter.mp hw).2.pow_right.of_isCoprime_of_dvd_right hd).symm
    by_cases hw':w = 0
    · simp [hw',hf.1]
    rw [hf.2.2 _ _ (isPrimary_ne_zero hs') hw' hc,he]
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mass R hq) (by positivity)).trans_eq (by ring)
end
end B2
end
section
namespace B2
open GaussianChen B3 Finset Real B2S
open scoped Classical
noncomputable section
def cut (L a:ℝ):=⌈exp (L^a)⌉₊
def band (L:ℝ):=gPrimeAnnulus (cut L 0.05) (cut L 0.96)
lemma cut_log {L a:ℝ} (hl:1≤L) (ha:0≤a) :
    L^a≤log (cut L a) ∧ log (cut L a)≤2*L^a:=by
  have h:=Nat.le_ceil (exp (L^a))
  have he:=Nat.ceil_lt_add_one (exp_pos (L^a)).le
  have ht:=one_le_rpow hl ha
  have hm:(cut L a:ℝ)≤exp (L^a)*exp (L^a):=by
    unfold cut
    nlinarith [Real.add_one_le_exp (L^a)]
  have hb:=log_le_log ((exp_pos _).trans_le h) hm
  have hc:=log_le_log (exp_pos _) h
  rw [log_mul (by positivity) (by positivity),log_exp] at hb
  rw [log_exp] at hc
  exact ⟨hc,by unfold cut; linarith⟩
lemma prep:∃ L₀:ℝ, 2≤L₀ ∧ ∀ {X L H B:ℝ}, Scales X L H → L₀≤L → 1≤B →
    (∀ p∈band L, Prime p ∧ L^4<(gnorm p:ℝ)) ∧
    ((rough (band L) (B*√X)).card:ℝ)≤cost B*X*(2*L^(-0.91:ℝ)):=by
  obtain ⟨M,hM,ha⟩:=annuli
  refine ⟨exp (100*M),by linarith [add_one_le_exp (100*M)],?_⟩
  intro X L H B hs hL hB
  have h0:=(exp_pos _).trans_le hL
  have hg:=log_le_log (exp_pos _) hL
  rw [log_exp] at hg
  have hl:100≤L:=by linarith [log_le_self h0.le]
  have h1:1≤L:=by linarith
  have hu (a:ℝ) (h:0.02≤a):M≤L^a:=by
    apply le_trans _ (rpow_le_rpow_of_exponent_le h1 h)
    rw [rpow_def_of_pos h0]; linarith [Real.add_one_le_exp (log L*0.02)]
  have hw:=cut_log h1 (by norm_num:(0:ℝ)≤0.05)
  have hz:=cut_log h1 (by norm_num:(0:ℝ)≤0.96)
  have hlow:L^4<(cut L 0.05:ℝ):=by
    have he:=Real.log_le_rpow_div h0.le (by norm_num:(0:ℝ)<0.025)
    rw [le_div_iff₀ (by norm_num:(0:ℝ)<0.025)] at he
    have hb:=mul_le_mul_of_nonneg_left ((show 1000≤M by linarith).trans (hu 0.025 (by norm_num)))
      (show 0≤L^(0.025:ℝ) by positivity)
    rw [← rpow_add h0, show (0.025:ℝ)+0.025 = 0.05 by norm_num] at hb
    have hc:(0:ℝ)<cut L 0.05:=(exp_pos _).trans_le (Nat.le_ceil _)
    rw [← log_lt_log_iff (by positivity) hc, log_pow, Nat.cast_ofNat]
    linarith [hw.1]
  refine ⟨fun p hp => ⟨(mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).1.2,
    hlow.trans_le (Nat.cast_le.mpr (mem_filter.mp hp).2)⟩,?_⟩
  have hh (a b:ℝ) (hab:0.02≤b-a):2*L^a≤L^b:=by
    have h:=mul_le_mul_of_nonneg_right ((show 2≤M by linarith).trans (hu _ hab))
      (show 0≤L^a by positivity)
    rwa [← rpow_add h0, sub_add_cancel] at h
  have h2:2≤cut L 0.05:=by
    have:L≤L^4:=le_self_pow₀ h1 (by norm_num)
    exact_mod_cast (show (2:ℝ)≤cut L 0.05 by linarith)
  have hr:=ha hs.1 hl hs.2.1 hB h2 ((hu 0.05 (by norm_num)).trans hw.1)
    (hw.2.trans ((hh 0.05 0.96 (by norm_num)).trans hz.1))
    (hz.2.trans ((hh 0.96 1 (by norm_num)).trans_eq (rpow_one _)))
  have hx:0<X:=by linarith [hs.1]
  have hc:=cost_pos hB
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _≤2*L^(0.05:ℝ)/L^(0.96:ℝ):=by gcongr <;> first | exact hw.2 | exact hz.1
    _ = _:=by rw [mul_div_assoc, ← rpow_sub h0,show (0.05:ℝ)-0.96 = -0.91 by norm_num]
def HitBound:Prop :=
  ∀ B K:ℝ, 1≤B → 0<K → ∃ C L₀:ℝ, 0<C ∧ 2≤L₀ ∧
    ∀ (X L H:ℝ) (f:G → ℂ) (j:ℕ) (q:G) (V:ℂ → ℂ),
    Scales X L H → Mult f → UnitsOK f j → L₀≤L →
    1≤N q → N q≤L^4 → TestAt X L (bandwidth X L H) f j q →
    Test B (K*L^4/√H) (√X) V →
    ∀ s∈parts q (B*√X), ∀ χ:GaussianChar q, ‖∑ w∈active (band L) (B*√X),
      gCharEval χ w*(f w*V (g (s*w)))‖≤(C*X/L^13)*‖g s‖⁻¹
theorem rational (hit:HitBound):RationalBound:=by
  intro B K hB hK
  obtain ⟨C,T,hc,ht,hm⟩:=hit B K hB hK
  obtain ⟨T',_,ha⟩:=prep
  have hb:=cost_pos hB
  refine ⟨(2*cost B + C)/Real.pi, max T T', by positivity, ht.trans (le_max_left _ _), ?_⟩
  intro X L H f j a q V hs hf hj hL hq hq' hd hv
  obtain ⟨h1,h2⟩:=max_le_iff.mp hL
  have hx:0<X:=by linarith [hs.1]
  have hl:1≤L:=by linarith
  have h0:0<L:=by linarith
  obtain ⟨hp,hr⟩:=ha hs h2 hB
  have he:(gnorm q:ℝ) = N q:=by rw [← Int.cast_natCast,gnorm_coe_int]; rfl
  have hqn:q≠0:=by
    intro e; subst q; simp [gnorm_zero] at he; linarith
  have hu:=major hqn (P:=band L) (fun p h => ⟨(hp p h).1, Nat.cast_lt.mp
    (he.trans_le hq' |>.trans_lt (hp p h).2)⟩) (B*√X) a hf hv.2.1
      (by positivity:0≤C*X/L^13) (hm X L H f j q V hs hf hj h1 hq hq' hd hv)
  let F (z:G):=f z*wave (g a/g q) (g z)*V (g z)
  have hw (z:G):‖F z‖≤1:=by
    unfold F
    rw [norm_mul,norm_mul,wave_norm,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.1 _)).trans (hf.2.1 z)
  rw [sum_ball hv le_rfl (sqrt_nonneg X)]
  change ‖∑ z∈B3.ball (B*√X), F z‖≤_
  rw [← sum_filter_add_sum_filter_not _ (fun z => hits (band L) z = ∅)]
  apply (norm_add_le _ _).trans
  have hv':‖∑ z∈rough (band L) (B*√X), F z‖≤((rough (band L) (B*√X)).card:ℝ) :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun z _ => hw z)).trans_eq
      (by simp))
  refine (add_le_add (hv'.trans hr) hu).trans ?_
  have ht':(gnorm q:ℝ)^3*(C*X/L^13)≤C*X*L^(-0.91:ℝ):=by
    have hh:L⁻¹≤L^(-0.91:ℝ):=by
      simpa only [Real.rpow_neg_one] using rpow_le_rpow_of_exponent_le hl (by norm_num:(-1:ℝ)≤-0.91)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity:0≤C*X))
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (he.trans_le hq') 3)
      (by positivity:0≤C*X/L^13)).trans_eq ?_
    field_simp
  refine (add_le_add le_rfl ht').trans_eq ?_
  have hpi:=Real.pi_pos
  field_simp
end
end B2
end
namespace B2
open B3 GaussianChen Real Finset
open scoped Classical
noncomputable section
def Cutoff (b:ℝ → ℂ):Prop :=
  (∀ t, ‖b t‖≤1) ∧ (∀ t≤1, b t = 1) ∧ (∀ t ≥ 2, b t = 0)
def piece (S:Finset G) (F:G → ℂ) (b:ℝ → ℂ) (x:ℝ) :=
  ∑ w∈S, F w*b (‖g w‖^2/x)
lemma small {S:Finset G} {F:G → ℂ} {b:ℝ → ℂ} (hb:Cutoff b)
    (hf:∀ w, ‖F w‖≤1) (hf0:F 0 = 0) {x:ℝ} (hx:0<x) :
    ‖piece S F b x‖≤32*x:=by
  have hz (w:G) (hw:w ∉ B3.ball (√(2*x))):F w*b (‖g w‖^2/x) = 0:=by
    have hh:=lt_of_not_ge (mt B3.mem_ball.mpr hw)
    rw [hb.2.2 _ ((le_div_iff₀ hx).mpr (by nlinarith [Real.sqrt_nonneg (2*x),sq_sqrt (show 0≤2*x by positivity)])),
      mul_zero]
  by_cases h:1≤√(2*x)
  · unfold piece
    rw [← sum_subset (filter_subset (fun w => w∈B3.ball (√(2*x))) S)
      (fun w hw hn => hz w (fun e => hn (mem_filter.mpr ⟨hw,e⟩)))]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 1 (fun w _ => ?_)).trans ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb.1 _)).trans (hf _)
    · rw [nsmul_eq_mul,mul_one]
      have hc:=card_ball h
      rw [sq_sqrt (show 0≤2*x by positivity)] at hc
      refine (Nat.cast_le.mpr (card_le_card (show S.filter (fun w => w∈B3.ball (√(2*x))) ⊆
        B3.ball (√(2*x)) from fun _ he => (mem_filter.mp he).2))).trans ?_
      linarith
  · have he:piece S F b x = 0:=by
      apply sum_eq_zero
      intro w _
      by_cases hw:w = 0
      · simp [hw,hf0]
      exact hz w (fun he => h ((one_le_g hw).trans (mem_ball.mp he)))
    rw [he,norm_zero]
    positivity
lemma telescope {S:Finset G} {F:G → ℂ} {b:ℝ → ℂ} (hb:Cutoff b)
    (hf:∀ w, ‖F w‖≤1) (hf0:F 0 = 0) {r y C:ℝ} (hr:0<r) (hy:0<y)
    (hc:0<C) (hs:∀ x:ℝ, y^2<x → x≤r^2 →
      ‖piece S F b x - piece S F b (x/2)‖≤C*y*√x) :
    ‖piece S F b (r^2)‖≤(32+4*C)*y*r:=by
  have ht (n:ℕ) (x:ℝ) (hx:0<x) (hx':x≤r^2) (hn:x≤2^n*y^2) :
      ‖piece S F b x‖≤(32+4*C)*y*√x:=by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_mul] at hn
      have hu:=sqrt_le_sqrt hn
      rw [sqrt_sq hy.le] at hu
      refine (small hb hf hf0 hx).trans ?_
      calc
        32*x = 32*√x*√x:=by rw [mul_assoc,mul_self_sqrt hx.le]
        _≤_:=by gcongr; linarith
    | succ n ih =>
      have hh:x/2≤2^n*y^2:=by rw [pow_succ] at hn; linarith
      by_cases h:y^2<x
      · have he:√(x/2)≤3/4*√x:=by
          nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity:0≤x/2),
            Real.sqrt_nonneg x, Real.sqrt_nonneg (x/2)]
        apply (norm_le_norm_sub_add _ (piece S F b (x/2))).trans
        apply (add_le_add (hs x h hx') (ih _ (by positivity) (by linarith) hh)).trans
        linarith [mul_le_mul_of_nonneg_left he (by positivity:0≤(32+4*C)*y),
          mul_nonneg hy.le (sqrt_nonneg x)]
      · apply ih x hx hx'
        exact (le_of_not_gt h).trans (le_mul_of_one_le_left (sq_nonneg _)
          (one_le_pow₀ (by norm_num)))
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (r^2/y^2) (by norm_num:(1:ℝ)<2)
  simpa only [sqrt_sq hr.le] using ht n (r^2) (by positivity) le_rfl
    ((div_lt_iff₀ (by positivity:0<y^2)).mp hn).le
end
end B2
namespace B2
open B3 GaussianChen Real Finset
open scoped Classical
noncomputable section
def Annular:Prop :=
  ∃ b:ℝ → ℂ, Cutoff b ∧ ∀ B K:ℝ, 1≤B → 0<K →
    ∃ C L₀:ℝ, 0<C ∧ 2≤L₀ ∧
    ∀ (X L H x:ℝ) (f:G → ℂ) (j:ℕ) (q:G) (χ:GaussianChar q) (U:ℂ → ℂ),
    Scales X L H → Mult f → UnitsOK f j → L₀≤L → X/L^26<x → x≤B^2*X →
    1≤N q → N q≤L^4 →
    (∀ (m:ℤ) (t:ℝ), (|m|:ℝ)≤bandwidth X L H → |t|≤bandwidth X L H →
      (∀ u:G, IsUnit u → gCharEval χ⁻¹ u*g u^m = 1) →
      40*log L≤twistLoss X f j (gCharEval χ⁻¹) m t) →
    Test B (K*L^4*√X/√H/√x) (√X) U →
    let A:=piece (active (band L) (B*√X)) (fun w => gCharEval χ w*(f w*U (g w))) b
    ‖A x - A (x/2)‖≤C*x/L^13
theorem hit (ha:Annular):HitBound:=by
  obtain ⟨b,hb,ha⟩:=ha
  intro B K hB hK
  have hB':0<B:=by linarith
  obtain ⟨C,T,hc,ht,hm⟩:=ha B (K*B) hB (by positivity)
  refine ⟨(32+4*(C*B))*B,T,by positivity,ht,?_⟩
  intro X L H f j q V hs hf hj hl hq hq' hd hv s hs' χ
  have hx:0<X:=by linarith [hs.1]
  have hL:0<L:=by linarith
  have hH:=(exp_pos _).trans_le hs.2.2.1
  have hqn:q≠0:=by intro e; norm_num [N,e,Zsqrtd.norm_zero] at hq
  have h1:=one_le_g (isPrimary_ne_zero (mem_filter.mp hs').2.1)
  have hp:0<‖g s‖:=by linarith
  let r:=B*√X/‖g s‖
  have hr:0<r:=by unfold r; positivity
  have hr':r≤B*√X:=div_le_self (by positivity) h1
  let F (w:G):=gCharEval χ w*(f w*V (g (s*w)))
  have he (w):‖F w‖≤1:=by
    unfold F
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (norm_gCharEval_le_one hqn _ _)).trans
      ((mul_le_of_le_one_right (by positivity) (hv.1 _)).trans (hf.2.1 w))
  have h0:F 0 = 0:=by simp [F,hf.1]
  let S:=active (band L) (B*√X)
  have htop:∑ w∈S, F w = piece S F b (r^2):=by
    apply sum_congr rfl
    intro w _
    by_cases h:‖g w‖≤r
    · rw [hb.2.1 _ ((div_le_one (by positivity:0<r^2)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) h _)),mul_one]
    · have ht':B*√X<‖g (s*w)‖:=by
        rw [map_mul,norm_mul,mul_comm ‖g s‖]
        exact (div_lt_iff₀ hp).mp (lt_of_not_ge h)
      unfold F; rw [hv.2.1 _ ht']; simp
  rw [htop]
  refine le_trans (telescope hb he h0 hr (by positivity:0<√X/L^13)
    (by positivity:0<C*B) ?_) ?_
  swap
  · dsimp [r]
    apply le_of_eq
    rw [show (32+4*(C*B))*(√X/L^13)*(B*√X/‖g s‖) =
      (32+4*(C*B))*B*(√X)^2/L^13*‖g s‖⁻¹ by ring, sq_sqrt hx.le]
  intro x hlow hhi
  have hx':=(sq_nonneg _).trans_lt hlow
  have hl':X/L^26<x:=by
    rw [div_pow,sq_sqrt hx.le,← pow_mul] at hlow
    exact hlow
  have hb':=(sqrt_le_sqrt hhi).trans_eq (sqrt_sq hr.le)
  have hu:x≤B^2*X:=by
    have h:=hhi.trans (pow_le_pow_left₀ hr.le hr' 2)
    rwa [mul_pow,sq_sqrt hx.le] at h
  have ht':=hm X L H x f j q χ (fun z => V (g s*z)) hs hf hj hl hl' hu hq hq'
    (fun m t hm' ht' hu' => hd _ m t ⟨hm',ht',fun _ _ h => congrArg (⇑(χ⁻¹)) (gModMk_eq_iff.mpr h),
      gCharEval_mul _,fun _ h => gCharEval_eq_zero_of_not_isCoprime _ h,hu'⟩)
  have hv':Test B (K*B*L^4*√X/√H/√x) (√X) (fun z => V (g s*z)):=by
    refine ⟨fun z => hv.1 _,fun z hz => hv.2.1 _ ?_,fun z w => (hv.2.2 _ _).trans ?_⟩
    · rw [norm_mul]
      exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) h1)
    · rw [← mul_sub,norm_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [le_div_iff₀ (by positivity:0<√x)]
      calc
        _ = K*L^4/√H*(√x*‖g s‖):=by ring
        _≤K*L^4/√H*(B*√X) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hb') (by positivity)
        _ = _:=by ring
  have hv'':=ht' hv'
  unfold F S
  simp only [map_mul]
  apply hv''.trans
  calc
    _ = C/L^13*√x*√x:=by rw [mul_assoc,mul_self_sqrt hx'.le]; ring
    _≤C/L^13*(B*√X)*√x:=by gcongr; exact hb'.trans hr'
    _ = _:=by ring
end
end B2

namespace B2
open scoped Classical
theorem boxes_of_annular (ha : Annular) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  classical
  have hmain := rational (hit ha)
  have haway := away
  dsimp only
  intro U hu hm hv hb
  obtain ⟨B,hB,ht⟩ := B3.dual U hu hm hv hb
  let K := B+2
  have hK : 0 < K := by dsimp [K]; linarith
  obtain ⟨C₁,L₁,hC₁,hL₁,hmj⟩ := hmain B (K + 2 * Real.pi) hB (by positivity)
  obtain ⟨C₂,L₂,hC₂,hL₂,hmn⟩ := haway B K hB hK
  refine ⟨C₁+C₂, max L₁ L₂, by positivity, hL₁.trans (le_max_left _ _), ?_⟩
  intro X L H f j γ hX hf hj hL hl hh hx
  have hsc : Scales X L H := ⟨hX, hl, hh, hx⟩
  have hH : 0 < H := (Real.exp_pos _).trans_le hh
  have hY : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  have hX' : 0 < X := hH.trans_le hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have hl' : 1 < L := by linarith
  have hL' : 0 < L := by linarith
  change 40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) (bandwidth X L H) f j → _
  intro hd
  obtain ⟨V,hv1,hvs,hvl,heq⟩ := ht (Real.sqrt X) (Real.sqrt H) hY (Real.sqrt_le_sqrt hx)
    (fun z => f z * wave γ (GaussianInt.toComplex z))
  unfold B3.box at heq
  rw [← Complex.ofReal_pow,Real.sq_sqrt hH.le] at heq
  have ht' : Test B (K / Real.sqrt H) (Real.sqrt X) V := ⟨hv1,hvs,hvl⟩
  refine le_trans heq.le ?_
  change ‖Wsum f γ V‖ ≤ _
  rcases choose_arc γ hl'.le hY with ha | ⟨a,q,hq,hq',hqQ,hnear⟩
  · refine (hmn X L H f γ V hsc hf h₂ ha ht').trans ?_
    gcongr
    exact le_add_of_nonneg_left hC₁.le
  · have htest := test_of_dist hl' hd hq hqQ
    have hV := absorb ht' hK hY hl'.le hnear
    rw [Wsum_shift f γ (GaussianInt.toComplex a / GaussianInt.toComplex q) V]
    refine (hmj X L H f j a q _ hsc hf hj h₁ hq hq' htest hV).trans ?_
    gcongr
    exact le_add_of_nonneg_right hC₂.le

end B2
