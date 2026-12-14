import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

section
open MeasureTheory Set
namespace B3
noncomputable section

abbrev g := GaussianInt.toComplex
abbrev G := GaussianInt

def ball (r : ℝ) : Finset G :=
  (((Finset.Icc (-⌈r⌉) ⌈r⌉) ×ˢ (Finset.Icc (-⌈r⌉) ⌈r⌉)).image
    (fun p => (⟨p.1, p.2⟩ : G))).filter (fun z => ‖g z‖ ≤ r)

@[simp] theorem mem_ball {z : G} {r : ℝ} : z ∈ ball r ↔ ‖g z‖ ≤ r := by
  unfold ball
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hI (n : ℤ) (hn : |(n:ℝ)| ≤ r) : n ∈ Finset.Icc (-⌈r⌉) ⌈r⌉ := by
    have hc := Int.le_ceil r
    have hL : -(↑⌈r⌉ : ℝ) ≤ (n:ℝ) := by linarith [(abs_le.mp hn).1]
    have hR : (n:ℝ) ≤ (↑⌈r⌉ : ℝ) := by linarith [(abs_le.mp hn).2]
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hL, by exact_mod_cast hR⟩
  apply Finset.mem_image.2
  refine ⟨(z.re, z.im), Finset.mem_product.2 ⟨hI _ ?_, hI _ ?_⟩, rfl⟩
  · simpa [g] using (Complex.abs_re_le_norm (g z)).trans h
  · simpa [g] using (Complex.abs_im_le_norm (g z)).trans h

theorem normG (z : G) : (Zsqrtd.norm z : ℝ) = ‖g z‖^2 :=
  (GaussianInt.intCast_real_norm z).trans (Complex.normSq_eq_norm_sq _)

theorem one_le_g {z : G} (hz : z ≠ 0) : 1 ≤ ‖g z‖ := by
  have h : (1:ℤ) ≤ Zsqrtd.norm z := GaussianInt.norm_pos.mpr hz
  have hh : (1:ℝ) ≤ Zsqrtd.norm z := by exact_mod_cast h
  rw [normG] at hh
  nlinarith [norm_nonneg (g z)]

theorem card_sep (s : Finset G) {r d : ℝ} (hr : d ≤ r) (hd : 0 < d)
    (hb : ∀ z ∈ s, ‖g z‖ ≤ r)
    (hsep : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → d ≤ ‖g z - g w‖) :
    (s.card : ℝ) ≤ 16 * (r/d)^2 := by
  let B (z : G) := Metric.ball (g z) (d/2)
  have hpd : (↑s : Set G).PairwiseDisjoint B := by
    intro z hz w hw h
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact hsep _ hz _ hw h
  have sub : (⋃ z ∈ s, B z) ⊆ Metric.ball (0:ℂ) (2*r) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
    have ht := dist_triangle x (g z) 0
    rw [dist_zero_right] at ht
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Metric.mem_ball.mp hxz, hb z hz, dist_zero_right (g z)]
  have hr0 : 0 < r := hd.trans_le hr
  have h := measureReal_mono (μ := volume) sub
  rw [measureReal_biUnion_finset hpd (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)] at h
  simp only [B, Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ d/2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r), ENNReal.coe_toReal, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h (show 0 < (NNReal.pi : ℝ) from Real.pi_pos)
  field_simp
  nlinarith

theorem card_ball {r : ℝ} (hr : 1 ≤ r) : ((ball r).card : ℝ) ≤ 16 * r^2 := by
  simpa only [div_one] using card_sep (ball r) hr zero_lt_one
    (fun _ hz => mem_ball.mp hz) (fun z _ w _ hne => by
      rw [← map_sub]
      exact one_le_g (sub_ne_zero.mpr hne))

end
end B3



open scoped NNReal
open Set MeasureTheory
namespace B3

private theorem geo_cross {U : Set ℂ} {x a : ℂ}
    (h : (x ∈ U ∧ x + a ∉ U) ∨ (x + a ∈ U ∧ x ∉ U)) :
    ∃ y ∈ frontier U, y ∈ Metric.closedBall x ‖a‖ := by
  let S := Metric.closedBall x ‖a‖
  have hS : IsPreconnected S := (convex_closedBall x ‖a‖).isPreconnected
  have hx : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have ha : x + a ∈ S := by simp [S, Metric.mem_closedBall, dist_eq_norm]
  by_contra nh
  push Not at nh
  have hsub : S ⊆ interior U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hyc : y ∈ closure U
    · left
      by_contra hyn
      exact nh y (show y ∈ frontier U from ⟨hyc, hyn⟩) hy
    · exact Or.inr hyc
  have hleft (y : ℂ) (hy : y ∈ S) (hyU : y ∈ U) : (S ∩ interior U).Nonempty := by
    refine ⟨y, hy, ?_⟩
    rcases hsub hy with h' | h'
    · exact h'
    · exact (h' (subset_closure hyU)).elim
  have hright (y : ℂ) (hy : y ∈ S) (hyU : y ∉ U) : (S ∩ (closure U)ᶜ).Nonempty := by
    refine ⟨y, hy, ?_⟩
    rcases hsub hy with h' | h'
    · exact (hyU (interior_subset h')).elim
    · exact h'
  have hi : (S ∩ interior U).Nonempty ∧ (S ∩ (closure U)ᶜ).Nonempty := by
    rcases h with h | h
    · exact ⟨hleft x hx h.1, hright (x+a) ha h.2⟩
    · exact ⟨hleft (x+a) ha h.1, hright x hx h.2⟩
  obtain ⟨y, _, hyi, hyc⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hsub hi.1 hi.2
  exact hyc (subset_closure (interior_subset hyi))

def Boundary (U : Set ℂ) : Prop :=
  ∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
    frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1

theorem geo (U : Set ℂ) (hfr : Boundary U) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℂ, ‖a‖ ≤ 1 →
      volume.real ((U \ ((fun x => x+a) ⁻¹' U)) ∪ (((fun x => x+a) ⁻¹' U) \ U)) ≤ K * ‖a‖ := by
  classical
  obtain ⟨s, hLip, hcov⟩ := hfr
  let l (f : ↥s) : ℝ≥0 := Classical.choose (hLip f.1 f.2)
  let k : ℝ≥0 := ∑ f : ↥s, l f
  let C : ℝ := ((k : ℝ) + 2)^2 * (NNReal.pi : ℝ)
  refine ⟨max 1 ((s.card : ℝ) * 3 * C), le_max_left _ _, ?_⟩
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    simp
  let δ : ℝ := ‖a‖
  have hδ : 0 < δ := norm_pos_iff.mpr ha0
  let n : ℕ := ⌈1 / δ⌉₊
  have hn₁ : 1 / δ ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < (n : ℝ) := (one_div_pos.mpr hδ).trans_le hn₁
  have hn₂ : (n : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnδ : 1 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn₁
  have hnδ₃ : ((n : ℝ) + 1) * δ ≤ 3 := by
    have h := mul_lt_mul_of_pos_right hn₂ hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
    change δ ≤ 1 at ha
    linarith
  let I := ↥s × Fin (n+1)
  let R := ((k : ℝ) + 2) * δ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B (p : I) : Set ℂ := Metric.closedBall (p.1.1 ((p.2.val : ℝ) / (n:ℝ))) R
  let D := (U \ ((fun x => x+a) ⁻¹' U)) ∪ (((fun x => x+a) ⁻¹' U) \ U)
  have hs : D ⊆ ⋃ p, B p := by
    intro x hx
    obtain ⟨y, hyf, hy⟩ := geo_cross (U := U) (x := x) (a := a) hx
    rcases Set.mem_iUnion.mp (hcov hyf) with ⟨f, hh⟩
    rcases Set.mem_iUnion.mp hh with ⟨hf, himg⟩
    rcases himg with ⟨t, ht, rfl⟩
    let F : ↥s := ⟨f,hf⟩
    let j := ⌊t * (n : ℝ)⌋₊
    have hj : (j : ℝ) ≤ t * (n : ℝ) := Nat.floor_le (mul_nonneg ht.1 hn.le)
    have hjN : j ≤ n := by exact_mod_cast hj.trans (mul_le_of_le_one_left hn.le ht.2)
    let i : Fin (n+1) := ⟨j, Nat.lt_succ_of_le hjN⟩
    have hjlo : (j : ℝ) / (n : ℝ) ≤ t := (div_le_iff₀ hn).2 hj
    have hjhi : t * (n : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have htδ : dist t ((j : ℝ) / (n : ℝ)) ≤ δ := by
      have hdiv : t - (j : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by
        rw [sub_lt_iff_lt_add, ← add_div]
        apply (lt_div_iff₀ hn).2
        linarith
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hjlo)]
      exact hdiv.le.trans ((div_le_iff₀ hn).mpr (by simpa [mul_comm] using hnδ))
    have hlk : l F ≤ k := Finset.single_le_sum (fun g _ => (show 0 ≤ l g from zero_le)) (Finset.mem_univ F)
    have hlk' : (l F : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
    have hLipF : LipschitzWith (l F) f := Classical.choose_spec (hLip F.1 F.2)
    have hfd : dist (f t) (f ((j:ℝ)/(n:ℝ))) ≤ (k : ℝ)*δ :=
      (hLipF.dist_le_mul _ _).trans (mul_le_mul hlk' htδ dist_nonneg (by positivity))
    have hxy : dist x (f t) ≤ δ := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    refine Set.mem_iUnion.mpr ⟨(F,i), Metric.mem_closedBall.mpr ?_⟩
    change dist x (f ((j:ℝ)/(n:ℝ))) ≤ R
    calc
      _ ≤ δ + (k:ℝ)*δ := (dist_triangle _ (f t) _).trans (add_le_add hxy hfd)
      _ ≤ R := by dsimp [R]; linarith
  have hcompact : IsCompact (⋃ p, B p) := isCompact_iUnion (fun p => isCompact_closedBall _ _)
  have hval (p : I) : volume.real (B p) = C * δ ^ 2 := by
    simp only [B, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.coe_toReal]
    dsimp [R,C]
    ring
  calc
    volume.real D ≤ volume.real (⋃ p, B p) := measureReal_mono hs hcompact.measure_lt_top.ne
    _ ≤ ∑ p, volume.real (B p) := measureReal_iUnion_fintype_le B
    _ = (s.card : ℝ) * ((n : ℝ) + 1) * (C * δ ^ 2) := by
      simp only [hval, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp [I]
    _ = ((s.card : ℝ)*(C*δ)) * (((n : ℝ)+1)*δ) := by ring
    _ ≤ ((s.card : ℝ)*(C*δ)) * 3 :=
      mul_le_mul_of_nonneg_left hnδ₃ (by dsimp [C]; positivity)
    _ = ((s.card : ℝ)*3*C) * ‖a‖ := by change _ = _ * δ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le

end B3
end

section
namespace B3
open MeasureTheory Set
noncomputable section

def win (U : Set ℂ) (Y : ℝ) (a : ℂ) : Set ℂ :=
  (fun v => (a-v) / (Y:ℂ)) ⁻¹' U

theorem win_meas {U : Set ℂ} (hm : MeasurableSet U) (Y : ℝ) (a : ℂ) :
    MeasurableSet (win U Y a) := hm.preimage (by fun_prop : Measurable (fun v : ℂ => (a-v)/(Y:ℂ)))

theorem win_vol (U : Set ℂ) {Y : ℝ} (hY : 0 < Y) (a : ℂ) :
    volume (win U Y a) = ENNReal.ofReal (Y^2) * volume U := by
  have e : win U Y a = Neg.neg ⁻¹' ((fun v => a + v) ⁻¹'
      ((fun x : ℂ => Y⁻¹ • x) ⁻¹' U)) := by
    ext v
    simp only [win, Set.mem_preimage, sub_eq_add_neg, Complex.real_smul,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [e, Measure.measure_preimage_neg, measure_preimage_add,
    Measure.addHaar_preimage_smul _ (inv_ne_zero hY.ne'), Complex.finrank_real_complex,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg Y)]

def wt (U : Set ℂ) (Y : ℝ) (b : ℂ → ℂ) (a : ℂ) : ℂ :=
  (∫ v in win U Y a, b v) / (Y:ℂ)^2

theorem wt_le {U : Set ℂ} {Y : ℝ} (hY : 0 < Y) (hv : volume U = 1)
    {b : ℂ → ℂ} (hb : ∀ v, ‖b v‖ ≤ 1) (a : ℂ) : ‖wt U Y b a‖ ≤ 1 := by
  have ht : volume (win U Y a) < ⊤ := by rw [win_vol U hY, hv, mul_one]; finiteness
  have h := norm_setIntegral_le_of_norm_le_const ht (fun x _ => hb x)
  rw [Measure.real, win_vol U hY, hv, mul_one, ENNReal.toReal_ofReal (sq_nonneg Y)] at h
  rw [wt, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hY.le,
    div_le_iff₀ (by positivity : 0 < Y^2)]
  exact h

theorem wt_diff {U : Set ℂ} {Y K : ℝ} (hY : 0 < Y)
    (hm : MeasurableSet U) (hv : volume U = 1)
    (hk : ∀ t : ℂ, ‖t‖ ≤ 1 →
      volume.real ((U \ ((fun x => x+t) ⁻¹' U)) ∪ (((fun x => x+t) ⁻¹' U) \ U)) ≤ K * ‖t‖)
    {b : ℂ → ℂ} (hb : ∀ v, ‖b v‖ ≤ 1) (hi : Integrable b) (a u : ℂ) (hu : ‖u‖ ≤ Y) :
    ‖wt U Y b (a+u) - wt U Y b a‖ ≤ K * (‖u‖ / Y) := by
  classical
  let t := u/(Y:ℂ)
  have ht : ‖t‖ = ‖u‖ / Y := by
    rw [show t = _ from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le]
  have ht1 : ‖t‖ ≤ 1 := by rw [ht, div_le_iff₀ hY, one_mul]; exact hu
  let S := win U Y a
  let T := win U Y (a+u)
  let E := (S \ T) ∪ (T \ S)
  have hs := win_meas hm Y a
  have hj := win_meas hm Y (a+u)
  have he : MeasurableSet E := (hs.diff hj).union (hj.diff hs)
  have hf (x : ℂ) : volume (win U Y x) < ⊤ := by
    rw [win_vol U hY, hv, mul_one]; finiteness
  have he' : volume E < ⊤ := (measure_mono (show E ⊆ S ∪ T by
    exact union_subset_union sdiff_subset sdiff_subset)).trans_lt (measure_union_lt_top (hf a) (hf (a+u)))
  let D := (U \ ((fun x => x+t) ⁻¹' U)) ∪ (((fun x => x+t) ⁻¹' U) \ U)
  have ee : E = win D Y a := by
    ext x
    have e : (a+u-x)/(Y:ℂ) = (a-x)/(Y:ℂ)+t := by unfold t; ring
    simp only [E,S,T,D,win, mem_union, mem_sdiff, mem_preimage, e]
  let F := fun v => T.indicator b v - S.indicator b v
  have heq : E.indicator F = F := by
    ext1 x
    by_cases hx : x ∈ E
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [E, mem_union, mem_sdiff, not_or, not_and, not_not] at hx
      by_cases hsx : x ∈ S
      · simp [F, hsx, hx.1 hsx]
      · simp [F, hsx, mt hx.2 hsx]
  have hF : ∀ x ∈ E, ‖F x‖ ≤ 1 := by
    intro x hx
    rcases hx with h | h
    · simp only [F, indicator_of_mem h.1, indicator_of_notMem h.2, zero_sub, norm_neg]; exact hb _
    · simp only [F, indicator_of_mem h.1, indicator_of_notMem h.2, sub_zero]; exact hb _
  have h := norm_setIntegral_le_of_norm_le_const he' hF
  rw [← integral_indicator he, heq, Measure.real, ee, win_vol D hY, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg Y), one_mul] at h
  change ‖(∫ x, T.indicator b x - S.indicator b x)‖ ≤ Y^2 * volume.real D at h
  rw [integral_sub (hi.indicator hj) (hi.indicator hs), integral_indicator hj, integral_indicator hs] at h
  rw [wt, wt, ← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hY.le,
    div_le_iff₀ (by positivity : 0 < Y^2), mul_comm (K * _), ← ht]
  exact h.trans (mul_le_mul_of_nonneg_left (hk t ht1) (sq_nonneg Y))

def phase (x : ℝ) := Complex.exp (2*Real.pi*Complex.I*x)

theorem nphase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add, mul_add, Complex.exp_add]

def regular (R Y K : ℝ) (V : G → ℂ) : Prop :=
  (∀ z, ‖V z‖ ≤ 1) ∧ (∀ z, K*R < ‖g z‖ → V z = 0) ∧
  ∀ z h, ‖g h‖ ≤ Y → ‖V (z+h) - V z‖ ≤ K * (‖g h‖ / Y)

def box (U : Set ℂ) (R Y : ℝ) (c : G → ℂ) : ℝ := by
  classical
  exact ∫ v in Metric.closedBall (0:ℂ) R,
    ‖(∑' z : G, if (g z-v)/(Y:ℂ) ∈ U then c z else 0) / (Y:ℂ)^2‖

def unitDual (z : ℂ) : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)

theorem unitDual_le (z : ℂ) : ‖unitDual z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [unitDual,hz]
  rw [unitDual, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

theorem unitDual_mul (z : ℂ) : z * unitDual z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [unitDual,hz]
  rw [unitDual, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem dual (U : Set ℂ) (hb : Bornology.IsBounded U) (hm : MeasurableSet U)
    (hv : volume U = 1) (hfr : Boundary U) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R Y : ℝ, 0 < Y → Y ≤ R → ∀ c : G → ℂ,
    ∃ V : G → ℂ, regular R Y K V ∧
      box U R Y c = ‖∑ z ∈ ball (K*R), c z * V z‖ := by
  classical
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  obtain ⟨k, hk, hgeo⟩ := geo U hfr
  let K := max k (r+1)
  have hkK : k ≤ K := le_max_left _ _
  have hkr : r+1 ≤ K := le_max_right _ _
  refine ⟨K, hk.trans hkK, ?_⟩
  intro R Y hY hYR c
  let D := Metric.closedBall (0:ℂ) R
  have hD : MeasurableSet D := measurableSet_closedBall
  have hw (z : G) (x : ℂ) (hx : x ∈ D) (hz : x ∈ win U Y (g z)) : ‖g z‖ ≤ K*R := by
    have hu := Metric.mem_closedBall.mp (hr hz)
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
      div_le_iff₀ hY] at hu
    have hx' := Metric.mem_closedBall.mp hx
    rw [dist_zero_right] at hx'
    have hk0 : 0 ≤ K-1 := by linarith
    calc
      _ ≤ ‖g z-x‖ + ‖x‖ := norm_le_norm_sub_add _ _
      _ ≤ (K-1)*R + R := add_le_add (hu.trans
        (mul_le_mul (by linarith) hYR hY.le hk0)) hx'
      _ = _ := by ring
  let S := ball (K*R)
  let W := fun z : G => win U Y (g z)
  let A := fun x => (∑ z ∈ S, (W z).indicator (fun _ => c z) x) / (Y:ℂ)^2
  have hA : Measurable A :=
    (Finset.measurable_fun_sum S (fun z _ => measurable_const.indicator (win_meas hm Y (g z)))).div_const _
  have he : box U R Y c = ∫ x in D, ‖A x‖ := by
    apply setIntegral_congr_fun hD
    intro x hx
    dsimp only [A]
    rw [tsum_eq_sum (s := S) (f := fun z : G => if (g z-x)/(Y:ℂ) ∈ U then c z else 0) (fun z hz => ite_eq_right (fun ht => hz (mem_ball.mpr (hw z x hx ht))))]
    congr 2
  let b := D.indicator (fun x => unitDual (A x))
  have hble (x : ℂ) : ‖b x‖ ≤ 1 := by
    by_cases hx : x ∈ D
    · unfold b; rw [indicator_of_mem hx]; exact unitDual_le _
    · simp [b,hx]
  have hi : Integrable b := by
    apply IntegrableOn.integrable_indicator _ hD
    have h1 : IntegrableOn (fun _ : ℂ => (1:ℝ)) D := integrableOn_const measure_closedBall_lt_top.ne
    have h2 : Measurable (fun x => unitDual (A x)) :=
      (Complex.continuous_conj.measurable.comp hA).div (Complex.measurable_ofReal.comp hA.norm)
    exact Integrable.mono' h1 h2.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => unitDual_le _)
  let V (z : G) := wt U Y b (g z)
  refine ⟨V, ⟨fun z => wt_le hY hv hble _, ?_, ?_⟩, ?_⟩
  · intro z hz
    unfold V wt
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx =>
      indicator_of_notMem (show x ∉ D from fun h => hz.not_ge (hw z x h hx)) _), zero_div]
  · intro z u hu
    unfold V
    rw [map_add]
    exact (wt_diff hY hm hv hgeo hble hi _ _ hu).trans
      (mul_le_mul_of_nonneg_right hkK (by positivity))
  · have eq : ((∫ x in D, ‖A x‖ : ℝ) : ℂ) = ∑ z ∈ S, c z * V z := by
      rw [← integral_complex_ofReal, ← integral_indicator hD]
      have e1 : D.indicator (fun x => (‖A x‖ : ℂ)) = fun x => A x * b x := by
        funext x
        by_cases hx : x ∈ D <;> simp [b,hx,unitDual_mul]
      let F (z : G) (x : ℂ) := c z * (W z).indicator b x / (Y:ℂ)^2
      have e2 : (fun x => A x * b x) = fun x => ∑ z ∈ S, F z x := by
        funext x
        dsimp only [A,F]
        rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx : x ∈ W z <;> simp [hx]
      rw [e1, e2, integral_finsetSum S (fun z _ =>
        ((hi.indicator (win_meas hm Y (g z))).const_mul _).div_const _)]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F,V,wt,W]
      rw [integral_div, integral_const_mul, integral_indicator (win_meas hm Y _), mul_div_assoc]
    rw [he, show (∑ z ∈ ball (K*R), c z * V z) = _ from eq.symm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]

end
end B3
end

section
namespace B3
open MeasureTheory Set
noncomputable section

theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖phase x - 1‖ := by
  let t := x - round x
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : phase x = Complex.exp (Complex.I * ((2*Real.pi*t : ℝ) : ℂ)) := by
    have h : phase (round x) = 1 := by
      rw [phase, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    calc
      _ = phase (t + (round x:ℝ)) := by simp [t]
      _ = phase t := by rw [phase_add,h,mul_one]
      _ = _ := by unfold phase; push_cast; ring_nf
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := Real.le_sin_mul (by positivity : 0 ≤ 2*|t|) (by linarith)
  rw [show Real.pi / 2 * (2 * |t|) = Real.pi * |t| by ring] at hl
  change 4 * |t| ≤ _
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at hl ⊢
    linarith [le_abs_self (Real.sin (Real.pi*t))]
  · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.sin_neg] at hl
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.sin (Real.pi*t))]

def near (z : ℂ) : G := ⟨round z.re, -round (-z.im)⟩
def gap (z : ℂ) := ‖z - g (near z)‖

theorem detect (z : ℂ) :
    ∃ u : G, ‖g u‖ = 1 ∧ gap z ≤ ‖phase (z*g u).re - 1‖ := by
  let i : G := ⟨0,1⟩
  have gi : g i = Complex.I := by simp [i,g,GaussianInt.toComplex_def']
  have h : gap z ≤ |z.re - round z.re| + |(-z.im) - round (-z.im)| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [show -z.im - (round (-z.im) : ℝ) = -(z.im - (-↑(round (-z.im)))) by ring, abs_neg]
    simp [near,g,GaussianInt.toComplex_def']
  rcases le_total |z.re - round z.re| |(-z.im) - round (-z.im)| with e | e
  · refine ⟨i, by rw [gi, Complex.norm_I], ?_⟩
    rw [gi,Complex.mul_I_re]
    linarith [chord (-z.im), abs_nonneg (-z.im - (round (-z.im):ℝ))]
  · refine ⟨1, by simp, ?_⟩
    rw [map_one, mul_one]
    linarith [chord z.re, abs_nonneg (z.re - (round z.re:ℝ))]

def twisted (γ : ℂ) (V : G → ℂ) (z : G) : ℂ := phase (γ*g z).re * V z

theorem shift {W D : ℝ} {F : G → ℂ} {γ : ℂ}
    (hW : 1 ≤ W) (hD : 0 ≤ D) (hs : ∀ z, W < ‖g z‖ → F z = 0)
    (q : G) (hq : ‖g q‖ ≤ W) (hd : ∀ z, ‖F (z+q) - F z‖ ≤ D) :
    ‖phase (γ*g q).re - 1‖ * ‖∑ z ∈ ball W, twisted γ F z‖ ≤ 64*W^2*D := by
  let S := ball (2*W)
  let T := twisted γ F
  have hs' (z : G) (hz : W < ‖g z‖) : T z = 0 := by simp [T,twisted,hs _ hz]
  have e1 : ∑ z ∈ ball W, twisted γ F z = ∑' z : G, T z :=
    (tsum_eq_sum (s := ball W) (f := T) (fun z hz =>
      hs' z (lt_of_not_ge (mt mem_ball.mpr hz)))).symm
  have e2 : ∑' z : G, T z = ∑ z ∈ S, T z := by
    apply tsum_eq_sum
    intro z hz
    have h : 2*W < ‖g z‖ := lt_of_not_ge (mt mem_ball.mpr hz)
    exact hs' _ (by linarith)
  have e3 : ∑' z : G, T z = ∑ z ∈ S, T (z+q) := by
    rw [← (Equiv.addRight q).tsum_eq T]
    apply tsum_eq_sum
    intro z hz
    have h : 2*W < ‖g z‖ := lt_of_not_ge (mt mem_ball.mpr hz)
    apply hs'
    change W < ‖g (z+q)‖
    have ht := norm_sub_le (g (z+q)) (g q)
    rw [← map_sub, add_sub_cancel_right] at ht
    linarith
  let p := phase (γ*g q).re
  have e4 : (p-1)*(∑' z : G, T z) = ∑ z ∈ S, (p*T z - T (z+q)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← e2, ← e3, sub_mul, one_mul]
  rw [e1, ← norm_mul, e4]
  have each (z : G) : ‖p*T z - T (z+q)‖ ≤ D := by
    have eq : p*T z - T (z+q) = phase (γ*g (z+q)).re * (F z - F (z+q)) := by
      simp only [p,T,twisted,map_add,mul_add,Complex.add_re,phase_add]
      ring
    rw [eq,norm_mul,nphase,one_mul,norm_sub_rev]
    exact hd _
  calc
    _ ≤ ∑ _z ∈ S, D := norm_sum_le_of_le S (fun z _ => each z)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hD
      exact (card_ball (by linarith : 1 ≤ 2*W)).trans (by linarith)

def minor (L Y : ℝ) (γ : ℂ) : Prop :=
  ∀ a q : G, 1 ≤ (Zsqrtd.norm q : ℝ) → (Zsqrtd.norm q : ℝ) ≤ L^4 →
    L^4/Y < ‖γ-g a/g q‖

theorem gap_lower {L Y : ℝ} {γ : ℂ} (hm : minor L Y γ) {q : G}
    (hq : q ≠ 0) (hL : ‖g q‖ ≤ L^2) :
    L^4/Y * ‖g q‖ < gap (γ*g q) := by
  have h := one_le_g hq
  have hq' : 0 < ‖g q‖ := by linarith
  have h1 : 1 ≤ (Zsqrtd.norm q : ℝ) := by rw [normG]; nlinarith
  have h2 : (Zsqrtd.norm q : ℝ) ≤ L^4 := by
    rw [normG, show L^4 = (L^2)^2 by ring]
    exact pow_le_pow_left₀ hq'.le hL 2
  have e := hm (near (γ*g q)) q h1 h2
  rw [sub_div' (norm_pos_iff.mp hq'), norm_div] at e
  exact (lt_div_iff₀ hq').mp e

end
end B3
end

section
namespace B3
open Finset
noncomputable section

theorem reciprocal_aux (n : ℕ) (r : ℝ) (h0 : 0 < r) (hn : r ≤ n) :
    ∑ z ∈ ball r, (‖g z‖)⁻¹ ≤ 64*r := by
  induction n generalizing r with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases hr : r < 1
    · have e : ∑ z ∈ ball r, (‖g z‖)⁻¹ = 0 := by
        apply sum_eq_zero
        intro z hz
        by_cases he : z = 0
        · simp [he]
        · exact False.elim (hr.not_ge ((one_le_g he).trans (mem_ball.mp hz)))
      rw [e]; positivity
    have hr1 := le_of_not_gt hr
    have hlo : ∑ z ∈ ball (r/2), (‖g z‖)⁻¹ ≤ 64*(r/2) := by
      by_cases h : n = 0
      · subst n
        norm_num at hn
        have e : ∑ z ∈ ball (r/2), (‖g z‖)⁻¹ = 0 := by
          apply sum_eq_zero
          intro z hz
          by_cases he : z = 0
          · simp [he]
          · linarith [one_le_g he,mem_ball.mp hz]
        rw [e]; positivity
      have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      push_cast at hn
      exact ih _ (by positivity) (by linarith)
    have hsub : ball (r/2) ⊆ ball r := fun z hz =>
      mem_ball.mpr ((mem_ball.mp hz).trans (by linarith))
    rw [← sum_sdiff hsub]
    have hhi : ∑ z ∈ ball r \ ball (r/2), (‖g z‖)⁻¹ ≤ 32*r := by
      calc
        _ ≤ ∑ _z ∈ ball r \ ball (r/2), (r/2)⁻¹ := by
          apply sum_le_sum
          intro z hz
          rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity : 0 < r/2)
            (lt_of_not_ge (mt mem_ball.mpr (mem_sdiff.mp hz).2)).le |>.trans_eq (one_div _)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          have h : ((ball r \ ball (r/2)).card : ℝ) ≤ 16*r^2 :=
            (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (card_ball hr1)
          calc
            _ ≤ 16*r^2 * (r/2)⁻¹ := by gcongr
            _ = _ := by field_simp; ring
    linarith

theorem resonance {r D : ℝ} {γ : ℂ} (hD : 0 < D) (_hr : 0 < r)
    (hsmall : 4*D*r < 1) {z w h : G}
    (hz : ‖g z‖ ≤ r) (hw : ‖g w‖ ≤ r) (hh : ‖g h‖ ≤ r)
    (ez : gap (γ*g z) ≤ D) (ew : gap (γ*g w) ≤ D) (eh : gap (γ*g h) ≤ D) :
    (γ*g (z-w) - g (near (γ*g z) - near (γ*g w))) * g h =
    (γ*g h - g (near (γ*g h))) * g (z-w) := by
  let a := near (γ*g z) - near (γ*g w)
  let b := near (γ*g h)
  have hq : ‖g (z-w)‖ ≤ 2*r := by
    rw [map_sub]
    linarith [norm_sub_le (g z) (g w)]
  have he : ‖γ*g (z-w) - g a‖ ≤ 2*D := by
    have e : γ*g (z-w) - g a =
        (γ*g z-g (near (γ*g z))) - (γ*g w-g (near (γ*g w))) := by
      unfold a; rw [map_sub,map_sub]; ring
    rw [e]
    exact (norm_sub_le _ _).trans ((add_le_add ez ew).trans (by linarith))
  have e : (γ*g (z-w) - g a) * g h - (γ*g h - g b) * g (z-w) =
      g (b * (z-w) - a * h) := by rw [map_sub g (b * _) _,map_mul,map_mul]; ring
  have heq : b * (z-w) - a * h = 0 := by
    by_contra hne
    have ht := one_le_g hne
    rw [← e] at ht
    have ht' := ht.trans (norm_sub_le _ _)
    rw [norm_mul,norm_mul] at ht'
    have h1 := mul_le_mul he hh (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul eh hq (norm_nonneg _) hD.le
    change ‖γ*g h-g b‖ * ‖g (z-w)‖ ≤ _ at h2
    linarith
  rw [heq,map_zero] at e
  exact sub_eq_zero.mp e

theorem weyl {r L Y : ℝ} {γ : ℂ} (hL : 1 ≤ L) (hY : 0 < Y)
    (hr : L^2 ≤ r) (hy : 4*(r*L^4/Y)*r < 1) (hm : minor L Y γ)
    (F : G → ℝ) (hf : ∀ h, 0 ≤ F h) (hb : ∀ h ∈ ball r, F h ≤ 1)
    (hc : ∀ h ∈ ball r, gap (γ*g h) * F h ≤ r/Y) :
    ∑ h ∈ ball r, F h ≤ 100*r^2/L^4 := by
  classical
  have hL0 : 0 < L := by linarith
  have hr1 : 1 ≤ r := by nlinarith
  have hr0 : 0 < r := by linarith
  let D := r*L^4/Y
  have hD : 0 < D := by unfold D; positivity
  let S := (ball r).filter (fun h => gap (γ*g h) ≤ D)
  have hS : S ⊆ ball r := filter_subset _ _
  have hfar : ∑ h ∈ ball r \ S, F h ≤ 16*r^2/L^4 := by
    calc
      _ ≤ ∑ _h ∈ ball r, 1/L^4 := by
        apply le_trans (b := ∑ _h ∈ ball r \ S, 1/L^4)
        · apply sum_le_sum
          intro h hh
          obtain ⟨hh, hn⟩ := mem_sdiff.mp hh
          have hgt : D < gap (γ*g h) := lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hh,he⟩))
          apply le_of_mul_le_mul_left _ hD
          exact (mul_le_mul_of_nonneg_right hgt.le (hf h)).trans
            ((hc h hh).trans (by unfold D; exact le_of_eq (by field_simp)))
        · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (card_ball hr1) (by positivity)
  have hnear : ∑ h ∈ S, F h ≤ 65*r^2/L^4 := by
    by_cases sep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → L^2 ≤ ‖g z-g w‖
    · have he := card_sep S hr (by positivity) (fun z hz => mem_ball.mp (hS hz)) sep
      calc
        _ ≤ ∑ _z ∈ S, (1:ℝ) := sum_le_sum fun z hz => hb z (hS hz)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          refine he.trans ?_
          field_simp
          nlinarith [sq_nonneg r]
    push Not at sep
    obtain ⟨z,hz,w,hw,hn,hq⟩ := sep
    let q := z-w
    let a := near (γ*g z) - near (γ*g w)
    have hq0 := one_le_g (sub_ne_zero.mpr hn)
    have hp : 0 < ‖g q‖ := zero_lt_one.trans_le hq0
    have hq2 : ‖g q‖ < L^2 := by unfold q; rw [map_sub]; exact hq
    have ha := hm a q (by rw [normG]; nlinarith [show 1 ≤ ‖g q‖ from hq0])
      (by rw [normG]; nlinarith [sq_le_sq₀ hp.le (sq_nonneg L) |>.mpr hq2.le])
    rw [sub_div' (norm_pos_iff.mp hp),norm_div,lt_div_iff₀ hp] at ha
    have each (h : G) (hh : h ∈ S.erase 0) : F h ≤ r/L^4 * (‖g h‖)⁻¹ := by
      obtain ⟨hnz, hh⟩ := mem_erase.mp hh
      have hhp := zero_lt_one.trans_le (one_le_g hnz)
      have e := resonance hD hr0 hy (mem_ball.mp (hS hz)) (mem_ball.mp (hS hw))
        (mem_ball.mp (hS hh)) (mem_filter.mp hz).2 (mem_filter.mp hw).2 (mem_filter.mp hh).2
      have ex := congrArg norm e
      rw [norm_mul,norm_mul] at ex
      have hd : L^4/Y * ‖g h‖ ≤ gap (γ*g h) := by
        apply le_of_mul_le_mul_right _ hp
        rw [mul_right_comm]
        exact (mul_le_mul_of_nonneg_right ha.le hhp.le).trans_eq ex
      apply le_of_mul_le_mul_left _ (by positivity : 0 < L^4/Y * ‖g h‖)
      exact (mul_le_mul_of_nonneg_right hd (hf h)).trans
        ((hc h (hS hh)).trans (le_of_eq (by field_simp)))
    have hzero : (0:G) ∈ S := by
      simp [S,gap,near,g,GaussianInt.toComplex_def',hr0.le,hD.le]
    rw [← add_sum_erase S F hzero]
    have hs : ∑ h ∈ S.erase 0, F h ≤ r/L^4 * (64*r) := by
      refine (sum_le_sum each).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans hS)
        (by intros; positivity)).trans (reciprocal_aux _ r hr0 (Nat.le_ceil _))
    have ht : 1 ≤ r^2/L^4 := by
      rw [le_div_iff₀ (by positivity),one_mul,show L^4 = (L^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg L) hr 2
    calc
      _ ≤ r^2/L^4 + r/L^4 * (64*r) := add_le_add ((hb 0 (hS hzero)).trans ht) hs
      _ = _ := by ring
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

theorem phase_sub (x y : ℝ) : phase x * (starRingEnd ℂ) (phase y) = phase (x-y) := by
  rw [sub_eq_add_neg,phase_add]
  congr 1
  simp [phase,← Complex.exp_conj, map_ofNat]

def pairV (V : G → ℂ) (p q w : G) := V (p*w) * (starRingEnd ℂ) (V (q*w))

theorem pair_shift {V : G → ℂ} {R Y K P : ℝ} (hK : 1 ≤ K) (hP : 0 < P)
    (hY : 2*P ≤ Y) (hv : regular R Y K V) {p q u : G}
    (hp : ‖g p‖ ≤ 2*P) (hq : ‖g q‖ ≤ 2*P) (hu : ‖g u‖ = 1) (z : G) :
    ‖pairV V p q (z+u) - pairV V p q z‖ ≤ K * (4*P/Y) := by
  have hk0 : 0 ≤ K := by linarith
  have hy0 : 0 < Y := by linarith
  have hs (b : G) (hb : ‖g b‖ ≤ 2*P) :
      ‖V (b*(z+u)) - V (b*z)‖ ≤ K * (2*P/Y) := by
    have he : ‖g (b*u)‖ = ‖g b‖ := by rw [map_mul,norm_mul,hu,mul_one]
    rw [mul_add]
    refine (hv.2.2 _ _ (he.le.trans (hb.trans hY))).trans ?_
    rw [he]
    gcongr
  have e : pairV V p q (z+u) - pairV V p q z =
      (V (p*(z+u)) - V (p*z)) * (starRingEnd ℂ) (V (q*(z+u))) +
        V (p*z) * (starRingEnd ℂ) (V (q*(z+u)) - V (q*z)) := by
    unfold pairV; rw [map_sub]; ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine (add_le_add (mul_le_mul (hs p hp) (hv.1 _) (norm_nonneg _) (by positivity))
    (mul_le_mul (hv.1 _) (hs q hq) (norm_nonneg _) zero_le_one)).trans ?_
  exact le_of_eq (by ring)

def corr (γ : ℂ) (V : G → ℂ) (W : ℝ) (p q : G) :=
  ‖∑ w ∈ ball W, twisted (γ*g (p-q)) (pairV V p q) w‖

theorem corr_sum {L P K Y R W : ℝ} {γ : ℂ} {V : G → ℂ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hP : L^2 ≤ P) (hY : 2*P ≤ Y)
    (hy : 4*(4*P*L^4/Y)*(4*P) < 1) (hW : 1 ≤ W) (he : K*R = P*W)
    (hm : minor L Y γ) (hv : regular R Y K V)
    (s : Finset G) (hs : ∀ p ∈ s, P ≤ ‖g p‖ ∧ ‖g p‖ ≤ 2*P) (p : G) (hp : p ∈ s) :
    ∑ q ∈ s, corr γ V W p q ≤ (64*W^2*K) * (100*(4*P)^2/L^4) := by
  classical
  have hP1 : 1 ≤ P := by nlinarith
  have hp0 : 0 < P := by linarith
  have hk0 : 0 < K := by linarith
  have hy0 : 0 < Y := by linarith
  have hw0 : 0 < W := by linarith
  let M := 64*W^2*K
  have hM : 0 < M := by unfold M; positivity
  let F (h : G) := if p-h ∈ s then corr γ V W p (p-h) / M else 0
  have hf (h : G) : 0 ≤ F h := by unfold F corr; split <;> positivity
  have hb (h : G) (_ : h ∈ ball (4*P)) : F h ≤ 1 := by
    unfold F
    split
    · rw [div_le_iff₀ hM,one_mul]
      unfold corr
      calc
        _ ≤ ∑ _w ∈ ball W, (1:ℝ) := by
          apply norm_sum_le_of_le
          intro w _
          simp only [twisted, pairV, norm_mul, nphase, Complex.norm_conj, one_mul]
          exact (mul_le_mul (hv.1 _) (hv.1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ ≤ M := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          refine (card_ball hW).trans ?_
          unfold M
          nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg W)]
    · exact zero_le_one
  have hc (h : G) (_ : h ∈ ball (4*P)) : gap (γ*g h) * F h ≤ 4*P/Y := by
    unfold F
    split
    next hq =>
      obtain ⟨u,hu,hdet⟩ := detect (γ*g h)
      have hsup (z : G) (hz : W < ‖g z‖) : pairV V p (p-h) z = 0 := by
        have hz' : K*R < ‖g (p*z)‖ := by
          rw [he,map_mul,norm_mul]
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hs p hp).1 hz hw0.le
            (hp0.trans_le (hs p hp).1)
        rw [pairV,hv.2.1 _ hz', zero_mul]
      have ht := shift (γ := γ*g h) hW (by positivity : 0 ≤ K*(4*P/Y)) hsup u
        (hu.le.trans hW) (pair_shift hK hp0 hY hv (hs p hp).2 (hs _ hq).2 hu)
      rw [← mul_div_assoc,div_le_iff₀ hM]
      unfold corr
      rw [sub_sub_cancel]
      exact (mul_le_mul_of_nonneg_right hdet (norm_nonneg _)).trans
        (ht.trans_eq (by unfold M; ring))
    next => rw [mul_zero]; positivity
  have ht := weyl hL hy0 (by linarith : L^2 ≤ 4*P) hy hm F hf hb hc
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hM.le)
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun q => p-q) (fun _ _ _ _ e => sub_right_injective e) ?_ ?_
    (fun h _ _ => mul_nonneg hM.le (hf h))
  · intro h hh
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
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

theorem bilinear_aux (s t : Finset G) (A : G → G → ℂ) (b : G → ℂ)
    (hb : ∀ w, ‖b w‖ ≤ 1) :
    ‖∑ w ∈ t, b w * ∑ p ∈ s, A p w‖^2 ≤
      (t.card:ℝ) * ∑ p ∈ s, ∑ q ∈ s, ‖∑ w ∈ t, A p w * (starRingEnd ℂ) (A q w)‖ := by
  have e : ((∑ w ∈ t, ‖∑ p ∈ s, A p w‖^2 : ℝ) : ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, ∑ w ∈ t, A p w * (starRingEnd ℂ) (A q w) := by
    rw [Complex.ofReal_sum]
    simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
  have h : ‖∑ w ∈ t, b w * ∑ p ∈ s, A p w‖ ≤ ∑ w ∈ t, ‖∑ p ∈ s, A p w‖ := by
    apply norm_sum_le_of_le
    intro w _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ‖((∑ w ∈ t, ‖∑ p ∈ s, A p w‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by
      rw [e]
      exact norm_sum_le_of_le s (fun p _ => norm_sum_le _ _)

theorem corr_bd (γ : ℂ) (V a : G → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) (W : ℝ) (p q : G) :
    ‖∑ w ∈ ball W, (a p * twisted γ V (p*w)) * (starRingEnd ℂ) (a q * twisted γ V (q*w))‖ ≤
    corr γ V W p q := by
  have eq (w : G) : (a p * twisted γ V (p*w)) * (starRingEnd ℂ) (a q * twisted γ V (q*w)) =
      (a p * (starRingEnd ℂ) (a q)) * twisted (γ*g (p-q)) (pairV V p q) w := by
    have e : (γ*g (p-q)*g w).re = (γ*g (p*w)).re - (γ*g (q*w)).re := by
      rw [← Complex.sub_re,map_sub,map_mul,map_mul,mul_sub,sub_mul,mul_assoc,mul_assoc]
    simp only [twisted, pairV, map_mul (starRingEnd ℂ), e, ← phase_sub]
    ring
  simp_rw [eq]
  rw [← mul_sum,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem bilinear {L P K Y R W : ℝ} {γ : ℂ} {V : G → ℂ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hP : L^2 ≤ P) (hY : 2*P ≤ Y)
    (hy : 4*(4*P*L^4/Y)*(4*P) < 1) (hW : 1 ≤ W) (he : K*R = P*W)
    (hm : minor L Y γ) (hv : regular R Y K V)
    (s : Finset G) (hs : ∀ p ∈ s, P ≤ ‖g p‖ ∧ ‖g p‖ ≤ 2*P)
    (a b : G → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) (hb : ∀ w, ‖b w‖ ≤ 1) :
    ‖∑ w ∈ ball W, b w * ∑ p ∈ s, a p * twisted γ V (p*w)‖ ≤
      20000*K*(K*R)^2/L^2 := by
  have hp1 : 1 ≤ P := by nlinarith
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hW0 : 0 < W := by linarith
  have hcard : (s.card:ℝ) ≤ 16*(2*P)^2 :=
    (Nat.cast_le.mpr (card_le_card (show s ⊆ ball (2*P) from
      fun p hp => mem_ball.mpr (hs p hp).2))).trans (card_ball (by linarith))
  have h := bilinear_aux s (ball W) (fun p w => a p * twisted γ V (p*w)) b hb
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine h.trans ?_
  have hbnd : ∑ p ∈ s, ∑ q ∈ s, corr γ V W p q ≤
      16*(2*P)^2 * (64*W^2*K * (100*(4*P)^2/L^4)) := by
    have e := sum_le_card_nsmul s _ _ (corr_sum hL hK hP hY hy hW he hm hv s hs)
    rw [nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine (mul_le_mul (card_ball hW)
    ((sum_le_sum fun p _ => sum_le_sum fun q _ => corr_bd γ V a ha W p q).trans hbnd)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = 104857600 * K * (P*W)^4 / L^4 := by ring
    _ ≤ 20000^2 * K^2 * (P*W)^4 / L^4 := by
      gcongr
      all_goals nlinarith
    _ = _ := by ring

end
end B3
end

section
namespace B3
open Finset
open scoped Classical
noncomputable section

def good (f : G → ℂ) := f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y

def primeSet (s : Finset G) : Prop :=
  (∀ p ∈ s, Prime p) ∧ ∀ p ∈ s, ∀ q ∈ s, q ∣ p → q = p

def hits (s : Finset G) (z : G) := s.filter (fun p => p ∣ z)
def rough (s : Finset G) (B : ℝ) := (ball B).filter (fun z => hits s z = ∅)
def co (s : Finset G) (f : G → ℂ) (w : G) := f w / ((hits s w).card+1:ℂ)
def share (s : Finset G) (f : G → ℂ) (z : G) := f z / ((hits s z).card:ℂ)
def partSum (s : Finset G) (f : G → ℂ) (B : ℝ) (T : G → ℂ) (p : G) :=
  ∑ z ∈ (ball B).filter (fun z => p ∣ z), share s f z * T z

theorem split_bound (s : Finset G) {f T : G → ℂ} (hf : good f) (ht : ∀ z, ‖T z‖ ≤ 1) (B : ℝ) :
    ‖∑ z ∈ ball B, f z * T z‖ ≤ ((rough s B).card:ℝ) + ‖∑ p ∈ s, partSum s f B T p‖ := by
  classical
  have eq : ∑ z ∈ ball B, f z * T z =
      (∑ z ∈ rough s B, f z * T z) + ∑ p ∈ s, partSum s f B T p := by
    unfold partSum rough
    simp_rw [sum_filter]
    rw [sum_comm (s := s), ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    simp only [← show hits s z = s.filter (fun p => p ∣ z) from rfl]
    by_cases hz : hits s z = ∅
    · simp [hz]
    · have h : (↑(hits s z).card : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      rw [ite_eq_right hz,zero_add,share,← mul_assoc,mul_div_cancel₀ _ h]
  rw [eq]
  apply (norm_add_le _ _).trans
  refine add_le_add_left ?_ _
  calc
    _ ≤ ∑ _z ∈ rough s B, (1:ℝ) := by
      apply norm_sum_le_of_le
      intro z _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _)).trans (ht _)
    _ = _ := by simp

theorem co_le (s : Finset G) {f : G → ℂ} (hf : good f) (w : G) : ‖co s f w‖ ≤ 1 := by
  have h : 1 ≤ (↑(hits s w).card:ℝ)+1 := by simp
  have e : (↑(hits s w).card:ℂ)+1 = ((↑(hits s w).card+1:ℝ):ℂ) := by push_cast; rfl
  rw [co,norm_div,e,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),one_mul]
  exact (hf.2.1 w).trans h

theorem share_mul {s : Finset G} {f : G → ℂ} (hs : primeSet s) (hf : good f)
    {p : G} (hp : p ∈ s) {w : G} (hw : ¬ p ∣ w) :
    share s f (p*w) = co s f w * f p := by
  have e : hits s (p*w) = insert p (hits s w) := by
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
  have h : p ∉ hits s w := fun hh => hw (mem_filter.mp hh).2
  rw [share,e,card_insert_of_notMem h,hf.2.2 p w (hs.1 _ hp).ne_zero
    (fun he => hw (he ▸ dvd_zero _)) ((hs.1 _ hp).coprime_iff_not_dvd.mpr hw),co]
  push_cast
  ring

theorem part_reindex {s : Finset G} {f T : G → ℂ} {B P W : ℝ}
    (ht : ∀ z, B < ‖g z‖ → T z = 0)
    (he : B = P*W) (hp0 : 0 < P) {p : G} (hp : P ≤ ‖g p‖) :
    partSum s f B T p = ∑ w ∈ ball W, share s f (p*w) * T (p*w) := by
  have hn : p ≠ 0 := by intro e; simp [e] at hp; linarith
  have hc (w : G) (h : p*w ∈ ball B) : w ∈ ball W := by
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
    obtain ⟨hz, w,rfl⟩ := mem_filter.mp hz
    exact ⟨w,hc w hz,h,rfl⟩
  · intros; rfl

theorem mult_count {W P : ℝ} (hW : P ≤ W) (hp0 : 0 < P) {p : G} (hp : P ≤ ‖g p‖) :
    (((ball W).filter (fun w => p ∣ w)).card : ℝ) ≤ 16*(W/P)^2 := by
  apply card_sep _ hW hp0 (fun z hz => mem_ball.mp (mem_filter.mp hz).1)
  intro z hz w hw hne
  obtain ⟨k,hk⟩ := dvd_sub (mem_filter.mp hz).2 (mem_filter.mp hw).2
  have hn : k ≠ 0 := by
    intro he; rw [he,mul_zero] at hk; exact hne (sub_eq_zero.mp hk)
  rw [← map_sub,hk,map_mul,norm_mul]
  exact hp.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_g hn))

theorem part_error {s : Finset G} {f T : G → ℂ} {B P W : ℝ}
    (hs : primeSet s) (hf : good f) (ht : ∀ z, ‖T z‖ ≤ 1)
    (ht' : ∀ z, B < ‖g z‖ → T z = 0)
    (he : B = P*W) (hp0 : 0 < P) (hW : P ≤ W) {p : G} (hp : p ∈ s) (h : P ≤ ‖g p‖) :
    ‖partSum s f B T p - ∑ w ∈ ball W, co s f w * (f p * T (p*w))‖ ≤ 32*(W/P)^2 := by
  rw [part_reindex ht' he hp0 h, ← sum_sub_distrib]
  calc
    _ ≤ ∑ w ∈ ball W, if p ∣ w then (2:ℝ) else 0 := by
      apply norm_sum_le_of_le
      intro w _
      by_cases hwp : p ∣ w
      · rw [ite_eq_left hwp]
        have hc : 0 < (hits s (p*w)).card :=
          card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,dvd_mul_right _ _⟩⟩
        have hc' : 1 ≤ ((hits s (p*w)).card:ℝ) := by exact_mod_cast hc
        have hh : ‖share s f (p*w)‖ ≤ 1 := by
          rw [share,norm_div,Complex.norm_natCast,div_le_iff₀ (by linarith),one_mul]
          exact (hf.2.1 _).trans hc'
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        have h1 := (mul_le_of_le_one_left (norm_nonneg (T (p*w))) hh).trans (ht _)
        have h2 := (mul_le_of_le_one_left (norm_nonneg (T (p*w))) (hf.2.1 p)).trans (ht _)
        have h3 := mul_le_mul (co_le s hf w) h2 (by positivity) zero_le_one
        linarith
      · rw [ite_eq_right hwp,share_mul hs hf hp hwp,mul_assoc,sub_self,norm_zero]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      linarith [mult_count hW hp0 h]

end
end B3
namespace B3
open Finset
open scoped Classical
noncomputable section

theorem block_bound {L P K Y R : ℝ} {γ : ℂ} {V : G → ℂ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hP : L^2 ≤ P) (hYR : Y ≤ R)
    (hy : 64*P^2*L^4 < Y) (hm : minor L Y γ) (hv : regular R Y K V)
    (s : Finset G) (hs : ∀ p ∈ s, P ≤ ‖g p‖ ∧ ‖g p‖ ≤ 2*P)
    {S : Finset G} (hS : primeSet S) (hsub : s ⊆ S) {f : G → ℂ} (hf : good f) :
    ‖∑ p ∈ s, partSum S f (K*R) (twisted γ V) p‖ ≤
      23000*K*(K*R)^2/L^2 := by
  have hP1 : 1 ≤ P := by nlinarith
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < P := by linarith
  have hK0 : 0 < K := by linarith
  have hP2 : 64*P^2 < Y := lt_of_le_of_lt
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)) hy
  have hY : 2*P ≤ Y := by nlinarith
  have hy0 : 0 < Y := by linarith
  have hr0 : 0 < R := by linarith
  let W := K*R/P
  have he : K*R = P*W := (mul_div_cancel₀ _ hp0.ne').symm
  have hw : P ≤ W := (le_div_iff₀ hp0).mpr (by nlinarith [le_mul_of_one_le_left hr0.le hK])
  have hW := hP1.trans hw
  have hW0 := zero_lt_one.trans_le hW
  have hy' : 4*(4*P*L^4/Y)*(4*P) < 1 := by
    field_simp
    linarith
  let T := twisted γ V
  have ht (z : G) : ‖T z‖ ≤ 1 := by rw [show T = twisted γ V from rfl,twisted,norm_mul,nphase,one_mul]; exact hv.1 _
  have ht' (z : G) (hz : K*R < ‖g z‖) : T z = 0 := by simp [T,twisted,hv.2.1 _ hz]
  let A (p : G) := partSum S f (K*R) T p
  let B (p : G) := ∑ w ∈ ball W, co S f w * (f p * T (p*w))
  have h1 : ‖∑ p ∈ s, B p‖ ≤ 20000*K*(K*R)^2/L^2 := by
    unfold B
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact bilinear hL hK hP hY hy' hW he hm hv s hs f _ hf.2.1 (co_le S hf)
  have h2 : ‖(∑ p ∈ s, A p) - ∑ p ∈ s, B p‖ ≤ 2048 * K * (K*R)^2/L^2 := by
    rw [← sum_sub_distrib]
    have hcard : (s.card:ℝ) ≤ 16*(2*P)^2 :=
      (Nat.cast_le.mpr (card_le_card (show s ⊆ ball (2*P) from
        fun p hp => mem_ball.mpr (hs p hp).2))).trans (card_ball (by linarith))
    calc
      _ ≤ ∑ _p ∈ s, 32*(W/P)^2 := norm_sum_le_of_le s
        (fun p hp => part_error hS hf ht ht' he hp0 hw (hsub hp) (hs _ hp).1)
      _ ≤ 16*(2*P)^2 * (32*(W/P)^2) := by rw [sum_const,nsmul_eq_mul]; gcongr
      _ = 2048*W^2 := by field_simp; ring
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity),he]
        have hlp : L^2 ≤ K*P^2 := hP.trans ((show P ≤ P^2 by nlinarith).trans
          (le_mul_of_one_le_left (sq_nonneg _) hK))
        exact (mul_le_mul_of_nonneg_left hlp (by positivity : 0 ≤ 2048*W^2)).trans_eq (by ring)
  calc
    _ ≤ _ := (norm_le_norm_sub_add (∑ p ∈ s, A p) (∑ p ∈ s, B p)).trans (add_le_add h2 h1)
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg L)
      have h : 0 ≤ K*(K*R)^2 := by positivity
      linarith

end
end B3
end

section
namespace B3
open Finset
open scoped Classical
noncomputable section

def nband (L : ℝ) := ⌊L^(0.99:ℝ)⌋₊
def width (L : ℝ) (n : ℕ) := L^2 * 2^n

theorem sum_blocks {L K Y R : ℝ} {γ : ℂ} {V : G → ℂ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hYR : Y ≤ R) (hm : minor L Y γ) (hv : regular R Y K V)
    {S : Finset G} (hS : primeSet S) {f : G → ℂ} (hf : good f)
    (n : ℕ) (hy : 64*(width L n)^2*L^4 < Y)
    (s : Finset G) (hsub : s ⊆ S) (hs : ∀ p ∈ s, L^2 ≤ ‖g p‖ ∧ ‖g p‖ < width L n) :
    ‖∑ p ∈ s, partSum S f (K*R) (twisted γ V) p‖ ≤
      n * (23000*K*(K*R)^2/L^2) := by
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have e := hs p hp
      simp [width] at e
      exact e.2.not_ge e.1
    simp [h]
  | succ n ih =>
    have hp : L^2 ≤ width L n := le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by norm_num))
    have e : width L (n+1) = 2*width L n := by unfold width; rw [pow_succ]; ring
    have he : 64*(width L n)^2*L^4 < Y := by
      apply lt_of_le_of_lt _ hy
      have h0 := (sq_nonneg L).trans hp
      have hl : width L n ≤ width L (n+1) := by rw [e]; linarith
      gcongr
    let a := s.filter (fun p => ‖g p‖ < width L n)
    let b := s.filter (fun p => ¬ ‖g p‖ < width L n)
    have ha := ih he a ((filter_subset _ _).trans hsub)
      (fun p h => ⟨(hs _ (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
    have hb (p : G) (h : p ∈ b) : width L n ≤ ‖g p‖ ∧ ‖g p‖ ≤ 2 * width L n := by
      rw [← e]
      exact ⟨le_of_not_gt (mem_filter.mp h).2, (hs _ (mem_filter.mp h).1).2.le⟩
    have h := block_bound hL hK hp hYR he hm hv b hb hS ((filter_subset _ _).trans hsub) hf
    rw [← sum_filter_add_sum_filter_not s (fun p => ‖g p‖ < width L n), Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ha h)

theorem size_ok {L H : ℝ} (hL : Real.exp 100000 ≤ L)
    (hh : Real.exp (L^(0.995:ℝ)) ≤ H) :
    64*(width L (nband L))^2*L^4 < Real.sqrt H := by
  have h0 : 0 < L := (Real.exp_pos _).trans_le hL
  have h1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 100000)).trans hL
  have hlg := Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at hlg
  have ha : 500 ≤ L^(0.005:ℝ) := by
    rw [Real.rpow_def_of_pos h0]
    linarith [Real.add_one_le_exp (Real.log L * 0.005)]
  have hb : 1 ≤ L^(0.99:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hc := mul_le_mul_of_nonneg_left ha (show 0 ≤ L^(0.99:ℝ) by positivity)
  rw [← Real.rpow_add h0,show (0.99:ℝ)+0.005 = 0.995 by norm_num] at hc
  have hd := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<0.99)
  have he := Real.log_le_self (by norm_num : (0:ℝ) ≤ 64)
  have hn : (nband L:ℝ)*Real.log 2 ≤ L^(0.99:ℝ) :=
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
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.99)] at hd
  linarith

theorem finite_bound {X L H K : ℝ} {γ : ℂ} {V : G → ℂ}
    (hL : Real.exp 100000 ≤ L) (hK : 1 ≤ K) (hh : Real.exp (L^(0.995:ℝ)) ≤ H)
    (hx : H ≤ X) (hm : minor L (Real.sqrt H) γ)
    (hv : regular (Real.sqrt X) (Real.sqrt H) K V)
    {S : Finset G} (hS : primeSet S) {f : G → ℂ} (hf : good f)
    (hs : ∀ p ∈ S, L^2 ≤ ‖g p‖ ∧ ‖g p‖ < width L (nband L)) :
    ‖∑ z ∈ ball (K*Real.sqrt X), f z * phase (γ*g z).re * V z‖ ≤
    ((rough S (K*Real.sqrt X)).card:ℝ) + 23000*K^3*X / L := by
  have h0 : 0 < L := (Real.exp_pos _).trans_le hL
  have h1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 100000)).trans hL
  have hn : (nband L:ℝ) ≤ L := (Nat.floor_le (by positivity : 0 ≤ L^(0.99:ℝ))).trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.99:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have ht (z : G) : ‖twisted γ V z‖ ≤ 1 := by
    rw [twisted,norm_mul,nphase,one_mul]; exact hv.1 _
  have h := sum_blocks h1 hK (Real.sqrt_le_sqrt hx) hm hv hS hf (nband L) (size_ok hL hh)
    S (by rfl) hs
  simp_rw [mul_assoc (f _) (phase _) (V _)]
  refine (split_bound S hf ht _).trans (add_le_add le_rfl (h.trans ?_))
  have hk0 : 0 < K := by linarith
  have hX : 0 < X := ((Real.exp_pos _).trans_le hh).trans_le hx
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hX.le]
  field_simp

end
end B3
end

section
def B3.Sieve : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C L₀ : ℝ, 0 < C ∧ ∀ X L : ℝ,
  3 ≤ X → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) →
  ∃ S : Finset B3.G, B3.primeSet S ∧
    (∀ p ∈ S, L^2 ≤ ‖B3.g p‖ ∧ ‖B3.g p‖ < B3.width L (B3.nband L)) ∧
    ((B3.rough S (K*Real.sqrt X)).card:ℝ) ≤ C * X * L^(-0.99:ℝ) * Real.log L

open B3

theorem B3.boxes_of_sieve (sieve : B3.Sieve) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let _D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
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
    let _M := 2*L^30*R/Y+10*Real.log X
    (∀ a q : GaussianInt, 1 ≤ N q → N q ≤ L^4 → L^4/Y < ‖γ-ι a/ι q‖) →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.99 : ℝ) * Real.log L) := by
  classical
  intro _N _i _B _J _D U hb hm hv hfr
  obtain ⟨K,hK,hdual⟩ := dual U hb hm hv hfr
  obtain ⟨C,M,hC,hM⟩ := sieve K hK
  have hk : 0 < K := by linarith
  refine ⟨(C+23000*K^3)/Real.pi, max M (Real.exp 100000), by positivity,
    le_max_of_le_right (by linarith [Real.add_one_le_exp 100000]), ?_⟩
  intro X L H f j γ hx hf _hj hL hl hh hX Y R _m ha A
  have hx0 : 0 < X := by linarith
  have hH : 0 < H := (Real.exp_pos _).trans_le hh
  have hY : 0 < Y := Real.sqrt_pos.mpr hH
  have hR : Y ≤ R := Real.sqrt_le_sqrt hX
  obtain ⟨S,hS,hp,hr⟩ := hM X L hx ((le_max_left _ _).trans hL) hl
  have hL' : Real.exp 100000 ≤ L := (le_max_right _ _).trans hL
  let c (z : G) := f z * phase (γ*g z).re
  obtain ⟨V,hV,he⟩ := hdual R Y hY hR c
  have he' : (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) = box U R Y c := by
    unfold box
    rw [← Complex.ofReal_pow,show Y^2 = H from Real.sq_sqrt hH.le]
    rfl
  rw [he', he]
  have hlg := Real.log_le_log (Real.exp_pos _) hL'
  rw [Real.log_exp] at hlg
  have hl1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 100000)).trans hL'
  have h0 : 0 < L := by linarith
  have hd : L⁻¹ ≤ L^(-0.99:ℝ)*Real.log L := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : (-1:ℝ) ≤ -0.99)
    rw [Real.rpow_neg_one] at hpow
    exact hpow.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  apply (finite_bound hL' hK hh hX ha hV hS hf hp).trans
  have hpi := Real.pi_pos
  have ht : 23000*K^3*X/L ≤ (23000*K^3*X) * (L^(-0.99:ℝ)*Real.log L) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine (add_le_add hr ht).trans_eq ?_
  field_simp

end

namespace B3
open Finset GaussianChen
open scoped Classical
noncomputable section

-- Upper Bonferroni weights, with even cutoff m.
def truncSign (m j : ℕ) : ℝ := if j ≤ m then (-1 : ℝ)^j else 0

lemma bonf (s : Finset G) (m : ℕ) (he : Even m) :
    (if s = ∅ then (1:ℝ) else 0) ≤ ∑ t ∈ s.powerset, truncSign m t.card := by
  by_cases hs : s = ∅
  · simp [hs, truncSign]
  rw [ite_eq_right hs, sum_powerset]
  simp only [sum_powersetCard _ _ (truncSign m), nsmul_eq_mul]
  have hsum : (∑ j ∈ range (s.card+1), (s.card.choose j : ℝ) * truncSign m j) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j * s.card.choose j := by
    let f (j : ℕ) := (s.card.choose j : ℝ) * truncSign m j
    have h₁ : ∀ j, s.card < j → f j = 0 := by
      intro j hj
      simp [f, Nat.choose_eq_zero_of_lt hj]
    have h₂ : ∀ j, m < j → f j = 0 := by
      intro j hj
      simp [f, truncSign, not_le.mpr hj]
    calc
      _ = ∑ j ∈ range (s.card+m+1), f j :=
        sum_subset (range_mono (by omega)) (fun j _ hj => h₁ j (by simp at hj; omega))
      _ = ∑ j ∈ range (m+1), f j :=
        (sum_subset (range_mono (by omega)) (fun j _ hj => h₂ j (by simp at hj; omega))).symm
      _ = _ := sum_congr rfl fun j hj => by
        simp [f, truncSign, Nat.le_of_lt_succ (mem_range.mp hj), mul_comm]
  rw [hsum]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs))
  rw [hn]
  have hc := congrArg (Int.cast : ℤ → ℝ)
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
  push_cast at hc
  rw [hc, he.neg_one_pow]
  positivity

lemma all_dvd {s : Finset G} (hs : primeSet s) (a : G) :
    (s.powerset.filter (fun t => (∏ p ∈ t, p) ∣ a)) = (hits s a).powerset := by
  ext t
  rw [mem_filter, mem_powerset, mem_powerset]
  constructor
  · rintro ⟨ht, h⟩ p hp
    exact mem_filter.mpr ⟨ht hp, (dvd_prod_of_mem (fun x => x) hp).trans h⟩
  · intro ht
    have hu : t ⊆ s := fun _ hp => (mem_filter.mp (ht hp)).1
    refine ⟨hu, prod_dvd_of_coprime ?_ fun _ hp => (mem_filter.mp (ht hp)).2⟩
    intro p hp q hq hne
    exact (hs.1 p (hu hp)).coprime_iff_not_dvd.mpr fun h =>
      hne (hs.2 q (hu hq) p (hu hp) h)

def ndiv (N : ℕ) (t : Finset G) : ℝ :=
  ((gBall N).filter (fun a => (∏ p ∈ t, p) ∣ a)).card

lemma sieve_count {s : Finset G} (hs : primeSet s) (m : ℕ) (he : Even m) (N : ℕ) :
    (((gBall N).filter (fun a => hits s a = ∅)).card : ℝ) ≤
      ∑ t ∈ s.powerset, truncSign m t.card * ndiv N t := by
  have aux (t : Finset G) : truncSign m t.card * ndiv N t =
      ∑ a ∈ gBall N, if (∏ p ∈ t, p) ∣ a then truncSign m t.card else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [aux]
  rw [sum_comm]
  have hl : (((gBall N).filter (fun a => hits s a = ∅)).card : ℝ) =
      ∑ a ∈ gBall N, if hits s a = ∅ then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hl]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter, all_dvd hs]
  exact bonf _ _ he

-- Pay E times the positive Euler weight 2^j / d for both errors:
-- the lattice discrepancy below the cutoff, and the omitted terms above it.
lemma weighted_aux (m j : ℕ) (A V d E H : ℝ)
    (hv : 0 ≤ V) (hd : 0 < d) (he : 0 ≤ E)
    (ha : |A - V / d| ≤ H) (hs : j ≤ m → H * d ≤ E) (hl : V ≤ E * 2^m) :
    truncSign m j * A ≤ V * ((-1)^j / d) + E * (2^j / d) := by
  by_cases hj : j ≤ m
  · rw [truncSign, ite_eq_left hj, ← sub_le_iff_le_add']
    have hid : (-1:ℝ)^j * A - V * ((-1)^j / d) = (-1)^j * (A - V/d) := by ring
    rw [hid]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg_one_pow, one_mul, ← mul_div_assoc]
    exact ha.trans ((le_div_iff₀ hd).mpr ((hs hj).trans
      (le_mul_of_one_le_right he (one_le_pow₀ (by norm_num)))))
  · rw [truncSign, ite_eq_right hj, zero_mul, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div]
    apply div_nonneg _ hd.le
    have hj' : m ≤ j := by omega
    have hb := hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj') he)
    have hn : -(1:ℝ) ≤ (-1)^j := by
      simpa only [abs_neg_one_pow] using neg_abs_le ((-1:ℝ)^j)
    linarith only [hb, mul_le_mul_of_nonneg_left hn hv]

lemma sieve_term {s t : Finset G} (hs : primeSet s) (ht : t ∈ s.powerset)
    {z m N : ℕ} (hz : 1 ≤ z) (hp : ∀ p ∈ s, gnorm p ≤ z)
    {E : ℝ} (he : 0 ≤ E)
    (hsml : (10 * Real.sqrt N + 29) * (z:ℝ)^m ≤ E)
    (hlg : Real.pi * N ≤ E * 2^m) :
    truncSign m t.card * ndiv N t ≤
      Real.pi * N * (∏ p ∈ t, (-1:ℝ) / gnorm p) + E * (∏ p ∈ t, (2:ℝ) / gnorm p) := by
  let d := ∏ p ∈ t, p
  have hsub := mem_powerset.mp ht
  have hne : d ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hs.1 p (hsub h)).ne_zero
  have hd : (1:ℝ) ≤ gnorm d := by
    exact_mod_cast (show 1 ≤ gnorm d from (gnorm_pos_iff d).mpr hne)
  have hprod (x : ℝ) : (∏ p ∈ t, x / gnorm p) = x^t.card / gnorm d := by
    rw [prod_div_distrib, prod_const]
    simp only [d, gnorm_prod, Nat.cast_prod]
  rw [hprod, hprod]
  apply weighted_aux m t.card _ _ _ _ (10 * Real.sqrt N + 29)
    (by positivity) (by linarith) he _ _ hlg
  · have h := congruence_disk_card N hne 0
    simp only [sub_zero] at h
    have hh := Real.sqrt_le_sqrt (div_le_self (show 0 ≤ (N:ℝ) by positivity) hd)
    exact h.trans (by gcongr)
  · intro hj
    refine le_trans (b := (10 * Real.sqrt N + 29) * (z:ℝ)^m) ?_ hsml
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hdz : gnorm d ≤ z ^ m := by
      rw [show d = ∏ p ∈ t, p from rfl, gnorm_prod]
      exact (prod_le_pow_card t gnorm z (fun p h => hp p (hsub h))).trans
        (pow_le_pow_right₀ hz hj)
    exact_mod_cast hdz

def mass (s : Finset G) := ∑ p ∈ s, (1:ℝ) / gnorm p

lemma euler_bound {s : Finset G} (hs : primeSet s) (c : ℝ) (hc : -1 ≤ c) :
    (∑ t ∈ s.powerset, ∏ p ∈ t, c / gnorm p) ≤ Real.exp (c * mass s) := by
  have h : c * mass s = ∑ p ∈ s, c / gnorm p := by
    simp only [mass, mul_sum, ← mul_div_assoc, mul_one]
  rw [← prod_add_one, h, Real.exp_sum]
  apply prod_le_prod₀ _ (fun p _ => Real.add_one_le_exp _)
  intro p hp
  have hn : (2:ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two (hs.1 p hp)
  rw [← neg_le_iff_add_nonneg, le_div_iff₀ (by linarith : (0:ℝ) < gnorm p)]
  linarith

lemma sieve_raw {s : Finset G} (hs : primeSet s) {z m N : ℕ} (hm : Even m)
    (hz : 1 ≤ z) (hp : ∀ p ∈ s, gnorm p ≤ z)
    {E : ℝ} (he : 0 ≤ E)
    (hsml : (10 * Real.sqrt N + 29) * (z:ℝ)^m ≤ E)
    (hlg : Real.pi * N ≤ E * 2^m) :
    (((gBall N).filter (fun a => hits s a = ∅)).card : ℝ) ≤
      Real.pi * N * Real.exp (-mass s) + E * Real.exp (2 * mass s) := by
  apply (sieve_count hs m hm N).trans
  apply (sum_le_sum fun t ht => sieve_term hs ht hz hp he hsml hlg).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h := euler_bound hs (-1) (by norm_num)
  rw [neg_one_mul] at h
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left (euler_bound hs 2 (by norm_num)) he)

-- The annulus is expressed in squared norms.  Its radii fit the dyadic blocks.
lemma cutoff {L : ℝ} (hL : 10000 ≤ L) :
    ∃ w z : ℕ, 2 ≤ w ∧ w ≤ z ∧ L^4 ≤ (w:ℝ) ∧ (z:ℝ) ≤ (width L (nband L))^2 ∧
      1 ≤ Real.log w ∧ Real.log w ≤ 5 * Real.log L ∧
      L^(0.99:ℝ) / 4 ≤ Real.log z ∧ Real.log z ≤ 6 * L := by
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  let w := ⌈L^4⌉₊
  let n := nband L
  have hn : 1 ≤ n := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow h1 (by norm_num))
  have hT : L^(0.99:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num : (0.99:ℝ) ≤ 1)
  have hnl : L^(0.99:ℝ) < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hnu : (n:ℝ) ≤ L := (Nat.floor_le (by positivity : 0 ≤ L^(0.99:ℝ))).trans hT
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw : L^4 ≤ (w:ℝ) := Nat.le_ceil _
  have hw₁ : L ≤ (w:ℝ) := (le_self_pow₀ h1 (by norm_num : (4:ℕ) ≠ 0)).trans hw
  have hw₂ : (w:ℝ) ≤ L^4 * 2 := by
    have hh : (w:ℝ) < L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ h1 (n := 4)]
  have hw0 : 0 < (w:ℝ) := h0.trans_le hw₁
  have hwl : 1 ≤ Real.log (w:ℝ) := by
    apply (Real.le_log_iff_exp_le hw0).mpr
    linarith [Real.exp_one_lt_d9]
  have hwu : Real.log (w:ℝ) ≤ 5 * Real.log L := by
    have h₅ : (w:ℝ) ≤ L^5 := by
      rw [pow_succ]
      exact hw₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    simpa using Real.log_le_log hw0 h₅ |>.trans_eq (Real.log_pow L 5)
  have h2 : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have hz : (↑(w*2^n) : ℝ) = (w:ℝ) * 2^n := by push_cast; rfl
  have hlog : Real.log (↑(w*2^n) : ℝ) = Real.log (w:ℝ) + n * Real.log 2 := by
    rw [hz, Real.log_mul hw0.ne' (by positivity), Real.log_pow]
  refine ⟨w, w*2^n, ?_, Nat.le_mul_of_pos_right _ (by positivity), hw, ?_,
    hwl, hwu, ?_, ?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ w by linarith)
  · change (↑(w*2^n) : ℝ) ≤ (L^2 * 2^n)^2
    rw [hz]
    calc
      _ ≤ L^4 * 2^n * 2^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hw₂.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  · rw [hlog]
    linarith only [hwl, hnl, hnr, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (by positivity : (0:ℝ) ≤ n)]
  · rw [hlog]
    linarith only [hwu, Real.log_le_self h0.le, hnu, mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ (1:ℝ) by linarith [Real.log_two_lt_d9]) (by positivity : (0:ℝ) ≤ n)]

lemma gnorm_sq (a : G) : (gnorm a : ℝ) = ‖g a‖^2 := by
  rw [← normG, ← gnorm_coe_int, Int.cast_natCast]

lemma annulus_spec {L : ℝ} {w z : ℕ} (hL : 0 < L) (hw : L^4 ≤ (w:ℝ))
    (hz : (z:ℝ) ≤ (width L (nband L))^2) :
    primeSet (gPrimeAnnulus w z) ∧
    (∀ p ∈ gPrimeAnnulus w z, gnorm p ≤ z) ∧
    (∀ p ∈ gPrimeAnnulus w z, L^2 ≤ ‖g p‖ ∧ ‖g p‖ < width L (nband L)) := by
  have aux (p) (hp : p ∈ gPrimeAnnulus w z) :
      IsPrimaryPrime p ∧ w ≤ gnorm p ∧ gnorm p < z := by
    obtain ⟨h, hw'⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_gPrimaryPrimes.mp h
    have hh := gnorm_prime_ge_two ha.2
    exact ⟨ha, hw', by omega⟩
  refine ⟨⟨fun p hp => (aux p hp).1.2, ?_⟩, fun p hp => (aux p hp).2.2.le, ?_⟩
  · intro p hp q hq hd
    exact by_contra fun hne =>
      primaryPrime_not_dvd_of_ne (aux q hq).1 (aux p hp).1 hne hd
  · intro p hp
    have hlo := hw.trans (Nat.cast_le.mpr (aux p hp).2.1)
    have hhi := lt_of_lt_of_le (Nat.cast_lt.mpr (aux p hp).2.2) hz
    rw [gnorm_sq] at hlo hhi
    have hn : 0 < width L (nband L) := by unfold width; positivity
    constructor
    · nlinarith [norm_nonneg (g p)]
    · nlinarith [norm_nonneg (g p)]

lemma mass_bound {L C : ℝ} {w z : ℕ} (hL : 0 < L) (hC : 0 < C) (hCL : C ≤ L)
    (hw : 1 ≤ Real.log w) (hw' : Real.log w ≤ 5 * Real.log L)
    (hz : L^(0.99:ℝ) / 4 ≤ Real.log z) (hz' : Real.log z ≤ 6 * L)
    (herr : |mass (gPrimeAnnulus w z) - Real.log (Real.log z / Real.log w)| ≤
      C / Real.log w) :
    Real.exp (-mass (gPrimeAnnulus w z)) ≤
      20 * Real.exp C * L^(-0.99:ℝ) * Real.log L ∧
    mass (gPrimeAnnulus w z) ≤ 7 * L := by
  have hw0 : 0 < Real.log w := by linarith
  have hT : 0 < L^(0.99:ℝ) := by positivity
  have hz0 : 0 < Real.log z := by linarith
  have hlog : 0 < Real.log L := by linarith
  have hq := div_pos hz0 hw0
  obtain ⟨hlo, hhi⟩ := abs_le.mp (herr.trans (div_le_self hC.le hw))
  constructor
  · calc
      _ ≤ Real.exp (C - Real.log (Real.log z / Real.log w)) :=
        Real.exp_le_exp.mpr (by linarith only [hlo])
      _ = Real.exp C * (Real.log w / Real.log z) := by
        rw [Real.exp_sub, Real.exp_log hq, div_eq_mul_inv, inv_div]
      _ ≤ Real.exp C * ((5 * Real.log L) / (L^(0.99:ℝ)/4)) := by gcongr
      _ = _ := by rw [Real.rpow_neg hL.le]; ring
  · have hx := Real.log_le_self hq.le
    linarith only [hhi, hx, div_le_self hz0.le hw, hz', hCL]

lemma X_large {L X : ℝ} (hL : 10000 ≤ L) (hX : 3 ≤ X)
    (h : L ≤ Real.log X ^ (1/100000 : ℝ)) : L^3 ≤ Real.log X := by
  have hl : 1 ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < X)).mpr
    linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ (Real.log X ^ (1/100000 : ℝ))^3 := by gcongr
    _ ≤ Real.log X := by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl
        (show (1/100000:ℝ) * (↑(3:ℕ) : ℝ) ≤ 1 by norm_num)

-- The log X condition allows all products of up to about 200 L primes.
lemma order_choice {L X : ℝ} {z : ℕ} (hL : 10000 ≤ L) (hx : 0 < X)
    (hxl : L^3 ≤ Real.log X) (hz : 1 ≤ z) (hz' : Real.log z ≤ 6 * L) :
    ∃ m : ℕ, Even m ∧ Real.exp (40 * L) ≤ 2^m ∧
      (z:ℝ)^m * Real.exp (40 * L) ≤ Real.sqrt X := by
  have h0 : 0 < L := by linarith
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  let m := 2 * ⌈100 * L⌉₊
  have hm : (m:ℝ) = 2 * (⌈100 * L⌉₊:ℝ) := by simp [m]
  have hm₁ : 200 * L ≤ (m:ℝ) := by linarith only [hm, Nat.le_ceil (100 * L)]
  have hm₂ : (m:ℝ) ≤ 202 * L := by
    linarith only [hm, hL, Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * L)]
  refine ⟨m, even_two_mul _, ?_, ?_⟩
  · have ha : 40 * L ≤ (m:ℝ) * Real.log 2 := by
      linarith only [hm₁, h0, mul_le_mul_of_nonneg_left
        (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (by positivity : (0:ℝ) ≤ m)]
    exact (Real.exp_le_exp.mpr ha).trans_eq (by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)])
  · have ha : (m:ℝ) * Real.log z ≤ 202 * L * (6 * L) :=
      (mul_le_mul_of_nonneg_left hz' (by positivity : (0:ℝ) ≤ m)).trans
        (mul_le_mul_of_nonneg_right hm₂ (by positivity))
    have hb : (m:ℝ) * Real.log z + 40 * L ≤ Real.log (Real.sqrt X) := by
      rw [Real.log_sqrt hx.le]
      linarith only [ha, hxl, h0, mul_le_mul_of_nonneg_right hL (sq_nonneg L),
        mul_le_mul_of_nonneg_right hL h0.le]
    have hc := Real.exp_le_exp.mpr hb
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hz0,
      Real.exp_log (Real.sqrt_pos.mpr hx)] at hc
    exact hc

def diskConst (K : ℝ) := 10*K + 29 + Real.pi*K^2

lemma disk_size {K X : ℝ} (hk : 1 ≤ K) (hx : 3 ≤ X) :
    let N := ⌊K^2 * X⌋₊
    ball (K * Real.sqrt X) ⊆ gBall N ∧
    Real.pi * N ≤ diskConst K * X ∧
    10 * Real.sqrt N + 29 ≤ diskConst K * Real.sqrt X := by
  intro N
  have hk0 : 0 < K := by linarith
  have hx0 : 0 < X := by linarith
  have hN : (N:ℝ) ≤ K^2 * X := Nat.floor_le (by positivity)
  have hid : (K * Real.sqrt X)^2 = K^2 * X := by rw [mul_pow, Real.sq_sqrt hx0.le]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_gBall]
    apply Nat.le_floor
    rw [gnorm_sq, ← hid]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball.mp hp) _
  · unfold diskConst
    calc
      _ ≤ Real.pi * (K^2 * X) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
  · have hr : Real.sqrt N ≤ K * Real.sqrt X := by
      rw [← hid] at hN
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ K * Real.sqrt X)] using
        Real.sqrt_le_sqrt hN
    have hr₁ : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
    unfold diskConst
    linarith only [hr, hr₁, show 0 ≤ Real.pi * K^2 * Real.sqrt X by positivity]

lemma disk_sieve {s : Finset G} (hs : primeSet s)
    {L X K : ℝ} (hk : 1 ≤ K) (hx : 3 ≤ X) (hL : 10000 ≤ L)
    (hxl : L^3 ≤ Real.log X)
    {z : ℕ} (hz : 1 ≤ z) (hz' : Real.log z ≤ 6 * L)
    (hp : ∀ p ∈ s, gnorm p ≤ z) :
    ((rough s (K * Real.sqrt X)).card:ℝ) ≤
      diskConst K * X * Real.exp (-mass s) +
      diskConst K * X * Real.exp (2 * mass s - 40 * L) := by
  have hk0 : 0 < K := by linarith
  have hx0 : 0 < X := by linarith
  have hc : 0 < diskConst K := by unfold diskConst; positivity
  obtain ⟨m, he, hm₁, hm₂⟩ := order_choice hL hx0 hxl hz hz'
  let N := ⌊K^2 * X⌋₊
  let E := diskConst K * X / Real.exp (40 * L)
  have he0 : 0 ≤ E := by unfold E; positivity
  obtain ⟨hball, hπ, hsq⟩ := disk_size hk hx
  have hbig : Real.pi * (N:ℝ) ≤ E * 2^m := by
    calc
      _ ≤ diskConst K * X := hπ
      _ = E * Real.exp (40 * L) := (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hm₁ he0
  have hsmall : (10 * Real.sqrt N + 29) * (z:ℝ)^m ≤ E := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_assoc]
    calc
      _ ≤ diskConst K * Real.sqrt X * Real.sqrt X :=
        mul_le_mul hsq hm₂ (by positivity) (by positivity)
      _ = diskConst K * X := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]
  have hsub : rough s (K * Real.sqrt X) ⊆ (gBall N).filter (fun a => hits s a = ∅) :=
    filter_subset_filter _ hball
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply (sieve_raw hs he hz hp he0 hsmall hbig).trans
  apply add_le_add (mul_le_mul_of_nonneg_right hπ (Real.exp_pos _).le)
  unfold E
  rw [Real.exp_sub]
  exact le_of_eq (by ring)

lemma final_bound {L X K C : ℝ} (hk : 1 ≤ K) (hx : 3 ≤ X) (hL : 10000 ≤ L)
    {s : Finset G} (h₁ : Real.exp (-mass s) ≤ 20 * Real.exp C * L^(-0.99:ℝ) * Real.log L)
    (h₂ : mass s ≤ 7 * L) :
    diskConst K * X * Real.exp (-mass s) +
    diskConst K * X * Real.exp (2 * mass s - 40 * L) ≤
    (diskConst K * (20 * Real.exp C + 1)) * X * L^(-0.99:ℝ) * Real.log L := by
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hk0 : 0 < K := by linarith
  have hx0 : 0 < X := by linarith
  have hc : 0 < diskConst K := by unfold diskConst; positivity
  have hlog : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le h0]
    linarith [Real.exp_one_lt_d9]
  have hE : Real.exp (2 * mass s - 40 * L) ≤ L^(-0.99:ℝ) * Real.log L := by
    calc
      _ ≤ Real.exp (-Real.log L) := Real.exp_le_exp.mpr (by
        linarith only [h₂, h0, Real.log_le_self h0.le])
      _ = L^(-1:ℝ) := by rw [Real.exp_neg, Real.exp_log h0, Real.rpow_neg_one]
      _ ≤ L^(-0.99:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ diskConst K * X))
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ diskConst K * X))).trans_eq (by ring)

theorem sieve_proved : Sieve := by
  intro K hk
  obtain ⟨C, hC, herr⟩ := gMertens_sum_inv_error
  have hk0 : 0 < K := by linarith
  refine ⟨diskConst K * (20 * Real.exp C + 1), max 10000 C,
    by unfold diskConst; positivity, ?_⟩
  intro X L hx hL' hxl
  obtain ⟨hL, hCL⟩ := max_le_iff.mp hL'
  have h0 : 0 < L := by linarith
  obtain ⟨w,z,hw,hwz,hw₁,hz₁,hw₂,hw₃,hz₂,hz₃⟩ := cutoff hL
  obtain ⟨hs,hp,hr⟩ := annulus_spec h0 hw₁ hz₁
  obtain ⟨h₁,h₂⟩ := mass_bound h0 hC hCL hw₂ hw₃ hz₂ hz₃ (herr w z hw hwz)
  exact ⟨gPrimeAnnulus w z, hs, hr,
    (disk_sieve hs hk hx hL (X_large hL hx hxl) (by omega : 1 ≤ z) hz₃ hp).trans
      (final_bound hk hx hL h₁ h₂)⟩

end
end B3

theorem Conjectures.Goldbach.Ogp04BoxesMinor : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let _D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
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
    let _M := 2*L^30*R/Y+10*Real.log X
    (∀ a q : GaussianInt, 1 ≤ N q → N q ≤ L^4 → L^4/Y < ‖γ-ι a/ι q‖) →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.99 : ℝ) * Real.log L) := by
  exact B3.boxes_of_sieve B3.sieve_proved

-- Check the declaration against the original signature, including the unused D and M.
recall Conjectures.Goldbach.Ogp04BoxesMinor : (by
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
    (∀ a q : GaussianInt, 1 ≤ N q → N q ≤ L^4 → L^4/Y < ‖γ-ι a/ι q‖) →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.99 : ℝ) * Real.log L)
