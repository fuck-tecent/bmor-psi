import Mathlib
import Conjectures.Goldbach.Anon05JointTotalDistinctV2.JointAux
/- Adapted from Anon05Joint (AjCut, AjSieve, AjCentral, AjALarge and AjSFourier).
The truncated count is unchanged. On primes the two phases agree. -/
noncomputable section
open scoped Classical
namespace MixedAJ
open Finset Real Filter GaussianChen GaussDisk Aj05Aux UniqueFactorizationMonoid
open Aj05 (cut law bell)

def dc (z : G) := ((factors z).map Associates.mk).toFinset.card

lemma between (X : ℕ) {z : G} (hz : z ≠ 0) :
    small X z ≤ dc z ∧ dc z ≤ omega z := by
  constructor
  · apply card_le_card_of_injOn Associates.mk
    · intro p hp
      obtain ⟨h,d⟩ := mem_filter.mp hp
      obtain ⟨q,hq,e⟩ := exists_mem_factors_of_dvd hz
        (mem_gPrimaryPrimes.mp h).1.2.irreducible d
      exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
        ⟨q,hq,Associates.mk_eq_mk_iff_associated.mpr e.symm⟩)
    · intro p hp q hq e
      have a := associated_iff_primary_eq.mp (Associates.mk_eq_mk_iff_associated.mp e)
      rwa [primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).1.1,
        primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hq).1).1.1] at a
  · exact (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le

lemma dc_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsCoprime x y) :
    dc (x*y) = dc x + dc y := by
  have e : (factors (x*y)).map Associates.mk = (factors x + factors y).map Associates.mk :=
    Multiset.map_mk_eq_map_mk_of_rel (factors_mul hx hy)
  unfold dc
  rw [e,Multiset.map_add,Multiset.toFinset_add]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
  obtain ⟨q,hq,he⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hb)
  have hd := (Associates.mk_eq_mk_iff_associated.mp he).symm.dvd.trans (dvd_of_mem_factors hq)
  exact (prime_of_factor p hp).not_isUnit
    ((h.of_isCoprime_of_dvd_left (dvd_of_mem_factors hp)).isUnit_of_dvd hd)

def H (u : ℝ) (z : G) := if z = 0 then (0 : ℂ) else phase u ^ dc z
lemma H_B (u : ℝ) : B (H u) := by
  refine ⟨by simp [H], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [H, hz, phase, norm_pow, Complex.norm_exp]
  · intro x y hx hy h
    simp only [H,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),dc_mul hx hy h,pow_add]

lemma H_U (u : ℝ) : U (H u) 0 := by
  refine Or.inr ⟨by decide, fun z hz => ?_⟩
  simp [H,hz.ne_zero,dc,(factors_eq_zero hz.ne_zero).mpr hz]

lemma H_prime (u : ℝ) {z : G} (hz : Prime z) : H u z = F u z := by
  obtain ⟨p,hp⟩ := Multiset.card_eq_one.mp (card_factors_of_irreducible hz.irreducible)
  simp [H,hz.ne_zero,dc,hp,F_prime u hz]

lemma sameD (X : ℕ) (u : ℝ) :
    D X (log X) X X (H u) 0 = D X (log X) X X (F u) 0 := by
  have e (χ : Fn) (m : ℤ) (t : ℝ) :
      B2.twistLoss X (H u) 0 χ m t = B2.twistLoss X (F u) 0 χ m t := by
    unfold B2.twistLoss
    congr 1
    apply tsum_congr
    intro z
    split
    · next h => rw [H_prime u h.1]
    · rfl
  unfold D losses
  simp_rw [e]

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (omega (As05.Z w) : ℝ) + t * (dc (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
lemma cut_point {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (s t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (s * (omega (As05.Z w) : ℝ) + t * (dc (As05.Z w + 1) : ℝ)) -
      phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))‖ ≤
      2 * max |s| |t| * (p_rest X (As05.Z w) + p_rest X (As05.Z w + 1)) := by
  refine (p_phase _ _).trans ?_
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
  have h := p_rest_nn X hP (p_in X hx hw).1
  have h' := p_rest_nn X hP (p_in X hx hw).2
  rw [abs_mul,abs_mul,mul_add]
  obtain ⟨ha,hb⟩ := between X (As05.in_S.mp hw).2.2
  have hdc : |(dc (As05.Z w + 1) : ℝ) - small X (As05.Z w + 1)| ≤
      |p_rest X (As05.Z w + 1)| := by
    rw [abs_of_nonneg h', abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha))]
    exact sub_le_sub (Nat.cast_le.mpr hb) le_rfl
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdc (abs_nonneg t)))
  change |s| * |p_rest X (As05.Z w)| + |t| * |p_rest X (As05.Z w + 1)| ≤ _
  rw [abs_of_nonneg h,abs_of_nonneg h']
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h')

theorem dropped : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    ‖cf X s t - cut X s t‖ ≤ C * max |s| |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro s t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [cf,cut,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => cut_point hX hx.1 s t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 2 * max |s| |t|)).trans_eq ?_
  ring

theorem reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - law X s t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := dropped
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).comp p_v_lim
  refine ⟨8*A+564,by positivity,?_⟩
  filter_upwards [he,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₃ hy hx hv hu
  intro s t hs ht
  have hr' : V X ^ (-7/16:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := Aj05.compare hx hv hy.2.2.1 h₃.2 (hs.trans hr') (ht.trans hr')
  have hmax : abs (max |s| |t|) ≤ V X ^ (-3/8:ℝ) := by
    rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)]
    exact (max_le hs ht).trans (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
  have hb := tiny_angle hv ha hmax
  rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cut X s t) _).trans
    ((add_le_add (h₁ s t) h).trans hb)

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,hA⟩ := reduction
  obtain ⟨B,hb,hB⟩ := Aj05.approx
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with X h₁ h₂ s t hs ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (law X s t) _).trans
    (add_le_add (h₁ s t hs ht) (h₂ s t hs ht))

namespace Large
open As05 Aj05.Large
lemma phase_sum (s t : ℝ) {z : G} (h0 : z ≠ 0) (h1 : z+1 ≠ 0) :
    phase (s * (omega z : ℝ) + t * (dc (z+1) : ℝ)) = F s z * H t (z+1) := by
  rw [F,ite_eq_right h0,H,ite_eq_right h1,phase,phase,phase,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_corr (X : ℕ) (s t : ℝ) :
    cf X s t = corr X (F s) (H t) 1 1 0 / ((As05.S X).card : ℂ) := by
  unfold cf corr
  refine congrArg (fun c : ℂ => c / ((As05.S X).card : ℂ)) ?_
  rw [show coset (X : ℝ) 1 0 = disk X by simp [coset],
    As05.S_sum X (fun z => F s z * H t (z+1)) (by simp [F,H]) (by simp [F,H])]
  refine sum_congr rfl ?_
  intro w hw
  exact phase_sum s t (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2

lemma cf_swap {X : ℝ} (hx : 1 ≤ X) (s t : ℝ) :
    ‖corr X (F s) (H t) 1 1 0 - corr X (H t) (F s) (-1) 1 0‖ ≤ 200 * √X := by
  let f : G → ℂ := fun z => H t z * F s (z + -1)
  have hf : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    dsimp [f]
    rw [norm_mul]
    simpa using mul_le_mul ((H_B t).2.1 z) ((F_B s).2.1 (z + -1)) (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hx
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hs := disk_translate (zero_le_one.trans hx) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : G) : f (1+z) = F s z * H t (z+1) := by
    simp [f,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,f] using hs

lemma bound (hall : As05.AsDiskAll) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ u v : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| → ∀ η : G, N η = 1 →
      ∀ f g : GaussDisk.Fn, B f → B g → U f 0 →
      D X (log X) X X f 0 = D X (log X) X X (F u) 0 →
        ‖corr X f g η 1 0‖ ≤ K * X / (V X)^2 := by
  obtain ⟨c,hc,hsep⟩ := lower
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u v hu hu' η hη f g hf hg hu0 he
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast (show 3≤X by omega)
  have hl1 : 1 ≤ log (X:ℝ) := by linarith
  have hsep'' := hsep' u hu hu'
  rw [← he] at hsep''
  let L := min ((log X)^(1/200000:ℝ)) (exp (D X (log X) X X f 0 / 40))
  have hL : V X ^ (2/b) ≤ L := large_scales hc hv hl1 rfl hsep'' hlog
  have hb := b_pos
  have hL1 : 1 ≤ L^(1/100:ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hv (by positivity)).trans hL) (by norm_num)
  have hq := Real.rpow_le_self_of_one_le hl1 (by norm_num : (4/200000:ℝ)≤1)
  have hs' := As05.shift_size hx3 hl hs
  have hbase := hdisk X (log X) X X f g 0 0 hx3 hf hg
    hu0 hq hs' η 1 hη.ge (hη.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then f z*g (z+η) else 0‖/(π*X) ≤
    K*L^(-b) at hbase
  rw [corr_sum] at hbase
  have h := As05.shift_decay (by linarith : 0<(X:ℝ)) hK hv (by positivity) hL hbase
  rw [div_mul_cancel₀ _ hb.ne',Real.rpow_ofNat] at h
  exact h

end Large
theorem large (hall : As05.AsDiskAll) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ C / (V X)^2 := by
  obtain ⟨K,hK,hbound⟩ := Large.bound hall
  refine ⟨K+200, by positivity, ?_⟩
  filter_upwards [hbound, As05.log_bound 2, eventually_ge_atTop 10000,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 2))] with X hB hlog hx hl s t hs ht hu
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hlog' : 0 < log X := by linarith
  have hv : 0 < V X := log_pos (by linarith)
  have hV : V X ≤ log X := by unfold V; linarith [Real.log_le_sub_one_of_pos hlog']
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
  have hsize : (V X)^2 ≤ √(X:ℝ) := (pow_le_pow_left₀ hv.le hV 2).trans hlog
  have hb : ‖corr X (F s) (H t) 1 1 0‖ ≤ K * X / (V X)^2 + 200 * √(X:ℝ) := by
    rcases le_max_iff.mp hu with h|h
    · exact (hB s t hs h 1 N_one _ _ (F_B s) (H_B t) (F_U s) rfl).trans (le_add_of_nonneg_right (by positivity))
    · rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (Large.cf_swap hx' s t) (hB t s ht h (-1) (by simp) _ _ (H_B t) (F_B s) (H_U t) (sameD X t)))
  have hlb := As05.S_lower hx
  have hpos : 0 < ((As05.S X).card:ℝ) := by linarith
  rw [Large.cf_corr,norm_div,Complex.norm_natCast,div_le_iff₀ hpos]
  refine hb.trans ?_
  have hne : V X ^ 2 ≠ 0 := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < V X ^ 2 by positivity)
  rw [add_mul,div_mul_cancel₀ _ hne,div_mul_eq_mul_div,div_mul_cancel₀ _ hne]
  have he : √(X:ℝ) * V X ^ 2 ≤ X := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg X)] using
      mul_le_mul_of_nonneg_left hsize (sqrt_nonneg (X:ℝ))
  linarith only [he, hlb, mul_le_mul_of_nonneg_left hlb hK.le]

end MixedAJ
open Aj05 (bell)
open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace MixedAJ.Inversion

/- Adapted from the character extraction and joint Gaussian estimates in
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd). -/
open Aj05Aux.Fourier (phase phase_add bell_bound three_intervals norm_phase)
open Aj05Aux (omega V)

private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

private lemma gauss_peak {W : ℝ} (hW : 0 < W) (k : ℤ) :
    ‖((exp (-((k:ℝ)-W)^2/(2*W)) / √(2*π*W) : ℝ) : ℂ)‖ ≤ 1 / √W := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he : exp (-((k:ℝ)-W)^2/(2*W)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (sqrt_le_sqrt (by nlinarith [pi_gt_three])))

private lemma gauss_mul_est {W C : ℝ} (hW : 1 ≤ W) (hC : 0 < C) {a b x y : ℂ}
    (ha : ‖a - x‖ ≤ C / W) (hb : ‖b - y‖ ≤ C / W)
    (hx : ‖x‖ ≤ 1 / √W) (hy : ‖y‖ ≤ 1 / √W) :
    ‖a*b - x*y‖ ≤ C * (2+C) / (W * √W) := by
  have hw : 0 < W := by linarith
  have h1 : ‖b‖ ≤ C/√W + 1/√W :=
    (norm_le_norm_sub_add b y).trans (add_le_add
      (hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_iff.mpr ⟨hw.le, by nlinarith⟩))) hy)
  rw [show a*b - x*y = (a-x)*b + x*(b-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha h1 (norm_nonneg _) (by positivity))
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem bell_joint : ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ i j : ℤ,
    ‖((∫ t in -π..π, bell W t * phase (-i) t) / (2 * (π : ℂ))) *
      ((∫ u in -π..π, bell W u * phase (-j) u) / (2 * (π : ℂ))) -
      ((exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W) : ℝ) : ℂ)‖ ≤
    C / (W * √W) := by
  obtain ⟨C,hC,main⟩ := bell_bound
  refine ⟨C * (2+C),by positivity,?_⟩
  intro W hW i j
  have hw : 0 < W := by linarith
  have h := gauss_mul_est hW hC (main W W hW i) (main W W hW j)
    (gauss_peak hw i) (gauss_peak hw j)
  rw [← Complex.ofReal_mul,div_mul_div_comm (exp _), mul_self_sqrt (by positivity),
    ← exp_add, ← add_div, ← neg_add] at h
  exact h

def first (w : ℤ × ℤ) : ℤ := (omega (As05.Z w) : ℤ)
def second (w : ℤ × ℤ) : ℤ := (dc ⟨w.1+1,w.2⟩ : ℤ)
def prob (X : ℕ) (i j : ℤ) : ℝ :=
  (((As05.S X).filter (fun z => first z = i ∧ second z = j)).card : ℝ) / (As05.S X).card

lemma repr (X : ℕ) (s t : ℝ) :
    cf X s t = ∑ z ∈ As05.S X, 1/((As05.S X).card:ℂ) * phase (first z) s * phase (second z) t := by
  simp_rw [mul_assoc]
  rw [←mul_sum, one_div, inv_mul_eq_div]
  unfold cf
  refine congrArg (fun u : ℂ => u / ((As05.S X).card:ℂ)) ?_
  refine sum_congr rfl ?_
  intro z _
  have hz : As05.Z z + 1 = ⟨z.1+1,z.2⟩ := by
    apply Zsqrtd.ext <;> simp [As05.Z]
  rw [hz, first, second, Aj05Aux.phase, phase, phase, ←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_cont (X : ℕ) : Continuous (Function.uncurry (cf X)) := by
  change Continuous (fun p : ℝ × ℝ => cf X p.1 p.2)
  simp_rw [repr,phase]
  fun_prop

lemma inversion (X : ℕ) (i j : ℤ) :
    (∫ s in -π..π, (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t)) /
      ((2 * π : ℂ)^2) = (prob X i j : ℂ) := by
  let T := (As05.S X).filter (fun z => second z = j)
  let A := 1/((As05.S X).card : ℂ)
  have he (s : ℝ) : (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t) =
        ((∑ z ∈ T, A * phase (first z) s) * phase (-i) s) * (2 * π : ℂ) := by
    let H (z : ℤ × ℤ) := A * phase (first z) s * phase (-i) s
    have hf (t : ℝ) : cf X s t * phase (-i) s = ∑ z ∈ As05.S X, H z * phase (second z) t := by
      rw [repr,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold H A; ring
    simp_rw [hf]
    rw [extract _ H second j, sum_mul]
    simp only [T,H,sum_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,extract T (fun _ => A) first i,
    mul_assoc,← sq,mul_div_cancel_right₀ _ (by
      exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))]
  rw [sum_const,nsmul_eq_mul,show T.filter (fun z => first z = i) =
    (As05.S X).filter (fun z => first z = i ∧ second z = j) by
      ext z; simp only [T,mem_filter]; tauto]
  unfold prob A
  push_cast
  ring

lemma bell_norm (W t : ℝ) : ‖bell W t‖ = exp (-(W/2)*t^2) := by
  rw [bell,Complex.norm_exp]
  congr 1
  simp [←Complex.ofReal_pow]
  ring

lemma bell_tail {W t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ |t|) :
    ‖bell W t‖ ≤ ((16:ℕ).factorial:ℝ)*2^16 / W^2 := by
  have hw : 0 < W := by linarith
  have h : W^(1/8:ℝ)/2 ≤ W/2*t^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) ht 2
    rw [sq_abs,←Real.rpow_mul_natCast hw.le] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0≤W/2))
    rw [show (1/8:ℝ) = 1 + (-7/16:ℝ)*(↑(2:ℕ)) by norm_num,
      Real.rpow_add hw,Real.rpow_one]
    exact le_of_eq (by ring)
  have he := Real.pow_div_factorial_le_exp (W^(1/8:ℝ)/2) (by positivity) 16
  rw [div_pow,←Real.rpow_mul_natCast hw.le,show (1/8:ℝ)*↑(16:ℕ)=2 by norm_num,
    Real.rpow_two] at he
  rw [bell_norm,neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := he.trans (Real.exp_le_exp.mpr h)
  field_simp at hh ⊢
  linarith

def tr (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in -π..π, (∫ t in -π..π, f s t)

lemma tr_sub {f g : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    tr f - tr g = tr (fun s t => f s t - g s t) := by
  have hc {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) :
      Continuous (fun s => ∫ t in -π..π, F s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  have hsi {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) (s : ℝ) :
      IntervalIntegrable (F s) volume (-π) π :=
    (show Continuous (F s) from h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  unfold tr
  rw [← intervalIntegral.integral_sub ((hc hf).intervalIntegrable ..) ((hc hg).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro s _
  exact (intervalIntegral.integral_sub (hsi hf s) (hsi hg s)).symm

lemma tr_bound {r h l : ℝ} (hr : 0 < r) (hrπ : r ≤ π) (hh0 : 0 ≤ h)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hl : ∀ s t, |s| ≤ r → |t| ≤ r → ‖f s t‖ ≤ l)
    (hh : ∀ s t, |s| ≤ π → |t| ≤ π → r ≤ max |s| |t| → ‖f s t‖ ≤ h) :
    ‖tr f‖ ≤ 2*(2*π)^2*h + 4*r^2*l := by
  have hcont : Continuous (fun s => ∫ t in -π..π, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have h1 (s : ℝ) (hs : |s| ≤ r) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h + 2*r*l := by
    refine three_intervals hr hrπ hh0 ?_ (fun t ht => hl s t hs ht) ?_
    · exact hf.comp (continuous_const.prodMk continuous_id)
    · intro t ht ht'
      exact hh s t (hs.trans hrπ) ht (ht'.trans (le_max_right ..))
  have h2 (s : ℝ) (hs : |s| ≤ π) (hs' : r ≤ |s|) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith only [pi_pos] : 0 ≤ π - -π)]
      ring
    intro t ht
    rw [Set.uIoc_of_le (by linarith only [pi_pos]),Set.mem_Ioc] at ht
    exact hh s t hs (abs_le.mpr ⟨ht.1.le,ht.2⟩) (hs'.trans (le_max_left ..))
  apply (three_intervals hr hrπ (by positivity : 0 ≤ 2*π*h) hcont h1 h2).trans
  linarith only [mul_le_mul_of_nonneg_right hrπ (by positivity : 0 ≤ π*h)]

lemma bell_le_one {W : ℝ} (hW : 1 ≤ W) (s : ℝ) : ‖bell W s‖ ≤ 1 := by
  rw [bell_norm]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by linarith)) (sq_nonneg s))

def cost : ℝ := ((16:ℕ).factorial:ℝ)*2^16

lemma bell_joint_tail {W s t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ max |s| |t|) :
    ‖bell W s * bell W t‖ ≤ cost / W^2 := by
  rw [norm_mul]
  rcases le_max_iff.mp ht with hs|ht
  · exact (mul_le_of_le_one_right (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW hs)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW ht)

def joint (W : ℝ) (i j : ℤ) : ℝ :=
  exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W)
def factor (W : ℝ) (i : ℤ) : ℂ := (∫ t in -π..π, bell W t * phase (-i) t)/(2 * π : ℂ)
def osc (f : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) := f s t * phase (-i) s * phase (-j) t
def product (W s t : ℝ) := bell W s * bell W t

lemma product_cont (W : ℝ) : Continuous (Function.uncurry (product W)) := by
  change Continuous (fun z : ℝ × ℝ => product W z.1 z.2)
  unfold product bell
  fun_prop

lemma osc_cont {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (i j : ℤ) :
    Continuous (Function.uncurry (osc f i j)) := by
  have hf' : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := hf
  change Continuous (fun z : ℝ × ℝ => f z.1 z.2 * phase (-i) z.1 * phase (-j) z.2)
  exact (hf'.mul (by unfold phase; fun_prop)).mul (by unfold phase; fun_prop)

lemma osc_norm (f g : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) :
    ‖osc f i j s t - osc g i j s t‖ = ‖f s t - g s t‖ := by
  simp only [osc,←sub_mul,norm_mul,norm_phase,mul_one]

lemma tr_product (W : ℝ) (i j : ℤ) :
    tr (osc (product W) i j) / (2*π:ℂ)^2 = factor W i * factor W j := by
  have he (s t : ℝ) : osc (product W) i j s t =
      (bell W s * phase (-i) s) * (bell W t * phase (-j) t) := by
    unfold osc product
    ring
  unfold tr factor
  simp_rw [he,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,div_mul_div_comm,←sq]

lemma local_bound {X : ℕ} {H L : ℝ} (hH : 0 < H) (hW : 1 ≤ V X)
    (hh : ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ H / (V X)^2)
    (hl : ∀ s t : ℝ, |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ L * (V X)^(-1/4:ℝ)) (i j : ℤ) :
    ‖(prob X i j : ℂ) - factor (V X) i * factor (V X) j‖ ≤
      2*(H+cost)/(V X)^2 + (L/π^2)/(V X)^(9/8:ℝ) := by
  have hw : 0 < V X := by linarith
  let r := (V X)^(-7/16:ℝ)
  let F := osc (cf X) i j
  let G := osc (product (V X)) i j
  have hf : Continuous (Function.uncurry F) := osc_cont (cf_cont X) i j
  have hg : Continuous (Function.uncurry G) := osc_cont (product_cont _) i j
  have h1 (s t : ℝ) (hs : |s|≤r) (ht : |t|≤r) :
      ‖F s t - G s t‖ ≤ L * (V X)^(-1/4:ℝ) := by
    unfold F G
    rw [osc_norm]
    exact hl s t hs ht
  have h2 (s t : ℝ) (hs : |s|≤π) (ht : |t|≤π) (hr : r ≤ max |s| |t|) :
      ‖F s t - G s t‖ ≤ (H + cost)/(V X)^2 := by
    unfold F G
    rw [osc_norm,add_div]
    exact (norm_sub_le ..).trans (add_le_add (hh s t hs ht hr) (bell_joint_tail hW hr))
  have hrπ : r ≤ π := (Real.rpow_le_one_of_one_le_of_nonpos hW
    (by norm_num : (-7/16:ℝ)≤0)).trans (by linarith only [Real.pi_gt_three])
  have hr : 0 < r := by unfold r; positivity
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hc : Continuous (Function.uncurry (fun s t => F s t - G s t)) := hf.sub hg
  have hu := tr_bound hr hrπ (by positivity : 0 ≤ (H+cost)/(V X)^2) hc h1 h2
  rw [←inversion,←tr_product,←sub_div,norm_div,norm_pow,
    ←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.two_pi_pos]
  change ‖tr F - tr G‖ / (2*π)^2 ≤ _
  rw [tr_sub hf hg]
  apply (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq
  have he : r^2 * (V X)^(-1/4:ℝ) = ((V X)^(9/8:ℝ))⁻¹ := by
    unfold r
    rw [←Real.rpow_mul_natCast hw.le,←Real.rpow_add hw,←Real.rpow_neg hw.le]
    norm_num
  rw [show 4*r^2*(L * (V X)^(-1/4:ℝ)) =
    4*L*(r^2*(V X)^(-1/4:ℝ)) by ring,he]
  field_simp
  ring

lemma join_bounds {H L D A B W : ℝ} (hH : 0 < H) (hD : 0 < D) (hW : 1 ≤ W)
    (z : ℂ) (h1 : ‖(A:ℂ)-z‖ ≤ 2*(H+cost)/W^2 + (L/π^2)/W^(9/8:ℝ))
    (h2 : ‖z-(B:ℂ)‖ ≤ D/(W*√W)) :
    |A-B| ≤ (2*(H+cost)+L/π^2+D)/W^(9/8:ℝ) := by
  have hw : 0<W := by linarith
  have hsq : W^(9/8:ℝ) ≤ W^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hs : W^(9/8:ℝ) ≤ W*√W := by
    apply (Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (9/8:ℝ) ≤ 1+1/2)).trans_eq
    rw [Real.rpow_add hw,Real.rpow_one,Real.sqrt_eq_rpow]
  have hc : 0 ≤ cost := by unfold cost; positivity
  rw [←Real.norm_eq_abs, ←Complex.norm_real,Complex.ofReal_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [add_div (2*(H+cost)+L/π^2),add_div (2*(H+cost))]
  exact add_le_add (h1.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) le_rfl))
    (h2.trans (div_le_div_of_nonneg_left hD.le (by positivity) hs))

end MixedAJ.Inversion
namespace MixedAJ
open Aj05Aux (V)

theorem fourier
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ C / (V X)^2)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ)) :
    (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    let G := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ G (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  classical
  obtain ⟨H,hH,hhigh⟩ := hh
  obtain ⟨L,hL,hlow⟩ := hl
  obtain ⟨D,hD,hgauss⟩ := Inversion.bell_joint
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ i j : ℤ,
      |Inversion.prob X i j - Inversion.joint (V X) i j| ≤
        (2*(H+Inversion.cost)+L/π^2+D)/(V X)^(9/8:ℝ) := by
    filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3 i j
    exact Inversion.join_bounds hH hD h3 _ (Inversion.local_bound hH h3 h1 h2 i j)
      (hgauss _ h3 i j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hc : 0 ≤ Inversion.cost := by unfold Inversion.cost; positivity
  exact ⟨2*(H+Inversion.cost)+L/π^2+D,by positivity,N,hN⟩

end MixedAJ



theorem Conjectures.Goldbach.Anon05JointTotalDistinctV2 : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    let G := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ G (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  exact MixedAJ.fourier (MixedAJ.large Conjectures.Goldbach.Ogp05DiskAll) MixedAJ.central
