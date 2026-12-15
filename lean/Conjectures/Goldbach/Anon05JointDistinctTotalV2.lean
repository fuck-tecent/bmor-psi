import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Anon05JointDistinctTotalV2.SmallArc
import Conjectures.Goldbach.Anon05JointDistinctTotalV2.Repulsion
import Conjectures.Goldbach.Anon05JointDistinctTotalV2.Integral

/- Mixed joint law. We adapt the truncation, large frequency estimate and
   inversion from littlett0704, Conjectures.Goldbach.Anon05Joint (d9dbe967b).
   The new first coordinate lies between the primary prime truncation and
   the total count. At large frequencies its phase has the same prime
   values and hence exactly the same twist losses as the total phase. -/

open scoped Classical
noncomputable section
namespace MixedAJ
open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open UniqueFactorizationMonoid

def distinct (z : G) : ℕ :=
  ((factors z).map Associates.mk).toFinset.card

lemma le_total (z : G) : distinct z ≤ omega z := by
  exact (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)

lemma small_le (X : ℕ) {z : G} (hz : z ≠ 0) : small X z ≤ distinct z := by
  apply Finset.card_le_card_of_injOn Associates.mk
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨q,hq,ha⟩ := exists_mem_factors_of_dvd hz
      (mem_gPrimaryPrimes.mp hp).1.2.irreducible hd
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
      ⟨q,hq,Associates.mk_eq_mk_iff_associated.mpr ha.symm⟩)
  · intro p hp q hq e
    have he := associated_iff_primary_eq.mp (Associates.mk_eq_mk_iff_associated.mp e)
    rwa [primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).1.1,
      primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hq).1).1.1] at he

lemma distinct_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsCoprime x y) :
    distinct (x*y) = distinct x + distinct y := by
  unfold distinct
  rw [Associates.rel_associated_iff_map_eq_map.mp (factors_mul hx hy),
    Multiset.map_add, Multiset.toFinset_add]
  apply card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
  obtain ⟨q,hq,e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hb)
  have hd := (Associates.mk_eq_mk_iff_associated.mp e).dvd_iff_dvd_left.mp
    (dvd_of_mem_factors hq)
  exact (irreducible_of_factor p hp).not_isUnit (h.isUnit_of_dvd' (dvd_of_mem_factors hp) hd)

def H (s : ℝ) (z : G) : ℂ := if z = 0 then 0 else phase s ^ distinct z

lemma H_prime (s : ℝ) {p : G} (hp : Prime p) : H s p = F s p := by
  have ho : omega p = 1 := card_factors_of_irreducible hp.irreducible
  have hl : 0 < distinct p := by
    obtain ⟨q,hq,_⟩ := exists_mem_factors_of_dvd hp.ne_zero hp.irreducible (dvd_refl p)
    exact card_pos.mpr ⟨Associates.mk q, Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨q,hq,rfl⟩)⟩
  have he : distinct p = omega p := le_antisymm (le_total _) (by rw [ho]; exact hl)
  rw [H,F,he]

lemma H_B (u : ℝ) : B (H u) := by
  refine ⟨by simp [H], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [H, hz, phase, norm_pow, Complex.norm_exp]
  · intro x y hx hy h
    rw [H, ite_eq_right (mul_ne_zero hx hy), H, ite_eq_right hx, H, ite_eq_right hy,
      distinct_mul hx hy h, pow_add]

lemma H_U (u : ℝ) : U (H u) 0 := by
  refine Or.inr ⟨by decide, fun z hz => ?_⟩
  simp [H,hz.ne_zero,distinct,(factors_eq_zero hz.ne_zero).mpr hz]

lemma H_D (u X Q M T : ℝ) : D X Q M T (H u) 0 = D X Q M T (F u) 0 := by
  have e : B2.twistLoss X (H u) 0 = B2.twistLoss X (F u) 0 := by
    funext χ m t
    unfold B2.twistLoss
    apply congrArg (fun a : ℝ => a / 4)
    apply tsum_congr
    intro z
    split
    · next h => rw [H_prime u h.1]
    · rfl
  unfold D losses
  rw [e]

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (distinct (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)

open Aj05 (cut law bell)

lemma cut_point {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (s t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (s * (distinct (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ)) -
      phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))‖ ≤
      2 * max |s| |t| * (p_rest X (As05.Z w) + p_rest X (As05.Z w + 1)) := by
  refine (p_phase _ _).trans ?_
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
  have h' := p_rest_nn X hP (p_in X hx hw).2
  rw [abs_mul,abs_mul,mul_add]
  have he : |(distinct (As05.Z w) : ℝ) - small X (As05.Z w)| ≤ p_rest X (As05.Z w) := by
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr (small_le X (As05.in_S.mp hw).2.1)))]
    exact sub_le_sub (Nat.cast_le.mpr (le_total _)) le_rfl
  change |s| * |(distinct (As05.Z w) : ℝ) - small X (As05.Z w)| +
    |t| * |p_rest X (As05.Z w + 1)| ≤ _
  rw [abs_of_nonneg h']
  exact add_le_add (mul_le_mul (le_max_left _ _) he (abs_nonneg _) (by positivity))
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
open As05
open Aj05.Large (lower large_log large_scales)

lemma phase_sum (s t : ℝ) {z : G} (h0 : z ≠ 0) (h1 : z+1 ≠ 0) :
    phase (s * (distinct z : ℝ) + t * (omega (z+1) : ℝ)) = H s z * F t (z+1) := by
  rw [H,ite_eq_right h0,F,ite_eq_right h1,phase,phase,phase,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_corr (X : ℕ) (s t : ℝ) :
    cf X s t = corr X (H s) (F t) 1 1 0 / ((As05.S X).card : ℂ) := by
  unfold cf corr
  refine congrArg (fun c : ℂ => c / ((As05.S X).card : ℂ)) ?_
  rw [show coset (X : ℝ) 1 0 = disk X by simp [coset],
    As05.S_sum X (fun z => H s z * F t (z+1)) (by simp [H,F]) (by simp [H,F])]
  refine sum_congr rfl ?_
  intro w hw
  exact phase_sum s t (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2

lemma cf_swap {X : ℝ} (hx : 1 ≤ X) (s t : ℝ) :
    ‖corr X (H s) (F t) 1 1 0 - corr X (F t) (H s) (-1) 1 0‖ ≤ 200 * √X := by
  let f : G → ℂ := fun z => F t z * H s (z + -1)
  have hf : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    dsimp [f]
    rw [norm_mul]
    simpa using mul_le_mul ((F_B t).2.1 z) ((H_B s).2.1 (z + -1)) (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hx
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hs := disk_translate (zero_le_one.trans hx) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : G) : f (1+z) = H s z * F t (z+1) := by
    simp [f,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,f] using hs

lemma bound (hall : As05.AsDiskAll) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      ∀ f g : G → ℂ, B f → B g → U f 0 → D X (log X) X X f 0 = D X (log X) X X (F u) 0 →
      (V X)^(-7/16:ℝ) ≤ |u| → ∀ η : G, N η = 1 →
        ‖corr X f g η 1 0‖ ≤ K * X / (V X)^2 := by
  obtain ⟨c,hc,hsep⟩ := lower
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u hu f g hf hg hj he hu' η hη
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
    hj hq hs' η 1 hη.ge (hη.le.trans hL1) one_ne_zero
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
  have hb : ‖corr X (H s) (F t) 1 1 0‖ ≤ K * X / (V X)^2 + 200 * √(X:ℝ) := by
    rcases le_max_iff.mp hu with h|h
    · exact (hB s hs _ _ (H_B s) (F_B t) (H_U s) (H_D s _ _ _ _) h 1 N_one).trans (le_add_of_nonneg_right (by positivity))
    · rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (Large.cf_swap hx' s t) (hB t ht _ _ (F_B t) (H_B s) (F_U t) rfl h (-1) (by simp)))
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

open Real MeasureTheory Filter Finset
namespace MixedAJ.Inversion
open Aj05 (bell)
open Aj05.Inversion (factor cost osc product osc_cont product_cont osc_norm bell_joint_tail
  tr_bound tr_product tr tr_sub)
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

def first (w : ℤ × ℤ) : ℤ := (distinct (As05.Z w) : ℤ)
def second (w : ℤ × ℤ) : ℤ := (omega ⟨w.1+1,w.2⟩ : ℤ)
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

end MixedAJ.Inversion

open Aj05Aux (V)

theorem Conjectures.Goldbach.Anon05JointDistinctTotalV2 : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    let G := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ G (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  classical
  obtain ⟨H,hH,hhigh⟩ := MixedAJ.large Conjectures.Goldbach.Ogp05DiskAll
  obtain ⟨L,hL,hlow⟩ := MixedAJ.central
  obtain ⟨D,hD,hgauss⟩ := Aj05.Inversion.bell_joint
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ i j : ℤ,
      |MixedAJ.Inversion.prob X i j - Aj05.Inversion.joint (V X) i j| ≤
        (2*(H+Aj05.Inversion.cost)+L/π^2+D)/(V X)^(9/8:ℝ) := by
    filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3 i j
    exact Aj05.Inversion.join_bounds hH hD h3 _ (MixedAJ.Inversion.local_bound hH h3 h1 h2 i j)
      (hgauss _ h3 i j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hc : 0 ≤ Aj05.Inversion.cost := by unfold Aj05.Inversion.cost; positivity
  exact ⟨2*(H+Aj05.Inversion.cost)+L/π^2+D,by positivity,N,hN⟩
