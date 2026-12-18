import Conjectures.TriangleLogSaving.Am124.HalfKernel
import Mathlib.NumberTheory.Chebyshev
namespace HalfJump
open MeasureTheory Set Filter
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem center_nonzero : riemannZeta (1/2) ≠ 0 := by
  let s : ℂ := 1/2
  have hs : s.re = 1/2 := by norm_num [s]
  have h := riemannZeta_eq_eulerMaclaurin_of_re_pos (s:=s) (by rw [hs];norm_num)
    (by norm_num [s])
  let f (u : ℝ) := (sawtooth u:ℂ) * (u:ℂ)^(-s-1)
  have h₁ : ∀ᵐ u ∂(volume.restrict (Ioi (1:ℝ))), ‖f u‖ ≤ u^(-(3/2):ℝ) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro u hu
    have hu₀ := zero_lt_one.trans (show 1 < u from hu)
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu₀,show (-s-1).re = -(3/2) by
        rw [Complex.sub_re,Complex.neg_re,Complex.one_re,hs];ring]
    exact mul_le_of_le_one_left (by positivity) ((sawtooth_abs_le u).trans (by norm_num))
  have h₂ : ‖∫ u in Ioi (1:ℝ), f u‖ ≤ 2 := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one) h₁).trans ?_
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one]
    norm_num
  change riemannZeta s = 1/(s-1) + 1/2 - s * ∫ u in Ioi (1:ℝ), f u at h
  intro he
  rw [show riemannZeta s = 0 from he,show 1/(s-1) + 1/2 = -(3/2) by unfold s;norm_num] at h
  have hh : (∫ u in Ioi (1:ℝ), f u) = -3 := by
    unfold s at h
    linear_combination 2 * h
  rw [hh] at h₂
  norm_num at h₂

end
end HalfJump


namespace HalfJump
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
noncomputable section

theorem point_re (y : ℝ) : (point y).re = 1/2 := by norm_num [point,Complex.mul_re]
theorem point_im (y : ℝ) : (point y).im = y := by norm_num [point,Complex.mul_im]

theorem point_eta {w : ℂ} (hw : w.re = 1/2) : point w.im = w := by
  apply Complex.ext <;> simp [point_re,point_im,hw]

theorem ord_pos_iff (y : ℝ) : 0 < ord y ↔ point y ∈ CriticalStripZeros := by
  rw [mem_criticalStripZeros,point_re]
  simp only [show 0 < (1/2:ℝ) by norm_num,show (1/2:ℝ) < 1 by norm_num,and_true]
  constructor
  · exact fun h => apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  intro h
  have hx : xi ≠ 0 := by
    intro he
    have hv := congrFun he 0
    rw [xi_zero] at hv
    norm_num at hv
  have htop := analyticOrderAt_ne_top_of_differentiable_ne_zero differentiable_xi hx (point y)
  have ha : AnalyticAt ℂ xi (point y) := analyticOnNhd_xi _ trivial
  have h0 : xi (point y) = 0 := by
    have hh : point y ∈ CriticalStripZeros := ⟨h,by rw [point_re]; norm_num,
      by rw [point_re]; norm_num⟩
    rw [criticalStripZeros_eq_xi_zeros] at hh
    exact hh
  have hn := ha.analyticOrderAt_ne_zero.mpr h0
  rw [←Nat.cast_analyticOrderNatAt htop] at hn
  have hN : 0 < analyticOrderNatAt xi (point y) := by
    exact Nat.pos_of_ne_zero (fun he => hn (by simp [he]))
  unfold ord
  rw [analyticOrderNatAt_riemannZeta_eq_xi (by rw [point_re]; norm_num)
    (by rw [point_re]; norm_num)]
  exact hN

theorem finite_complex_window (H : ℝ) :
    {ρ : CriticalStripZeros | |(ρ:ℂ).im| ≤ H}.Finite := by
  have hs : {ρ : ℂ | ρ ∈ CriticalStripZeros ∧ |ρ.im| ≤ H}.Finite :=
    (criticalStripZeros_strip_finite (-H) H).subset (fun ρ h =>
      ⟨h.1,(abs_le.mp h.2).1,(abs_le.mp h.2).2⟩)
  exact (hs.preimage Subtype.val_injective.injOn).subset (fun ρ h => ⟨ρ.property,h⟩)

def complexWindow (H : ℝ) : Finset CriticalStripZeros := (finite_complex_window H).toFinset

def posPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => 0 < (ρ:ℂ).im)

def negPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im < 0)

def centerPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im = 0)

noncomputable def imEmbedding (hRH : RiemannHypothesis) : CriticalStripZeros ↪ ℝ :=
  ⟨fun ρ => (ρ:ℂ).im,fun a b h => by
    apply Subtype.ext
    exact Complex.ext ((strip_re hRH a.property).trans (strip_re hRH b.property).symm) h⟩

def positiveOrdinates (hRH : RiemannHypothesis) (H : ℝ) : Finset ℝ :=
  (posPart H).map (imEmbedding hRH)

theorem positiveOrdinates_spec (hRH : RiemannHypothesis) (H y : ℝ) :
    y ∈ positiveOrdinates hRH H ↔ y ∈ Ioc 0 H ∧ 0 < ord y := by
  unfold positiveOrdinates
  rw [Finset.mem_map]
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    have hp := (Finset.mem_filter.mp hρ).2
    have hw : |(ρ:ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
    change ((ρ:ℂ).im ∈ Ioc 0 H) ∧ 0 < ord (ρ:ℂ).im
    refine ⟨⟨hp,(le_abs_self _).trans hw⟩,(ord_pos_iff _).mpr ?_⟩
    rw [point_eta (strip_re hRH ρ.property)]
    exact ρ.property
  · rintro ⟨hy,ho⟩
    have hρ := (ord_pos_iff y).mp ho
    let ρ : CriticalStripZeros := ⟨point y,hρ⟩
    have hi : (ρ:ℂ).im = y := point_im y
    refine ⟨ρ,Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_,?_⟩,hi⟩
    · change |(ρ:ℂ).im| ≤ H
      rw [hi,abs_of_pos hy.1]
      exact hy.2
    · exact hi.symm ▸ hy.1

def conjugateRoot (ρ : CriticalStripZeros) : CriticalStripZeros :=
  ⟨star (ρ:ℂ),star_mem_criticalStripZeros ρ.property⟩

theorem conjugateRoot_involutive : Function.Involutive conjugateRoot := by
  intro ρ
  apply Subtype.ext
  exact star_star (ρ:ℂ)

theorem conjugateRoot_im (ρ : CriticalStripZeros) :
    (conjugateRoot ρ:ℂ).im = -(ρ:ℂ).im := Complex.conj_im _

theorem conjugateRoot_mem_neg {H : ℝ} {ρ : CriticalStripZeros} :
    conjugateRoot ρ ∈ negPart H ↔ ρ ∈ posPart H := by
  unfold posPart negPart complexWindow
  rw [Finset.mem_filter,Finset.mem_filter,(finite_complex_window H).mem_toFinset,
    (finite_complex_window H).mem_toFinset]
  change (|(conjugateRoot ρ:ℂ).im| ≤ H ∧ (conjugateRoot ρ:ℂ).im < 0) ↔
    (|(ρ:ℂ).im| ≤ H ∧ 0 < (ρ:ℂ).im)
  rw [conjugateRoot_im,abs_neg,neg_lt_zero]

def mult (ρ : CriticalStripZeros) : ℕ := analyticOrderNatAt riemannZeta (ρ:ℂ)

theorem conjugateRoot_mult (ρ : CriticalStripZeros) : mult (conjugateRoot ρ) = mult ρ :=
  analyticOrderNatAt_riemannZeta_star ρ.property.2.1 ρ.property.2.2

theorem complexWindow_split (H : ℝ) (F : CriticalStripZeros → ℝ) :
    ∑ ρ ∈ complexWindow H, F ρ =
      (∑ ρ ∈ posPart H, F ρ)+(∑ ρ ∈ negPart H, F ρ)+(∑ ρ ∈ centerPart H, F ρ) := by
  classical
  have hP := Finset.sum_filter_add_sum_filter_not (complexWindow H) (fun ρ : CriticalStripZeros =>
    0 < (ρ:ℂ).im) F
  have hN := Finset.sum_filter_add_sum_filter_not
    ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im))
    (fun ρ => (ρ:ℂ).im < 0) F
  have eN : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => (ρ:ℂ).im < 0) = negPart H := by
    ext ρ
    simp only [negPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,hn⟩; exact ⟨h,hn⟩
    · rintro ⟨h,hn⟩; exact ⟨⟨h,by linarith⟩,hn⟩
  have eC : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => ¬ (ρ:ℂ).im < 0) = centerPart H := by
    ext ρ
    simp only [centerPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,h1⟩,h2⟩; exact ⟨h,by linarith⟩
    · rintro ⟨h,h1⟩; exact ⟨⟨h,by rw [h1]; norm_num⟩,by rw [h1]; norm_num⟩
  rw [eN,eC] at hN
  change (∑ i ∈ posPart H, F i) + _ = _ at hP
  linarith only [hP,hN]

theorem finite_num_window (Z : ZetaZeroEnumeration) (H : ℝ) :
    {n | |(Z.zero n).im| ≤ H}.Finite := by
  apply (Z.finite_norm_le (H+1)).subset
  intro n hn
  have hr := (mem_criticalStripZeros.mp (Z.mem_strip n)).2
  have hh := Complex.norm_le_abs_re_add_abs_im (Z.zero n)
  rw [abs_of_pos hr.1] at hh
  change |(Z.zero n).im| ≤ H at hn
  exact hh.trans (by linarith [hr.2])


theorem center_empty (rh : RiemannHypothesis) (H : ℝ) : centerPart H = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro r hr
  have hi : (r:ℂ).im = 0 := (Finset.mem_filter.mp hr).2
  have he := point_eta (strip_re rh r.property)
  rw [hi,show point 0 = 1/2 by simp [point]] at he
  apply center_nonzero
  rw [he]
  exact r.property.1

theorem cut_summable (Z : ZetaZeroEnumeration) (x H : ℝ) :
    Summable (fun n => cut x H (Z.zero n)) := by
  classical
  let B := (finite_num_window Z H).toFinset
  exact (hasSum_sum_of_ne_finset_zero (s:=B) (f:=fun n => cut x H (Z.zero n))
    (fun n hn => ite_eq_right (fun hm =>
      hn ((finite_num_window Z H).mem_toFinset.mpr hm)))).summable

theorem cut_total (Z : ZetaZeroEnumeration) (x H : ℝ) :
    (∑' n, cut x H (Z.zero n)) =
      ∑ r ∈ complexWindow H, (mult r:ℂ) * (x:ℂ)^(r:ℂ) / (r:ℂ) := by
  have hs := (Z.hasSum_distinct (f:=cut x H) (cut_summable Z x H).hasSum).tsum_eq
  rw [tsum_eq_sum (s:=complexWindow H) (fun r hr => by
      have hc : ¬ |(r:ℂ).im| ≤ H := fun ht => hr ((finite_complex_window H).mem_toFinset.mpr ht)
      simp [cut,hc])] at hs
  rw [←hs]
  apply Finset.sum_congr rfl
  intro r hr
  have h : |(r:ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp hr
  rw [cut,ite_eq_left h,mul_div_assoc]
  rfl

end
end HalfJump

namespace HalfJump
open Filter Set
open scoped ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem cut_real (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 0 < x)
    (T : ℝ) :
    (∑' n, cut x T (Z.zero n)).re = 2*(spec x (positiveOrdinates rh T)).re := by
  let F (r : CriticalStripZeros) := ((mult r:ℂ) * (x:ℂ)^(r:ℂ) / (r:ℂ)).re
  have he (r : CriticalStripZeros) : F (conjugateRoot r) = F r := by
    unfold F
    rw [conjugateRoot_mult]
    change ((mult r:ℂ) * (x:ℂ)^(conj (r:ℂ)) / conj (r:ℂ)).re = _
    have hc : (x:ℂ)^conj (r:ℂ) = conj ((x:ℂ)^(r:ℂ)) := by
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ←Complex.exp_conj,map_mul,←Complex.ofReal_log hx.le,Complex.conj_ofReal]
    rw [hc,←show conj (mult r:ℂ) = (mult r:ℂ) by simp,←map_mul,←map_div₀,Complex.conj_re]
    simp
  have neg : (∑ r ∈ negPart T, F r) = ∑ r ∈ posPart T, F r := by
    symm
    refine Finset.sum_bij (fun r _ => conjugateRoot r)
      (fun r hr => conjugateRoot_mem_neg.mpr hr)
      (fun a _ b _ h => conjugateRoot_involutive.injective h) ?_ (fun r _ => (he r).symm)
    intro r hr
    refine ⟨conjugateRoot r,conjugateRoot_mem_neg.mp ?_,conjugateRoot_involutive r⟩
    rwa [conjugateRoot_involutive]
  have pos : (spec x (positiveOrdinates rh T)).re = ∑ r ∈ posPart T, F r := by
    rw [spec,positiveOrdinates,Finset.sum_map,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r _
    change ((ord (r:ℂ).im:ℂ)*(x:ℂ)^point (r:ℂ).im / point (r:ℂ).im).re = _
    rw [ord,point_eta (strip_re rh r.property)]
    rfl
  rw [cut_total,Complex.re_sum,pos]
  change (∑ r ∈ complexWindow T, F r) = _
  rw [complexWindow_split,neg,center_empty rh,Finset.sum_empty]
  ring

theorem zero_single {x c T : ℝ} (hx : 2 ≤ x) (hc : 1 < c) (hT : 0 ≤ T)
    {w : ℂ} (hw : w.re = 1/2) :
    ‖K x c T w - cut x T w‖ ≤ (162*x^c) * errWeight T w.im := by
  have hb := J_bound (c:=c) hx hT w (by linarith)
  have hw' : 1/2 ≤ ‖w‖ := by rw [←hw]; exact (le_abs_self w.re).trans (Complex.abs_re_le_norm _)
  have hw₀ : 0 < ‖w‖ := by linarith
  have hy : 1+abs w.im ≤ 3*‖w‖ := by linarith [Complex.abs_im_le_norm w]
  have he : cut x T w = (if |w.im| ≤ T then (x:ℂ)^w else 0) / w := by
    unfold cut
    split <;> simp
  rw [K,he,←sub_div,norm_div,errWeight]
  apply (div_le_div_of_nonneg_right hb hw₀.le).trans
  have hx' : 0 < x := by linarith
  field_simp
  linarith

theorem zero_sum {C T x c : ℝ} (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (hx : 2 ≤ x) (hc : 1 < c) (hT : 0 ≤ T)
    (hK : Summable (fun n => K x c T (Z.zero n)))
    (hs : Summable (fun n => errWeight T (Z.zero n).im))
    (hb : (∑' n, errWeight T (Z.zero n).im) ≤ C) :
    |(∑' n, K x c T (Z.zero n)).re - 2*(spec x (positiveOrdinates rh T)).re| ≤
    (162*x^c)*C := by
  let g := fun n => K x c T (Z.zero n) - cut x T (Z.zero n)
  have hx' : 0 < x := by linarith
  have hg (n : ℕ) : ‖g n‖ ≤ (162*x^c)*errWeight T (Z.zero n).im :=
    zero_single hx hc hT (strip_re rh (Z.mem_strip n))
  have hn := (hs.mul_left (162*x^c)).of_nonneg_of_le (fun _ => norm_nonneg _) hg
  rw [←cut_real rh Z hx',←Complex.sub_re,←hK.tsum_sub (cut_summable Z x T)]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hg (hs.mul_left _)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end
end HalfJump

namespace HalfJump
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
noncomputable section

theorem budget_cap {N : ℕ} (hN : 4 ≤ N) : 3/(N:ℝ) ≤ 3*budget N := by
  have h := logN hN
  unfold budget
  field_simp
  nlinarith

theorem arch_term {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    |(perronKernel x (abscissa N) ((N:ℝ)^2)*(-(arch:ℂ))).re + arch| ≤
      3*abs arch*budget N := by
  let k := perronKernel x (abscissa N) ((N:ℝ)^2)
  have h : ‖(k-1)*(-(arch:ℂ))‖ ≤ 3*abs arch*budget N := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right ((origin_pole hN hx hxN).trans (budget_cap hN))
      (abs_nonneg _)).trans
    exact le_of_eq (by ring)
  have hi := (Complex.abs_re_le_norm _).trans h
  rw [sub_mul,one_mul,sub_neg_eq_add,Complex.add_re,Complex.ofReal_re] at hi
  exact hi

theorem transfer_zeros (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N)
    {C : ℝ} (hc : 0 < C)
    (hK : Summable (fun n => K x (abscissa N) ((N:ℝ)^2) (Z.zero n)))
    (hs : Summable (fun n => errWeight ((N:ℝ)^2) (Z.zero n).im))
    (hb : (∑' n, errWeight ((N:ℝ)^2) (Z.zero n).im) ≤ C*(Real.log N)^2/(N:ℝ)^2) :
    |(∑' n, K x (abscissa N) ((N:ℝ)^2) (Z.zero n)).re -
      2*(spec x (positiveOrdinates rh ((N:ℝ)^2))).re| ≤ (486*C)*budget N := by
  have h := zero_sum rh Z (by exact_mod_cast hx : (2:ℝ) ≤ x) (abs_pos hN)
    (sq_nonneg (N:ℝ)) hK hs hb
  apply h.trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_le hN hx hxN) (by norm_num : (0:ℝ) ≤ 162))
    (show 0 ≤ C*(Real.log N)^2/(N:ℝ)^2 by positivity)).trans
  unfold budget
  exact le_of_eq (by field_simp;ring)

theorem explicit_formula (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ∃ Γ : Finset ℝ,
    (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 ((N:ℝ)^2) ∧ 0 < ord y) ∧
    ∀ x : ℕ, 2 ≤ x → x ≤ N → N ≤ 2*x →
      |midway x - x + 2*(spec x Γ).re + arch| ≤ C*budget N := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨D,hD,hd⟩ := density Z
  obtain ⟨B,hB,hb⟩ := perron
  refine ⟨B + 3*abs arch + 3 + 486*D + 31,by positivity,?_⟩
  intro N hN
  let T := (N:ℝ)^2
  refine ⟨positiveOrdinates rh T,positiveOrdinates_spec rh T,?_⟩
  intro x hx hxN hx'
  obtain ⟨hs,he⟩ := hd N hN
  obtain ⟨hz,ht,hv⟩ := vertical_eq rh Z hN hx
  have hA := arch_term hN hx hxN
  have hZ := transfer_zeros rh Z hN hx hxN hD hz hs he
  have hP := (Complex.abs_re_le_norm _).trans (hb N x hN hx hxN)
  have hK := (Complex.abs_re_le_norm _).trans ((one_pole hN hx hxN).trans (budget_cap hN))
  have hT := (Complex.abs_re_le_norm _).trans (trivial_sum hN hx hxN hx' ht)
  rw [hv,Complex.sub_re,Complex.ofReal_re,Complex.sub_re,Complex.sub_re,Complex.add_re] at hP
  rw [Complex.sub_re,Complex.natCast_re] at hK
  dsimp only [T]
  rw [abs_le] at hA hP hZ hK hT ⊢
  constructor <;> linarith only [hA.1,hA.2,hP.1,hP.2,hZ.1,hZ.2,hK.1,hK.2,hT.1,hT.2]

end
end HalfJump

namespace HalfJump
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def z (n : ℕ) := Λ n - 1

def S (N : ℕ) := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b

def I (N : ℕ) := Icc 1 (N/2)

def B (N : ℕ) := ∑ n ∈ I N, z n

def jump (N : ℕ) := ∑ n ∈ I N, z n * Λ (N-n)

def row (N a b : ℕ) := if a+b ≤ N then z a*z b else 0

theorem row_symm (N a b : ℕ) : row N a b = row N b a := by
  rw [row,row,Nat.add_comm,mul_comm]

theorem row_sum (N a : ℕ) : (∑ b ∈ Icc 1 N, row N a b) =
    ∑ b ∈ Icc 1 (N-a), z a*z b := by
  unfold row
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp only [mem_filter,mem_Icc]
  omega

theorem row_half (N : ℕ) :
    (∑ a ∈ I N, ∑ b ∈ Icc 1 N, row N a b) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a ≤ N/2 then row N a b else 0 := by
  have he : I N = (Icc 1 N).filter (fun a => a ≤ N/2) := by
    ext a
    simp only [I,mem_filter,mem_Icc]
    omega
  rw [he,sum_filter]
  refine sum_congr rfl ?_
  intro a _
  by_cases h : a ≤ N/2 <;> simp [h]

theorem row_square (N : ℕ) :
    B N ^ 2 = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      if a ≤ N/2 ∧ b ≤ N/2 then z a*z b else 0 := by
  have he : I N = (Icc 1 N).filter (fun a => a ≤ N/2) := by
    ext a
    simp only [I,mem_filter,mem_Icc]
    omega
  rw [B,pow_two,sum_mul,he,sum_filter]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,sum_filter]
  by_cases h : a ≤ N/2 <;> simp [h]

theorem triangle (N : ℕ) : S N + B N ^ 2 =
    2 * (∑ a ∈ I N, z a * ∑ b ∈ Icc 1 (N-a), z b) := by
  have he (a : ℕ) : z a * (∑ b ∈ Icc 1 (N-a), z b) = (∑ b ∈ Icc 1 N, row N a b) := by
    rw [mul_sum,row_sum]
  unfold S
  simp_rw [he,←row_sum]
  rw [row_square,row_half,two_mul]
  conv => rhs; arg 2; rw [sum_comm]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [row_symm N b a]
  unfold row
  split_ifs <;> first | omega | ring

theorem max_first (N : ℕ) :
    (∑ n ∈ I N, |z n|) ≤ (Real.log 4 + 5)*N := by
  have hp : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hb := Chebyshev.psi_le_const_mul_self (x:=((N/2:ℕ):ℝ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast,show Ioc 0 (N/2) = I N by
      ext n;simp only [I,mem_Ioc,mem_Icc];omega] at hb
  calc
    _ ≤ ∑ n ∈ I N, (Λ n + 1) := by
      apply sum_le_sum
      intro n _
      have h := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
      unfold z
      rw [abs_le]
      constructor <;> linarith
    _ ≤ (Real.log 4 + 5)*((N/2:ℕ):ℝ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
        show (I N).card = N/2 by simp [I]]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self N 2) (by positivity)

theorem z_mass (x : ℕ) :
    (∑ n ∈ Icc 1 x, z n) = midway x - x + Λ x/2 := by
  unfold z midway
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  ring

end
end HalfJump

namespace HalfJump
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def e (u : ℝ) := Complex.exp (Complex.I*u)

def P (N : ℕ) (y : ℝ) := ∑ n ∈ I N,
  (z n:ℂ)*(Real.sqrt (N-n:ℕ):ℂ)*e (y*Real.log (N-n:ℕ))

def A (N : ℕ) (Γ : Finset ℝ) := ∑ y ∈ Γ, (ord y:ℂ)*P N y/point y

theorem point_pow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x:ℂ)^point y = (Real.sqrt x:ℂ)*e (y*Real.log x) := by
  rw [point,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hx.le,e]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (Complex.I*y),
    ←Complex.ofReal_log hx.le]
  congr 2
  ring

theorem A_sum (N : ℕ) (Γ : Finset ℝ) : (A N Γ).re =
    ∑ n ∈ I N, z n * (spec (N-n:ℕ) Γ).re := by
  have he : A N Γ = ∑ n ∈ I N, (z n:ℂ)*spec (N-n:ℕ) Γ := by
    unfold A P spec
    simp_rw [mul_sum,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    have hr := mem_Icc.mp hn
    have hx : (0:ℝ) < (N-n:ℕ) := by exact_mod_cast (show 0 < N-n by omega)
    apply sum_congr rfl
    intro y _
    rw [point_pow hx]
    ring
  rw [he,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def R (N : ℕ) (Γ : Finset ℝ) (n : ℕ) :=
  midway (N-n) - (N-n:ℕ) + 2*(spec (N-n:ℕ) Γ).re + arch

theorem combined (N : ℕ) (Γ : Finset ℝ) :
    S N + B N ^ 2 + 4*(A N Γ).re - jump N + 2*arch*B N =
    2 * ∑ n ∈ I N, z n * R N Γ n := by
  rw [triangle,A_sum,jump,B,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [z_mass,R]
  ring

theorem complete (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 ((N:ℝ)^2) ∧ 0 < ord y) ∧
      |S N + B N ^ 2 + 4*(A N Γ).re - jump N + 2*arch*B N| ≤ C*(Real.log N)^2 := by
  obtain ⟨C,hC,h⟩ := explicit_formula rh
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  refine ⟨2*(Real.log 4+5)*C,by positivity,?_⟩
  intro N hN
  obtain ⟨Γ,hΓ,hr⟩ := h N hN
  refine ⟨Γ,hΓ,?_⟩
  rw [combined,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he (n : ℕ) (hn : n ∈ I N) : |z n * R N Γ n| ≤ |z n| * (C*budget N) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact hr (N-n) (by omega) (by omega) (by omega)
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  rw [←sum_mul] at hsum
  have hu := hsum.trans (mul_le_mul_of_nonneg_right (max_first N)
    (show 0 ≤ C * budget N by unfold budget;positivity))
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold budget
  exact le_of_eq (by field_simp)

end
end HalfJump
