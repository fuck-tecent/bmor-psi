import Conjectures.TriangleLogSaving.SM24.Spec
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section
namespace Mesh24
open Complex Filter Finset

def spectral (z : ℂ) := 1/2 + I*z

def backLine : ℂ ↪ ℂ where
  toFun s := (s-1/2) * (-I)
  inj' := by
    intro x y h
    have e : x - 1/2 = y - 1/2 := mul_right_cancel₀ (neg_ne_zero.mpr I_ne_zero) h
    exact sub_left_injective e

lemma backLine_spectral (z : ℂ) : backLine (spectral z) = z := by
  change (1/2+I*z-1/2)*(-I) = z
  rw [add_sub_cancel_left, mul_comm I, mul_assoc, mul_neg, I_mul_I]
  simp

lemma spectral_backLine (s : ℂ) : spectral (backLine s) = s := by
  change 1/2+I*((s-1/2)*(-I)) = s
  rw [mul_left_comm, mul_neg, I_mul_I]
  ring

lemma spectral_coords (z : ℂ) :
    (spectral z).re = 1/2-z.im ∧ (spectral z).im = z.re := by
  simp [spectral, sub_eq_add_neg]

lemma zeta_analytic_left : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s.re < 1} := by
  have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  intro s hs
  apply hd.analyticAt
  apply isOpen_ne.mem_nhds
  intro he
  subst s
  exact (lt_irrefl (1:ℝ)) hs

lemma zeta_order_pos (s : ℂ) (hs : s.re < 1) (hz : riemannZeta s = 0) :
    1 ≤ analyticOrderNatAt riemannZeta s := by
  have hn : analyticOrderAt riemannZeta 0 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [riemannZeta_zero]; norm_num))]
    simp
  have hfin := zeta_analytic_left.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_lt 1).isPreconnected (x := 0) (y := s) (by simp) hs hn
  apply Nat.one_le_iff_ne_zero.mpr
  intro he
  have hcast := Nat.cast_analyticOrderNatAt hfin
  rw [he, Nat.cast_zero] at hcast
  exact (zeta_analytic_left s hs).analyticOrderAt_ne_zero.mpr hz hcast.symm

lemma order_spectral (E : ℂ → ℂ) (z : ℂ) (ha : AnalyticAt ℂ E z) (hne : E z ≠ 0)
    (hs : (spectral z).re < 1) :
    analyticOrderNatAt (fun w => E w*riemannZeta (spectral w)) z =
      analyticOrderNatAt riemannZeta (spectral z) := by
  have hA : AnalyticAt ℂ spectral z := by unfold spectral; fun_prop
  have hD : deriv spectral z ≠ 0 := by
    have hd : HasDerivAt spectral I z := by
      unfold spectral
      simpa only [mul_one] using (((hasDerivAt_id' z).const_mul I).const_add (1/2:ℂ))
    exact hd.deriv.symm ▸ I_ne_zero
  have hg : AnalyticAt ℂ (riemannZeta ∘ spectral) z :=
    (zeta_analytic_left _ hs).comp hA
  unfold analyticOrderNatAt
  change (analyticOrderAt (fun w => E w*(riemannZeta ∘ spectral) w) z).toNat = _
  rw [analyticOrderAt_fun_mul ha hg, ha.analyticOrderAt_eq_zero.mpr hne, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hA hD]

private def countMain (x : ℝ) :=
  (x/(2*Real.pi))*Real.log (x/(2*Real.pi*Real.exp 1))+7/8

set_option maxHeartbeats 800000 in
private lemma count_increment (c : ℝ) (hc : 100 ≤ c) :
    countMain (c+8) - countMain (c-8) ≤ 16*(Real.log c+1)+16 := by
  let D := 2*Real.pi*Real.exp 1
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hπ (Real.one_le_exp_iff.mpr (by norm_num))
  have ht : 0 < c-8 := by linarith
  have hu : 0 < c+8 := by linarith
  have hc' : 0 < c := by linarith
  have hlog : Real.log (c+8) ≤ Real.log c + 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu hc')
    rw [Real.log_div hu.ne' hc'.ne'] at h
    have : (c+8)/c ≤ 2 := (div_le_iff₀ hc').2 (by linarith)
    linarith
  have hlog' : Real.log ((c+8)/D) ≤ Real.log c + 1 := by
    rw [Real.log_div hu.ne' (by linarith : D ≠ 0)]
    linarith [Real.log_nonneg hd]
  have hinc := Real.log_le_sub_one_of_pos (div_pos hu ht)
  rw [Real.log_div hu.ne' ht.ne'] at hinc
  have hs : (c-8)*(Real.log ((c+8)/D) - Real.log ((c-8)/D)) ≤ 16 := by
    rw [Real.log_div hu.ne' (by linarith : D ≠ 0),Real.log_div ht.ne' (by linarith : D ≠ 0),
      sub_sub_sub_cancel_right]
    apply le_trans (mul_le_mul_of_nonneg_left hinc ht.le)
    rw [mul_sub,mul_div_cancel₀ _ ht.ne']
    linarith
  have hnum : (c+8)*Real.log ((c+8)/D) - (c-8)*Real.log ((c-8)/D) ≤
      16*(Real.log c+1)+16 := by
    nlinarith only [hs,hlog']
  unfold countMain
  rw [add_sub_add_right_eq_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  apply (div_le_iff₀ (by linarith : 0 < 2 * Real.pi)).mpr
  exact hnum.trans (le_mul_of_one_le_right (by linarith [Real.log_nonneg (by linarith : 1 ≤ c)]) hπ)

set_option maxHeartbeats 800000 in
lemma zeta_count_box (q c : ℝ) (hq : 1 ≤ q) (hlog : Real.log c ≤ 2*q^16+5)
    (hc : 100 ≤ c) :
    ∃ S : Finset ℂ,
      (∀ s : ℂ, s ∈ S ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im-c| ≤ 7 ∧
        |1/2-s.re| ≤ 1/10000 ∧ riemannZeta s = 0) ∧
      (∑ s ∈ S, (analyticOrderNatAt riemannZeta s : ℝ)) ≤ 1000*q^16 := by
  classical
  obtain ⟨A, ha, hA⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (c-8) (by linarith)
  obtain ⟨B, hb, hB⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (c+8) (by linarith)
  have hs : A ⊆ B := by
    intro s h
    obtain ⟨h1,h2,h3,h4,h5⟩ := (ha s).mp h
    exact (hb s).mpr ⟨h1,h2,h3,by linarith,h5⟩
  let S := (B \ A).filter (fun s => |s.im-c| ≤ 7 ∧ |1/2-s.re| ≤ 1/10000)
  refine ⟨S,?_,?_⟩
  · intro s
    simp only [S, mem_filter, Finset.mem_sdiff, hb, ha]
    constructor
    · rintro ⟨⟨⟨h1,h2,_,_,h5⟩,_⟩,h6,h7⟩
      exact ⟨h1,h2,h6,h7,h5⟩
    · rintro ⟨h1,h2,h6,h7,h5⟩
      refine ⟨⟨⟨h1,h2,?_,?_,h5⟩,?_⟩,h6,h7⟩
      · linarith [(abs_le.mp h6).1]
      · linarith [(abs_le.mp h6).2]
      · rintro ⟨_,_,_,h,_⟩
        linarith [(abs_le.mp h6).1]
  · have hsub : S ⊆ B \ A := filter_subset _ _
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f := fun s =>
      (analyticOrderNatAt riemannZeta s : ℝ)) hsub (by intros; positivity))
    have hincr := count_increment c hc
    have hl : Real.log (c-8) ≤ Real.log c := Real.log_le_log (by linarith) (by linarith)
    have hh : Real.log (c+8) ≤ Real.log c + 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < c+8) (by linarith : 0<c))
      rw [Real.log_div (by linarith : c+8≠0) (by linarith : c≠0)] at h
      linarith [(div_le_iff₀ (by linarith : 0<c)).mpr (by linarith : c+8 ≤ 2*c)]
    have hadd := sum_sdiff (f := fun s => (analyticOrderNatAt riemannZeta s : ℝ)) hs
    push_cast at hA hB
    unfold countMain at hincr
    linarith only [hincr,hl,hh,hlog,hadd,(abs_le.mp hA).1,(abs_le.mp hB).2,
      one_le_pow₀ hq (n:=16)]

set_option maxHeartbeats 1000000 in
lemma counted_exp_factor (q c : ℝ) (hq : 1 ≤ q) (hlog : Real.log c ≤ 2*q^16+5)
    (hc : 100 ≤ c) (E : ℂ → ℂ) (hE : ∀ z : ℂ, |z.im| ≤ 1/10000 →
      AnalyticAt ℂ E z ∧ E z ≠ 0) :
    Counted q c (fun w => E w * riemannZeta (spectral w)) := by
  classical
  obtain ⟨S,hS,hb⟩ := zeta_count_box q c hq hlog hc
  refine ⟨S.map backLine, ?_, ?_, ?_⟩
  · intro z hz hi he
    obtain ⟨hr,him⟩ := spectral_coords z
    have hv : riemannZeta (spectral z) = 0 :=
      (mul_eq_zero.mp he).resolve_left (hE z hi).2
    refine mem_map.mpr ⟨spectral z, (hS _).mpr ?_,backLine_spectral z⟩
    rw [hr,him]
    obtain ⟨hn,hp⟩ := abs_le.mp hi
    exact ⟨by linarith,by linarith,hz,by rwa [sub_sub_cancel],hv⟩
  · rw [card_map]
    calc
      _ = ∑ _s ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ s ∈ S, (analyticOrderNatAt riemannZeta s : ℝ) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨_,h,_,_,he⟩ := (hS _).mp hs
        exact_mod_cast zeta_order_pos s h he
      _ ≤ _ := hb
  · rw [sum_map]
    apply le_trans _ hb
    apply sum_le_sum
    intro s hs
    obtain ⟨_,h,_,hd,_⟩ := (hS _).mp hs
    have hr := (spectral_coords (backLine s)).1
    rw [spectral_backLine] at hr
    have hi : |(backLine s).im| ≤ 1/10000 := by
      rwa [hr, sub_sub_cancel] at hd
    have h' : (spectral (backLine s)).re < 1 := by rwa [spectral_backLine]
    rw [order_spectral E _ (hE _ hi).1 (hE _ hi).2 h',spectral_backLine]

end Mesh24
