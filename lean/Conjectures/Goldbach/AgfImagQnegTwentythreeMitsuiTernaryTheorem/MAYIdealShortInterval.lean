import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CosetLograngeAp

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardIdealAnalytic

open NumberField Complex CMGold MaynardContinuation

variable (K : Type) [Field K] [NumberField K]

theorem pole_strip_growth {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ s : ℂ, 1-η ≤ s.re →
      AnalyticAt ℂ (poleRemoved K) s ∧ ∀ t : ℝ, ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv (poleRemoved K) s‖ ≤ B*(|t|+2)*(|t|+2)^ε ∧
        (1 < s.re → ‖dedekindZeta K s‖ ≤ B*(|t|+2)^ε * (1+1/‖s-1‖)) := by
  obtain ⟨δ,C,hδ,hδ',hC,hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  obtain ⟨A,hA,hbound⟩ := deriv_regularPart_small_power K hδ hδ' hC hcount hε hε'
  let V := A * 4^ε
  let B := 4*V + dedekindZeta_residue K
  have hr := dedekindZeta_residue_pos K
  have hV : 0 < V := by unfold V; positivity
  have hB : 0 < B := by unfold B; positivity
  have hBV : 4*V ≤ B := le_add_of_nonneg_right hr.le
  refine ⟨B,δ*ε/4,hB,by positivity,fun s hs => ?_⟩
  have hinside : 1 - δ < s.re := by linarith [mul_le_of_le_one_right hδ.le hε']
  have ha := analytic_regularPart K hδ' hC hcount s hinside
  refine ⟨((analyticAt_id.sub analyticAt_const).mul ha).add analyticAt_const, ?_⟩
  intro t ht
  let P := (|t|+2)^ε
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
  have hP0 := zero_lt_one.trans_le hP
  have huid : A * (‖s‖+2)^ε ≤ V * P := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht hε.le) hA.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity), ← mul_assoc]
  have h0 := (hbound s hs).1.trans huid
  have h1 := (hbound s hs).2.trans huid
  constructor
  · have hd : HasDerivAt (poleRemoved K)
        (1 * regularPart K s + (s-1) * deriv (regularPart K) s) s :=
      (((hasDerivAt_id' s).sub_const 1).mul ha.differentiableAt.hasDerivAt).add_const _
    rw [hd.deriv,one_mul]
    have hn := norm_sub_le s (1:ℂ)
    rw [norm_one] at hn
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ V*P + (‖s‖+1)*(V*P) := by
        rw [norm_mul]
        exact add_le_add h0 (mul_le_mul hn h1 (norm_nonneg _) (by positivity))
      _ = (‖s‖+2)*(V*P) := by ring
      _ ≤ (4*(|t|+2))*(V*P) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (4*V)*(|t|+2)*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBV (by positivity)) hP0.le
  · intro hs'
    rw [dedekindZeta_eq K hδ hδ' hC hcount hs']
    apply (norm_add_le _ _).trans
    rw [norm_div,Complex.norm_of_nonneg hr.le,mul_add,mul_one, ← mul_div_assoc,mul_one]
    have hbr : dedekindZeta_residue K ≤ B := le_add_of_nonneg_left (by positivity)
    exact add_le_add (h0.trans (mul_le_mul_of_nonneg_right (by linarith) hP0.le))
      (div_le_div_of_nonneg_right (hbr.trans (le_mul_of_one_le_right hB.le hP)) (norm_nonneg _))

private theorem zeta_triple (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖dedekindZeta K σ‖^3 * ‖dedekindZeta K (σ + I*t)‖^4 *
      ‖dedekindZeta K (σ + 2*I*t)‖ := by
  have h := qLSeries_three_four_one (norm_idealOne_le_one (K:=K)) (norm_idealOne_le_one (K:=K))
    (fun J hJ => by
      have h0 : J ≠ 0 := fun hz => hJ (hz ▸ map_zero _)
      rw [idealOne_apply h0,one_pow]) hσ t
  simpa only [qDirCoeff_idealOne,LSeries_qRepCount_eq_dedekindZeta] using h

theorem sample_root {x y z Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hY : 1296 < Y) (hl : 1 ≤ x^3*y^4*z)
    (hu : x ≤ Y/(1/Y^9)) (hv : z ≤ Y) : 6/Y^8 ≤ y := by
  have hY0 : 0 < Y := by linarith
  by_contra! h
  have hbad : 1 ≤ (Y/(1/Y^9))^3 * (6/Y^8)^4 * Y := by
    apply hl.trans
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx hu 3) (pow_le_pow_left₀ hy h.le 4)
      (by positivity) (by positivity)) hv hz (by positivity)
  have he : (Y/(1/Y^9))^3 * (6/Y^8)^4 * Y = 1296/Y := by field_simp; ring
  rw [he, le_div_iff₀ hY0, one_mul] at hbad
  exact hY.not_ge hbad

private theorem small_height_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → |t| ≤ 1 →
      c * (|t|+2) ≤ ‖poleRemoved K (σ + I*t)‖ := by
  let S := Metric.closedBall (0:ℂ) 3 ∩ {s : ℂ | 1 ≤ s.re}
  have hcompact : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  have hne : S.Nonempty := ⟨1,by norm_num [S, Metric.mem_closedBall]⟩
  have hc : ContinuousOn (fun s => ‖poleRemoved K s‖) S :=
    fun s hs => (poleRemoved_analytic K hs.2).continuousAt.norm.continuousWithinAt
  obtain ⟨w,hw,hmin⟩ := hcompact.exists_isMinOn hne hc
  have hw0 := norm_pos_iff.mpr (poleRemoved_nonzero K hw.2)
  refine ⟨‖poleRemoved K w‖/3,by positivity,fun σ t hσ hσ' ht => ?_⟩
  have hs : (σ:ℂ)+I*t ∈ S := by
    refine ⟨?_,by simpa using hσ⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,zero_mul,one_mul,
      zero_add,add_zero,sub_zero,abs_of_nonneg (zero_le_one.trans hσ)]
    linarith
  apply le_trans _ (hmin hs)
  linarith [mul_le_mul_of_nonneg_left ht hw0.le]

private theorem shifted_sample {Y σ t : ℝ} (hY : 1296 < Y)
    (hσ : 1+1/Y^9 ≤ σ) (hσ' : σ ≤ 2) (ht : 1 ≤ |t|)
    (hu : ∀ s : ℂ, 1 < s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖dedekindZeta K s‖ ≤ Y/2 * (1+1/‖s-1‖)) :
    2*(|t|+2)/Y^8 ≤ ‖poleRemoved K (σ+I*t)‖ := by
  have hY0 : 0 < Y := by linarith
  have hσ0 : 1 < σ := (lt_add_of_pos_right _ (by positivity)).trans_le hσ
  have hσ1 := sub_pos.mpr hσ0
  have hn0 : ‖(σ:ℂ)‖+2 ≤ 4*(|t|+2) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hσ0.le)]
    linarith [abs_nonneg t]
  have h0 : ‖dedekindZeta K σ‖ ≤ Y/(1/Y^9) := by
    apply (hu _ hσ0 hn0).trans
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_of_nonneg hσ1.le]
    have hlow : 1/Y^9 ≤ σ-1 := by linarith
    have hy : 1 ≤ 1/(σ-1) := (one_le_div hσ1).mpr (by linarith)
    have hsmall : 1+1/(σ-1) ≤ 2 * (1/(1/Y^9)) := by
      linarith [one_div_le_one_div_of_le (by positivity) hlow]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ Y/2)).trans_eq (by ring)
  have ht2 : 1 ≤ ‖(σ:ℂ) + 2*I*t - 1‖ := by
    apply le_trans _ (abs_im_le_norm _)
    simp [abs_mul]
    linarith
  have hn2 : ‖(σ:ℂ)+2*I*t‖+2 ≤ 4*(|t|+2) := by
    apply (add_le_add_left (norm_le_abs_re_add_abs_im _) 2).trans
    norm_num [abs_mul, abs_of_nonneg (zero_le_one.trans hσ0.le)]
    linarith
  have h2 : ‖dedekindZeta K (σ + 2*I*t)‖ ≤ Y := by
    apply (hu _ (by simpa using hσ0) hn2).trans
    have ha := one_div_le_one_div_of_le zero_lt_one ht2
    exact (mul_le_mul_of_nonneg_left (show 1+1/‖(σ:ℂ)+2*I*t-1‖ ≤ 2 by linarith)
      (by positivity : 0 ≤ Y/2)).trans_eq (by ring)
  have hmid := sample_root (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hY (zeta_triple K t hσ0) h0 h2
  have hlow : (|t|+2)/3 ≤ ‖(σ:ℂ)+I*t-1‖ := by
    apply le_trans _ (abs_im_le_norm _)
    simp
    linarith
  rw [poleRemoved_eq K (by simpa using hσ0),norm_mul]
  exact (show 2*(|t|+2)/Y^8 = (|t|+2)/3 * (6/Y^8) by ring).trans_le
    (mul_le_mul hlow hmid (by positivity) (norm_nonneg _))

private theorem high_lower {Y σ t : ℝ} (hY : 1296 < Y)
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) (ht : 1 ≤ |t|)
    (hu : ∀ s : ℂ, 1 < s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖dedekindZeta K s‖ ≤ Y/2 * (1+1/‖s-1‖))
    (hd : ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖deriv (poleRemoved K) s‖ ≤ Y * (|t|+2)) :
    (|t|+2)/Y^8 ≤ ‖poleRemoved K (σ+I*t)‖ := by
  have hY0 : 0 < Y := by linarith
  let d := 1/Y^9
  let τ := max σ (1+d)
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith : 1 ≤ Y))
  have hστ : σ ≤ τ := le_max_left ..
  have hτ : 1 ≤ τ := hσ.trans hστ
  have hτ' : τ ≤ 2 := max_le hσ' (by linarith)
  have hnear : τ - σ ≤ d := sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hconv : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  have hmem (x : ℝ) (h : 1 ≤ x) (h' : x ≤ 2) : (x:ℂ)+I*t ∈ S := by
    refine ⟨by simpa using h, ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp [abs_of_nonneg (zero_le_one.trans h)]
    linarith
  have hb (s : ℂ) (hs : s ∈ S) : ‖deriv (poleRemoved K) s‖ ≤ Y * (|t|+2) := by
    have hn := hs.2
    rw [Metric.mem_closedBall,dist_zero_right] at hn
    exact hd s hs.1 (by linarith)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (𝕜:=ℂ)
    (fun _ hs => (poleRemoved_analytic K hs.1).differentiableAt) hb hconv
    (hmem σ hσ hσ') (hmem τ hτ hτ')
  have hdist : ‖((τ:ℂ)+I*t)-(σ+I*t)‖ = τ-σ := by
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hστ)]
  rw [hdist] at hlip
  have hdiff := hlip.trans (mul_le_mul_of_nonneg_left hnear (by positivity))
  rw [show Y*(|t|+2)*d=(|t|+2)/Y^8 by unfold d; field_simp] at hdiff
  have hlo := shifted_sample K hY (show 1+1/Y^9 ≤ τ from le_max_right ..) hτ' ht hu
  rw [mul_div_assoc] at hlo
  have htri := norm_add_le (poleRemoved K (τ+I*t)-poleRemoved K (σ+I*t)) (poleRemoved K (σ+I*t))
  rw [sub_add_cancel] at htri
  linarith only [hdiff,hlo,htri]

theorem pole_strip_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemoved K (σ+I*t)‖ := by
  obtain ⟨B,η,hB,hη,hg⟩ := pole_strip_growth K (by positivity : 0 < ε/8) (by linarith)
  obtain ⟨c,hc,hsmall⟩ := small_height_lower K
  let M := 1297+2*B
  have hM : 1296 < M := by unfold M; linarith
  have hM0 : 0 < M := by linarith
  refine ⟨min c (1/M^8),by positivity, fun σ t hσ hσ' => ?_⟩
  let T := |t|+2
  let P := T^(ε/8)
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have hT0 := zero_lt_one.trans_le hT
  have hP : 1 ≤ P := Real.one_le_rpow hT (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  rcases le_total |t| 1 with ht | ht
  · apply le_trans _ (hsmall σ t hσ hσ' ht)
    exact (div_le_self (by positivity) (Real.one_le_rpow hT hε.le)).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) hT0.le)
  have hY : 1296 < M * P := hM.trans_le (le_mul_of_one_le_right hM0.le hP)
  have hup (s : ℂ) (hs : 1 < s.re) (hn : ‖s‖+2 ≤ 4*T) :
      ‖dedekindZeta K s‖ ≤ M*P/2 * (1+1/‖s-1‖) := by
    apply ((hg s (by linarith)).2 t hn).2 hs |>.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change B*P ≤ M*P/2
    unfold M
    nlinarith only [hP0]
  have hder (s : ℂ) (hs : 1 ≤ s.re) (hn : ‖s‖+2 ≤ 4*T) :
      ‖deriv (poleRemoved K) s‖ ≤ M*P*T := by
    apply ((hg s (by linarith)).2 t hn).1.trans
    change B*T*P ≤ M*P*T
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold M; linarith) hT0.le) hP0.le
  apply le_trans _ (high_lower K hY hσ hσ' ht hup hder)
  have hp : P^8 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT0.le,show (ε/8)*((8:ℕ):ℝ)=ε by norm_num]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) hT0.le)
    (by positivity : 0 ≤ T^ε)).trans_eq ?_
  rw [mul_pow,hp,one_div,inv_mul_eq_div,div_div]

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField Complex
open OAI.LargePrimeGaps (logRiesz near_strip_geometry logRiesz_power_bound logRiesz_local)

variable (K : Type) [Field K] [NumberField K]

private theorem pole_disks {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B c d : ℝ, 0 < B ∧ 0 < c ∧ 0 < d ∧ d ≤ 1/4 ∧ B*d ≤ c/2 ∧
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      let T := |t|+2
      let P := T^ε
      c*T/P ≤ ‖poleRemoved K (σ+I*t)‖ ∧
      ∀ w ∈ Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
        AnalyticAt ℂ (poleRemoved K) w ∧ ‖deriv (poleRemoved K) w‖ ≤ B*T*P := by
  obtain ⟨B,η,hB,hη,hg⟩ := pole_strip_growth K hε hε'
  obtain ⟨c,hc,hl⟩ := pole_strip_lower K hε hε'
  let d := min (min (1/4:ℝ) (η/4)) (c/(2*B))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : d ≤ 1/4 := (min_le_left ..).trans (min_le_left ..)
  have hηd : d ≤ η/4 := (min_le_left ..).trans (min_le_right ..)
  have hBd : B*d ≤ c/2 := by
    have he : d ≤ c/(2*B) := min_le_right ..
    refine (mul_le_mul_of_nonneg_left he hB.le).trans_eq ?_
    field_simp
  refine ⟨B,c,d,hB,hc,hd,hsmall,hBd,fun σ t hσ hσ' => ⟨hl σ t hσ hσ',?_⟩⟩
  intro w hw
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
  obtain ⟨hw1,hw2⟩ := near_strip_geometry hσ hσ' hP hd.le hsmall hηd hw
  have ha := hg w (by linarith)
  exact ⟨ha.1,(ha.2 t (by linarith [abs_nonneg t])).1⟩

theorem pole_zero_free_region {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℂ, 1-d/(|s.im|+2)^ε ≤ s.re →
      AnalyticAt ℂ (poleRemoved K) s ∧ poleRemoved K s ≠ 0 := by
  obtain ⟨B,c,d,hB,hc,hd,hd1,hBd,hdisk⟩ := pole_disks K
    (by positivity : 0 < ε/2) (by linarith)
  refine ⟨d,hd,fun s hs => ?_⟩
  rcases le_total 1 s.re with h | h
  · exact ⟨poleRemoved_analytic K h,poleRemoved_nonzero K h⟩
  let T := |s.im|+2
  let P := T^(ε/2)
  have hT : 0 < T := by unfold T; positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow (by unfold T; linarith [abs_nonneg s.im]) (by positivity)
  have hP := zero_lt_one.trans_le hP1
  have hpow : P^2 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT.le, show ε/2*((2:ℕ):ℝ)=ε by norm_num]
  have hmem : s ∈ Metric.closedBall (((1:ℝ):ℂ) + I*s.im) (d/P^2) := by
    rw [Metric.mem_closedBall,dist_eq_norm,hpow]
    have he : s - (((1:ℝ):ℂ) + I*s.im) = ((s.re-1:ℝ):ℂ) := by
      apply Complex.ext <;> simp
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
    change 1-d/T^ε ≤ s.re at hs
    linarith only [hs]
  obtain ⟨hl,hg⟩ := hdisk 1 s.im le_rfl (by norm_num)
  have hm : 0 < c*T/P := by positivity
  have hr : d/P^2 ≤ 1/4 := (div_le_self hd.le (one_le_pow₀ hP1)).trans hd1
  have he : B*T*P*(d/P^2) ≤ c*T/P/2 := by
    calc
      _ = B*d*T/P := by field_simp
      _ ≤ c/2*T/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBd hT.le) hP.le
      _ = _ := by ring
  have hn := logRiesz_local (by positivity : 0 < d/P^2) hr hm
    (by positivity : 0 ≤ B*T*P) (by simp : 1 ≤ (((1:ℝ):ℂ) + I*s.im).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hl he
  exact ⟨(hg s hmem).1,hn.1 s hmem⟩

theorem pole_logRiesz_analytic {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logRiesz (poleRemoved K)) s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s+1 ≠ 0 := fun he => by
    have h := congrArg Complex.re he
    simp at h
    linarith
  exact (regularLogDerivative_analytic K s hs).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1)

theorem pole_logRiesz_bound (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (logRiesz (poleRemoved K)) ((σ:ℂ)+I*t)‖ ≤
        A*(|t|+2)^(-(3/2:ℝ)) := by
  let ε := 1/(4*((n:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨B,c,d,hB,hc,hd,hd1,hBd,hdisk⟩ := pole_disks K hε hε1
  let A := (n.factorial:ℝ)*(32*B/c)/d^n
  refine ⟨A,by unfold A; positivity,fun σ t hσ hσ' => ?_⟩
  let T := |t|+2
  let P := T^ε
  have hT : 0 < T := by unfold T; positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow (by unfold T; linarith [abs_nonneg t]) hε.le
  obtain ⟨hl,hg⟩ := hdisk σ t hσ hσ'
  have h := logRiesz_power_bound n hP1 hT hc hB hd hd1 hBd (by simpa using hσ : 1 ≤ ((σ:ℂ)+I*t).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hl
  rw [show ((σ:ℂ)+I*t).im = t by simp] at h
  refine h.trans_eq ?_
  change A * P^(2*n+2) / T^2 = A*T^(-(3/2:ℝ))
  unfold P
  have he : ε * ((2*n+2:ℕ):ℝ) = 1/2 := by unfold ε; push_cast; field_simp; ring
  rw [← Real.rpow_mul_natCast hT.le,he,← Real.rpow_natCast T 2, mul_div_assoc,
    ← Real.rpow_sub hT, show (1/2:ℝ)-((2:ℕ):ℝ) = -(3/2:ℝ) by norm_num]

end MaynardIdealAnalytic

namespace MaynardRiesz

open OAI.LargePrimeGaps Complex Filter Topology MeasureTheory
open scoped FourierTransform

noncomputable section

def StripDecay (G : ℂ → ℂ) (C : ℕ → ℝ) (W : ℝ) : Prop :=
  ∀ (n : ℕ) (σ t : ℝ), 1 ≤ σ → σ ≤ 2 →
    ‖iteratedDeriv n G ((σ:ℂ) + I*t)‖ ≤ C n * W * (|t|+2)^(-(3/2:ℝ))

def PolarSeries (a : ℕ → ℂ) (μ : ℂ) (G : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → LSeries a s / (s*(s+1)) = G s + μ*(1/((s-1)*s*(s+1)))

def vertical (G : ℂ → ℂ) (σ t : ℝ) : ℂ := G ((σ:ℂ) + 2*Real.pi*t*I)

def verticalConstant (C : ℕ → ℝ) (n : ℕ) : ℝ := (2*Real.pi)^n * C n
def transformConstant (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  verticalConstant C n * (|∫ t, decayMajorant t| + 1)
def prefixConstant (C : ℕ → ℝ) (A : ℝ) : ℝ := transformConstant C ⌈A⌉₊ * Real.exp 1

variable {G : ℂ → ℂ} {C : ℕ → ℝ} {W : ℝ} (hC : ∀ n, 0 < C n)
    (hW : 1 ≤ W) (hana : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ G s) (hb : StripDecay G C W)

include hC in
theorem prefixConstant_pos (A : ℝ) : 0 < prefixConstant C A := by
  unfold prefixConstant transformConstant verticalConstant
  have := hC ⌈A⌉₊
  positivity

include hana in
theorem smooth_vertical {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (vertical G σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ G ((σ:ℂ)+(2*Real.pi*I)*(t:ℂ)) :=
    fun t => hana _ (by simp [hσ])
  convert vertical_contDiff h using 1
  funext t
  unfold vertical
  congr 1
  ring

include hana hb hC hW

theorem vertical_bound (n : ℕ) (σ t : ℝ) (hσ : 1 ≤ σ) (hu : σ ≤ 2) :
    ‖iteratedDeriv n (vertical G σ) t‖ ≤ (verticalConstant C n * W) * decayMajorant t := by
  have h : ∀ y : ℝ, AnalyticAt ℂ G ((σ:ℂ)+(2*Real.pi*I)*(y:ℂ)) :=
    fun y => hana _ (by simp [hσ])
  have he : vertical G σ = fun y : ℝ => G ((σ:ℂ)+(2*Real.pi*I)*(y:ℂ)) := by
    funext y
    unfold vertical
    congr 1
    ring
  have hex : (2:ℂ)*Real.pi*I*(t:ℂ) = I*((2*Real.pi*t:ℝ):ℂ) := by push_cast; ring
  rw [he,vertical_iteratedDeriv h n]
  simp only [norm_mul,norm_pow,hex]
  have hfac : ‖(2:ℂ)*Real.pi*I‖ = 2*Real.pi := by simp [abs_of_pos Real.pi_pos]
  have hle : (|2*Real.pi*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [abs_nonneg t,Real.pi_gt_three]
  have h0 := hb n σ (2*Real.pi*t) hσ hu
  have hn : 0 ≤ C n * W := mul_nonneg (hC n).le (zero_le_one.trans hW)
  rw [← norm_mul, ← norm_mul, hfac]
  exact (mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left hle hn)) (by positivity :
    0 ≤ (2*Real.pi)^n)).trans_eq (by unfold verticalConstant; ring)

theorem vertical_integrable {σ : ℝ} (hσ : 1 ≤ σ) (hu : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (vertical G σ)) :=
  integrable_of_decay_bound ((smooth_vertical hana hσ).continuous_iteratedDeriv n (by simp))
    (fun t => vertical_bound hC hW hana hb n σ t hσ hu)

theorem mellin_inverse_bound {σ x : ℝ} (hσ : 1 ≤ σ) (hu : σ ≤ 2) (hx : 1 < x) (n : ℕ) :
    ‖mellinInv σ G (1/x)‖ ≤ transformConstant C n * W * x^σ / (Real.log x)^n := by
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have h := smooth_vertical hana hσ
  have hi := vertical_integrable hC hW hana hb hσ hu
  have hbound := integral_norm_le_of_decay_bound (h.continuous_iteratedDeriv n (by simp))
    (fun t => vertical_bound hC hW hana hb n σ t hσ hu)
  have hfourier := fourierInv_decay h hi n hbound (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0),
    show -(Real.log (1/x)) = Real.log x by simp]
  change (1/x)^(-σ)*‖𝓕⁻ (vertical G σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le, ←Real.rpow_neg hx0.le, neg_neg]
  have hD : 0 ≤ verticalConstant C n * W := by
    unfold verticalConstant
    have := hC n
    have := zero_lt_one.trans_le hW
    positivity
  refine (mul_le_mul_of_nonneg_left hfourier (by positivity : 0 ≤ x^σ)).trans ?_
  rw [abs_of_pos hlog]
  let J := ∫ t, decayMajorant t
  calc
    _ ≤ x^σ * (verticalConstant C n * W * (|J|+1) / (Real.log x)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)) hD
    _ = _ := by unfold transformConstant J; ring

theorem strip_integrable {σ : ℝ} (hσ : 1 ≤ σ) (hu : σ ≤ 2) : VerticalIntegrable G σ := by
  have hπ : 2*Real.pi ≠ 0 := by positivity
  have hi := (vertical_integrable hC hW hana hb hσ hu 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => vertical G σ ((2*Real.pi)⁻¹*t)) =
      (fun t : ℝ => G ((σ:ℂ)+t*I)) := by
    funext t
    unfold vertical
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

omit hC hW hana hb in
private theorem mellinInv_eq_of_vertical_eq {σ : ℝ} {F H : ℂ → ℂ} (x : ℝ)
    (he : ∀ t : ℝ, F ((σ:ℂ)+t*I) = H ((σ:ℂ)+t*I)) :
    mellinInv σ F x = mellinInv σ H x := by
  simp only [mellinInv,he]

variable {a : ℕ → ℂ} {μ : ℂ} (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (hid : PolarSeries a μ G)

include hsum hid

theorem riesz_pole_split {σ x : ℝ} (hσ : 1 < σ) (hu : σ ≤ 2) (hx : 0 < x) :
    rieszSum a x = mellinInv σ G (1/x) + μ * poleRieszKernel (1/x) := by
  rw [← rieszSum_mellinInv hσ.le hx a (hsum _ (by simpa using hσ))]
  calc
    _ = mellinInv σ (fun s : ℂ => G s + μ*(1/((s-1)*s*(s+1)))) (1/x) := by
      apply mellinInv_eq_of_vertical_eq
      exact fun t => hid _ (by simpa using hσ)
    _ = mellinInv σ G (1/x) + mellinInv σ (fun s : ℂ => μ*(1/((s-1)*s*(s+1)))) (1/x) :=
      mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
        (strip_integrable hC hW hana hb hσ.le hu) ((poleRiesz_verticalIntegrable hσ).const_mul _)
    _ = _ := by
      rw [mellinInv_const_mul σ (fun s : ℂ => 1/((s-1)*s*(s+1))) μ,
        poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]

variable (hm : ‖μ‖ ≤ 1)

include hm

theorem weighted_error (A : ℝ) {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    ‖weightedPrefix a x - μ*(x:ℂ)^2/2‖ ≤
      prefixConstant C A * W * x^2 * (Real.log x)^(-A) + x := by
  have hx0 := zero_lt_one.trans hx
  have hl0 := zero_lt_one.trans_le hl
  let σ := 1 + 1 / Real.log x
  have hσ : 1 < σ := lt_add_of_pos_right _ (one_div_pos.mpr hl0)
  have hu : σ ≤ 2 := by unfold σ; linarith [(div_le_one hl0).mpr hl]
  have hmain : ‖rieszSum a x-μ*(x:ℂ)/2‖ ≤
      transformConstant C ⌈A⌉₊ * W * x^σ / (Real.log x)^⌈A⌉₊ + 1 := by
    have he : rieszSum a x-μ*(x:ℂ)/2 =
        mellinInv σ G (1/x) + μ*((-1+1/(2*x):ℝ):ℂ) := by
      rw [riesz_pole_split hC hW hana hb hsum hid hσ hu hx0,poleRieszKernel_inv hx.le]
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (mellin_inverse_bound hC hW hana hb hσ.le hu hx ⌈A⌉₊) ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
    have h₁ : 0 < 1/(2*x) := by positivity
    have h₂ : 1/(2*x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have he : weightedPrefix a x - μ*(x:ℂ)^2/2 = (x:ℂ)*(rieszSum a x-μ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  refine (mul_le_mul_of_nonneg_left hmain hx0.le).trans ?_
  have hb' := prefixConstant_pos hC A
  have hW' := zero_lt_one.trans_le hW
  calc
    _ = prefixConstant C A * W * x^2 * (Real.log x)^(-(⌈A⌉₊:ℝ)) + x := by
      unfold σ prefixConstant
      rw [rpow_one_add_inv_log hx, Real.rpow_neg hl0.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : A ≤ (⌈A⌉₊:ℝ) := Nat.le_ceil A
      gcongr

theorem weighted_saving (A : ℝ) {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hpow : (Real.log x)^A ≤ x) :
    ‖weightedPrefix a x - μ*(x:ℂ)^2/2‖ ≤
      (prefixConstant C A + 1) * W * x^2 * (Real.log x)^(-A) := by
  have hlog := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  have hX : x ≤ W*x^2*(Real.log x)^(-A) := by
    rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hpow hx0.le).trans
      ((sq x).symm.le.trans (le_mul_of_one_le_left (sq_nonneg _) hW))
  exact (weighted_error hC hW hana hb hsum hid hm A hx hl).trans
    ((add_le_add le_rfl hX).trans_eq (by ring))

omit hC hW hana hb hsum hid in
theorem unsmooth_saving {A D d x : ℝ} (hA : 0 < A) (hd : 0 ≤ d)
    (hx : 2 ≤ x) (hl : 1 ≤ Real.log x) (hpow : (Real.log x)^(2*A+1) ≤ x)
    (ha : ∀ n, ‖a n‖ ≤ d*Real.log n)
    (hw : ∀ y : ℝ, x ≤ y → y ≤ 2*x →
      ‖weightedPrefix a y - μ*(y:ℂ)^2/2‖ ≤ D*x^2*(Real.log x)^(-(2*A+1))) :
    ‖(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) - μ*(x:ℂ)‖ ≤
      (2*D+4*d+1)*x*(Real.log x)^(-A) := by
  let L := Real.log x
  let h := x/L^(A+1)
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ L := hl
  have hL0 := zero_lt_one.trans_le hL
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ x := div_le_self hx0.le (Real.one_le_rpow hL (by linarith))
  have h1 : 1 ≤ h := by
    rw [show h=x/L^(A+1) from rfl, le_div_iff₀ (by positivity),one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith : A+1 ≤ 2*A+1)).trans hpow
  have hy : x+h ≤ 2*x := by linarith
  have hly : Real.log (x+h) ≤ 2*L := by
    have h := Real.log_le_log (by linarith : 0<x+h) (by nlinarith : x+h ≤ x^2)
    rw [Real.log_pow] at h
    exact h
  have hcoeff (n : ℕ) (hn : n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) : ‖a n‖ ≤ 2*d*L := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
    have hn' := (Nat.le_floor_iff (by linarith : 0 ≤ x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (ha n).trans ((mul_le_mul_of_nonneg_left
      ((Real.log_le_log hn0 hn').trans hly) hd).trans_eq (by ring))
  have hsum' := prefix_unsmoothing hx0.le hh (show 0 ≤ 2*d*L by positivity) a μ hcoeff
  have hE₁ := hw (x+h) (by linarith) hy
  have hE₂ := hw x le_rfl (by linarith)
  refine hsum'.trans ?_
  have herr := div_le_div_of_nonneg_right (add_le_add hE₁ hE₂) hh.le
  have hD' : (D*x^2*L^(-(2*A+1)) + D*x^2*L^(-(2*A+1)))/h = 2*D*x*L^(-A) := by
    unfold h
    rw [← two_mul,div_eq_mul_inv,inv_div]
    have he : L^(-(2*A+1))*L^(A+1) = L^(-A) := by rw [← Real.rpow_add hL0]; congr 1; ring
    rw [← he]
    field_simp
  have hhL : h*L = x*L^(-A) := by
    unfold h
    rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
    field_simp
  have ht : (h+1)*(2*d*L) ≤ 4*d*(x*L^(-A)) := by
    rw [← hhL]
    exact (mul_le_mul_of_nonneg_right (show h+1 ≤ 2*h by linarith)
      (by positivity : 0 ≤ 2*d*L)).trans_eq (by ring)
  have hm' : ‖μ‖*h/2 ≤ x*L^(-A) := by
    rw [← hhL]
    nlinarith [mul_le_mul_of_nonneg_right hm hh.le]
  exact (add_le_add (add_le_add (herr.trans_eq hD') ht) hm').trans_eq (by unfold L; ring)

theorem sharp_saving {d A : ℝ} (hd : 0 ≤ d) (ha : ∀ n, ‖a n‖ ≤ d*Real.log n) (hA : 0 < A)
    {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ Real.log x) (hpow : (Real.log x)^(2*A+1) ≤ x) :
    ‖(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) - μ*(x:ℂ)‖ ≤
      (8*prefixConstant C (2*A+1)+4*d+9)*W*x*(Real.log x)^(-A) := by
  let B := 2*A+1
  have hB : 0 < B := by unfold B; positivity
  let D := prefixConstant C B
  have hD : 0 < D := prefixConstant_pos hC _
  have hW0 := zero_lt_one.trans_le hW
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  have hl0 := zero_lt_one.trans_le hl
  have hw (y : ℝ) (hxy : x ≤ y) (hy : y ≤ 2*x) :
      ‖weightedPrefix a y - μ*(y:ℂ)^2/2‖ ≤ 4*(D+1)*W*x^2*(Real.log x)^(-B) := by
    have hly := Real.log_le_log hx0 hxy
    have hy1 := hx1.trans_le hxy
    refine (weighted_error hC hW hana hb hsum hid hm B hy1 (hl.trans hly)).trans ?_
    have hP : 2*x ≤ 2*W*x^2*(Real.log x)^(-B) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2*x)).trans
        ((by ring : 2*x*x = 2*1*x^2).le.trans (by gcongr))
    have h₁ : D*W*y^2*(Real.log y)^(-B) ≤ D*W*(2*x)^2*(Real.log x)^(-B) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hl0 hly (neg_nonpos.mpr hB.le))
        (Real.rpow_nonneg (hl0.le.trans hly) _)
        (by positivity)
      have : 0 < y := hx0.trans_le hxy
      gcongr
    refine (add_le_add h₁ (hy.trans hP)).trans ?_
    linarith only [show 0 ≤ W*x^2*(Real.log x)^(-B) by positivity]
  refine (unsmooth_saving hm hA hd hx hl hpow ha hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hx0.le
  change 2*(4*(D+1)*W)+4*d+1 ≤ (8*D+4*d+9)*W
  nlinarith

end
end MaynardRiesz

namespace MaynardIdealAnalytic

open NumberField CMGold MaynardRiesz OAI.LargePrimeGaps Finset Filter

variable (K : Type) [Field K] [NumberField K]

theorem lambda_polar_series :
    PolarSeries (lambdaCoeff K) 1 (logRiesz (poleRemoved K)) := by
  intro s hs
  change LSeries (lambdaCoeff K) s / (s*(s+1)) =
    regularLogDerivative K s / (s*(s+1)) + 1*(1/((s-1)*s*(s+1)))
  rw [regularLogDerivative_eq K hs, sub_div, div_div, one_mul, mul_assoc (s-1),sub_add_cancel]

theorem pole_strip_decay :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ StripDecay (logRiesz (poleRemoved K)) C 1 := by
  choose C hC h using pole_logRiesz_bound K
  exact ⟨C,hC,fun n σ t hσ hu => by simpa only [mul_one] using h n σ t hσ hu⟩

theorem weightedPrefix_estimate (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → 1 ≤ Real.log x → (Real.log x)^A ≤ x →
      ‖weightedPrefix (lambdaCoeff K) x - (x:ℂ)^2/2‖ ≤ C*x^2/(Real.log x)^A := by
  obtain ⟨D,hD,hb⟩ := pole_strip_decay K
  refine ⟨prefixConstant D A+1,add_pos (prefixConstant_pos hD _) zero_lt_one,?_⟩
  intro x hx hl hpow
  have h := weighted_saving hD le_rfl (fun _ hs => pole_logRiesz_analytic K hs) hb
    (fun _ hs => lambda_summable K hs) (lambda_polar_series K) (le_of_eq norm_one) A hx hl hpow
  simpa only [one_mul,mul_one,Real.rpow_neg (Real.log_pos hx).le,div_eq_mul_inv] using h

theorem weightedPrefix_log_saving (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖weightedPrefix (lambdaCoeff K) x - (x:ℂ)^2/2‖ ≤ C*x^2/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := weightedPrefix_estimate K A
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), eventually_log_rpow_le_rpow A zero_lt_one] with x hx hl hp
  exact h x hx hl (by simpa only [Real.rpow_one] using hp)

theorem sharp_prefix_estimate (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → 1 ≤ Real.log x → (Real.log x)^(2*A+1) ≤ x →
      |(∑ I ∈ idealBall K ⌊x⌋₊, vm I) - x| ≤ C*x/(Real.log x)^A := by
  obtain ⟨D,hD,hb⟩ := pole_strip_decay K
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ha (n : ℕ) : ‖lambdaCoeff K n‖ ≤ d*Real.log n :=
    (norm_lambdaCoeff_le K n).trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hd)
  have hpos := prefixConstant_pos hD (2*A+1)
  refine ⟨8*prefixConstant D (2*A+1)+4*d+9,by positivity,?_⟩
  intro x hx hl hpow
  have h := sharp_saving hD le_rfl (fun _ hs => pole_logRiesz_analytic K hs) hb
    (fun _ hs => lambda_summable K hs) (lambda_polar_series K)
    (le_of_eq norm_one) hd ha hA hx hl hpow
  have hs : ∑ n ∈ Ioc 0 ⌊x⌋₊, lambdaCoeff K n = ((∑ I ∈ idealBall K ⌊x⌋₊, vm I : ℝ):ℂ) := by
    rw [← lambdaReal_sum_eq_vm, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
      lambdaReal_of_not_prime_pow K not_isPrimePow_zero,zero_add,Complex.ofReal_sum]
    exact sum_congr rfl fun n _ => lambdaCoeff_eq_ofReal K n
  rw [hs,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_one,
    Real.rpow_neg (zero_lt_one.trans_le hl).le,← div_eq_mul_inv] at h
  exact h

theorem prime_ideal_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ I ∈ idealBall K ⌊x⌋₊, vm I) - x| ≤ C*x/(Real.log x)^A := by
  obtain ⟨D,hD,hsharp⟩ := sharp_prefix_estimate K A hA
  have hevent : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ (Real.log x)^(2*A+1) ≤ x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      eventually_log_rpow_le_rpow (2*A+1) zero_lt_one] with x hl hp
    exact ⟨hl, by simpa only [Real.rpow_one] using hp⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hevent
  let M := (Module.finrank ℚ K:ℝ)*(Real.log 4+4)+1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨max D (M*(Real.log X)^A),hD.trans_le (le_max_left ..),?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  rcases le_total X x with h | h
  · exact (hsharp x hx (hX x h).1 (hX x h).2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hx0.le) (by positivity))
  have hvm : |(∑ I ∈ idealBall K ⌊x⌋₊, vm I) - x| ≤ M*x := by
    rw [← lambdaReal_sum_eq_vm,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
      lambdaReal_of_not_prime_pow K not_isPrimePow_zero,zero_add]
    have hpos := sum_nonneg (s:=Ioc 0 ⌊x⌋₊) (fun n _ => lambdaReal_nonneg K n)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hpos,abs_of_pos hx0]
    unfold M
    rw [add_mul,one_mul]
    exact add_le_add (sum_lambda_le K hx0.le) le_rfl
  apply hvm.trans
  rw [le_div_iff₀ (by positivity), mul_right_comm M]
  apply mul_le_mul_of_nonneg_right _ hx0.le
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl.le (Real.log_le_log hx0 h) hA.le) hM).trans (le_max_right ..)

theorem prime_ideal_log_saving_nat (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ I ∈ idealBall K N, vm I) - (N:ℝ)| ≤ C*N/(Real.log (N:ℝ))^A := by
  obtain ⟨C,hC,h⟩ := prime_ideal_log_saving K A hA
  refine ⟨C,hC,fun N hN => ?_⟩
  simpa only [Nat.floor_natCast] using h N (by exact_mod_cast hN)

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField CMGold MaynardHeckeBoundary OAI.LargePrimeGaps Finset Filter
open scoped Classical Topology

variable (K : Type) [Field K] [NumberField K]

noncomputable def degreeOneBall (x : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊x⌋₊).filter fun I => I.absNorm.Prime

noncomputable def degreeOneWindow (x h : ℝ) : Finset (Ideal (𝓞 K)) :=
  degreeOneBall K (x+h) \ degreeOneBall K x

theorem mem_degreeOneWindow {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (I : Ideal (𝓞 K)) :
    I ∈ degreeOneWindow K x h ↔ I.absNorm.Prime ∧ x < I.absNorm ∧ (I.absNorm:ℝ) ≤ x+h := by
  simp only [degreeOneWindow,degreeOneBall,Finset.mem_sdiff,mem_filter,mem_idealBall,
    Nat.le_floor_iff (add_nonneg hx hh),Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨⟨hi,hu⟩,hp⟩,hnot⟩
    exact ⟨hp,lt_of_not_ge (fun he => hnot ⟨⟨hi,he⟩,hp⟩),hu⟩
  · rintro ⟨hp,hl,hu⟩
    have hi : I ≠ 0 := fun hz => hp.ne_zero (by simp [hz])
    exact ⟨⟨⟨hi,hu⟩,hp⟩,fun h => hl.not_ge h.1.2⟩

theorem degree_one_theta_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ I ∈ degreeOneBall K x, Real.log I.absNorm) - x| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := prime_ideal_log_saving K A hA
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨C+d*|D|,add_pos_of_pos_of_nonneg hC (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_log_rpow_le_rpow A (by norm_num : (0:ℝ)<1/2)] with x hx hp
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  let W := ∑ I ∈ idealBall K ⌊x⌋₊, vm I
  let E := ∑ I ∈ idealBall K ⌊x⌋₊ with ¬ I.absNorm.Prime, vm I
  have hid : (∑ I ∈ degreeOneBall K x, Real.log I.absNorm) = W-E := by
    unfold W E degreeOneBall
    rw [← sum_filter_add_sum_filter_not (idealBall K ⌊x⌋₊) (fun I : Ideal (𝓞 K) => I.absNorm.Prime) vm]
    rw [add_sub_cancel_right]
    apply sum_congr rfl
    intro I hI
    have hi : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (mem_filter.mp hI).2))
    exact (vm_prime hi).symm
  have he : E ≤ (d*|D|)*x/(Real.log x)^A := by
    calc
      _ ≤ d*(Chebyshev.psi x-Chebyshev.theta x) := nonprime_norm_mass K x
      _ ≤ d*(D*Real.sqrt x) := mul_le_mul_of_nonneg_left (hD x) hd
      _ ≤ (d*|D|) * Real.sqrt x := by rw [← mul_assoc]; gcongr; exact le_abs_self _
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity),mul_assoc]
        rw [← Real.sqrt_eq_rpow] at hp
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt hx0.le)) (by positivity)
  rw [hid,sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ E from sum_nonneg fun I _ => vm_nonneg I),add_mul,add_div]
  exact add_le_add (h x hx) he

theorem degree_one_window_weighted (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ x →
      |(∑ I ∈ degreeOneWindow K x h, Real.log I.absNorm) - h| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := degree_one_theta_saving K A hA
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro t ht ht'
  have hx0 := zero_lt_one.trans hx1
  have hxt : x ≤ x+t := le_add_of_nonneg_right ht
  have hsub : degreeOneBall K x ⊆ degreeOneBall K (x+t) := by
    intro I hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hn,hb⟩ := mem_idealBall.mp hi
    exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hn,hb.trans (Nat.floor_mono hxt)⟩,hp⟩
  have hlog := Real.log_pos hx1
  have hlog' := Real.log_le_log hx0 hxt
  have hl : C*(x+t)/(Real.log (x+t))^A ≤ C*(2*x)/(Real.log x)^A := by
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      (by positivity) (Real.rpow_le_rpow hlog.le hlog' hA.le)
  rw [degreeOneWindow,sum_sdiff_eq_sub hsub]
  have hmain := (hX _ (hx.trans hxt)).trans hl
  have hsmall := hX x hx
  rw [show ∀ a b : ℝ, a-b-t = (a-(x+t))-(b-x) by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add hmain hsmall).trans_eq (by ring))

private theorem interval_card_error {x h L U N W E : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hr : 0 < L) (hlog : L ≤ U) (hlip : U-L ≤ h/x) (he : 0 ≤ E)
    (hl : N*L ≤ W) (hu : W ≤ N*U) (hw : |W-h| ≤ E) :
    |N - h/L| ≤ E/L + h^2/(x*L^2) := by
  have hp := hr.trans_le hlog
  have herr := abs_le.mp hw
  have hg : h*(U-L) ≤ h^2/(x*L)*U := by
    calc
      _ ≤ h*(h/x) := mul_le_mul_of_nonneg_left hlip hh
      _ = h^2/(x*L)*L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hlower : h-N*L ≤ E + h^2/(x*L) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hg,mul_le_mul_of_nonneg_right hlog he,
      mul_le_mul_of_nonneg_right (by linarith only [herr,hu] : h-E ≤ N*U) hr.le]
  have hupper : N*L-h ≤ E+h^2/(x*L) := by
    linarith only [hl,herr,show 0 ≤ h^2/(x*L) by positivity]
  have hz : E/L + h^2/(x*L^2) = (E+h^2/(x*L))/L := by field_simp
  rw [hz, ← mul_div_cancel_right₀ N hr.ne', ← sub_div,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [abs_le]
  exact ⟨by linarith only [hlower], hupper⟩

theorem degree_one_window_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ x →
      |((degreeOneWindow K x h).card:ℝ) - h/Real.log x| ≤
        C*x/(Real.log x)^(A+1) + h^2/(x*(Real.log x)^2) := by
  obtain ⟨C,hC,h⟩ := degree_one_window_weighted K A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hmain hx
  intro t ht ht'
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hxy := le_add_of_nonneg_right (a:=x) ht
  have hlog := Real.log_le_log hx0 hxy
  have hlip : Real.log (x+t)-Real.log x ≤ t/x := by
    rw [← Real.log_div (hx0.trans_le hxy).ne' hx0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (hx0.trans_le hxy) hx0)).trans_eq (by field_simp; ring)
  let U := degreeOneWindow K x t
  have hbounds (I) (hI : I ∈ U) : Real.log x ≤ Real.log I.absNorm ∧
      Real.log I.absNorm ≤ Real.log (x+t) := by
    obtain ⟨_,h₁,h₂⟩ := (mem_degreeOneWindow K hx0.le ht I).mp hI
    exact ⟨Real.log_le_log hx0 h₁.le,Real.log_le_log (hx0.trans h₁) h₂⟩
  have hlow := sum_le_sum (s:=U) fun I hI => (hbounds I hI).1
  have hupp := sum_le_sum (s:=U) fun I hI => (hbounds I hI).2
  rw [sum_const,nsmul_eq_mul] at hlow hupp
  rw [Real.rpow_add hl, Real.rpow_one,← div_div]
  exact interval_card_error hx0 ht hl hlog hlip (by positivity) hlow hupp (hmain t ht ht')

theorem short_degree_one_weighted (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      let h := x/(Real.log x)^B
      |(∑ I ∈ degreeOneWindow K x h, Real.log I.absNorm) - h| ≤ C*h/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := degree_one_window_weighted K (B+A) (by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hmain hx hl
  have hx0 := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  refine (hmain _ (by positivity : 0 ≤ x/(Real.log x)^B)
    (div_le_self hx0.le (Real.one_le_rpow hl hB.le))).trans_eq ?_
  rw [Real.rpow_add hp]
  ring

theorem short_degree_one_count (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |((degreeOneWindow K x (x/(Real.log x)^B)).card:ℝ) - x/(Real.log x)^(B+1)| ≤
        C*x/(Real.log x)^(2*B+2) := by
  obtain ⟨C,hC,h⟩ := degree_one_window_bound K (2*B+1) (by positivity)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hmain hx hl
  have hx0 := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  have hw := hmain _ (by positivity : 0 ≤ x/(Real.log x)^B)
    (div_le_self hx0.le (Real.one_le_rpow hl hB.le))
  have hrew : (Real.log x)^(B+1) = (Real.log x)^B * Real.log x := by
    rw [Real.rpow_add hp,Real.rpow_one]
  rw [hrew,← div_div]
  refine hw.trans_eq ?_
  have hpow : (Real.log x)^(2*B+2) = ((Real.log x)^B)^2 * (Real.log x)^2 := by
    rw [Real.rpow_add hp, mul_comm (2:ℝ) B, Real.rpow_mul hp.le,Real.rpow_two,Real.rpow_two]
  rw [show 2*B+1+(1:ℝ) = 2*B+2 by ring,hpow]
  field_simp

theorem short_degree_one_ratio (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |((degreeOneWindow K x (x/(Real.log x)^B)).card:ℝ) * (Real.log x)^(B+1)/x - 1| ≤
        C/(Real.log x)^(B+1) := by
  obtain ⟨C,hC,h⟩ := short_degree_one_count K B hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x he hx
  have hx0 := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  let D := (Real.log x)^(B+1)
  have hd : 0 < D := by unfold D; positivity
  have hr : (Real.log x)^(2*B+2) = D^2 := by
    rw [show 2*B+(2:ℝ) = (B+1)*2 by ring,Real.rpow_mul hp.le,Real.rpow_two]
  rw [hr] at he
  have hn : ∀ N : ℝ, |N*D/x-1| = |N-x/D| * (D/x) := by
    intro N
    rw [← abs_of_pos (div_pos hd hx0),← abs_mul]
    congr 1
    field_simp
  rw [hn]
  exact (mul_le_mul_of_nonneg_right he (div_pos hd hx0).le).trans_eq (by
    change C*x/D^2*(D/x) = C/D
    field_simp)

theorem short_degree_one_limit (B : ℝ) (hB : 0 < B) :
    Tendsto (fun x : ℝ =>
      ((degreeOneWindow K x (x/(Real.log x)^B)).card:ℝ) * (Real.log x)^(B+1)/x) atTop (𝓝 1) := by
  obtain ⟨C,_,h⟩ := short_degree_one_ratio K B hB
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_
    (((tendsto_rpow_atTop (by linarith : 0 < B+1)).comp Real.tendsto_log_atTop).const_div_atTop C)
  simpa only [Real.norm_eq_abs,Function.comp_apply] using h

end MaynardIdealAnalytic
