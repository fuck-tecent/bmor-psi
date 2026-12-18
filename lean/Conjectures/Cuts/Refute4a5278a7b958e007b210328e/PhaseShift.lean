import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Phase
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open Filter Set Metric
open scoped Topology

namespace Shift18

private theorem phase_diff {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {z : ℂ}
    (hi : |z.im| ≤ 1/4) : DifferentiableAt ℂ (SM23.th G) z :=
  (theta_hasDeriv G hG z hi).differentiableAt

private theorem log_difference {c u : ℝ} (hc : 50 < c) (hu : |u-c| ≤ 50) :
    |Real.log (u/(2*Real.pi)) - Real.log (c/(2*Real.pi))| ≤ 50/(c-50) := by
  have hu' : c-50 ≤ u := by linarith [(abs_le.mp hu).1]
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := by linarith
  have hp : 0 < 2*Real.pi := by positivity
  rw [Real.log_div hu0.ne' hp.ne', Real.log_div hc0.ne' hp.ne',
    show Real.log u - Real.log (2*Real.pi) - (Real.log c - Real.log (2*Real.pi)) =
      Real.log u - Real.log c by ring, abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hc0 hu0)
    rw [Real.log_div hc0.ne' hu0.ne', div_sub_one hu0.ne'] at h
    have h' : (c-u)/u ≤ 50/(c-50) := by
      apply (div_le_div_iff₀ hu0 (by linarith)).2
      have h₀ : c-u ≤ 50 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ c-50 by linarith)]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hu0 hc0)
    rw [Real.log_div hu0.ne' hc0.ne', div_sub_one hc0.ne'] at h
    refine h.trans ?_
    apply (div_le_div_iff₀ hc0 (by linarith)).2
    have h₀ : u-c ≤ 50 := (abs_le.mp hu).2
    nlinarith [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ c-50 by linarith)]

theorem increment_bound {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {C : ℝ}
    (hD : ∀ z : ℂ, 10≤z.re → |z.im|≤1/4 →
      ‖deriv (SM23.th G) z - ((Real.log (z.re/(2*Real.pi))/2:ℝ):ℂ)‖ ≤ C/z.re)
    (hC : 0 ≤ C) {c : ℝ} (hc : 60 ≤ c) {w : ℂ} (hw : ‖w‖ ≤ 50) (hi : |w.im| ≤ 1/4) :
    ‖SM23.th G ((c:ℂ)+w) - (SM23.th G c + ((Real.log (c/(2*Real.pi))/2:ℝ):ℂ)*w)‖ ≤
      (50*(C+25))/(c-50) := by
  let b : ℂ := ((Real.log (c/(2*Real.pi))/2:ℝ):ℂ)
  let S : Set ℂ := closedBall (c:ℂ) 50 ∩ ({z | -(1/4:ℝ) ≤ z.im} ∩ {z | z.im ≤ 1/4})
  have hs : Convex ℝ S := (convex_closedBall _ _).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have hre (z : ℂ) (hz : z ∈ S) : |z.re-c| ≤ 50 := by
    have hz' : ‖z-(c:ℂ)‖ ≤ 50 := by simpa [dist_eq_norm] using hz.1
    simpa using (Complex.abs_re_le_norm (z-(c:ℂ))).trans hz'
  have him (z : ℂ) (hz : z ∈ S) : |z.im| ≤ 1/4 := abs_le.mpr hz.2
  let f : ℂ → ℂ := fun z => SM23.th G z - b*z
  have hf (z : ℂ) (hz : z ∈ S) : HasDerivAt f (deriv (SM23.th G) z-b) z := by
    exact (phase_diff hG (him z hz)).hasDerivAt.sub
      (by simpa using (hasDerivAt_id z).const_mul b)
  have hd (z : ℂ) (hz : z ∈ S) : ‖deriv f z‖ ≤ (C+25)/(c-50) := by
    rw [(hf z hz).deriv]
    have hzre : c-50 ≤ z.re := by linarith [(abs_le.mp (hre z hz)).1]
    have h₁ := (hD z (by linarith) (him z hz)).trans
      (div_le_div_of_nonneg_left hC (by linarith) hzre)
    have h₂ := log_difference (show 50 < c by linarith) (hre z hz)
    have h₂' : ‖((Real.log (z.re/(2*Real.pi))/2:ℝ):ℂ)-b‖ ≤ 25/(c-50) := by
      dsimp only [b]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (by rw [add_div]; exact add_le_add h₁ h₂')
  have hzero : (c:ℂ) ∈ S := by simp [S]
  have hlast : (c:ℂ)+w ∈ S := by
    simpa [S, mem_closedBall, dist_eq_norm, abs_le, and_assoc] using And.intro hw hi
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt) hd hs hzero hlast
  rw [show f ((c:ℂ)+w)-f (c:ℂ) = SM23.th G ((c:ℂ)+w)-(SM23.th G c+b*w) by
    dsimp [f]; ring, add_sub_cancel_left] at h
  refine h.trans ?_
  calc
    _ ≤ ((C+25)/(c-50))*50 :=
      mul_le_mul_of_nonneg_left hw (div_nonneg (by linarith) (by linarith))
    _ = _ := by ring

private theorem absolute_window {w : ℂ} (hre : |w.re| ≤ 7) (him : |w.im| ≤ 2) : ‖w‖ ≤ 9 := by
  linarith [Complex.norm_le_abs_re_add_abs_im w]

private theorem log_eventually (u : ℝ) : ∀ᶠ K : ℕ in atTop, u ≤ Real.log (K:ℝ) :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop u)

private theorem cast_eventually (u : ℝ) : ∀ᶠ K : ℕ in atTop, u ≤ (K:ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop u)

theorem low_shift (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (d : ℝ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ (y : ℝ) (w : ℂ),
    d*(K:ℝ) ≤ y → y ≤ K → |w.re| ≤ 7 → |w.im| ≤ 2/Real.log K →
    ‖SM23.th G ((y:ℂ)+w)-(SM23.th G y+((Real.log (y/(2*Real.pi))/2:ℝ):ℂ)*w)‖ ≤ ε := by
  obtain ⟨C, hC, hD⟩ := theta_deriv hG
  filter_upwards [log_eventually 8, cast_eventually ((60+50*(C+25)/ε)/d)] with K hlog hK
  intro y w hy _ hre him
  have h₀ : 60+50*(C+25)/ε ≤ y := ((div_le_iff₀ hd).mp hK).trans (by simpa [mul_comm] using hy)
  have hy' : 60 ≤ y := by linarith [show 0 ≤ 50*(C+25)/ε by positivity]
  have him' : |w.im| ≤ 1/4 := him.trans ((div_le_iff₀ (by linarith : 0 < Real.log K)).2 (by linarith))
  have hw := absolute_window hre (him'.trans (by norm_num))
  refine (increment_bound hG hD hC.le hy' (hw.trans (by norm_num)) him').trans ?_
  apply (div_le_iff₀ (by linarith : 0 < y-50)).2
  have he := (div_le_iff₀ hε).mp (show 50*(C+25)/ε ≤ y-50 by linarith)
  simpa [mul_comm] using he

private theorem high_log {K c : ℝ} (hk : 1 ≤ K) (h₁ : 2*Real.pi*K^2 ≤ c)
    (h₂ : c ≤ 2*Real.pi*K^2+a*K) :
    0 ≤ Real.log (c/(2*Real.pi)) - 2*Real.log K ∧
      Real.log (c/(2*Real.pi)) - 2*Real.log K ≤ 1/K := by
  have hkp : 0 < K := by linarith
  have hp : 0 < 2*Real.pi := by positivity
  have hc : 0 < c := (by positivity : 0 < 2*Real.pi*K^2).trans_le h₁
  have he : Real.log (c/(2*Real.pi)) - 2*Real.log K = Real.log (c/(2*Real.pi*K^2)) := by
    rw [show c/(2*Real.pi*K^2) = (c/(2*Real.pi))/K^2 by ring, Real.log_div (div_pos hc hp).ne' (pow_pos hkp 2).ne',
      Real.log_pow]
    norm_num
  rw [he]
  refine ⟨Real.log_nonneg ((one_le_div (by positivity)).2 h₁), ?_⟩
  refine (Real.log_le_sub_one_of_pos (div_pos hc (by positivity))).trans ?_
  rw [div_sub_one (by positivity : 2*Real.pi*K^2 ≠ 0)]
  apply (div_le_div_iff₀ (by positivity) hkp).2
  have ha : a ≤ 2*Real.pi := by linarith [a_bounds.2, Real.pi_gt_three]
  have h₃ : c - 2*Real.pi*K^2 ≤ 2*Real.pi*K := by
    linarith [mul_le_mul_of_nonneg_right ha hkp.le]
  nlinarith [mul_le_mul_of_nonneg_right h₃ hkp.le]

theorem high_theta (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ (c : ℝ) (w σ : ℂ),
    2*Real.pi*(K:ℝ)^2 ≤ c → c ≤ 2*Real.pi*(K:ℝ)^2+a*K →
    |w.re|≤7 → |w.im|≤2/Real.log K → ‖σ‖≤40 →
    ‖SM23.th G ((c:ℂ)+w+σ/(Real.log K:ℂ))-
      (SM23.th G c + (Real.log K:ℂ)*w + σ)‖ ≤ ε := by
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  filter_upwards [log_eventually 168, cast_eventually 1,
    cast_eventually (60+100*(C+25)/ε), cast_eventually (50/ε)] with K hlog hk hK hs
  intro c w σ hc hc' hre him hσ
  have hkp : 0 < (K:ℝ) := by linarith
  have hL : 0 < Real.log K := by linarith
  have hLc : (Real.log K:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hck : (K:ℝ) ≤ c := by nlinarith [Real.pi_gt_three]
  have hc60 : 60 ≤ c := by linarith [show 0 ≤ 100*(C+25)/ε by positivity]
  let s := σ/(Real.log K:ℂ)
  have hsNorm : ‖s‖ ≤ 40/Real.log K := by
    dsimp only [s]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hσ hL.le
  have hwi : |w.im| ≤ 2 := him.trans ((div_le_iff₀ hL).2 (by linarith))
  have hv : ‖w+s‖ ≤ 50 := by
    have hsb := hsNorm.trans ((div_le_iff₀ hL).2 (show 40 ≤ 1*Real.log K by linarith))
    linarith [norm_add_le w s, absolute_window hre hwi]
  have hvi : |(w+s).im| ≤ 1/4 := by
    rw [Complex.add_im]
    refine (abs_add_le _ _).trans ?_
    have hsi := (Complex.abs_im_le_norm s).trans hsNorm
    calc
      _ ≤ 2/Real.log K + 40/Real.log K := add_le_add him hsi
      _ ≤ 1/4 := by rw [← add_div]; exact (div_le_iff₀ hL).2 (by linarith)
  have hsA : ‖SM23.th G ((c:ℂ)+(w+s)) -
      (SM23.th G c + ((Real.log (c/(2*Real.pi))/2:ℝ):ℂ)*(w+s))‖ ≤ ε/2 := by
    refine (increment_bound hG hD hC.le hc60 hv hvi).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < c-50)).2
    have he := (div_le_iff₀ hε).mp (show 100*(C+25)/ε ≤ c-50 by linarith)
    linarith
  have hsB : ‖((Real.log (c/(2*Real.pi))/2:ℝ):ℂ) - (Real.log K:ℂ)‖ ≤ 1/(2*K) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h₁,h₂⟩ := high_log hk hc hc'
    rw [abs_of_nonneg (by linarith)]
    linarith [show (1:ℝ)/(2*K) = (1/K)/2 by ring]
  have hsC : ((Real.log K:ℂ)*(w+s)) = (Real.log K:ℂ)*w+σ := by
    dsimp only [s]
    rw [mul_add, ← mul_div_assoc, mul_comm (Real.log K:ℂ) σ, mul_div_cancel_right₀ _ hLc]
  rw [add_assoc, add_assoc (SM23.th G c), ← hsC]
  change ‖SM23.th G ((c:ℂ)+(w+s)) - (SM23.th G c + (Real.log K:ℂ)*(w+s))‖ ≤ ε
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (SM23.th G c + ((Real.log (c/(2*Real.pi))/2:ℝ):ℂ)*(w+s)) _).trans ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul]
  have hB := mul_le_mul hsB hv (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ)/(2*K))
  have hC' : (1:ℝ)/(2*K)*50 ≤ ε/2 := by
    have he := (div_le_iff₀ hε).mp hs
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)*K)).2 (by linarith)
  linarith [hB.trans hC']

end Shift18
