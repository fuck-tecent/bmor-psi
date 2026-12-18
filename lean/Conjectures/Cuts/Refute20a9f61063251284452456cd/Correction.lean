import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PhaseShift

open Filter Set Metric
open scoped Topology

namespace Shift20

open Shift18

private noncomputable def normalized (u : ℂ × ℂ) : ℂ :=
  u.2^(-1/4:ℂ) * SM23.Psi u.1

private noncomputable def correctionRegion : Set (ℂ × ℂ) := closedBall (2/5:ℂ) (1/16) ×ˢ closedBall 1 (1/2)

private theorem cos_scaled_ne {w : ℂ} (h : ∀ k : ℤ, w.re ≠ (2*(k:ℝ)+1)/4) :
    Complex.cos (2*(Real.pi:ℂ)*w) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k hk
  apply h k
  have hh := congrArg Complex.re hk
  simp [Complex.mul_re] at hh
  have h₀ : Real.pi*(4*w.re-(2*(k:ℝ)+1)) = 0 := by linear_combination 2*hh
  have he := (mul_eq_zero.mp h₀).resolve_left Real.pi_pos.ne'
  linarith only [he]

private theorem psi_good {p : ℂ} (hp : p ∈ closedBall (2/5:ℂ) (1/16)) :
    SM23.Psi p ≠ 0 ∧ ContinuousAt SM23.Psi p := by
  have hp' : ‖p-(2/5:ℂ)‖ ≤ 1/16 := by simpa [mem_closedBall, dist_eq_norm] using hp
  have hr := (Complex.abs_re_le_norm (p-(2/5:ℂ))).trans hp'
  have hi := (Complex.abs_im_le_norm (p-(2/5:ℂ))).trans hp'
  norm_num at hr hi
  have hr₁ : 1/3 ≤ p.re := by linarith [(abs_le.mp hr).1]
  have hr₂ : p.re ≤ 1/2 := by linarith [(abs_le.mp hr).2]
  have hPatch : ¬(p=1/4 ∨ p=3/4) := by
    rintro (he|he)
    · rw [he] at hr₁
      norm_num at hr₁
    · rw [he] at hr₂
      norm_num at hr₂
  have hden : Complex.cos (2*(Real.pi:ℂ)*p) ≠ 0 := by
    apply cos_scaled_ne
    intro k hk
    have hk₁ : (0:ℤ) < k := by
      by_contra! bad
      have hc : (k:ℝ) ≤ 0 := by exact_mod_cast bad
      linarith
    have hk₂ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hnum : Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16)) ≠ 0 := by
    apply cos_scaled_ne
    intro k hk
    norm_num [pow_two, Complex.mul_re, Complex.sub_re, Complex.div_re] at hk
    have hh : p.im^2 ≤ (1/16:ℝ)^2 := by
      have h₁ : 0 ≤ p.im+1/16 := by linarith [(abs_le.mp hi).1]
      have h₂ : 0 ≤ 1/16-p.im := by linarith [(abs_le.mp hi).2]
      nlinarith [mul_nonneg h₁ h₂]
    have ha : (-(1:ℝ)/2) < p.re^2-p.im^2-p.re-1/16 := by
      nlinarith [sq_nonneg (p.re-1/2)]
    have hb : p.re^2-p.im^2-p.re-1/16 < -(1:ℝ)/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hr₂), sq_nonneg p.im]
    have hk₁ : k < -1 := by
      by_contra! hk₁
      have hc : (-1:ℝ) ≤ k := by exact_mod_cast hk₁
      nlinarith
    have hk₂ : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    nlinarith
  refine ⟨by rw [SM23.Psi, ite_eq_right hPatch]; exact div_ne_zero hnum hden, ?_⟩
  have hcont : ContinuousAt (fun w : ℂ =>
      Complex.cos (2*(Real.pi:ℂ)*(w^2-w-1/16))/Complex.cos (2*(Real.pi:ℂ)*w)) p :=
    have hid : Continuous (fun z : ℂ => z) := continuous_id
    have hprod : Continuous (fun z : ℂ => 2*(Real.pi:ℂ)*(z^2-z-1/16)) :=
      continuous_const.mul (((hid.pow 2).sub hid).sub continuous_const)
    have hlin : Continuous (fun z : ℂ => 2*(Real.pi:ℂ)*z) := continuous_const.mul hid
    ((Complex.continuous_cos.comp hprod).continuousAt).div
      ((Complex.continuous_cos.comp hlin).continuousAt) hden
  have hne : ∀ᶠ w in 𝓝 p, ¬(w=1/4 ∨ w=3/4) :=
    ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds hPatch)
  exact hcont.congr (by filter_upwards [hne] with w hw; rw [SM23.Psi, ite_eq_right hw])

private theorem correction_pos {u : ℂ × ℂ} (hu : u ∈ correctionRegion) : 0 < ‖normalized u‖ := by
  have h : ‖u.2-1‖ ≤ 1/2 := by simpa [mem_closedBall, dist_eq_norm] using hu.2
  have hre := Complex.abs_re_le_norm (u.2-1)
  have hpos : 0 < u.2.re := by simp at hre; linarith [(abs_le.mp (hre.trans h)).1]
  have hn : u.2 ≠ 0 := fun h => by simp [h] at hpos
  exact norm_pos_iff.mpr (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hn)) (psi_good hu.1).1)

private theorem correction_cont : ContinuousOn normalized correctionRegion := by
  intro u hu
  have h : ‖u.2-1‖ ≤ 1/2 := by simpa [mem_closedBall, dist_eq_norm] using hu.2
  have hre := Complex.abs_re_le_norm (u.2-1)
  have hpos : 0 < u.2.re := by simp at hre; linarith [(abs_le.mp (hre.trans h)).1]
  have hcp : ContinuousAt (fun z : ℂ => z^(-1/4:ℂ)) u.2 :=
    continuousAt_cpow_const (Complex.mem_slitPlane_iff.2 (Or.inl hpos))
  exact ((hcp.comp continuous_snd.continuousAt).mul
    ((psi_good hu.1).2.comp continuous_fst.continuousAt)).continuousWithinAt

private theorem correction_uniform (ε : ℝ) (hε : 0 < ε) : ∃ M δ : ℝ, 0<M ∧ 0<δ ∧
    (∀ u ∈ correctionRegion, 0 < ‖normalized u‖ ∧ ‖normalized u‖ ≤ M) ∧
    ∀ u ∈ correctionRegion, ∀ v ∈ correctionRegion, dist u v ≤ δ →
      ‖normalized v-normalized u‖ ≤ ε*‖normalized u‖ := by
  have hC : IsCompact correctionRegion := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hN : correctionRegion.Nonempty := ⟨(2/5,1), by norm_num [correctionRegion, mem_closedBall]⟩
  obtain ⟨u, hu, hmin⟩ := hC.exists_isMinOn hN correction_cont.norm
  obtain ⟨v, hv, hmax⟩ := hC.exists_isMaxOn hN correction_cont.norm
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hC.uniformContinuousOn_of_continuous correction_cont) _ (mul_pos hε (correction_pos hu))
  refine ⟨‖normalized v‖, δ, correction_pos hv, hδ,
    fun p hp => ⟨correction_pos hp, hmax hp⟩, fun p hp q hq hh => ?_⟩
  have h := hd q hq p hp (by rwa [dist_comm])
  rw [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hmin hp) hε.le)

private noncomputable def rad (z : ℂ) : ℂ := z/(2*(Real.pi:ℂ))

private noncomputable def coord (k : ℝ) (z : ℂ) : ℂ × ℂ :=
  ((rad z)^(1/2:ℂ)-(k:ℂ), rad z/((k:ℂ)^2))

private theorem root_sq (z : ℂ) : (z^(1/2:ℂ))^2 = z := by
  simp

private theorem delta_rad {k : ℝ} {z : ℂ} (hk : 1000 ≤ k) {c : ℝ}
    (hc : 2*Real.pi*k^2+(49/10)*k ≤ c)
    (hc' : c ≤ 2*Real.pi*k^2+(247/50)*k) (hz : ‖z-(c:ℂ)‖ ≤ 10) :
    ‖rad z-((k^2+(4/5)*k:ℝ):ℂ)‖ ≤ k/25 := by
  have hp : (2*(Real.pi:ℂ)) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2*Real.pi).ne'
  have he : rad z-((k^2+(4/5)*k:ℝ):ℂ) =
      (z-((2*Real.pi*(k^2+(4/5)*k):ℝ):ℂ))/(2*(Real.pi:ℂ)) := by
    unfold rad
    push_cast
    field_simp
  have hcoeff₁ : (49/10:ℝ) ≤ 2*Real.pi*(4/5) := by linarith [Real.pi_gt_d2]
  have hcoeff₂ : 2*Real.pi*(4/5) ≤ 51/10 := by linarith [Real.pi_lt_d2]
  have hbase : |c - 2*Real.pi*(k^2+(4/5)*k)| ≤ k/5 := by
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_right hcoeff₁ (by linarith : 0≤k)
    have h₂ := mul_le_mul_of_nonneg_right hcoeff₂ (by linarith : 0≤k)
    constructor <;> nlinarith only [hc,hc',h₁,h₂]
  rw [he, norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ (by positivity)).2
  have hs : ‖z-((2*Real.pi*(k^2+(4/5)*k):ℝ):ℂ)‖ ≤ 10+k/5 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (c:ℂ) _).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add hz hbase
  refine hs.trans ?_
  have ht := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by linarith : 0 ≤ k/25)
  nlinarith only [ht,hk]

private theorem near_rad {k : ℝ} {z : ℂ} (hk : 1000 ≤ k)
    (h : ‖rad z-((k^2+(4/5)*k:ℝ):ℂ)‖ ≤ k/25) :
    ‖rad z-((k^2:ℝ):ℂ)‖ ≤ k := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((k^2+(4/5)*k:ℝ):ℂ)) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show k^2+4/5*k-k^2=4/5*k by ring, abs_of_nonneg (by linarith)]
  linarith

private theorem re_rad {k : ℝ} {z : ℂ} (hk : 1000 ≤ k) (h : ‖rad z-((k^2:ℝ):ℂ)‖ ≤ k) :
    0 < (rad z).re ∧ k/2 ≤ ((rad z)^(1/2:ℂ)).re := by
  have hd := (Complex.abs_re_le_norm (rad z-((k^2:ℝ):ℂ))).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at hd
  have hp : 0 < (rad z).re := by nlinarith [(abs_le.mp hd).1]
  refine ⟨hp, ?_⟩
  refine (Real.le_sqrt_of_sq_le (show (k/2)^2 ≤ (rad z).re by
    nlinarith [(abs_le.mp hd).1])).trans (SM23.re_cpow_half_bounds (rad z) hp).1

private theorem coord_mem {k : ℝ} {z : ℂ} (hk : 1000 ≤ k)
    (hΔ : ‖rad z-((k^2+(4/5)*k:ℝ):ℂ)‖ ≤ k/25) : coord k z ∈ correctionRegion := by
  have h := near_rad hk hΔ
  have hp : 0 < k := by linarith
  let s := (rad z)^(1/2:ℂ)
  have hs : s^2 = rad z := root_sq _
  have hRe := (re_rad hk h).2
  change s-(k:ℂ) ∈ closedBall (2/5:ℂ) (1/16) ∧ rad z/(k:ℂ)^2 ∈ closedBall (1:ℂ) (1/2)
  rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
  constructor
  · have hnorm : k ≤ ‖s+(k:ℂ)‖ := by
      have ht := Complex.abs_re_le_norm (s+(k:ℂ))
      have h₀ : 0 ≤ s.re+k := by linarith
      rw [Complex.add_re, Complex.ofReal_re, abs_of_nonneg h₀] at ht
      linarith
    have hmul : (s-(k:ℂ))*(s+(k:ℂ)) = rad z-((k^2:ℝ):ℂ) := by push_cast; rw [← hs]; ring
    have hp' : ‖s-(k:ℂ)‖ ≤ 1 := by
      apply le_of_mul_le_mul_right _ hp
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
        (by simpa only [← norm_mul, hmul] using h)
    have hmul' : (s-(k:ℂ)-2/5)*(s+(k:ℂ)) =
        (rad z-((k^2+(4/5)*k:ℝ):ℂ))-(2/5)*(s-(k:ℂ)) := by
      push_cast
      rw [← hs]
      ring
    have hbig : ‖(s-(k:ℂ)-2/5)*(s+(k:ℂ))‖ ≤ k/16 := by
      rw [hmul']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(2/5:ℂ)‖ = 2/5 by norm_num]
      linarith only [hΔ,hp',hk]
    rw [norm_mul] at hbig
    apply le_of_mul_le_mul_right _ hp
    refine ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans hbig).trans_eq ?_
    ring
  · have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have he : rad z/(k:ℂ)^2-1 = (rad z-((k^2:ℝ):ℂ))/(k:ℂ)^2 := by
      push_cast
      field_simp
    rw [he, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (div_le_iff₀ (by positivity)).2 (h.trans (by nlinarith))

private theorem coord_close {k : ℝ} {z w : ℂ} (hk : 1000 ≤ k)
    (hz : ‖rad z-((k^2:ℝ):ℂ)‖ ≤ k) (hw : ‖rad w-((k^2:ℝ):ℂ)‖ ≤ k)
    (h : ‖z-w‖ ≤ 1) : dist (coord k z) (coord k w) ≤ 1/k := by
  have hp : 0 < k := by linarith
  have hr : ‖rad z-rad w‖ ≤ 1 := by
    rw [rad, rad, ← sub_div, norm_div, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ (by positivity)).2 (by linarith [Real.pi_gt_three])
  let s := (rad z)^(1/2:ℂ)
  let t := (rad w)^(1/2:ℂ)
  have hs : s^2 = rad z := root_sq _
  have ht : t^2 = rad w := root_sq _
  have hsre : k/2 ≤ s.re := (re_rad hk hz).2
  have htre : k/2 ≤ t.re := (re_rad hk hw).2
  have hn : k ≤ ‖s+t‖ := by
    have ha := Complex.abs_re_le_norm (s+t)
    rw [Complex.add_re, abs_of_nonneg (by linarith)] at ha
    linarith
  have hmul : (s-t)*(s+t) = rad z-rad w := by rw [← hs, ← ht]; ring
  have hrp : ‖s-t‖*‖s+t‖ ≤ 1 := by rwa [← norm_mul, hmul]
  have hx := mul_le_mul_of_nonneg_left hn (norm_nonneg (s-t))
  rw [Prod.dist_eq, max_le_iff]
  unfold coord
  simp only [dist_eq_norm, sub_sub_sub_cancel_right]
  constructor
  · exact (le_div_iff₀ hp).2 (hx.trans hrp)
  · rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact ((div_le_div_of_nonneg_right hr (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith)))

private noncomputable def prefactor (K : ℕ) : ℂ := (-1:ℂ)^(K-1) * ((K:ℂ)^2)^(-1/4:ℂ)

private theorem correction_factor {K : ℕ} (hk : 1000 ≤ (K:ℝ))
    (z : ℂ) :
    SM23.Rr K z = prefactor K * normalized (coord (K:ℝ) z) := by
  have hp : 0 < (K:ℝ) := by linarith
  have hk0 : (K:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have hc : (((K:ℂ)^2) * (rad z/((K:ℂ)^2)))^(-1/4:ℂ) =
      ((K:ℂ)^2)^(-1/4:ℂ) * (rad z/((K:ℂ)^2))^(-1/4:ℂ) := by
    apply Complex.mul_cpow
    rw [show ((K:ℂ)^2).arg = 0 by
      rw [show (K:ℂ)^2 = (((K:ℝ)^2:ℝ):ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by positivity), zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [mul_comm ((K:ℂ)^2), div_mul_cancel₀ _ hk0] at hc
  rw [SM23.Rr_eq]
  change (-1:ℂ)^(K-1) * (rad z)^(-1/4:ℂ) * SM23.Psi ((rad z)^(1/2:ℂ)-(K:ℂ)) = _
  have he : ((K:ℝ):ℂ) = (K:ℂ) := Complex.ofReal_natCast _
  unfold prefactor normalized coord
  rw [he, hc]
  ring

private theorem norm_prefactor {K : ℕ} (hk : 0 < (K:ℝ)) : ‖prefactor K‖ = (K:ℝ)^(-1/2:ℝ) := by
  rw [prefactor, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show (K:ℂ)^2 = (((K:ℝ)^2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), show (-1/4:ℂ).re = -1/4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
  norm_num

/-- Uniform stability of the first correction across the microscopic displacements. -/
theorem correction_shift (ε : ℝ) (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop,
    ∀ (c : ℝ) (w σ : ℂ), 2*Real.pi*(K:ℝ)^2+(49/10)*K≤c → c≤2*Real.pi*(K:ℝ)^2+(247/50)*(K:ℝ) →
    |w.re|≤7 → |w.im|≤2/Real.log K → ‖σ‖≤40 →
    ‖SM23.Rr K ((c:ℂ)+w+σ/(Real.log K:ℂ)) - SM23.Rr K ((c:ℂ)+w)‖ ≤
      ε*‖SM23.Rr K ((c:ℂ)+w)‖ ∧ 0<‖SM23.Rr K ((c:ℂ)+w)‖ ∧
      ‖SM23.Rr K ((c:ℂ)+w)‖ ≤ (K:ℝ)^(-(3:ℝ)/8) := by
  obtain ⟨M, δ, hM, hδ, hN, hU⟩ := correction_uniform ε hε
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hPow := (tendsto_rpow_atTop (y := (1:ℝ)/8) (by norm_num)).comp hCast
  filter_upwards [hCast.eventually (eventually_ge_atTop (1000:ℝ)),
    hCast.eventually (eventually_ge_atTop (1/δ)),
    hLog.eventually (eventually_ge_atTop (40:ℝ)),
    hPow.eventually (eventually_ge_atTop M)] with K hK hKδ hlog hKM
  intro c w σ hc hc' hw hwi hσ
  change 40 ≤ Real.log (K:ℝ) at hlog
  change M ≤ (K:ℝ)^(1/8:ℝ) at hKM
  have hL : 0 < Real.log K := by linarith
  have hwi' : |w.im| ≤ 2 := hwi.trans ((div_le_iff₀ hL).2 (by linarith))
  have hwn : ‖w‖ ≤ 9 := by linarith [Complex.norm_le_abs_re_add_abs_im w]
  let s : ℂ := σ/(Real.log K:ℂ)
  have hs : ‖s‖ ≤ 1 := by
    dsimp only [s]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact (div_le_iff₀ hL).2 (by linarith)
  let z : ℂ := (c:ℂ)+w
  let z' : ℂ := z+s
  let k : ℝ := K
  have hz : ‖z-(c:ℂ)‖ ≤ 10 := by
    simpa [z] using hwn.trans (by norm_num : (9:ℝ) ≤ 10)
  have hz' : ‖z'-(c:ℂ)‖ ≤ 10 := by
    have he : z'-(c:ℂ) = w+s := by dsimp [z',z]; ring
    rw [he]
    linarith only [norm_add_le w s,hwn,hs]
  have hzΔ := delta_rad hK hc hc' hz
  have hzΔ' := delta_rad hK hc hc' hz'
  have hzR := near_rad hK hzΔ
  have hzR' := near_rad hK hzΔ'
  have hzu := coord_mem hK hzΔ
  have hzv := coord_mem hK hzΔ'
  have hd : ‖z-z'‖ ≤ 1 := by simpa [z'] using hs
  have hd' := coord_close hK hzR hzR' hd
  have hp : 0<k := by change 0<(K:ℝ); linarith
  have hδ' : 1/k ≤ δ := by
    exact (div_le_iff₀ hp).2 (by linarith [(div_le_iff₀ hδ).mp hKδ])
  have hfinal := hU (coord k z) hzu (coord k z') hzv (hd'.trans hδ')
  change ‖SM23.Rr K z' - SM23.Rr K z‖ ≤ ε * ‖SM23.Rr K z‖ ∧
    0 < ‖SM23.Rr K z‖ ∧ ‖SM23.Rr K z‖ ≤ (K:ℝ)^(-(3:ℝ)/8)
  rw [correction_factor hK z, correction_factor hK z', ← mul_sub, norm_mul, norm_mul,
    norm_prefactor hp]
  have hPowpos : 0 < k^(-1/2:ℝ) := Real.rpow_pos_of_pos hp _
  have hMass := hN (coord k z) hzu
  refine ⟨?_, mul_pos hPowpos hMass.1, ?_⟩
  · calc
      _ ≤ k^(-1/2:ℝ)*(ε*‖normalized (coord k z)‖) := mul_le_mul_of_nonneg_left hfinal hPowpos.le
      _ = _ := by ring
  · calc
      _ ≤ k^(-1/2:ℝ)*M := mul_le_mul_of_nonneg_left hMass.2 hPowpos.le
      _ ≤ k^(-1/2:ℝ)*k^(1/8:ℝ) := mul_le_mul_of_nonneg_left hKM hPowpos.le
      _ = _ := by rw [← Real.rpow_add hp]; norm_num [k]

theorem high_shift (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ (c : ℝ) (w σ : ℂ),
    2*Real.pi*(K:ℝ)^2+(49/10)*K ≤ c → c ≤ 2*Real.pi*(K:ℝ)^2+(247/50)*(K:ℝ) →
    |w.re|≤7 → |w.im|≤2/Real.log K → ‖σ‖≤40 →
    ‖SM23.th G ((c:ℂ)+w+σ/(Real.log K:ℂ))-
      (SM23.th G c + (Real.log K:ℂ)*w + σ)‖ ≤ ε ∧
    ‖SM23.Rr K ((c:ℂ)+w+σ/(Real.log K:ℂ)) - SM23.Rr K ((c:ℂ)+w)‖ ≤
      ε*‖SM23.Rr K ((c:ℂ)+w)‖ ∧ 0<‖SM23.Rr K ((c:ℂ)+w)‖ ∧
      ‖SM23.Rr K ((c:ℂ)+w)‖ ≤ (K:ℝ)^(-(3:ℝ)/8) := by
  filter_upwards [high_theta G hG ε hε, correction_shift ε hε] with K h₁ h₂
  intro c w σ hc hc' hw hwi hσ
  have hc'' : c ≤ 2*Real.pi*(K:ℝ)^2+a*K := by
    have h := mul_le_mul_of_nonneg_right (show (247/50:ℝ) ≤ a by linarith [a_bounds.1])
      (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    linarith
  have hc₀ : 2*Real.pi*(K:ℝ)^2 ≤ c := by linarith [show 0 ≤ (K:ℝ) from Nat.cast_nonneg K]
  exact ⟨h₁ c w σ hc₀ hc'' hw hwi hσ, h₂ c w σ hc hc' hw hwi hσ⟩

/-- A uniform lower bound for the correction on the relevant slice of the high window. -/
theorem correction_floor : ∀ᶠ K : ℕ in atTop, ∀ (c : ℝ) (z : ℂ),
    2*Real.pi*(K:ℝ)^2+(49/10)*K≤c → c≤2*Real.pi*(K:ℝ)^2+(247/50)*(K:ℝ) → |z.re|≤7 →
    |z.im|≤2/Real.log K → (1/(K:ℝ)) ≤ ‖SM23.Rr K ((c:ℂ)+z)‖ := by
  have hC : IsCompact correctionRegion := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hN : correctionRegion.Nonempty := ⟨(2/5,1), by norm_num [correctionRegion, mem_closedBall]⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hN correction_cont.norm
  let b := ‖normalized p‖
  have hb : 0 < b := correction_pos hp
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hPow := (tendsto_rpow_atTop (y := (1:ℝ)/2) (by norm_num)).comp hCast
  filter_upwards [hCast.eventually (eventually_ge_atTop (1000:ℝ)),
    hLog.eventually (eventually_ge_atTop (40:ℝ)),
    hPow.eventually (eventually_ge_atTop (1/b))] with K hK hl hk
  intro c z hc hc' hz hzi
  change 40 ≤ Real.log (K:ℝ) at hl
  change 1/b ≤ (K:ℝ)^(1/2:ℝ) at hk
  have hK0 : 0<(K:ℝ) := by linarith
  have hL : 0<Real.log K := by linarith
  have hzi' : |z.im| ≤ 2 := hzi.trans ((div_le_iff₀ hL).2 (by linarith))
  have hn : ‖z‖ ≤ 9 := by linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hr : ‖((c:ℂ)+z)-(c:ℂ)‖ ≤ 10 := by
    simpa using hn.trans (by norm_num : (9:ℝ) ≤ 10)
  have hcoord := coord_mem hK (delta_rad hK hc hc' hr)
  have hle : 1 ≤ (K:ℝ)^(1/2:ℝ)*b := by
    simpa [mul_comm] using (div_le_iff₀ hb).1 hk
  rw [correction_factor hK ((c:ℂ)+z), norm_mul, norm_prefactor hK0]
  have hhalf : 0 < (K:ℝ)^(-1/2:ℝ) := Real.rpow_pos_of_pos hK0 _
  calc
    1/(K:ℝ) = ((K:ℝ)^(-1/2:ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      norm_num [Real.rpow_neg_one, one_div]
    _ ≤ (K:ℝ)^(-1/2:ℝ)*b := by
      rw [sq]
      apply mul_le_mul_of_nonneg_left _ hhalf.le
      rw [show ((-1/2):ℝ) = -(1/2) by ring, Real.rpow_neg hK0.le, ← one_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hK0 _)).2 (by simpa [mul_comm] using hle)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmin hcoord) hhalf.le

end Shift20
