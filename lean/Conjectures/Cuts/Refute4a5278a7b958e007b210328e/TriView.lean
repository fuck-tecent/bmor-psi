import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Correction
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LowZeta
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaTri
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View

open Filter Set Metric Complex
open scoped Topology

noncomputable section
namespace Shift18

private theorem phase_error {x y : ℂ} {δ : ℝ} (h : ‖x-y‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖Complex.exp x-Complex.exp y‖ ≤ (2*δ)*‖Complex.exp y‖ := by
  rw [show Complex.exp x-Complex.exp y = (Complex.exp (x-y)-1)*Complex.exp y by
    rw [sub_mul, one_mul, ← Complex.exp_add]; congr 1; ring, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((Complex.norm_exp_sub_one_le (h.trans hδ)).trans (by linarith)) (norm_nonneg _)

private theorem exp_bound {z : ℂ} {H : ℝ} (hz : |z.im| ≤ H) :
    ‖Complex.exp (Complex.I*z)‖ ≤ Real.exp H ∧
      ‖Complex.exp (-Complex.I*z)‖ ≤ Real.exp H := by
  rw [Complex.norm_exp, Complex.norm_exp]
  constructor <;> apply Real.exp_le_exp.mpr <;> simp <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]

private theorem exp_low {z : ℂ} {H : ℝ} (hz : |z.im| ≤ H) :
    Real.exp (-H) ≤ ‖Complex.exp (Complex.I*z)‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp
  linarith [(abs_le.mp hz).2]

private theorem phase_analytic {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {z : ℂ}
    (hi : |z.im| < 1/4) : AnalyticAt ℂ (SM23.th G) z := by
  let S : Set ℂ := {w | |w.im| < 1/4}
  have hS : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hD : DifferentiableOn ℂ (SM23.th G) S := fun w hw =>
    (theta_hasDeriv G hG w (show |w.im| < 1/4 from hw).le).differentiableAt.differentiableWithinAt
  exact hD.analyticOnNhd hS z hi

private theorem actual_analytic {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    {K : ℕ} (hk : 1000 ≤ K) (c y : ℝ) (z : ℂ)
    (hDom : ∀ σ ∈ closedBall (0:ℂ) 40, let q := (c:ℂ)+z+σ/(Real.log K:ℂ);
      q ∈ SM23.Dom K ∧ |q.im| < 1/4) :
    AnalyticOnNhd ℂ (fun σ => actual G K c y σ z) (closedBall (0:ℂ) 40) := by
  intro σ hσ
  let q : ℂ → ℂ := fun s => (c:ℂ)+z+s/(Real.log K:ℂ)
  have hq : AnalyticAt ℂ q σ :=
    analyticAt_const.add analyticAt_id.div_const
  have hd : q σ ∈ SM23.Dom K ∧ |(q σ).im| < 1/4 := hDom σ hσ
  have hr : AnalyticAt ℂ (fun s => SM23.Rr K (q s)) σ :=
    (SM23.analyticAt_Rr K hk (q σ) hd.1).comp hq
  have hg : AnalyticAt ℂ (fun s => SM23.th G (q s)) σ :=
    (phase_analytic hG (z := q σ) hd.2).comp hq
  have ha : AnalyticAt ℂ (fun s => Complex.exp (Complex.I*SM23.th G (q s))) σ :=
    (analyticAt_const.mul hg).cexp'
  have hb : AnalyticAt ℂ (fun s => Complex.exp (-Complex.I*SM23.th G (q s))) σ :=
    (analyticAt_const.mul hg).cexp'
  exact (hr.add (ha.mul analyticAt_const)).add (hb.mul analyticAt_const)

private theorem ideal_split (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (K : ℕ) (c y : ℝ) (σ z : ℂ) :
    let H := SM23.th G c + (Real.log K:ℂ)*z + σ
    let L := SM23.th G y + (b y:ℂ)*z
    ideal G K c y σ z = Complex.exp (Complex.I*H)*Z ((y:ℂ)+z) +
      Complex.exp (-Complex.I*H)*Complex.exp (2*Complex.I*L)*Z ((y:ℂ)+z) := by
  dsimp only [ideal, P]
  have hc : ((SM23.th G (c:ℂ)).re:ℂ) = SM23.th G c := by
    apply Complex.ext <;> simp [SM23.th_ofReal_im G hG]
  have hy : ((SM23.th G (y:ℂ)).re:ℂ) = SM23.th G y := by
    apply Complex.ext <;> simp [SM23.th_ofReal_im G hG]
  simp only [Complex.ofReal_sub]
  rw [hc, hy, Complex.cos]
  have he : ∀ U V Q : ℂ,
      Complex.exp (Complex.I*U)*Q*(2*((Complex.exp ((V-U)*Complex.I)+
        Complex.exp (-(V-U)*Complex.I))/2)) =
      Complex.exp (Complex.I*V)*Q + Complex.exp (-Complex.I*V)*Complex.exp (2*Complex.I*U)*Q := by
    intro U V Q
    rw [show (2:ℂ)*((Complex.exp ((V-U)*Complex.I)+Complex.exp (-(V-U)*Complex.I))/2) =
      Complex.exp ((V-U)*Complex.I)+Complex.exp (-(V-U)*Complex.I) by ring,
      mul_add, mul_comm (Complex.exp (Complex.I*U)) Q, mul_assoc, mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> ring_nf
  let U := SM23.th G y+(b y:ℂ)*z
  let V := SM23.th G c+(Real.log K:ℂ)*z+σ
  have e₁ : SM23.th G c-SM23.th G y+((Real.log K:ℂ)-(b y:ℂ))*z+σ = V-U := by
    dsimp [U,V]; ring
  rw [e₁]
  exact he U V _

private theorem term_error {x y f g : ℂ} {δ : ℝ} (h : ‖x-y‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖Complex.exp x*f-Complex.exp y*g‖ ≤
      2*δ*‖Complex.exp y*g‖ + 3*‖Complex.exp y‖*‖f-g‖ := by
  have he := phase_error h hδ
  have hx : ‖Complex.exp x‖ ≤ 3*‖Complex.exp y‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (Complex.exp x) (Complex.exp y) 0
    simp only [sub_zero] at ht
    nlinarith [norm_nonneg (Complex.exp y)]
  rw [show Complex.exp x*f-Complex.exp y*g =
    Complex.exp x*(f-g)+(Complex.exp x-Complex.exp y)*g by ring, norm_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right hx (norm_nonneg (f-g))
  have h₂ := mul_le_mul_of_nonneg_right he (norm_nonneg g)
  nlinarith

private theorem low_ratio {K : ℝ} (hK : 0<K) {C η : ℝ}
    (h : C ≤ η*K^(7/40:ℝ)) : C*K^(-(3:ℝ)/8) ≤ η*K^(-(1:ℝ)/5) := by
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hK.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hK]
  norm_num

private theorem sigma_fit {K : ℕ} (hK : 1000 ≤ (K:ℝ)) (hL : 200 ≤ Real.log (K:ℝ))
    {c : ℝ} (hc : 2*Real.pi*(K:ℝ)^2+20≤c) (hc' : c≤2*Real.pi*(K:ℝ)^2+K/10)
    {z σ : ℂ} (hz : |z.re| ≤ 7) (hzi : |z.im| ≤ 2/Real.log K) (hσ : ‖σ‖ ≤ 40) :
    let q := (c:ℂ)+z+σ/(Real.log K:ℂ);
    q ∈ SM23.Dom K ∧ |q.im| < 1/4 := by
  let q := (c:ℂ)+z+σ/(Real.log K:ℂ)
  let z' := σ/(Real.log K:ℂ)
  have hp : 0 < Real.log K := by linarith
  have hq' : ‖z'‖ ≤ 40/Real.log K := by
    dsimp only [z']
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hσ hp.le
  have hq'' := hq'.trans ((div_le_iff₀ hp).2 (show 40≤1*Real.log K by linarith))
  have hr := abs_le.mp ((Complex.abs_re_le_norm z').trans hq'')
  have hh := abs_le.mp hz
  have ha : |q.im|<1/4 := by
    change |((c:ℂ)+z+z').im| < 1/4
    rw [Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add]
    refine ((abs_add_le _ _).trans (add_le_add hzi ((Complex.abs_im_le_norm z').trans hq'))).trans_lt ?_
    rw [← add_div]
    exact (div_lt_iff₀ hp).2 (by linarith)
  have hqr : q.re = c+z.re+z'.re := by change ((c:ℂ)+z+z').re = _; simp
  refine ⟨⟨?_, ?_, ha.trans (by norm_num)⟩, ha⟩
  · change 2*Real.pi*(K:ℝ)^2-3 < q.re
    rw [hqr]
    linarith
  · change q.re < 2*Real.pi*((K:ℝ)+1)^2+3
    rw [hqr]
    have hk' : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hk']

private theorem reflected_ideal {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    {K : ℕ} {c y : ℝ} {σ z : ℂ} (hr : 0 < ((y:ℂ)+z).re) (hi : |((y:ℂ)+z).im| < 1/2) :
    let H := SM23.th G c + (Real.log K:ℂ)*z + σ
    let L := SM23.th G y + (b y:ℂ)*z
    ideal G K c y σ z = Complex.exp (Complex.I*H)*Z ((y:ℂ)+z) +
      Complex.exp (-Complex.I*H+2*Complex.I*(L-SM23.th G ((y:ℂ)+z))) *
        star (Z (star ((y:ℂ)+z))) := by
  rw [ideal_split G hG, zeta_reflect hG hr hi]
  dsimp only
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  congr 3; ring

private theorem tri_split (K : ℕ) (G : ℂ → ℂ) (c y : ℝ) (σ z : ℂ) :
    let X := SM23.th G ((c:ℂ)+z)
    let f := F K ((y:ℂ)+z)
    let gs := star (F K (star ((y:ℂ)+z)))
    tri (Complex.exp (Complex.I*X)*f) (Complex.exp (-Complex.I*X)*gs) (SM23.Rr K ((c:ℂ)+z)) σ =
      Complex.exp (Complex.I*(X+σ))*f + Complex.exp (-Complex.I*(X+σ))*gs + SM23.Rr K ((c:ℂ)+z) := by
  dsimp only [tri]
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
/-- The frozen three-term polynomial controls both the actual and the limiting holomorphic families. -/
theorem tri_view_scale (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (d : ℝ) (hd : 0<d)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ,
    2*Real.pi*(K:ℝ)^2+20≤c → c≤2*Real.pi*(K:ℝ)^2+K/10 → d*K ≤ y → y ≤ K →
    ∀ z : ℂ, |z.re|≤7 → |z.im|≤2/Real.log K → ∃ A B C : ℂ,
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m ∧ (1/(K:ℝ)) ≤ m ∧ ‖F K ((y:ℂ)+z)‖ ≤ Real.exp 100*m ∧
    m ≤ Real.exp 100*(1+‖F K ((y:ℂ)+z)‖+‖F K ((y:ℂ)+star z)‖) ∧ AnalyticOnNhd ℂ (fun σ => actual G K c y σ z) (closedBall (0:ℂ) 40) ∧
    (∀ σ∈closedBall (0:ℂ) 40, ‖actual G K c y σ z-tri A B C σ‖ ≤ ε*m) ∧
    ((K:ℝ)^(-(1:ℝ)/5)<‖F K ((y:ℂ)+z)‖ → ∀ σ∈closedBall (0:ℂ) 40,
      ‖ideal G K c y σ z-tri A B C σ‖ ≤ ε*m) := by
  obtain ⟨C₀, hC₀, hZ⟩ := zeta_approx (d/2) (by positivity)
  let E := Real.exp 50
  let δ := min (1/4) (ε/(100*E^2))
  have hE : 0<E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ0 : δ ≤ 1/4 := min_le_left _ _
  have hδ1 : δ * (100*E^2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0<100*E^2)).mp (min_le_right _ _)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hPower := (tendsto_rpow_atTop (y := (7:ℝ)/40) (by norm_num)).comp hCast
  filter_upwards [high_shift G hG δ hδ, low_shift G hG d hd δ hδ, correction_floor,
    hCast.eventually (eventually_ge_atTop (1000:ℝ)),
    hCast.eventually (eventually_ge_atTop (16/d)),
    hLog.eventually (eventually_ge_atTop (200:ℝ)),
    hPower.eventually (eventually_ge_atTop (C₀/δ)),
    hPower.eventually (eventually_ge_atTop (1/δ))] with K hH hL hFloor hK hKd hlog hp₁ hp₂
  intro c y hc hc' hy hy' z hz hzi
  change 200≤Real.log (K:ℝ) at hlog
  change C₀/δ≤(K:ℝ)^(7/40:ℝ) at hp₁
  change 1/δ≤(K:ℝ)^(7/40:ℝ) at hp₂
  have hK0 : 0<(K:ℝ) := by linarith
  have hK' : 1000 ≤ K := by exact_mod_cast hK
  have hlog0 : 0 < Real.log K := by linarith
  have hc0 : 2*Real.pi*(K:ℝ)^2≤c := by linarith
  let q := (y:ℂ)+z
  let X := SM23.th G ((c:ℂ)+z)
  let f := F K q
  let g₀ := star (F K (star q))
  let A₀ := Complex.exp (Complex.I*X)*f
  let B₀ := Complex.exp (-Complex.I*X)*g₀
  let C₁ := SM23.Rr K ((c:ℂ)+z)
  let m := max (max ‖A₀‖ ‖B₀‖) ‖C₁‖
  have hzero := hH c z 0 hc0 hc' hz hzi (by simp)
  have hX : ‖X - (SM23.th G c + (Real.log K:ℂ)*z)‖ ≤ δ := by simpa [X] using hzero.1
  have hXim : |X.im| ≤ 3 := by
    have hdiff := (Complex.abs_im_le_norm (X-(SM23.th G c + (Real.log K:ℂ)*z))).trans hX
    have hl : Real.log K*|z.im| ≤ 2 := by
      have h := (le_div_iff₀ hlog0).mp hzi
      rwa [mul_comm] at h
    have eqim : (SM23.th G c + (Real.log K:ℂ)*z).im = Real.log K*z.im := by
      rw [Complex.add_im, SM23.th_ofReal_im G hG, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [Complex.sub_im, eqim] at hdiff
    have hsum : |X.im| ≤ |X.im-Real.log K*z.im|+|Real.log K*z.im| := by
      simpa only [sub_zero] using (abs_sub_le X.im (Real.log K*z.im) 0)
    refine hsum.trans ?_
    rw [abs_mul, abs_of_pos hlog0]
    linarith
  have hA : ‖A₀‖ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hB : ‖B₀‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hC : ‖C₁‖ ≤ m := le_max_right _ _
  have hm : 0 < m := hzero.2.2.1.trans_le hC
  have hf : ‖f‖ ≤ E*m := by
    have h := exp_low (hXim.trans (by norm_num : (3:ℝ) ≤ 50))
    have hh : Real.exp (-50)*‖f‖ ≤ m := (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by
      simpa [A₀, norm_mul] using hA)
    rw [Real.exp_neg] at hh
    have h₁ : ‖f‖/E ≤ m := by simpa [div_eq_inv_mul, E] using hh
    simpa [mul_comm] using (div_le_iff₀ hE).mp h₁
  have hm0 : (1/(K:ℝ)) ≤ m := (hFloor c z hc0 hc' hz hzi).trans hC
  have hBig : E ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
  have hm1 : ‖f‖ ≤ Real.exp 100*m := hf.trans (mul_le_mul_of_nonneg_right hBig hm.le)
  have hm2 : m ≤ Real.exp 100*(1+‖f‖+‖F K ((y:ℂ)+star z)‖) := by
    obtain ⟨he₁,he₂⟩ := exp_bound (hXim.trans (by norm_num : (3:ℝ) ≤ 50))
    have hfg : ‖g₀‖ = ‖F K ((y:ℂ)+star z)‖ := by simp [g₀,q]
    rw [← hfg]
    change max (max ‖A₀‖ ‖B₀‖) ‖C₁‖ ≤ _
    refine max_le (max_le ?_ ?_) ?_
    · dsimp only [A₀]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (he₁.trans hBig) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg g₀]) (Real.exp_nonneg _))
    · dsimp only [B₀]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (he₂.trans hBig) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg f]) (Real.exp_nonneg _))
    · have hC1 : ‖C₁‖ ≤ 1 := hzero.2.2.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
      exact hC1.trans ((by exact hE1.trans hBig : 1 ≤ Real.exp 100).trans
        (le_mul_of_one_le_right (Real.exp_nonneg _) (by linarith [norm_nonneg f,norm_nonneg g₀])))
  refine ⟨A₀,B₀,C₁,hm,hm0,hm1,hm2,actual_analytic hG hK' c y z (fun σ hσ =>
    sigma_fit hK hlog hc hc' hz hzi (by simpa [mem_closedBall, dist_eq_norm] using hσ)), ?_, ?_⟩
  · intro σ hσ
    have hσ' : ‖σ‖≤40 := by simpa [mem_closedBall, dist_eq_norm] using hσ
    let Q := SM23.th G ((c:ℂ)+z+σ/(Real.log K:ℂ))
    let U := X+σ
    have hS := hH c z σ hc0 hc' hz hzi hσ'
    have hQU : ‖Q-U‖ ≤ 2*δ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub Q (SM23.th G c + (Real.log K:ℂ)*z+σ) U
      have heq : SM23.th G c + (Real.log K:ℂ)*z+σ-U = -(X-(SM23.th G c+(Real.log K:ℂ)*z)) := by
        dsimp [U]; ring
      rw [heq, norm_neg] at hh
      linarith [hh, hS.1]
    have he' : 2*δ ≤ 1 := by linarith
    have huim : |U.im| ≤ 50 := by
      rw [show U.im = X.im+σ.im from rfl]
      linarith [abs_add_le X.im σ.im, (Complex.abs_im_le_norm σ).trans hσ']
    have hAU : ‖Complex.exp (Complex.I*U)*f‖ ≤ E*m := by
      rw [show Complex.I*U = Complex.I*X+Complex.I*σ by dsimp [U]; ring,
        Complex.exp_add, mul_comm (Complex.exp (Complex.I*X)), mul_assoc, norm_mul]
      exact mul_le_mul (exp_bound ((Complex.abs_im_le_norm σ).trans (hσ'.trans (by norm_num)))).1
        hA (norm_nonneg _) hE.le
    have hBU : ‖Complex.exp (-Complex.I*U)*g₀‖ ≤ E*m := by
      rw [show -Complex.I*U = -Complex.I*X+ -Complex.I*σ by dsimp [U]; ring,
        Complex.exp_add, mul_comm (Complex.exp (-Complex.I*X)), mul_assoc, norm_mul]
      exact mul_le_mul (exp_bound ((Complex.abs_im_le_norm σ).trans (hσ'.trans (by norm_num)))).2
        hB (norm_nonneg _) hE.le
    have hP : ∀ i : ℂ, ‖i‖ = 1 → ‖i*Q-i*U‖≤2*δ := by
      intro i hi; rwa [← mul_sub, norm_mul, hi, one_mul]
    have h₁ := term_error (f := f) (g := f) (hP _ Complex.norm_I) he'
    have h₂ := term_error (f := g₀) (g := g₀) (hP (-Complex.I) (by rw [norm_neg, norm_I])) he'
    simp only [sub_self, norm_zero, mul_zero, add_zero] at h₁ h₂
    have hC' := hS.2.1.trans (mul_le_mul_of_nonneg_left hC hδ.le)
    rw [tri_split]
    change ‖(SM23.Rr K ((c:ℂ)+z+σ/(Real.log K:ℂ)) + Complex.exp (Complex.I*Q)*f +
        Complex.exp (-Complex.I*Q)*g₀) - (Complex.exp (Complex.I*U)*f+
        Complex.exp (-Complex.I*U)*g₀+C₁)‖ ≤ ε*m
    rw [show SM23.Rr K ((c:ℂ)+z+σ/(Real.log K:ℂ))+Complex.exp (Complex.I*Q)*f+
          Complex.exp (-Complex.I*Q)*g₀-(Complex.exp (Complex.I*U)*f+Complex.exp (-Complex.I*U)*g₀+C₁) =
        (Complex.exp (Complex.I*Q)*f-Complex.exp (Complex.I*U)*f)+
        (Complex.exp (-Complex.I*Q)*g₀-Complex.exp (-Complex.I*U)*g₀)+
        (SM23.Rr K ((c:ℂ)+z+σ/(Real.log K:ℂ))-C₁) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hAU (by positivity)))
      (h₂.trans (mul_le_mul_of_nonneg_left hBU (by positivity)))) hC').trans ?_
    have hExt : 0 ≤ E^2-E := by nlinarith [mul_nonneg hE.le (show 0≤E-1 by linarith)]
    have hcoef : 2*(2*δ)*E+2*(2*δ)*E+δ ≤ ε := by
      have hEE : E ≤ E^2 := by linarith
      have hE2 : 1 ≤ E^2 := hE1.trans hEE
      nlinarith only [hδ1, mul_le_mul_of_nonneg_left hEE hδ.le,
        mul_le_mul_of_nonneg_left hE2 hδ.le, show 0 ≤ δ*E^2 by positivity]
    convert mul_le_mul_of_nonneg_right hcoef hm.le using 1
    ring

  · intro hF σ hσ
    have hσ' : ‖σ‖≤40 := by simpa [mem_closedBall, dist_eq_norm] using hσ
    let U := X+σ
    let H := SM23.th G c + (Real.log K:ℂ)*z + σ
    let L := SM23.th G y + (b y:ℂ)*z
    have hUH : ‖H-U‖ ≤ δ := by
      have hE' : H-U = -(X-(SM23.th G c+(Real.log K:ℂ)*z)) := by dsimp [H,U]; ring
      rwa [hE', norm_neg]
    have hLow : ‖SM23.th G q-L‖ ≤ δ := hL y z hy hy' hz hzi
    have hLow' : ‖L-SM23.th G q‖ ≤ δ := by rwa [norm_sub_rev]
    have hi : |q.im| ≤ 1/8 := by
      change |((y:ℂ)+z).im|≤1/8
      simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      exact hzi.trans ((div_le_iff₀ hlog0).2 (by linarith))
    have hqy : (d/2)*(K:ℝ) ≤ q.re := by
      have hh := (div_le_iff₀ hd).mp hKd
      change (d/2)*(K:ℝ) ≤ ((y:ℂ)+z).re
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.mp hz).1]
    have hq1 : 1 ≤ q.re := by
      have hh := (div_le_iff₀ hd).mp hKd
      linarith
    have hq2 : q.re ≤ 2*(K:ℝ) := by
      change ((y:ℂ)+z).re ≤ _
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.mp hz).2]
    have hg₁ : ‖Z q-f‖ ≤ δ*‖f‖ := by
      rw [norm_sub_rev]
      exact (hZ K q (by omega) hq1 hqy hq2 hi).trans
        ((low_ratio hK0 (by linarith [(div_le_iff₀ hδ).mp hp₁])).trans
        (mul_le_mul_of_nonneg_left hF.le hδ.le))
    have hg₂ : ‖star (Z (star q))-g₀‖ ≤ δ*‖f‖ := by
      rw [show star (Z (star q))-g₀ = star (Z (star q)-F K (star q)) by simp [g₀], norm_star, norm_sub_rev]
      exact (hZ K (star q) (by omega) (by simpa using hq1) (by simpa using hqy)
        (by simpa using hq2) (by simpa using hi)).trans
        ((low_ratio hK0 (by linarith [(div_le_iff₀ hδ).mp hp₁])).trans
        (mul_le_mul_of_nonneg_left hF.le hδ.le))
    have hCδ : ‖C₁‖ ≤ δ*‖f‖ := by
      have hr := low_ratio hK0 (C := 1) (η := δ) (by linarith [(div_le_iff₀ hδ).mp hp₂])
      exact hzero.2.2.2.trans ((by simpa using hr : (K:ℝ)^(-(3:ℝ)/8) ≤ δ*(K:ℝ)^(-(1:ℝ)/5)).trans
        (mul_le_mul_of_nonneg_left hF.le hδ.le))
    have hAphase : ‖Complex.I*H-Complex.I*U‖ ≤ δ := by rwa [← mul_sub, norm_mul, norm_I, one_mul]
    have hBphase : ‖(-Complex.I*H+2*Complex.I*(L-SM23.th G q))-(-Complex.I*U)‖ ≤ 3*δ := by
      rw [show -Complex.I*H+2*Complex.I*(L-SM23.th G q)- -Complex.I*U =
        -Complex.I*(H-U)+2*Complex.I*(L-SM23.th G q) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_mul, Complex.norm_two, norm_I, mul_one]
      linarith
    have heA : δ≤1 := by linarith
    have heB : 3*δ≤1 := by linarith
    have h₁ := term_error (f := Z q) (g := f) hAphase heA
    have h₂ := term_error (f := star (Z (star q))) (g := g₀) hBphase heB
    have huim : |U.im| ≤ 50 := by
      rw [show U.im = X.im+σ.im from rfl]
      linarith [abs_add_le X.im σ.im, (Complex.abs_im_le_norm σ).trans hσ']
    obtain ⟨hE₁,hE₂⟩ := exp_bound huim
    rw [reflected_ideal hG (hq1.trans_lt' zero_lt_one) (hi.trans_lt (by norm_num)), tri_split]
    change ‖(Complex.exp (Complex.I*H)*Z q + Complex.exp (-Complex.I*H+
      2*Complex.I*(L-SM23.th G q))*star (Z (star q))) -
      (Complex.exp (Complex.I*U)*f+Complex.exp (-Complex.I*U)*g₀+C₁)‖ ≤ ε*m
    rw [show Complex.exp (Complex.I*H)*Z q + Complex.exp (-Complex.I*H+
      2*Complex.I*(L-SM23.th G q))*star (Z (star q))-
      (Complex.exp (Complex.I*U)*f+Complex.exp (-Complex.I*U)*g₀+C₁) =
      (Complex.exp (Complex.I*H)*Z q-Complex.exp (Complex.I*U)*f)+
      (Complex.exp (-Complex.I*H+2*Complex.I*(L-SM23.th G q))*star (Z (star q))-
        Complex.exp (-Complex.I*U)*g₀)-C₁ by ring]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hAU : ‖Complex.exp (Complex.I*U)*f‖ ≤ E*m := by
      rw [show Complex.I*U = Complex.I*X+Complex.I*σ by dsimp [U]; ring,
        Complex.exp_add, mul_comm (Complex.exp (Complex.I*X)), mul_assoc, norm_mul]
      exact mul_le_mul (exp_bound ((Complex.abs_im_le_norm σ).trans (hσ'.trans (by norm_num)))).1
        hA (norm_nonneg _) hE.le
    have hBU : ‖Complex.exp (-Complex.I*U)*g₀‖ ≤ E*m := by
      rw [show -Complex.I*U = -Complex.I*X+ -Complex.I*σ by dsimp [U]; ring,
        Complex.exp_add, mul_comm (Complex.exp (-Complex.I*X)), mul_assoc, norm_mul]
      exact mul_le_mul (exp_bound ((Complex.abs_im_le_norm σ).trans (hσ'.trans (by norm_num)))).2
        hB (norm_nonneg _) hE.le
    have hterm : ∀ p : ℂ, ‖p‖≤E → ∀ t : ℂ, ‖t‖≤δ*‖f‖ →
        3*‖p‖*‖t‖ ≤ 3*E*(δ*(E*m)) := by
      intro p hp t ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
        (ht.trans (mul_le_mul_of_nonneg_left hf hδ.le)) (norm_nonneg _) (by positivity)
    have h₁' := h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hAU (by positivity))
      (hterm _ hE₁ _ hg₁))
    have h₂' := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hBU (by positivity))
      (hterm _ hE₂ _ hg₂))
    refine (add_le_add (add_le_add h₁' h₂') (hCδ.trans (mul_le_mul_of_nonneg_left hf hδ.le))).trans ?_
    have hExt : 0 ≤ E^2-E := by nlinarith [mul_nonneg hE.le (show 0≤E-1 by linarith)]
    have hcoef : (2*δ*E+3*E*(δ*E))+(2*(3*δ)*E+3*E*(δ*E))+δ*E ≤ ε := by
      nlinarith only [hδ1, mul_nonneg hδ.le hExt, show 0 ≤ δ*E^2 by positivity]
    convert mul_le_mul_of_nonneg_right hcoef hm.le using 1
    ring

theorem tri_view (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (d : ℝ) (hd : 0<d)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ,
    2*Real.pi*(K:ℝ)^2+20≤c → c≤2*Real.pi*(K:ℝ)^2+K/10 → d*K ≤ y → y ≤ K →
    ∀ z : ℂ, |z.re|≤7 → |z.im|≤2/Real.log K → ∃ A B C : ℂ,
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m ∧ AnalyticOnNhd ℂ (fun σ => actual G K c y σ z) (closedBall (0:ℂ) 40) ∧
    (∀ σ∈closedBall (0:ℂ) 40, ‖actual G K c y σ z-tri A B C σ‖ ≤ ε*m) ∧
    ((K:ℝ)^(-(1:ℝ)/5)<‖F K ((y:ℂ)+z)‖ → ∀ σ∈closedBall (0:ℂ) 40,
      ‖ideal G K c y σ z-tri A B C σ‖ ≤ ε*m) := by
  filter_upwards [tri_view_scale G hG d hd ε he] with K h
  intro c y hc hc' hy hy' z hz hzi
  obtain ⟨A,B,C,hp,_,_,_,hR⟩ := h c y hc hc' hy hy' z hz hzi
  exact ⟨A,B,C,hp,hR⟩

end Shift18
