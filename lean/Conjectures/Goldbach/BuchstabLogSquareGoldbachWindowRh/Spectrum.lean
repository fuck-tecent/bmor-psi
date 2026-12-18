import Conjectures.Goldbach.ShortIntervalFourFifthsGrh

/- The reflected moment comparison and window profile arguments below are adapted
from Conjectures.Goldbach.ShortIntervalFourFifthsGrh. We use the nonnegative
residual directly, and retain the logarithmic saving at arbitrarily large X. -/

open Real MeasureTheory Set GoldbachEnergy GoldbachEnergy.PowerError
open scoped ENNReal
namespace Conjectures.Goldbach.FourFifths.LogSquare

theorem growth {L : ℝ} (h : 100 ≤ L) :
    10000 * L^3 ≤ exp (L/3) := by
  have hp : 0 ≤ L := by linarith
  have he := pow_div_factorial_le_exp (x := L/3) (by linarith) 14
  norm_num [Nat.factorial] at he
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 11) (pow_nonneg hp 3)
  linarith only [he,hm,pow_nonneg hp 3]

theorem params {X : ℝ} (hx : 0 < X) (hl : 100 ≤ log X) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    30 ≤ V ∧ V ≤ L/3 ∧ 0 < δ ∧ δ ≤ 1/1000 ∧ δ*exp V ≤ 1/1000 ∧
    δ*L^3 ≤ 1/1000 ∧ 10000*L^3 ≤ √X ∧ 10000*L^3 ≤ X*exp (-V) := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  change 100 ≤ L at hl
  have hp : 0 < L := by linarith
  have hv : 30 ≤ V := by dsimp [V]; linarith [le_sqrt_of_sq_le (show (10:ℝ)^2 ≤ L by linarith)]
  have hv' : V ≤ L/3 := by
    have h : √L ≤ L/9 := (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    dsimp [V]; linarith
  have h3 := growth hl
  have hu : 10000*L^3 ≤ X*exp (-V) := by
    rw [← exp_log hx, ← exp_add]
    exact h3.trans (exp_le_exp.mpr (by change L/3 ≤ L + -V; linarith))
  have hs : 10000*L^3 ≤ √X := by
    have e : exp (L/2) = √X := by rw [exp_half, exp_log hx]
    rw [← e]
    exact h3.trans (exp_le_exp.mpr (by linarith))
  have h1 : 1 ≤ L^3 := one_le_pow₀ (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
  have hd : 0 < δ := by unfold δ; positivity
  have hd3 : δ*L^3 ≤ 1/1000 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hx]
    have hm := pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_sqrt hx.le] at hm
    linarith only [hm, mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le 3), pow_nonneg hp.le 5]
  have hde : δ*exp V ≤ 1/1000 := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at hu
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hx]
    linarith only [hu,mul_le_mul_of_nonneg_right h2 (exp_pos V).le,
      mul_nonneg (sq_nonneg L) (exp_pos V).le]
  exact ⟨hv,hv',hd, (le_mul_of_one_le_right hd.le h1).trans hd3,hde,hd3,hs,hu⟩

private theorem polyBound {L T : ℝ} (hl : 100 ≤ L) (ht : 0 ≤ T) (htl : T ≤ L) :
    zeroWindowErrorPoly T ≤ 100*L^3 := by
  have h2 := pow_le_pow_left₀ ht htl 2
  have h3 := pow_le_pow_left₀ ht htl 3
  unfold zeroWindowErrorPoly
  linarith only [htl,h2,h3,hl,mul_le_mul_of_nonneg_right hl (sq_nonneg L),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ L by linarith)]

theorem logBound {X : ℝ} (hx : 0 < X) (hl : 100 ≤ log X) :
    let L := log X
    let δ := L^2/X
    let ell := log (1+δ)
    let b := sqrt (1+δ)
    let c := log (1/(π*ell))
    b*ell*(c^2-2*(23/100)*c+26/10)+(b-1)^2/π^2+2*δ^2*zeroWindowErrorPoly (log (1/ell))
        ≤ δ*((L-8)^2+6) := by
  let L := log X
  let δ := L^2/X
  let ell := log (1+δ)
  let b := sqrt (1+δ)
  let c := log (1/(π*ell))
  let T := log (1/ell)
  obtain ⟨_,_,hd,hcap,_,hd3,_,_⟩ := params hx hl
  change 0 < δ at hd
  change δ ≤ 1/1000 at hcap
  change δ*L^3 ≤ 1/1000 at hd3
  change 100 ≤ L at hl
  have hp : 0 < L := by linarith
  have hC : 0 < 1+δ := by linarith
  have hdx : X*δ = L^2 := by dsimp [δ]; field_simp
  have he : 0 < ell := log_pos (by linarith)
  have he' : ell ≤ δ := by simpa [ell] using log_le_sub_one_of_pos hC
  have hd2 : δ ≤ 2*ell := by
    have h := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hC) hC.le
    rw [show (1-(1+δ)⁻¹)*(1+δ)=δ by field_simp; ring] at h
    exact h.trans (by change ell*(1+δ) ≤ 2*ell; nlinarith)
  have hT : T ≤ L := by
    apply log_le_log (one_div_pos.mpr he)
    rw [div_le_iff₀ he]
    nlinarith only [hdx,mul_le_mul_of_nonneg_left hd2 hx.le,hl,sq_nonneg (L-100)]
  have hT0 : 0 ≤ T := log_nonneg ((one_le_div he).mpr (by linarith))
  have hc : 0 ≤ c := log_nonneg ((one_le_div (mul_pos pi_pos he)).mpr (by
    nlinarith only [he',hcap,mul_le_mul_of_nonneg_right pi_lt_four.le he.le]))
  have hc' : c ≤ L-8 := by
    have hpi : δ ≤ π*ell := by nlinarith [pi_gt_three]
    have hh : 8 ≤ log (L^2) := by
      apply (le_log_iff_exp_le (by positivity)).mpr
      have h := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 8
      rw [← exp_nat_mul] at h
      norm_num at h
      nlinarith
    have ht : 1/(π*ell) ≤ X/L^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hdx,mul_le_mul_of_nonneg_left hpi hx.le]
    have hh' := log_le_log (by positivity) ht
    rw [log_div hx.ne' (by positivity)] at hh'
    exact hh'.trans (sub_le_sub_left hh L)
  have hb : 1 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hb' : b ≤ 1+δ := sqrt_le_iff.mpr ⟨hC.le, by nlinarith⟩
  have hmain : b*ell*(c^2-2*(23/100)*c+26/10) ≤ δ*((L-8)^2+4) := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show c^2-2*(23/100)*c+26/10 ≤ (L-8)^2+3 by
        linarith only [hc,pow_le_pow_left₀ hc hc' 2]) (mul_nonneg (by linarith : 0 ≤ b) he.le)
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hb' he' he.le hC.le)
      (show 0 ≤ (L-8)^2+3 by positivity)).trans
    have hh : δ*((L-8)^2+3) ≤ 1 := by
      have hh' : (L-8)^2+3 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
      exact (mul_le_mul_of_nonneg_left hh' hd.le).trans (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh hd.le]
  have hb2 : (b-1)^2/π^2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ b-1) (show b-1 ≤ δ by linarith) 2,
      mul_le_mul_of_nonneg_left hcap hd.le, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le 2) hd.le,hd.le]
  have hz : 2*δ^2*zeroWindowErrorPoly T ≤ δ := by
    have h := mul_le_mul_of_nonneg_left (polyBound hl hT0 hT) (sq_nonneg δ)
    linarith only [h, mul_le_mul_of_nonneg_left hd3 hd.le,hd.le]
  change b*ell*(c^2-2*(23/100)*c+26/10)+(b-1)^2/π^2+2*δ^2*zeroWindowErrorPoly T ≤ δ*((L-8)^2+6)
  linarith only [hmain,hb2,hz]

private theorem ls_spectral_nonlog_bound {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : 100 ≤ log X)
    (hψ : Chebyshev.psi (exp (3*√(log X))) ≤ 1.1*exp (3*√(log X))) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    let D := 4/5+(11/10)*V^2/π^2
    ((440+(π/V)^2)/2+4*((π/V)^2+π/V+1/4)*exp (V/2))*(δ^2*(8/159)) +
      (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4) := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  let D := 4/5+(11/10)*V^2/π^2
  let t := π/V

  obtain ⟨hv,_,hδ,hcap,hDe,hd3,_,_⟩ := params (by linarith : 0 < X) hXX
  change 30 ≤ V at hv
  have hV : 0 < V := by linarith
  change 0 < δ at hδ
  change δ ≤ 1/1000 at hcap
  change δ*exp V ≤ 1/1000 at hDe
  change δ*L^3 ≤ 1/1000 at hd3
  change 100 ≤ L at hXX
  have hL0 : 0 ≤ L := by linarith
  have hV2 : V^2 = 9*L := by dsimp [V]; nlinarith only [sq_sqrt hL0]
  have hV1 : π ≤ V := by linarith [pi_lt_four]
  have ht0 : 0 ≤ t := div_nonneg pi_pos.le hV.le
  have ht1 : t ≤ 1 := (div_le_one hV).mpr hV1
  have ht2 : t^2 ≤ 1 := (pow_le_pow_left₀ ht0 ht1 2).trans_eq (by norm_num)
  have hπ2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2
  have hD : 2*D ≤ 1.6+2.008*L := by
    dsimp only [D]
    rw [hV2]
    have hk : (11/10:ℝ)*9*2 ≤ 2.008*π^2 := by linarith only [hπ2]
    have hp := mul_le_mul_of_nonneg_right hk hL0
    have hs : 2*((11/10)*(9*L)/π^2) ≤ 2.008*L := by
      rw [mul_div_assoc',div_le_iff₀ (sq_pos_of_pos pi_pos)]
      linarith only [hp]
    linarith only [hs]

  have hlog : 0.5 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hDlog : D / log 2 ≤ L^3 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlog)).2
    have h1 := mul_le_mul_of_nonneg_left hlog (pow_nonneg hL0 3)
    have h2 := mul_le_mul_of_nonneg_right hXX (sq_nonneg L)
    linarith only [h1,h2,hD,mul_le_mul_of_nonneg_right hXX hL0,hXX]
  have hψ' : δ * Chebyshev.psi (exp V) ≤ 1.1/1000 := by
    have h := mul_le_mul_of_nonneg_left hψ hδ.le
    linarith only [h,hDe]
  have hDe' : δ * exp (V/2) ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hδ.le).trans hDe
  have hC1 : δ*((440+t^2)/2) ≤ 221*δ := by
    simpa only [mul_comm δ _] using mul_le_mul_of_nonneg_right (by linarith only [ht2] : (440+t^2)/2 ≤ 221) hδ.le
  have hC2 := mul_le_mul_of_nonneg_right (by linarith only [ht1,ht2] : 4*(t^2+t+1/4) ≤ 9)
    (mul_nonneg hδ.le (exp_pos (V/2)).le)
  have hCd : 0 ≤ δ := hδ.le
  have hCδ : (((440+t^2)/2+4*(t^2+t+1/4)*exp (V/2))*δ)*(8/159) ≤ 1 := by
    linarith only [hC1,hC2,hcap,hDe']
  have hDδ := mul_le_mul_of_nonneg_left hDlog hδ.le
  have hE : 2*δ*(Chebyshev.psi (exp V)+D/log 2) ≤ 1 := by linarith only [hψ',hDδ,hd3]
  have h := add_le_add hCδ (add_le_add hD hE)
  change ((440+t^2)/2+4*(t^2+t+1/4)*exp (V/2))*(δ^2*(8/159)) +
    (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4)
  have h' := mul_le_mul_of_nonneg_left h hδ.le
  linarith only [h',hCd]

theorem ls_window_spectral_log_bound
    (hRH : RiemannHypothesis) (hRight : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : 100 ≤ log X) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    ∀ M : ℝ, (∑' ρ : {z : ℂ // Complex.riemannXi z = 0}, (analyticOrderNatAt Complex.riemannXi ρ : ℝ) *
      ‖intervalCoefficient δ ρ‖^2 * log (|ρ.val.im|/(2*π))) ≤ M →
      fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (M+δ*(2.008*L+4)) := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  let D := 4/5+(11/10)*V^2/π^2
  dsimp only
  intro M hM
  obtain ⟨hv,_,hδ,hc,hd,_,_,_⟩ := params (by linarith : 0 < X) hXX
  have hV : 0 < V := lt_of_lt_of_le (by norm_num) hv
  change 0 < δ at hδ
  have hcap : δ ≤ 1/100 := hc.trans (by norm_num)
  have hshort : δ*exp V < 1 := hd.trans_lt (by norm_num)
  have hs := cosineWindow_spectral_upper_of_tsum hRH hV hδ hcap hshort hM (cosineWindow_prime_square_bound hRight hV)
  have hψ := MangoldtMoment.psi_le hRight (exp_pos V).le
  have hnum := ls_spectral_nonlog_bound hX hXX (by
    change Chebyshev.psi (exp V) ≤ 1.1 * exp V
    rw [show (1.1:ℝ) = 11/10 by norm_num]
    exact hψ)
  change ((440+(π/V)^2)/2+4*((π/V)^2+π/V+1/4)*exp (V/2))*(δ^2*(8/159)) +
      (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4) at hnum
  have heq : cosineWindow V = Vynohradov.W V := funext (cosineWindow_eq_vynohradov V)
  change fullSpectralEnergy (cosineWindow V) δ ≤ _ at hs
  change fullSpectralEnergy (Vynohradov.W V) δ ≤ _
  rw [←heq]
  exact hs.trans (ENNReal.ofReal_le_ofReal (by simpa only [add_assoc] using add_le_add_right hnum M))


end Conjectures.Goldbach.FourFifths.LogSquare
