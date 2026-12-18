import Conjectures.Goldbach.ShortIntervalFourFifthsGrh

/- The reflected moment comparison and window profile arguments below are adapted
from Conjectures.Goldbach.ShortIntervalFourFifthsGrh. We use the nonnegative
residual directly, and retain the logarithmic saving at arbitrarily large X. -/

open Real MeasureTheory Set GoldbachEnergy GoldbachEnergy.PowerError
open scoped ENNReal
namespace Conjectures.Goldbach.FourFifths.LogSquare

private theorem ls_error_parameters {x : ℝ} (hx : 4*10^18 ≤ x) :
    let L := log x
    let V := 3*√L
    let δ := L^2/x
    0 < V ∧ 0 ≤ δ ∧ δ ≤ 0.29 ∧ 23.15 ≤ L-V ∧ δ^2*(2*(x*exp V)) ≤ 4 ∧ 3 ≤ x*exp (-V) := by
  let L := log x
  let V := 3*√L
  let δ := L^2/x
  have hx0 : 0 < x := by linarith
  have hL : 42.8 ≤ L := log_lower hx
  have hL0 : 0 < L := by linarith
  have hxL : exp L = x := exp_log hx0
  have hr := sqrt_nonneg L
  have hr2 := sq_sqrt hL0.le
  have hV0 : 0 < V := mul_pos (by norm_num) (sqrt_pos.mpr hL0)
  have hVhalf : V ≤ L/2 := by
    dsimp [V]
    nlinarith [mul_nonneg (show 0 ≤ L - 36 by linarith) hL0.le,
      sq_nonneg (L/2 - 3*√L)]
  have hu : 23.15 ≤ L - V := by
    by_contra! hp
    have hpos : 0 ≤ L-23.15 := by linarith
    have hlt : L-23.15 < 3*√L := by dsimp [V] at hp; linarith
    have hs := (sq_lt_sq₀ hpos (mul_nonneg (by norm_num) hr)).mpr hlt
    nlinarith [sq_nonneg (L-42.8)]
  have hD0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hD : δ ≤ 0.29 := by
    dsimp only [δ]
    rw [div_le_iff₀ hx0, ← hxL]
    have h3 := pow_div_factorial_le_exp L hL0.le 3
    norm_num [Nat.factorial] at h3
    nlinarith only [h3, mul_nonneg (sq_nonneg L) (show 0 ≤ L-42 by linarith)]
  have hscale : δ^2*(2*(x*exp V)) = (2*L^4)/exp (L-V) := by
    rw [exp_sub, hxL]
    dsimp only [δ]
    field_simp
  have h9 := pow_div_factorial_le_exp (x := L/2) (by linarith) 9
  norm_num [Nat.factorial] at h9
  have hp5 : (42 : ℝ)^5 ≤ L^5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have h4 : (2*L^4) ≤ 4*exp (L/2) := by
    have hmul := mul_le_mul_of_nonneg_right hp5 (pow_nonneg hL0.le 4)
    nlinarith only [h9, hmul, pow_nonneg hL0.le 4]
  have hsmall : δ^2*(2*(x*exp V)) ≤ 4 := by
    rw [hscale, div_le_iff₀ (exp_pos _)]
    exact h4.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  have hY : 3 ≤ x*exp (-V) := by
    rw [← hxL, ← exp_add]
    linarith [add_one_le_exp (L + -V)]
  exact ⟨hV0,hD0,hD,hu,hsmall,hY⟩

private theorem ls_error_moments {x : ℝ} (hx : 4*10^18 ≤ x) (W : ℝ → ℝ)
    (hWm : Measurable W) (hW0 : ∀ v, 0 ≤ W v) (hW1 : ∀ v, W v ≤ 1)
    (hWcut : ∀ v, 3*√(log x) ≤ |v| → W v = 0) :
    let L := log x
    let V := 3*√L
    let δ := L^2/x
    let w := fun y : ℝ => (x/y)^2*W (log (x/y))
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Bfun δ y^2*w y))
        ≤ ENNReal.ofReal (4/5*δ^2*x^2/(x*exp (-V))^5) ∧
      (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Pfun δ y^2*w y))
        ≤ ENNReal.ofReal (δ*x^2*Eb L V δ) := by
  let L := log x
  let V := 3*√L
  let δ := L^2/x
  let w := fun y : ℝ => (x/y)^2*W (log (x/y))
  have hx0 : 0 < x := by linarith
  obtain ⟨hV,hd0,hd1,hu,hs,hY⟩ := ls_error_parameters hx
  have hw0 (y : ℝ) : 0 ≤ w y := mul_nonneg (sq_nonneg _) (hW0 _)
  have hwu (y : ℝ) : w y ≤ (x/y)^2 := mul_le_of_le_one_right (sq_nonneg _) (hW1 _)
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have hwlo (y : ℝ) (hy : 0 < y) (hle : y ≤ x*exp (-V)) : w y = 0 := by
    have he : exp V * y ≤ x := by
      calc
        _ ≤ exp V * (x*exp (-V)) := mul_le_mul_of_nonneg_left hle (exp_pos _).le
        _ = _ := by rw [exp_neg]; field_simp
    have hv : V ≤ log (x/y) := (le_log_iff_exp_le (div_pos hx0 hy)).mpr ((le_div_iff₀ hy).mpr he)
    simp [w, hWcut _ (hv.trans (le_abs_self _))]
  have hwhi (y : ℝ) (hle : x * exp V ≤ y) : w y = 0 := by
    have hy := (mul_pos hx0 (exp_pos V)).trans_le hle
    have he := log_le_log (mul_pos hx0 (exp_pos V)) hle
    rw [log_mul hx0.ne' (exp_pos V).ne', log_exp] at he
    have hv : V ≤ -log (x/y) := by rw [log_div hx0.ne' hy.ne']; linarith
    simp [w, hWcut _ (hv.trans (neg_le_abs _))]
  exact ⟨weighted_trivial_square w hw0 hwu hwlo hx0 hd0 hY,
    weighted_prime_power_square w hx0 hV hd0 hd1 hu hs hwm hw0 hwu hwlo hwhi⟩

private theorem ls_reflected_upper (hRH : RiemannHypothesis) {X : ℝ} (hX : 4*10^18 ≤ X) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (a^2) →
    4/5 * δ^2/(X*exp (-V))^5 ≤ b^2 →
    δ * Eb L V δ ≤ c^2 →
    reflectedWindowEnergy X V δ / X ≤ (a+b+c)^2/(δ^2*X) := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  dsimp only
  intro a b c ha hb hc hspec hB hP
  change 4/5*δ^2/(X*exp (-V))^5 ≤ b^2 at hB
  change δ*Eb L V δ ≤ c^2 at hP
  have hx : 0 < X := by linarith
  have hL : 42.8 ≤ L := log_lower hX
  have hL0 : 0 < L := by linarith
  have hvbig : 1 ≤ V := by dsimp [V]; nlinarith only [sqrt_nonneg L, sq_sqrt hL0.le, hL]
  have hV : 0 < V := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs := ls_error_parameters hX
  obtain ⟨_, _, _, _, _, hlo⟩ := hs
  have hmid : X*exp (-V) ≤ X/2 := by
    rw [exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hx.le (by norm_num)
    linarith only [exp_le_exp.mpr hvbig, exp_one_gt_d9]
  have hwc : Continuous (Vynohradov.W V) := Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one
  have hwcut (v : ℝ) (hv : V ≤ |v|) : Vynohradov.W V v = 0 := by
    rcases hv.eq_or_lt with e | e
    · simp [Vynohradov.W, ← e, hV.ne', Vynohradov.kerProfile_one]
    · simp [Vynohradov.W, not_le.mpr e]
  have hw1 (v : ℝ) : Vynohradov.W V v ≤ 1 := by
    unfold Vynohradov.W
    split_ifs with hv
    · apply cosineWindowWeight_le_one (div_nonneg (abs_nonneg _) hV.le) ((div_le_one hV).mpr hv)
    · norm_num
  have hpsi := mean_square_le_full_spectrum hRH hx hδ.le (show 1 < X*exp (-V) by change 3 ≤ X*exp (-V) at hlo; linarith)
    (Vynohradov.W V) hwc Vynohradov.hasCompactSupport_rad
    (fun v => Vynohradov.rad_neg v) (Vynohradov.W_nonneg hV)
    (fun v hv => hwcut v (hv.trans (le_abs_self _))) (Vynohradov.What_nonneg hV)
  have hpsi' := hpsi.trans (mul_le_mul_right hspec (ENNReal.ofReal (X^2)))
  rw [← ENNReal.ofReal_mul (sq_nonneg X)] at hpsi'
  have herrors := ls_error_moments hX (Vynohradov.W V) hwc.measurable
    (Vynohradov.W_nonneg hV) hw1 hwcut
  apply reflected_energy_upper_of_moments hx hV hδ hmid ha hb hc hpsi'
  · apply herrors.1.trans
    apply ENNReal.ofReal_le_ofReal
    change 4/5*δ^2*X^2/(X*exp (-V))^5 ≤ _
    convert mul_le_mul_of_nonneg_left hB (sq_nonneg X) using 1; ring
  · apply herrors.2.trans
    apply ENNReal.ofReal_le_ofReal
    change δ*X^2*Eb L V δ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hP (sq_nonneg X)]

theorem ls_reflected_normalized (hRH : RiemannHypothesis) {X M : ℝ}
    (hX : 4*10^18 ≤ X) (hM : 0 < M) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    let B := (4/5)*δ/(X*exp (-V))^5
    let E := Eb L V δ
    fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) →
    reflectedWindowEnergy X V δ / X ≤ (√M+(√E+√B))^2/(L^2) := by
  let L := log X
  let V := 3*√L
  let H := L^2
  let δ := H/X
  let B := (4/5)*δ/(X*exp (-V))^5
  let E := Eb L V δ
  change fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) →
    reflectedWindowEnergy X V δ / X ≤ (√M+(√E+√B))^2/H
  intro hs
  have hx : 0 < X := by linarith
  have hL : 0 < L := by dsimp [L]; linarith [log_lower hX]
  have hV : 0 < V := by dsimp [V]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hδ : 0 < δ := div_pos hH hx
  have he : δ*X = H := by dsimp [δ]; field_simp
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨_,_,_,hu,_,_⟩ := ls_error_parameters hX
  change 23.15 ≤ L-V at hu
  have hu0 : 0 < L-V := by linarith
  have ht2 : 0 < log 2 := log_pos (by norm_num)
  have ht4 : 0 < log 4 := log_pos (by norm_num)
  have hE : 0 < E := by dsimp [E,Eb]; positivity
  have hA' : (√δ*√M)^2 = δ*M := by rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hM.le]
  have hB' : (√δ*√B)^2 = (4/5)*δ^2/(X*exp (-V))^5 := by
    rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hB.le]; dsimp [B]; ring
  have hE' : (√δ*√E)^2 = δ*Eb L V δ := by rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hE.le]
  have hh := ls_reflected_upper hRH hX (√δ*√M) (√δ*√B) (√δ*√E)
    (by positivity) (by positivity) (by positivity) (by rw [hA']; exact hs) hB'.symm.le hE'.symm.le
  apply hh.trans_eq
  change (√δ*√M+√δ*√B+√δ*√E)^2/(δ^2*X) = _
  rw [show √δ*√M+√δ*√B+√δ*√E = √δ*(√M+(√E+√B)) by ring,
    mul_pow, sq_sqrt hδ.le, ← he]
  field_simp


end Conjectures.Goldbach.FourFifths.LogSquare
