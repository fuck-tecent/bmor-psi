import Conjectures.Goldbach.BuchstabLogSquareGoldbachWindowRh.Spectrum
import Conjectures.Goldbach.BuchstabLogSquareGoldbachWindowRh.Moments
import Conjectures.Goldbach.BuchstabLogSquareGoldbachWindowRh.Cover

open Real MeasureTheory Set GoldbachEnergy GoldbachEnergy.PowerError
open scoped ENNReal
namespace Conjectures.Goldbach.FourFifths.LogSquare


private theorem powerBound {L V δ : ℝ} (hl : 100 ≤ L) (hv : 30 ≤ V) (hv' : V ≤ L/3)
    (hd : 0 < δ) (hc : δ ≤ 1/1000) : Eb L V δ ≤ 1 := by
  let u := L-V
  have hp : 0 < L := by linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hu' : u ≤ L := by dsimp [u]; linarith
  have ht : 0.5 ≤ log 2 := by linarith [log_two_gt_d9]
  have ht' : 0 < log 2 := by linarith
  have hq : 0 < log 4 := log_pos (by norm_num)
  have hq' : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₁ : (L+V+1)/log 2 ≤ 4*L := by
    rw [div_le_iff₀ ht']
    nlinarith
  have h₂ : u/log 2 ≤ 2*L := by
    rw [div_le_iff₀ ht']
    nlinarith
  have hf : (L+V+1)/log 2 * (1+δ) * log 4 ≤ 24*L := by
    have h := mul_le_mul h₁ (show 1+δ ≤ 2 by linarith) (by positivity) (by positivity)
    linarith only [mul_le_mul h hq' hq.le (by positivity)]
  have he₁ : exp (-u/2) ≤ exp (-(L/3)) := exp_le_exp.mpr (by dsimp [u]; linarith)
  have he₂ : exp (-(2*u)/3) ≤ exp (-(L/3)) := exp_le_exp.mpr (by dsimp [u]; linarith)
  have he₃ : exp (-u) ≤ exp (-(L/3)) := exp_le_exp.mpr (by dsimp [u]; linarith)
  have h₃ := mul_le_mul (show u+2 ≤ 2*L by linarith) he₁ (by positivity) (by positivity)
  have h₄ := mul_le_mul (mul_le_mul h₂ (show u/2+3/4 ≤ L by linarith) (by positivity)
    (by positivity)) he₂ (by positivity) (by positivity)
  have hs : (u+2)*exp (-u/2) + u/log 2*(u/2+3/4)*exp (-(2*u)/3)+3*exp (-u)
      ≤ 3*L^2*exp (-(L/3)) := by
    have hm := mul_le_mul_of_nonneg_right (show 2*L+3 ≤ L^2 by nlinarith) (exp_pos (-(L/3))).le
    linarith only [hm,he₃,h₃,h₄]
  apply (mul_le_mul hf hs (by positivity) (by positivity)).trans
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [growth hl,pow_nonneg hp.le 3]

private theorem coverBound {X : ℝ} (hx : 0 < X) (hl : 100 ≤ log X) :
    let L := log X
    let V := 3*√L
    let δ := L^2/X
    (L-3)^2/L^2 * X <
      2 * X * (1/2 - (955/100) / V^2 - exp (-V)) - 2 * δ * X -
        √X * L^2 / (2 * π) := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  obtain ⟨hv,_,hd,_,_,hd3,hs,_⟩ := params hx hl
  change 30 ≤ V at hv
  change 100 ≤ L at hl
  change 0 < δ at hd
  change δ*L^3 ≤ 1/1000 at hd3
  change 10000*L^3 ≤ √X at hs
  have hp : 0 < L := by linarith
  have hv0 : 0 < V := by linarith
  have hv2 : V^2 = 9*L := by dsimp [V]; linarith only [sq_sqrt hp.le]
  have he : exp (-V) ≤ 1/(4*L) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h := pow_div_factorial_le_exp V hv0.le 2
    norm_num [Nat.factorial] at h
    linarith
  have hd' : δ ≤ 1/(10*L) := by
    rw [le_div_iff₀ (by positivity)]
    have h : 10*L ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
    exact (mul_le_mul_of_nonneg_left h hd.le).trans (by linarith)
  have htheta : √X * L^2 / (2 * π) ≤ X/(2*L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : L^3 ≤ √X := by linarith only [hs,pow_nonneg hp.le 3]
    linarith only [mul_le_mul_of_nonneg_left ht (sqrt_nonneg X),sq_sqrt hx.le,
      mul_le_mul_of_nonneg_left pi_gt_three.le hx.le,hx]
  have hcoef : (L-3)^2/L^2 < 1-4/L := by
    field_simp
    linarith
  have hrest : (1-4/L)*X ≤
      2*X*(1/2 - (955/100) / V^2 - 1/(4*L)) - 2*(1/(10*L))*X - X/(2*L) := by
    rw [hv2]
    field_simp
    linarith
  change (L-3)^2/L^2 * X < 2*X*(1/2-(955/100)/V^2-exp (-V))-2*δ*X-√X*L^2/(2*π)
  apply (mul_lt_mul_of_pos_right hcoef hx).trans_le
  linarith only [hrest,htheta,mul_le_mul_of_nonneg_right he hx.le,mul_le_mul_of_nonneg_right hd' hx.le]

/- For L at least 100 the spectral term contributes at most L - 5 to
the square root of the scaled moment. Each remaining error costs at most
one. The empty interval would require a moment larger than this. -/
private theorem largeWindow (hRH : RiemannHypothesis)
    (hRight : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {X : ℝ} (hX : 4*10^18 ≤ X) (hl : 100 ≤ log X) :
    ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + log X^2 ∧ Represented n := by
  let L := log X
  let V := 3*√L
  let δ := L^2/X
  let M := (L-5)^2
  let E := Eb L V δ
  let B := (4/5)*δ/(X*exp (-V))^5
  have hx : 0 < X := by linarith
  obtain ⟨hv,hv',hd,hc,_,_,_,hu⟩ := params hx hl
  change 100 ≤ L at hl
  change 0 < δ at hd
  change δ ≤ 1/1000 at hc
  change 10000*L^3 ≤ X*exp (-V) at hu
  have hp : 0 < L := by linarith
  have hm : 0 < M := sq_pos_of_pos (show 0 < L-5 by linarith)
  have hz := ((xiComplex_log_energy_bound hRH hd (hc.trans (by norm_num))).2).trans (logBound hx hl)
  have hz' : (∑' z : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi z : ℝ)*‖intervalCoefficient δ z‖^2*
      log (|z.val.im|/(2*π))) ≤ δ*((L-8)^2+6) := by
    simpa only [intervalCoefficient, Complex.sq_norm] using hz
  have hs := ls_window_spectral_log_bound hRH hRight hX hl _ hz'
  have hnorm : fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) := by
    apply hs.trans
    apply ENNReal.ofReal_le_ofReal
    change δ*((L-8)^2+6)+δ*(2.008*L+4) ≤ δ*M
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hd.le
    dsimp [M]; linarith
  have henergy := ls_reflected_normalized hRH hX hm hnorm
  have hE : √E ≤ 1 := by
    apply sqrt_le_iff.mpr
    rw [one_pow]
    exact ⟨by norm_num,powerBound hl hv hv' hd hc⟩
  have hB : √B ≤ 1 := by
    have hu' : 1 ≤ X*exp (-V) := by linarith [show 1 ≤ L^3 from one_le_pow₀ (by linarith)]
    apply sqrt_le_iff.mpr
    rw [one_pow]
    refine ⟨by norm_num,(div_le_one (by positivity)).mpr ?_⟩
    apply le_trans _ (one_le_pow₀ hu')
    linarith
  have hM : √M = L-5 := sqrt_sq (show 0 ≤ L-5 by linarith)
  have htotal : √M+(√E+√B) ≤ L-3 := by linarith
  have hupp : reflectedWindowEnergy X V δ / X ≤ (L-3)^2/L^2 :=
    henergy.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htotal 2) (sq_nonneg _))
  by_contra hno
  have hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ*X ∧ Represented n := by
    rwa [show δ*X = log X^2 from div_mul_cancel₀ _ hx.ne']
  have hlo := cover hRH hX hd (hc.trans (by norm_num)) hempty
  exact (not_lt_of_ge ((div_le_iff₀ hx).mp hupp)) ((coverBound hx hl).trans_le hlo)

end Conjectures.Goldbach.FourFifths.LogSquare

open Conjectures.Goldbach.FourFifths

theorem Conjectures.Goldbach.BuchstabLogSquareGoldbachWindowRh : (RiemannHypothesis →
  ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
    ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + (Real.log X) ^ 2 ∧
      Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q) := by
  intro hRH X hX
  have hX : (4:ℝ)*10^18 ≤ X := by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hX
  have hRight : ∀ s : ℂ, 1/2<s.re → s≠1 → riemannZeta s≠0 := by
    intro s hs hs1 hz
    have hr := hRH s hz (by
      rintro ⟨n,rfl⟩
      norm_num [Complex.mul_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]) hs1
    linarith
  by_cases h : X ≤ 10^44
  · obtain ⟨n,hn,hn',hg⟩ := represented_in_four_fifths_window hRH hRight hX h
    exact ⟨n,hn,by linarith [sq_nonneg (Real.log X)],hg⟩
  have hl : 100 ≤ log X := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 10^44) (le_of_not_ge h)
    rw [log_pow, log_ten_eq] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,log_two_gt_d9,log_five_gt_d9]
  exact LogSquare.largeWindow hRH hRight hX hl
