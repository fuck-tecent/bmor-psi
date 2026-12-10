import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.RealRows
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.TerminalRows

open Filter Finset Real
namespace IwaniecShift
open ContinuousMass

def RowApprox (c : ℝ) (d : ℕ) (b : Bool) (h : Row) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y : ℝ in atTop, ∀ z : ℕ, 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
      terminalRow d b y z * sqrt (1+log y) ≤
        c*h.f (sqrt ((1+log y)/log z)) + ε

theorem first_comparison {c : ℝ} (hc : 0<c)
    (hlim : Tendsto (fun z : ℕ => sieveEuler z*sqrt (log z)) atTop (nhds c)) :
    RowApprox c 0 true triangle := by
  intro ε hε
  let δ := min 1 (ε/(c+7))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left .. 
  have hδε : δ*(c+7) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) δ hδ)
  have hratio : Tendsto (fun y : ℝ => sqrt (2+2/log y)) atTop (nhds (sqrt 2)) := by
    have hh : Tendsto (fun y : ℝ => 2/log y) atTop (nhds 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(2:ℝ))).add hh))
  filter_upwards [eventually_ge_atTop (max 4 (((N:ℝ)+1)^2)),
    hratio.eventually_lt_const (show sqrt 2 < sqrt 2+δ by linarith)] with y hy hrat
  intro z hz _
  have hy4 := (le_max_left ..).trans hy
  have hyN := (le_max_right ..).trans hy
  have hy0 : 0<y := by linarith
  have hly := log_pos (show 1<y by linarith)
  let w := ⌈sqrt y⌉₊
  have hw : sqrt y ≤ (w:ℝ) := Nat.le_ceil _
  have hw2 : (2:ℝ)≤w := (le_sqrt_of_sq_le (by linarith)).trans hw
  have hwN : N ≤ w := by
    have h := (le_sqrt_of_sq_le hyN).trans hw
    exact_mod_cast (show (N:ℝ) ≤ w by linarith)
  let L := 1+log y
  have hL : 0<L := by dsimp [L]; linarith
  let x (t : ℕ) := sqrt (L/log t)
  have he : terminalRow 0 true y z = sieveEuler (min z w)-sieveEuler z := by
    change terminalMass 1 true y z - 0 = _
    simpa only [sub_zero] using first_upper_terminal y z
  by_cases hez : z≤w
  · rw [he,min_eq_left hez,sub_self,zero_mul]
    exact add_nonneg (mul_nonneg hc.le (triangle.nonneg _)) hε.le
  have hwz := le_of_not_ge hez
  have hw0 : 0<(w:ℝ) := by linarith
  have hlogw := log_pos (show (1:ℝ)<w by linarith)
  have hlogz := log_le_log hw0 (show (w:ℝ)≤z by exact_mod_cast hwz)
  have hlogw' := log_le_log (sqrt_pos.mpr hy0) hw
  rw [log_sqrt hy0.le] at hlogw'
  have hxw : x w ≤ sqrt 2+δ := by
    apply (sqrt_le_sqrt _).trans hrat.le
    apply (div_le_iff₀ hlogw).mpr
    have heq : (2+2/log y)*(log y/2) = L := by dsimp [L]; field_simp; ring
    exact heq ▸ mul_le_mul_of_nonneg_left hlogw' (by positivity : (0:ℝ)≤2+2/log y)
  have hxz := sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le hlogw hlogz)
  change x z ≤ x w at hxz
  have h3 : x w ≤ 3 := by linarith [show sqrt (2:ℝ) ≤ 2 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]
  have hmul (t : ℕ) (h : 0<log t) : sqrt (log t) * x t = sqrt L := by
    dsimp [x]; rw [sqrt_div hL.le]; field_simp [(sqrt_pos.mpr h).ne']
  have hUp := (abs_lt.mp (by simpa only [Real.dist_eq] using hN w hwN)).2
  have hLo := (abs_lt.mp (by simpa only [Real.dist_eq] using hN z (hwN.trans hwz))).1
  have h1 : sieveEuler w *sqrt L ≤ (c+δ)*x w := by
    rw [←hmul w hlogw,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have h2 : (c-δ)*x z ≤ sieveEuler z *sqrt L := by
    rw [←hmul z (hlogw.trans_le hlogz),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  rw [he,min_eq_right hwz,sub_mul]
  change _ ≤ c * max 0 (sqrt 2-max 0 (x z)) + ε
  rw [max_eq_right (show 0 ≤ x z from sqrt_nonneg _)]
  have htriangle := mul_le_mul_of_nonneg_left (le_max_right 0 (sqrt 2-x z)) hc.le
  nlinarith only [h1,h2,htriangle,hδε,mul_le_mul_of_nonneg_left hxw hc.le,
    mul_le_mul_of_nonneg_left h3 hδ.le,mul_le_mul_of_nonneg_left (hxz.trans h3) hδ.le,hδ.le]

end IwaniecShift
