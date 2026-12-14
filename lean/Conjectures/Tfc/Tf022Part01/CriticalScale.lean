import Mathlib
open Filter
open scoped Topology
namespace CriticalScale

theorem peak_diverges {n α p r : ℝ} (hn : 0<n) (ha : 0<α) (han : α<n) (hp : 2<p)
    (hr : r=2*n*p/(n+α)) {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r))
    (hqr : ∀ j, r<q j) (hM : ∀ j, 0≤M j)
    (hineq : ∀ j, (n*(p-1)-α)/(n+α-2*n*p/q j) ≤ (M j)^(q j-2)) :
    Tendsto M atTop atTop := by
  have hsum := add_pos hn ha
  have hpr : p<r := by rw [hr,lt_div_iff₀ hsum]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr han)]
  have hr0 : 0<r := by linarith
  have hnum : 0<n*(p-1)-α := by nlinarith [mul_pos hn (sub_pos.mpr hp)]
  have he : 2*n*p/r=n+α := by
    apply (div_eq_iff hr0.ne').2; rw [hr]; field_simp [hsum.ne']
  have hden : Tendsto (fun j => n+α-2*n*p/q j) atTop (𝓝 0) := by
    simpa only [he,sub_self,Pi.div_apply] using (tendsto_const_nhds (x:=n+α)).sub ((tendsto_const_nhds (x:=2*n*p)).div hq hr0.ne')
  apply tendsto_atTop.2
  intro B
  let K := max 1 B
  have hK : 1≤K := le_max_left _ _
  have hKpos := zero_lt_one.trans_le hK
  have hz : Tendsto (fun j => K^(r+1)*(n+α-2*n*p/q j)) atTop (𝓝 0) := by simpa using hden.const_mul (K^(r+1))
  filter_upwards [hz.eventually_lt_const hnum,hq.eventually_lt_const (by linarith : r<r+1)] with j hj hjq
  by_contra! hsmall
  have hqj := hqr j
  have hq0 : 0<q j := hr0.trans hqj
  have hd : 0<n+α-2*n*p/q j := by
    apply sub_pos.mpr; rw [div_lt_iff₀ hq0]
    rw [hr,div_lt_iff₀ hsum] at hqj
    linarith
  have h1 := Real.rpow_le_rpow (hM j) (hsmall.le.trans (le_max_right 1 B)) (by linarith : 0≤q j-2)
  have h2 := Real.rpow_le_rpow_of_exponent_le hK (by linarith : q j-2≤r+1)
  exact (not_lt_of_ge ((div_le_iff₀ hd).mp ((hineq j).trans (h1.trans h2)))) hj

theorem shrinking_power {M a : ℕ → ℝ} {b : ℝ} (hM : Tendsto M atTop atTop)
    (ha : Tendsto a atTop (𝓝 b)) (hb : b<0) :
    Tendsto (fun j => (M j)^(a j)) atTop (𝓝 0) := by
  have hl := (tendsto_rpow_neg_atTop (by linarith : 0< -(b/2))).comp hM
  apply squeeze_zero' _ _ (by simpa only [neg_neg,Function.comp_def] using hl)
  · exact (hM.eventually_ge_atTop 0).mono fun j hj => Real.rpow_nonneg hj _
  · filter_upwards [hM.eventually_ge_atTop 1,ha.eventually_lt_const (by linarith : b<b/2)] with j hj hj'
    exact Real.rpow_le_rpow_of_exponent_le hj hj'.le
end CriticalScale
