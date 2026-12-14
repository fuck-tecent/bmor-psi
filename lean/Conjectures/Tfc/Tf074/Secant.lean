import Conjectures.Tfc.Tf074.Tf072Jacobi

/- Power secants with a varying exponent. The response factorization and
the two limiting regimes use Scout072 by kamyururi, via TF075. -/
open TF075Prior.Scout072 Filter Set
open scoped Topology
noncomputable section
namespace Pair74

lemma powSlopeLt {x y r : ℝ} (hr : 1 ≤ r) (hx : 0 < x) (hxy : x < y) :
    ∃ u ∈ Icc x y, y^r - x^r = r*u^(r-1)*(y-x) := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^r) (fun z => r*z^(r-1))
    hxy (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn
    (fun z hz => Real.hasDerivAt_rpow_const (Or.inl (hx.trans hz.1).ne'))
  exact ⟨u,⟨hu.1.le,hu.2.le⟩,((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩

lemma powSlope {x y r : ℝ} (hr : 1 ≤ r) (hx : 0 < x) (hy : 0 < y) :
    ∃ u ∈ Icc (min x y) (max x y), x^r - y^r = r*u^(r-1)*(x-y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨u,hu,he⟩ := powSlopeLt hr hx h
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨u,hu,by linear_combination -he⟩
  · subst y
    exact ⟨x,by simp,by simp⟩
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact powSlopeLt hr hy h

lemma divided {x y l c u r d : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c)
    (he : res l x - res l y = slopeFactor l c * (x-y))
    (hu : x^r - y^r = r*u^(r-1)*(x-y)) :
    (x^r-y^r)/d = r*u^(r-1)*(slopeFactor l c)⁻¹*((res l x-res l y)/d) := by
  have hs := (zero_lt_one.trans_le (slopeFactor_ge hl hc)).ne'
  rw [he,hu,mul_div_assoc (slopeFactor l c),← mul_assoc,inv_mul_cancel_right₀ hs,mul_div_assoc]

lemma secantBound {x y d l r : ℝ} (hl : 1 ≤ l) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (hx : 0 < x) (hy : 0 < y) (hb : |(res l x-res l y)/d| ≤ 1) :
    |(x^r-y^r)/d| ≤ 4*x^(r-1) + 4*y^(r-1) := by
  obtain ⟨c,hc,he⟩ := secant hl hx hy
  obtain ⟨u,hu,hs⟩ := powSlope hr hx hy
  have hc0 := ((lt_min hx hy).trans_le hc.1).le
  have hu0 := (lt_min hx hy).trans_le hu.1
  have hc1 := slopeFactor_ge hl hc0
  have hsp := zero_lt_one.trans_le hc1
  have hr0 := zero_lt_one.trans_le hr
  rw [divided hl hc0 he hs,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ r*u^(r-1)*(slopeFactor l c)⁻¹)]
  apply (mul_le_of_le_one_right (by positivity) hb).trans
  apply (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hc1)).trans
  rw [← mul_add]
  apply mul_le_mul hr' _ (by positivity) (by norm_num)
  rcases le_total x y with h|h
  · rw [max_eq_right h] at hu
    exact (Real.rpow_le_rpow hu0.le hu.2 (sub_nonneg.mpr hr)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h] at hu
    exact (Real.rpow_le_rpow hu0.le hu.2 (sub_nonneg.mpr hr)).trans
      (le_add_of_nonneg_right (by positivity))

lemma secantLimit {l x y d r : ℕ → ℝ} {V W : ℝ}
    (hl : Tendsto l atTop atTop) (hl' : ∀ n, 1 ≤ l n)
    (hr : Tendsto r atTop (𝓝 3)) (hr' : ∀ n, 1 ≤ r n)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hV : 0 < V) (hV' : V ≠ 1)
    (ha : Tendsto x atTop (𝓝 (min V 1))) (hb : Tendsto y atTop (𝓝 (min V 1)))
    (hX : Tendsto (fun n => res (l n) (x n)) atTop (𝓝 V))
    (hY : Tendsto (fun n => res (l n) (y n)) atTop (𝓝 V))
    (hW : Tendsto (fun n => (res (l n) (x n)-res (l n) (y n))/d n) atTop (𝓝 W)) :
    Tendsto (fun n => (x n ^ r n-y n ^ r n)/d n) atTop (𝓝 ((if V < 1 then 3*V^2 else 0)*W)) := by
  choose c hc hEq using fun n => secant (hl' n) (hx n) (hy n)
  choose u hu he using fun n => powSlope (hr' n) (hx n) (hy n)
  have hc' := squeeze_minmax ha hb hc
  have hp : Tendsto (fun n => c n ^ l n) atTop (𝓝 (V-min V 1)) := by
    have hX' : Tendsto (fun n => x n ^ l n) atTop (𝓝 (V-min V 1)) := by
      simpa only [res,add_sub_cancel_left] using hX.sub ha
    have hY' : Tendsto (fun n => y n ^ l n) atTop (𝓝 (V-min V 1)) := by
      simpa only [res,add_sub_cancel_left] using hY.sub hb
    exact squeeze_minmax hX' hY' (squeeze_rpow hx hy hl' hc)
  have hfac : Tendsto (fun n => (slopeFactor (l n) (c n))⁻¹) atTop
      (𝓝 (if V < 1 then 1 else 0)) := by
    by_cases h : V < 1
    · rw [ite_eq_left h]
      rw [min_eq_left h.le] at hc'
      exact slope_subcritical hl hc' hV h
    · have h' := lt_of_le_of_ne (not_lt.mp h) hV'.symm
      rw [ite_eq_right h]
      rw [min_eq_right h'.le] at hc' hp
      exact slope_supercritical hl hc' hp (sub_pos.mpr h')
  have hu' := (squeeze_minmax ha hb hu).rpow (hr.sub_const 1) (Or.inr (by norm_num))
  rw [show (3:ℝ)-1=2 by norm_num,Real.rpow_two] at hu'
  have hprod := ((hr.mul hu').mul hfac).mul hW
  have hid : 3*(min V 1)^2*(if V < 1 then 1 else 0) = if V < 1 then 3*V^2 else 0 := by
    split_ifs with h
    · rw [min_eq_left h.le,mul_one]
    · ring
  rw [hid] at hprod
  exact hprod.congr' (Eventually.of_forall fun n =>
    (divided (d:=d n) (hl' n) ((lt_min (hx n) (hy n)).trans_le (hc n).1).le (hEq n) (he n)).symm)

end Pair74
