import Conjectures.TriangleLogSaving.SM24.Weight
import Conjectures.TriangleLogSaving.SM24.Spec
import Conjectures.TriangleLogSaving.SM10

noncomputable section

namespace Mesh24

open Filter Complex Metric Set
open scoped Classical ComplexConjugate

theorem disk_local {q a c d r : ℝ} {Z Y : ℂ → ℂ}
    (hq : 100 ≤ q) (hl : Local q a c Z Y)
    (hd : |d-c| + r ≤ a + 1/q^4) (hr : r ≤ 1/10000)
    {z : ℂ} (hz : ‖z-(d:ℂ)‖ ≤ r) :
    AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧
      (1/q^22 ≤ |z.im| ∨ Away q Z z.re →
        Z z ≠ 0 ∧ Y z ≠ 0 ∧ ‖Y z-Z z‖ ≤ Real.exp (-(q^16/50))*‖Z z‖) := by
  have hqpos : 0 < q := by linarith
  have hq₄ : (100:ℝ)^4 ≤ q^4 := by gcongr
  have hsmall : 1/q^4 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hqpos 4)).2
    norm_num at hq₄
    linarith
  have hx : |z.re-d| ≤ r := by
    have hx := (Complex.abs_re_le_norm (z-(d:ℂ))).trans hz
    simpa only [Complex.sub_re, Complex.ofReal_re] using hx
  have hy : |z.im| ≤ r := by
    have hy := (Complex.abs_im_le_norm (z-(d:ℂ))).trans hz
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hy
  apply hl z _ (hy.trans hr)
  rw [show z.re-c = (z.re-d)+(d-c) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private theorem circle_away {q d r : ℝ} {Z : ℂ → ℂ}
    (hq : 100 ≤ q) (hleft : Clear q Z (d-r)) (hright : Clear q Z (d+r))
    {z : ℂ} (hz : ‖z-(d:ℂ)‖ = r) :
    1/q^22 ≤ |z.im| ∨ Away q Z z.re := by
  by_cases hv : 1/q^22 ≤ |z.im|
  · exact Or.inl hv
  · right
    intro u hu
    have hq0 : 0 < q := by linarith
    have hy : |z.im| ≤ 1/q^21 := (le_of_not_ge hv).trans (by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hq0 21)
      exact pow_le_pow_right₀ (by linarith) (by norm_num))
    have hx : |z.re-d| ≤ r := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (z-(d:ℂ))).trans_eq hz
    have hs : r ≤ |z.re-d| + |z.im| := by
      have h := norm_add_le ((z-(d:ℂ)).re:ℂ) (((z-(d:ℂ)).im:ℂ)*I)
      rw [Complex.re_add_im, hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero] at h
      exact h
    by_cases hsign : 0 ≤ z.re-d
    · apply hright u
      rw [show u-(d+r) = (u-z.re)+(z.re-(d+r)) by ring]
      rw [abs_of_nonneg hsign] at hs hx
      have hk : |z.re-(d+r)| ≤ |z.im| := by
        rw [abs_of_nonpos (by linarith : z.re-(d+r) ≤ 0)]
        linarith
      exact (abs_add_le _ _).trans ((add_le_add hu (hk.trans hy)).trans_eq (by ring))
    · apply hleft u
      rw [show u-(d-r) = (u-z.re)+(z.re-(d-r)) by ring]
      rw [abs_of_nonpos (le_of_not_ge hsign)] at hs hx
      have hk : |z.re-(d-r)| ≤ |z.im| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ z.re-(d-r))]
        linarith
      exact (abs_add_le _ _).trans ((add_le_add hu (hk.trans hy)).trans_eq (by ring))

theorem disk_sum_finite {F : ℂ → ℂ} {d r : ℝ} (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ F (closedBall (d:ℂ) r))
    (hB : ∀ z ∈ sphere (d:ℂ) r, F z ≠ 0) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ ‖z-(d:ℂ)‖ < r ∧ F z = 0) ∧
      ∀ f : ℂ → ℂ, diskSum F f d r = ∑ z ∈ s, (analyticOrderNatAt F z:ℂ)*f z := by
  have hi : (((d+r:ℝ):ℂ)) ∈ sphere (d:ℂ) r := by
    apply mem_sphere.mpr
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    simpa using abs_of_pos hr
  have hn : ¬ EqOn F 0 (closedBall (d:ℂ) r) := by
    intro h
    exact hB _ hi (h (sphere_subset_closedBall hi))
  have he := (hA.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall (d:ℂ) r).isPreconnected).resolve_left hn
  have hfin := (isCompact_closedBall (d:ℂ) r).finite_sdiff_of_mem_codiscreteWithin he
  have hm (z : ℂ) : z ∈ hfin.toFinset ↔ ‖z-(d:ℂ)‖ < r ∧ F z = 0 := by
    have hez : z ∈ hfin.toFinset ↔ z ∈ closedBall (d:ℂ) r ∧ F z = 0 := by simp
    rw [hez]
    constructor
    · rintro ⟨hz, hz₀⟩
      have hz' : ‖z-(d:ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      exact ⟨hz'.lt_of_ne (fun e => hB z (mem_sphere.mpr (by rwa [dist_eq_norm])) hz₀), hz₀⟩
    · rintro ⟨hz, hz₀⟩
      exact ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.le), hz₀⟩
  refine ⟨hfin.toFinset, hm, fun f => ?_⟩
  unfold diskSum
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by
    intro z hz
    have hz₀ : ‖z-(d:ℂ)‖ < r := by
      by_contra ht
      exact hz (ite_eq_right ht)
    have hzd : z ∈ closedBall (d:ℂ) r := by
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact hz₀.le
    have hzero : F z = 0 := by
      by_contra ht
      apply hz
      simp only [ite_eq_left hz₀]
      have ho := analyticOrderAt_eq_zero.mpr (Or.inr ht : ¬ AnalyticAt ℂ F z ∨ F z ≠ 0)
      simp [analyticOrderNatAt, ho]
    simpa using And.intro hzd hzero)]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' : z ∈ closedBall (d:ℂ) r ∧ F z = 0 := by simpa using hz
  have hzn : ‖z-(d:ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz'.1
  exact ite_eq_left (hzn.lt_of_ne fun heq =>
    hB z (mem_sphere.mpr (by simpa [dist_eq_norm] using heq)) hz'.2)

private theorem disk_smooth_eq {F : ℂ → ℂ} {d r : ℝ} (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ F (closedBall (d:ℂ) r))
    (hB : ∀ z ∈ sphere (d:ℂ) r, F z ≠ 0) (a c L : ℝ) :
    diskSum F (smooth a c L) d r =
      (diskSum F (test a c L) d r + star (diskSum F (test a c (-L)) d r))/2 := by
  obtain ⟨s, _, hs⟩ := disk_sum_finite hr hA hB
  rw [hs, hs, hs]
  change ∑ z ∈ s, (analyticOrderNatAt F z:ℂ) *
      ((test a c L z + conj (test a c (-L) z))/2) =
      ((∑ z ∈ s, (analyticOrderNatAt F z:ℂ)*test a c L z) +
         conj (∑ z ∈ s, (analyticOrderNatAt F z:ℂ)*test a c (-L) z))/2
  simp only [map_sum, map_mul, map_natCast, div_eq_mul_inv, ← Finset.sum_add_distrib]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem apply_sm10 {Z Y f : ℂ → ℂ} {c : ℂ} {r ε M : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε) (hh : ε ≤ 1/2) (hM : 0 ≤ M)
    (hA : ∀ z ∈ closedBall c r, AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧ AnalyticAt ℂ f z)
    (hB : ∀ z ∈ sphere c r, Z z ≠ 0 ∧ ‖Y z - Z z‖ ≤ ε*‖Z z‖ ∧ ‖deriv f z‖ ≤ M) :
    ‖(∑ᶠ z : ℂ, if ‖z-c‖ < r then (analyticOrderNatAt Y z:ℂ)*f z else 0) -
      (∑ᶠ z : ℂ, if ‖z-c‖ < r then (analyticOrderNatAt Z z:ℂ)*f z else 0)‖
      ≤ 2*r*ε*M := by
  have he := (Conjectures.TriangleLogSaving.SM10 Z (fun z => Y z-Z z) f c r ε M
    hr hε hh hM (fun z hz => ⟨(hA z hz).1, (hA z hz).2.1.sub (hA z hz).1,
      (hA z hz).2.2⟩) hB).2
  change ‖(∑ᶠ z : ℂ, if ‖z-c‖ < r then
    (analyticOrderNatAt (fun y => Z y+1*(Y y-Z y)) z:ℂ)*f z else 0) -
    (∑ᶠ z : ℂ, if ‖z-c‖ < r then
    (analyticOrderNatAt (fun y => Z y+0*(Y y-Z y)) z:ℂ)*f z else 0)‖ ≤ _ at he
  simpa only [one_mul, zero_mul, add_zero, add_sub_cancel] using he

theorem disk_bounds : ∀ᶠ q : ℝ in atTop,
    ∀ (Z Y : ℂ → ℂ) (a c L : ℝ), 4 ≤ a → a ≤ 6 → q^16 ≤ L → L ≤ 3*q^16 →
    Local q a c Z Y → WeightBound q a c L ∧ DiskBound q a c L Z Y := by
  filter_upwards [weight_bounds, eventually_ge_atTop (100:ℝ)] with q hw hq
  intro Z Y a c L ha ha' hL hL' hlocal
  have hw := hw a c L ha ha' hL hL'
  refine ⟨fun z => (hw z).2, ?_⟩
  intro d r hd hr hr' hleft hright
  have hqp : 0 ≤ q := by linarith
  have hpos : 0 < r := by linarith
  let eps := Real.exp (-(q^16/50))
  let M := Real.exp (q^16/100)
  have hhalf : eps ≤ 1/2 := by
    dsimp [eps]
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have hq₁₆ : (100:ℝ)^16 ≤ q^16 := by gcongr
    norm_num at hq₁₆
    linarith [Real.add_one_le_exp (q^16/50)]
  have hlocal' : ∀ z ∈ closedBall (d:ℂ) r, AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z := by
    intro z hz
    have hh := disk_local hq hlocal hd hr' (z := z)
      (by simpa [mem_closedBall, dist_eq_norm] using hz)
    exact ⟨hh.1, hh.2.1⟩
  have hb : ∀ z ∈ sphere (d:ℂ) r, Z z ≠ 0 ∧ Y z ≠ 0 ∧ ‖Y z-Z z‖ ≤ eps*‖Z z‖ := by
    intro z hz
    have he : ‖z-(d:ℂ)‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    exact (disk_local hq hlocal hd hr' he.le).2.2 (circle_away hq hleft hright he)
  have hgeom : ∀ z ∈ sphere (d:ℂ) r, |z.im| ≤ 1/10000 := by
    intro z hz
    have hh := Complex.abs_im_le_norm (z-(d:ℂ))
    rw [show ‖z-(d:ℂ)‖ = r by simpa [mem_sphere, dist_eq_norm] using hz] at hh
    exact (by simpa using hh : |z.im| ≤ r).trans hr'
  have hone : ‖diskSum Y (fun _ => 1) d r - diskSum Z (fun _ => 1) d r‖ ≤ 0 := by
    simpa only [diskSum, mul_zero] using
      (apply_sm10 (f := fun _ => 1) hpos (show 0 ≤ eps by positivity) hhalf (M := 0)
        le_rfl (fun z hz => ⟨(hlocal' z hz).1, (hlocal' z hz).2, analyticAt_const⟩)
        (fun z hz => ⟨(hb z hz).1, (hb z hz).2.2, by simp⟩))
  refine ⟨fun z he => ⟨(hb z (mem_sphere.mpr (by rwa [dist_eq_norm]))).1,
    (hb z (mem_sphere.mpr (by rwa [dist_eq_norm]))).2.1⟩,
    (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hone (norm_nonneg _)))).symm, ?_⟩
  have hp : ‖diskSum Y (test a c L) d r - diskSum Z (test a c L) d r‖ ≤ 2*r*eps*M := by
    apply apply_sm10 hpos (by positivity) hhalf (by positivity)
    · exact fun z hz => ⟨(hlocal' z hz).1, (hlocal' z hz).2, test_analytic a c L z⟩
    · exact fun z hz => ⟨(hb z hz).1, (hb z hz).2.2, ((hw z).1 (hgeom z hz)).1⟩
  have hm : ‖diskSum Y (test a c (-L)) d r - diskSum Z (test a c (-L)) d r‖ ≤ 2*r*eps*M := by
    apply apply_sm10 hpos (by positivity) hhalf (by positivity)
    · exact fun z hz => ⟨(hlocal' z hz).1, (hlocal' z hz).2, test_analytic a c (-L) z⟩
    · exact fun z hz => ⟨(hb z hz).1, (hb z hz).2.2, ((hw z).1 (hgeom z hz)).2⟩
  rw [disk_smooth_eq hpos (fun z hz => (hlocal' z hz).1) (fun z hz => (hb z hz).1),
    disk_smooth_eq hpos (fun z hz => (hlocal' z hz).2) (fun z hz => (hb z hz).2.1)]
  have he (x y u v : ℂ) : (x+star y)/2 - (u+star v)/2 = ((x-u)+star (y-v))/2 := by
    rw [star_sub]
    ring
  rw [he, norm_div]
  norm_num
  have hend : eps*M ≤ 1 := by
    dsimp [eps,M]
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hqp 16])
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
  rw [← map_sub, Complex.norm_conj, norm_sub_rev _ (diskSum Y (test a c L) d r),
    norm_sub_rev _ (diskSum Y (test a c (-L)) d r)]
  have hh : 2*r*eps*M ≤ 1 := calc
    _ = (2*r)*(eps*M) := by ring
    _ ≤ (2*r)*1 := mul_le_mul_of_nonneg_left hend (by positivity)
    _ ≤ _ := by linarith
  linarith

end Mesh24
