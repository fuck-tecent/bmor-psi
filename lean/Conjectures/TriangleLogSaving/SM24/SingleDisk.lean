import Conjectures.TriangleLogSaving.SM24.Disk

noncomputable section

namespace Mesh24

open Metric Set
open scoped Classical

private theorem disk_analytic {q a c d r : ℝ} {Z Y : ℂ → ℂ}
    (hq : 100 ≤ q) (hl : Local q a c Z Y)
    (hd : |d-c|+r ≤ a+1/q^4) (hr : r ≤ 1/10000) :
    AnalyticOnNhd ℂ Z (closedBall (d:ℂ) r) ∧
    AnalyticOnNhd ℂ Y (closedBall (d:ℂ) r) := by
  have hh (z : ℂ) (hz : z ∈ closedBall (d:ℂ) r) :=
    disk_local hq hl hd hr (z := z) (by simpa [mem_closedBall, dist_eq_norm] using hz)
  exact ⟨fun z hz => (hh z hz).1, fun z hz => (hh z hz).2.1⟩

theorem disk_support_finite {q a c d r : ℝ} {Z Y : ℂ → ℂ}
    (hq : 100 ≤ q) (hl : Local q a c Z Y) (hd : |d-c|+r ≤ a+1/q^4)
    (hr : 0 < r) (hr' : r ≤ 1/10000)
    (hB : ∀ z : ℂ, ‖z-(d:ℂ)‖ = r → Z z ≠ 0 ∧ Y z ≠ 0) :
    {z : ℂ | ‖z-(d:ℂ)‖ < r ∧ analyticOrderNatAt Z z ≠ 0}.Finite ∧
    {z : ℂ | ‖z-(d:ℂ)‖ < r ∧ analyticOrderNatAt Y z ≠ 0}.Finite := by
  have hOne (F : ℂ → ℂ) (hA : AnalyticOnNhd ℂ F (closedBall (d:ℂ) r))
      (hB' : ∀ z : ℂ, ‖z-(d:ℂ)‖ = r → F z ≠ 0) :
      {z : ℂ | ‖z-(d:ℂ)‖ < r ∧ analyticOrderNatAt F z ≠ 0}.Finite := by
    obtain ⟨s, hs, _⟩ := disk_sum_finite hr hA
      (fun z hz => hB' z (by simpa [mem_sphere, dist_eq_norm] using hz))
    refine s.finite_toSet.subset ?_
    intro z hz
    exact (hs z).mpr ⟨hz.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero hz.2⟩
  obtain ⟨hZ, hY⟩ := disk_analytic hq hl hd hr'
  exact ⟨hOne Z hZ (fun z h => (hB z h).1), hOne Y hY (fun z h => (hB z h).2)⟩

private theorem disk_weight_change {F f g : ℂ → ℂ} {d r E : ℝ} {s : Finset ℂ}
    (hs : ∀ ψ : ℂ → ℂ, diskSum F ψ d r = ∑ z ∈ s, (analyticOrderNatAt F z:ℂ)*ψ z)
    (hE : ∀ z ∈ s, ‖f z-g z‖ ≤ E) :
    ‖diskSum F f d r-diskSum F g d r‖ ≤
      (∑ z ∈ s, (analyticOrderNatAt F z:ℝ))*E := by
  rw [hs, hs, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hE z hz) (by positivity)

theorem single_disk {q t l a c L d r : ℝ} {Z Y : ℂ → ℂ}
    (hq : 3000000000 ≤ q) (_ha : 4 ≤ a) (ha' : a ≤ 6)
    (_ht : t+a+2 ≤ c) (_hl : c+a+2 ≤ t+l)
    (_hL : q^16 ≤ L) (_hL' : L ≤ 3*q^16)
    (hd : |d-c|+r ≤ a+1/q^4) (hr : 1/1000000 ≤ r) (hr' : r ≤ 1/10000)
    (hleft : Clear q Z (d-r)) (hright : Clear q Z (d+r))
    (hlocal : Local q a c Z Y) (hw : WeightBound q a c L)
    (hb : DiskBound q a c L Z Y) (hc : Counted q c Z) :
    ‖diskSum Z (w a c L) d r-diskSum Y (w a c L) d r‖ ≤ 1+2*(1000*q^16)*(1000/q^8) := by
  have hq' : 100 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hrpos : 0 < r := by linarith
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb d r hd hr hr' hleft hright
  obtain ⟨hZ, hY⟩ := disk_analytic hq' hlocal hd hr'
  obtain ⟨sZ, hmZ, hsZ⟩ := disk_sum_finite hrpos hZ
    (fun z hz => (hb₁ z (by simpa [mem_sphere, dist_eq_norm] using hz)).1)
  obtain ⟨sY, hmY, hsY⟩ := disk_sum_finite hrpos hY
    (fun z hz => (hb₁ z (by simpa [mem_sphere, dist_eq_norm] using hz)).2)
  have hpositions (z : ℂ) (hz : ‖z-(d:ℂ)‖ < r) :
      |z.re-c| ≤ a+1/q^4 ∧ |z.im| ≤ 1/10000 := by
    have hx : |z.re-d| ≤ r := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (z-(d:ℂ))).trans hz.le
    have hy : |z.im| ≤ r := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z-(d:ℂ))).trans hz.le
    refine ⟨?_, hy.trans hr'⟩
    rw [show z.re-c = (z.re-d)+(d-c) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hin (z : ℂ) (hz : ‖z-(d:ℂ)‖ < r) (hz₀ : Z z = 0 ∨ Y z = 0) :
      ‖w a c L z-smooth a c L z‖ ≤ 1000/q^8 := by
    obtain ⟨hx, hy⟩ := hpositions z hz
    apply (hw z).1 _ hx
    by_contra! hbig
    have hn := (hlocal z (hx.trans (by
      have : (100:ℝ)^4 ≤ q^4 := by gcongr
      have he : 1/q^4 ≤ 1/2 := (div_le_iff₀ (pow_pos hqpos 4)).2 (by
        norm_num at this
        linarith)
      linarith)) hy).2.2 (Or.inl hbig.le)
    exact hz₀.elim hn.1 hn.2.1
  obtain ⟨A, hA, _, hmass⟩ := hc
  have hsub : sZ ⊆ A := by
    intro z hz
    obtain ⟨hz, hzero⟩ := (hmZ z).mp hz
    obtain ⟨hx, hy⟩ := hpositions z hz
    apply hA z _ hy hzero
    have hq4 : 1 ≤ q^4 := one_le_pow₀ (by linarith : 1 ≤ q)
    have he : 1/q^4 ≤ 1 := (div_le_iff₀ (pow_pos hqpos 4)).2 (by simpa using hq4)
    linarith
  have hm₁ : (∑ z ∈ sZ, (analyticOrderNatAt Z z:ℝ)) ≤ 1000*q^16 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hmass
  have hm₂ : (∑ z ∈ sY, (analyticOrderNatAt Y z:ℝ)) ≤ 1000*q^16 := by
    rw [hsZ, hsY] at hb₂
    simp only [mul_one] at hb₂
    have hsum := congrArg Complex.re hb₂
    simp only [Complex.re_sum, Complex.natCast_re] at hsum
    rwa [← hsum]
  have he₁ := disk_weight_change hsZ (f := w a c L) (g := smooth a c L)
    (fun z hz => hin z ((hmZ z).mp hz).1 (Or.inl ((hmZ z).mp hz).2))
  have he₂ := disk_weight_change hsY (f := w a c L) (g := smooth a c L)
    (fun z hz => hin z ((hmY z).mp hz).1 (Or.inr ((hmY z).mp hz).2))
  have hE : 0 ≤ 1000/q^8 := by positivity
  set wz := diskSum Z (w a c L) d r
  set wy := diskSum Y (w a c L) d r
  set sz := diskSum Z (smooth a c L) d r
  set sy := diskSum Y (smooth a c L) d r
  have hchange₁ : ‖wz-sz‖ ≤ (1000*q^16)*(1000/q^8) :=
    he₁.trans (mul_le_mul_of_nonneg_right hm₁ hE)
  have hchange₂ : ‖wy-sy‖ ≤ (1000*q^16)*(1000/q^8) :=
    he₂.trans (mul_le_mul_of_nonneg_right hm₂ hE)
  calc
    _ = ‖(wz-sz)+(sz-sy)+(sy-wy)‖ := by congr 1; ring
    _ ≤ ‖wz-sz‖+‖sz-sy‖+‖sy-wy‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by rw [norm_sub_rev sy wy]; linarith

end Mesh24
