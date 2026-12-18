import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View
import Conjectures.TriangleLogSaving.SM24.RootCount

noncomputable section
namespace Shift18
open Complex Filter Finset

def shiftedZ (y : ℝ) (w : ℂ) := Z ((y : ℂ) + w)

set_option maxHeartbeats 600000 in
theorem shifted_count (y A L : ℝ) (hy : 100 ≤ y) (hl : Real.log y ≤ A)
    (ha : 20000 ≤ A) (hL : A ≤ L) :
    (∀ z ∈ D L, AnalyticAt ℂ (shiftedZ y) z ∧ analyticOrderAt (shiftedZ y) z ≠ ⊤) ∧
    ∃ S : Finset ℂ, (∀ z ∈ D L, shiftedZ y z = 0 → z ∈ S) ∧
      (∀ z ∈ S, z ∈ D L) ∧
      (∑ z ∈ S, (analyticOrderNatAt (shiftedZ y) z : ℝ)) ≤ 1000*A := by
  classical
  let q := A ^ ((1:ℝ)/16)
  have hq : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
  have hqA : q ^ 16 = A := by
    rw [show q = _ from rfl, ← Real.rpow_mul_natCast (by linarith : 0 ≤ A)]
    norm_num
  let f (z : ℂ) := Mesh24.spectral ((y:ℂ) + z)
  have heq : shiftedZ y = riemannZeta ∘ f := rfl
  have han (z : ℂ) : AnalyticAt ℂ f z := by unfold f Mesh24.spectral; fun_prop
  have hder (z : ℂ) : deriv f z ≠ 0 := by
    have hd : HasDerivAt f I z := by
      unfold f Mesh24.spectral
      simpa only [mul_one] using ((((hasDerivAt_id' z).const_add (y:ℂ)).const_mul I).const_add
        (1/2:ℂ))
    exact hd.deriv.symm ▸ I_ne_zero
  have hord (z : ℂ) : analyticOrderAt (shiftedZ y) z = analyticOrderAt riemannZeta (f z) := by
    rw [heq, analyticOrderAt_comp_of_deriv_ne_zero (han z) (hder z)]
  have hb (z : ℂ) (hz : z ∈ D L) :
      0 < (f z).re ∧ (f z).re < 1 ∧ |(f z).im-y| ≤ 7 ∧ |1/2-(f z).re| ≤ 1/10000 := by
    have hw : |z.im| ≤ 1/10000 := hz.2.trans <|
      (div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith)
    obtain ⟨hr,hi⟩ := Mesh24.spectral_coords ((y:ℂ) + z)
    unfold f
    rw [hr,hi]
    simp only [add_im, ofReal_im, zero_add, add_re, ofReal_re, add_sub_cancel_left,
      sub_sub_cancel]
    exact ⟨by linarith [(abs_le.mp hw).2], by linarith [(abs_le.mp hw).1],hz.1,hw⟩
  constructor
  · intro z hz
    have hleft := (hb z hz).2.1
    have hzero : analyticOrderAt riemannZeta 0 ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [riemannZeta_zero]; norm_num))]
      simp
    rw [hord, heq]
    exact ⟨(Mesh24.zeta_analytic_left (f z) hleft).comp (han z),
      Mesh24.zeta_analytic_left.analyticOrderAt_ne_top_of_isPreconnected
        (convex_halfSpace_re_lt 1).isPreconnected (x := 0) (y := f z)
          (by simp) hleft hzero⟩
  · obtain ⟨R,hR,hcount⟩ := Mesh24.zeta_count_box q y hq (by rw [hqA]; linarith) hy
    let g : ℂ ↪ ℂ := ⟨fun s => Mesh24.backLine s - (y:ℂ), by
      intro s t h
      exact Mesh24.backLine.injective (sub_left_injective h)⟩
    let S := (R.map g).filter (fun z => z ∈ D L)
    refine ⟨S,?_, fun _ h => (mem_filter.mp h).2, ?_⟩
    · intro z hz h0
      obtain ⟨h1,h2,h3,h4⟩ := hb z hz
      refine mem_filter.mpr ⟨mem_map.mpr ⟨f z, (hR _).mpr ⟨h1,h2,h3,h4,h0⟩, ?_⟩, hz⟩
      change Mesh24.backLine (Mesh24.spectral ((y:ℂ)+z)) - y = z
      rw [Mesh24.backLine_spectral, add_sub_cancel_left]
    · have hs : S ⊆ R.map g := filter_subset _ _
      apply le_trans (sum_le_sum_of_subset_of_nonneg
        (f := fun z => (analyticOrderNatAt (shiftedZ y) z:ℝ)) hs (by intros; positivity))
      rw [sum_map]
      rw [hqA] at hcount
      refine le_trans (sum_le_sum (fun s (_ : s ∈ R) => ?_)) hcount
      have hg : f (g s) = s := by
        change Mesh24.spectral ((y:ℂ)+(Mesh24.backLine s - (y:ℂ))) = s
        rw [add_sub_cancel, Mesh24.spectral_backLine]
      rw [analyticOrderNatAt, analyticOrderNatAt, hord, hg]

end Shift18
