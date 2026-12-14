import Mathlib
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.ChangeBasis
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Assembly
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2SiegelWalfisz

/- The files in this proof adapt the ternary circle method of
   @zc635, AntQgold5RademacherMitsuiObstructionFreeTernary (af7eef370),
   and the local obstruction at 2 of @jiazhenz026,
   AntZsqrt3RademacherMitsuiTernary (b14ada532), to the discriminant 8 order.
   We use the integral basis 1, 1+√2 and the coordinate change proved by
   @gfhdhytghd in Zsqrt2ChenTypeV3.ChangeBasis (6ce75ec02).
   All three referenced proofs are from goldbach-proofs, Apache-2.0. -/

open RootTwoDot

theorem Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2 : (by
    classical
    exact ∃ N : ℕ, ∀ z : Zsqrtd 2, (0 < z.re ∧ 0 < z.norm) → N ≤ z.norm →
      ¬ ((⟨0, 1⟩ : Zsqrtd 2) ∣ z) →
      ∃ p q r : Zsqrtd 2, Prime p ∧ Prime q ∧ Prime r ∧
        (0 < p.re ∧ 0 < p.norm) ∧ (0 < q.re ∧ 0 < q.norm) ∧ (0 < r.re ∧ 0 < r.norm) ∧
        z = p + q + r) := by
  obtain ⟨N,hN⟩ := QGold2Mitsui.mitsui_ternary_of_box_siegel_walfisz QGold2Mitsui.box_siegel_walfisz
  refine ⟨N,?_⟩
  intro z hz hsize hprim
  have hodd : ((sqrtTwoEquiv.symm z).re + (sqrtTwoEquiv.symm z).im) % 2 ≠ 0 := by
    change (z.re - z.im + z.im) % 2 ≠ 0
    intro he
    apply hprim
    refine ⟨⟨z.im,z.re / 2⟩,?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  obtain ⟨p,q,r,hp,hq,hr,hp₁,hp₂,hq₁,hq₂,hr₁,hr₂,hsum⟩ := hN (sqrtTwoEquiv.symm z)
    (by rw [sqrtTwoEquiv_trace]; exact mul_pos (by decide) hz.1)
    (by rw [sqrtTwoEquiv_norm]; exact hz.2) hodd (by rw [sqrtTwoEquiv_norm]; exact hsize)
  have tp (w : QuadraticAlgebra ℤ 1 2) (ht : 0 < 2*w.re + 2*w.im)
      (hn : 0 < QuadraticAlgebra.norm w) :
      0 < (sqrtTwoEquiv w).re ∧ 0 < (sqrtTwoEquiv w).norm := by
    have hn' := sqrtTwoEquiv_norm (sqrtTwoEquiv w)
    rw [RingEquiv.symm_apply_apply] at hn'
    exact ⟨show 0 < w.re + w.im by omega, hn'.symm ▸ hn⟩
  refine ⟨sqrtTwoEquiv p,sqrtTwoEquiv q,sqrtTwoEquiv r,
    (MulEquiv.prime_iff sqrtTwoEquiv).mpr hp, (MulEquiv.prime_iff sqrtTwoEquiv).mpr hq,
    (MulEquiv.prime_iff sqrtTwoEquiv).mpr hr, tp p hp₁ hp₂, tp q hq₁ hq₂, tp r hr₁ hr₂, ?_⟩
  rw [← map_add, ← map_add, hsum, RingEquiv.apply_symm_apply]
