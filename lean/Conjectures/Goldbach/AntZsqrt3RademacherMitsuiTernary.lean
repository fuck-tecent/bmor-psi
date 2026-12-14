import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Assembly
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SiegelWalfisz
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Siegel2

theorem Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary : (by
  classical
  exact ∃ N : ℕ, ∀ z : Zsqrtd 3,
    0 < z.re → 0 < z.norm → (z.re + z.im) % 2 ≠ 0 → (N : ℤ) ≤ z.norm →
    ∃ p q r : Zsqrtd 3,
      Prime p ∧ Prime q ∧ Prime r ∧
      0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ 0 < r.re ∧ 0 < r.norm ∧
      p + q + r = z) :=
  ZS3Mitsui.mitsui_ternary_of_box_siegel_walfisz
    (ZS3Mitsui.box_siegel_walfisz_of_siegel
      (fun _ hε hε1 => ZS3Mitsui.qLFunction_quadratic_siegel hε hε1))
