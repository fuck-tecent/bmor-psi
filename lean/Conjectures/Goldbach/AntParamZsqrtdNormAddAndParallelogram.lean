import Mathlib

theorem Conjectures.Goldbach.AntParamZsqrtdNormAddAndParallelogram : (by
  classical
  exact ∀ (d : ℤ) (z w : Zsqrtd d),
    (z + w).norm = z.norm + w.norm + 2 * (z.re * w.re - d * z.im * w.im) ∧
    (z + w).norm + (z - w).norm = 2 * (z.norm + w.norm)) := by
  intro d z w
  constructor <;> simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub] <;> ring
