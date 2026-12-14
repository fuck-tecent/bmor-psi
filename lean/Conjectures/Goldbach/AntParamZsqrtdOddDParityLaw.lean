import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

private theorem normParity (k : ℤ) (z : Zsqrtd (2*k+1)) :
    z.norm % 2 = (z.re + z.im) % 2 := by
  have hr := (Int.mod_modEq z.re 2).symm
  have hi := (Int.mod_modEq z.im 2).symm
  have hd : 2*k+1 ≡ 1 [ZMOD 2] := by
    change (2 * k + 1) % 2 = 1 % 2
    omega
  have h := (hr.mul hr).sub ((hd.mul hi).mul hi)
  rw [Zsqrtd.norm_def, h.eq, (hr.add hi).eq]
  rcases (show z.re % 2 = 0 ∨ z.re % 2 = 1 by omega) with hx | hx <;>
    rcases (show z.im % 2 = 0 ∨ z.im % 2 = 1 by omega) with hy | hy <;> norm_num [hx,hy]

theorem Conjectures.Goldbach.AntParamZsqrtdOddDParityLaw : by
  classical
  exact ∀ (k : ℤ) (z w : Zsqrtd (2 * k + 1)),
    (z.norm % 2 = 0 ↔ (z.re + z.im) % 2 = 0) ∧
    (z.norm % 2 ≠ 0 → w.norm % 2 ≠ 0 → ((z + w).re + (z + w).im) % 2 = 0) := by
  intro k z w
  refine ⟨by rw [normParity], ?_⟩
  rw [normParity, normParity]
  change (z.re + z.im) % 2 ≠ 0 → (w.re + w.im) % 2 ≠ 0 →
    (z.re + w.re + (z.im + w.im)) % 2 = 0
  omega
