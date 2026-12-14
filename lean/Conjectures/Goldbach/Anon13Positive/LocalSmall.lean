import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount

noncomputable section
namespace APos

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer

variable {context : Type 1} {M : ManySortedModel context} [M.Basic]
variable {F : Fam context} [∀ ctx, Field (F ctx)] [∀ ctx, NumberField (F ctx)]
variable [M.NumberFieldTheory F] {H : M.R} {v : M.Place F} {B : ℕ}

def LocalSmall (H : M.R) (v : M.Place F) (a : M.ty F) : Prop :=
  a = 0 ∨ ¬ Minor H (-M.logAbs a v)

theorem local_one (hu : Unlimited H) (v : M.Place F) : ¬ LocalSmall H v 1 := by
  rintro (h|h)
  · exact one_ne_zero h
  · apply h
    rw [M.logAbs_one,Cost.zero_apply,neg_zero]
    exact Minor.zero hu.nonneg

theorem local_mul {a b : M.ty F} (ha : Minor H (M.logAbs a v)) (hb : LocalSmall H v b) :
    LocalSmall H v (a * b) := by
  by_cases hz : a = 0
  · exact Or.inl (by rw [hz,zero_mul])
  by_cases hz' : b = 0
  · exact Or.inl (by rw [hz',mul_zero])
  right
  intro h
  apply (hb.resolve_left hz')
  rw [M.logAbs_mul hz hz', Cost.plus_apply] at h
  exact (ha.add h).of_le (by linarith)

theorem eval_minor (heval : ∀ a : M.Cost F, 0 ≤ a → a v ≤ B * M.mean a)
    {a : M.Cost F} (ha : 0 ≤ a) (hmean : Minor H (M.mean a)) :
    Minor H (a v) :=
  ((Limited.natCast B).mul_minor (Nat.cast_nonneg _) hmean).of_le (heval a ha)

theorem minor_log (heval : ∀ a : M.Cost F, 0 ≤ a → a v ≤ B * M.mean a)
    {a : M.ty F} (ha : Little H (M.height a)) : Minor H (M.logAbs a v) := by
  rw [M.height_eq_mean] at ha
  apply (eval_minor heval le_sup_right ha.minor).of_le
  rw [Cost.sup_apply]
  exact le_sup_left

theorem local_sub (hu : Unlimited H) (heval : ∀ a : M.Cost F, 0 ≤ a → a v ≤ B * M.mean a)
    {a b : M.ty F} (ha : LocalSmall H v a) (hb : LocalSmall H v b) :
    LocalSmall H v (a - b) := by
  rw [sub_eq_add_neg]
  by_cases hz : a = 0
  · rw [hz,zero_add]
    simpa only [LocalSmall,neg_eq_zero,M.logAbs_neg] using hb
  by_cases hz' : b = 0
  · simpa [hz'] using ha
  by_cases h : a + -b = 0
  · exact Or.inl h
  right
  intro hbad
  have hlog := Cost.le_iff.mp (M.logAbs_add_le h) v
  rw [Cost.plus_apply,Cost.sup_apply,Cost.sup_apply,Cost.zero_apply,M.logAbs_neg] at hlog
  have htwo : Little H (M.height (2 : M.ty F)) := by
    rw [← one_add_one_eq_two]
    apply (Limited.one.little hu).of_le (M.height_nonneg _)
    apply (M.height_add_le _ _).trans
    rw [M.height_one]
    linarith only [M.log_le_sub_one_of_pos (show (0 : M.R) < 2 from zero_lt_two)]
  have herror := hbad.add ((Minor.zero hu.nonneg).max (minor_log heval htwo))
  rcases le_total (M.logAbs a v) (M.logAbs b v) with hl | hl
  · rw [sup_eq_right.mpr hl] at hlog
    exact (hb.resolve_left hz') (herror.of_le (by linarith))
  · rw [sup_eq_left.mpr hl] at hlog
    exact (ha.resolve_left hz) (herror.of_le (by linarith))

end APos
