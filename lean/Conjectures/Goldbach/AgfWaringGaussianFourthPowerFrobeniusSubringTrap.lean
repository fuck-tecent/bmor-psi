import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma fourth_exp (z : GaussianInt) :
    (z^4).re = z.re^4 - 6*z.re^2*z.im^2 + z.im^4 ∧
    (z^4).im = 4*z.re*z.im*(z.re^2-z.im^2) := by
  rw [show z^4 = (z*z)*(z*z) by ring]
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul]
  constructor <;> ring

private lemma im3 (z : GaussianInt) : (3 : ℤ) ∣ (z^4).im := by
  rw [(fourth_exp z).2]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact (show ∀ x y : ZMod 3, 4*x*y*(x^2-y^2)=0 by decide) _ _

private lemma residue (a b : ℤ) (h : Odd (a+b)) :
    16 ∣ a^4 - 6*a^2*b^2 + b^4 - 1 + 4*a*b*(a^2-b^2) := by
  obtain ⟨t,ht⟩ := h
  obtain rfl : b = 2*t+1-a := by omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
  push_cast
  exact (show ∀ x t : ZMod 16,
    let y := 2*t+1-x
    x^4 - 6*x^2*y^2 + y^4 - 1 + 4*x*y*(x^2-y^2) = 0 by decide +kernel) _ _

theorem Conjectures.Goldbach.AgfWaringGaussianFourthPowerFrobeniusSubringTrap : (by
  classical
  exact
    (∀ z : GaussianInt, (3 : ℤ) ∣ (z ^ 4).im) ∧
    (∀ p : GaussianInt, Odd (p.re + p.im) → (⟨8, 8⟩ : GaussianInt) ∣ (p ^ 4 - 1)) ∧
    (∀ (s : ℕ) (f : Fin s → GaussianInt) (w : GaussianInt),
      (∑ i : Fin s, (f i) ^ 4) = w → (3 : ℤ) ∣ w.im)) := by
  refine ⟨im3,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx⟩ := residue p.re p.im hp
    obtain ⟨y,hy⟩ := residue p.im p.re (by rwa [add_comm])
    refine ⟨⟨x,-y⟩,?_⟩
    ext
    · change (p^4).re-1 = 8*x + (-1)*8*(-y)
      rw [(fourth_exp p).1]
      linarith
    · change (p^4).im-0 = 8*(-y)+8*x
      rw [(fourth_exp p).2]
      linarith
  · rintro s f _ rfl
    generalize (Finset.univ : Finset (Fin s)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Zsqrtd.im_add]
      exact dvd_add (im3 _) ih
