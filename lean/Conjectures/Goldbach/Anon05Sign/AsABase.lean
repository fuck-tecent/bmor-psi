import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Data

open GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace As05

def Lf (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else (-1 : ℂ) ^ (factors z).card

def Uf (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else 1

theorem Lf_unit {z : GaussianInt} (hz : IsUnit z) : Lf z = 1 := by
  rw [Lf, ite_eq_right hz.ne_zero, (factors_eq_zero hz.ne_zero).mpr hz]
  simp

theorem Lf_prime {z : GaussianInt} (hz : Prime z) : Lf z = -1 := by
  rw [Lf, ite_eq_right hz.ne_zero, card_factors_of_irreducible hz.irreducible, pow_one]

theorem Lf_B : GaussDisk.B Lf := by
  refine ⟨by simp [Lf], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [Lf, hz, norm_pow]
  · intro x y hx hy _
    rw [Lf, ite_eq_right (mul_ne_zero hx hy), Lf, ite_eq_right hx, Lf, ite_eq_right hy,
      Multiset.card_eq_card_of_rel (factors_mul hx hy), Multiset.card_add, pow_add]

theorem Uf_B : GaussDisk.B Uf := by
  refine ⟨by simp [Uf], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [Uf, hz]
  · intro x y hx hy _
    simp [Uf, hx, hy]

theorem Lf_U : GaussDisk.U Lf 0 := by
  exact Or.inr ⟨by decide, fun z hz => by rw [Lf_unit hz, pow_zero]⟩

end As05
