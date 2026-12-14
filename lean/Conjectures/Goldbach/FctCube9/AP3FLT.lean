import Mathlib.NumberTheory.FLT.Three
namespace FctCube9
theorem flt3_int : FermatLastTheoremWith ℤ 3 :=
  fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
theorem cd_flt : ∀ a b c : ℤ, a^3+b^3=c^3 → a=0 ∨ b=0 ∨ c=0 := by
  intro a b c h
  by_contra! hn
  exact flt3_int a b c hn.1 hn.2.1 hn.2.2 h

end FctCube9

