import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/-!
# 二进范数和在常数上平凡的赋值

The two identities are used in project 12 of Alpöge–Anonymous–Claude,
PadicValuationGraphs/RegCanon2Lam and TwoAdicResidueFields/Term3.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026
Andrew V. Sutherland. Apache License 2.0. Reformulated for version 4.36 with
a direct proof using both projections of the value group.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
-/

namespace Goldbach.Octic.Boundary
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

/-- 代数闭包上的规范范数延拓原来的二进范数。 -/
theorem norm_two : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
  have h := PadicAlgCl.norm_extends 2 (2 : ℚ_[2])
  have hp := Padic.norm_p (p := 2)
  norm_num only [Nat.cast_ofNat] at hp
  simpa only [map_ofNat,hp,one_div] using h

/-- 若字典序值群的两个坐标均为零，赋值只能是零或一。 -/
private lemma projections {g : Γ} (a : logLeNatAbs g = 0) (b : primrecSucc g = 0) :
    g ≤ 1 := by
  by_cases h : g = 0
  · simp [h]
  obtain ⟨x,rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs,primrecSucc,WithZero.coe_ne_zero,↓reduceDIte,
    WithZero.unzero_coe,neg_eq_zero] at a b
  have eq : ofLex (Multiplicative.toAdd x) = ((0:ℝ),(0:ℤ)) := Prod.ext a b
  have hx : x = 1 := by
    change ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd 1) at eq
    exact Multiplicative.toAdd.injective (ofLex.injective eq)
  simp [hx]

/-- 函数域的点赋值在基域元素上至多为一。 -/
theorem constant_le {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {u : Valuation F Γ}
    (hu : PlaceImpl (PadicAlgCl 2) u) (c : PadicAlgCl 2) :
    u (algebraMap (PadicAlgCl 2) F c) ≤ 1 :=
  projections (hu.1 _) (hu.2 c)

end Goldbach.Octic.Boundary
