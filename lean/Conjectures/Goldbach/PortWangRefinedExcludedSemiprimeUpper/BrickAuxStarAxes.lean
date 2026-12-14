import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarRange

/- BrickAuxStarAxes -/
section

/-! Mesh endpoints in millionths. The five-factor mesh has 49 endpoints
stored in ascending order in successive groups of eighteen bits. -/
namespace EXBrick.Star
namespace Tri

def mesh (i : ℕ) := if i = 0 then 37940 else min 198290 (55000+900*(i-1))

theorem grid : Grid mesh 161 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j h
  unfold mesh
  split_ifs <;> omega

end Tri
namespace Five

def mesh (i : ℕ) : ℕ :=
  let a := 24390388138058402660117290897999532880841841004598616461457035940871270101252313910394503785512372289900067485078233101189329288824513195986055456988349268738942575437267716930566235198357869039457396565374948054436382068372245536685202632995605497972843547786253364
  (a >>> (18 * min i 48)) % 262144

theorem grid : Grid mesh 48 := by
  refine ⟨by decide, by decide, monotone_nat_of_le_succ ?_⟩
  intro i
  by_cases h : i < 48
  · have H : ∀ j : Fin 48, mesh j.val ≤ mesh (j.val+1) := by decide +kernel
    exact H ⟨i,h⟩
  unfold mesh
  rw [min_eq_right (show 48 ≤ i by omega), min_eq_right (show 48 ≤ i+1 by omega)]

end Five
end EXBrick.Star

end
