import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalActionCode
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SpectralCoefficientCompression
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable section
local instance (α : Type*) [Finite α] : Fintype α := Fintype.ofFinite α

abbrev TangentLabel (e : ℕ) := RingLine (ZMod e) × ZMod e

def principalColumns (e d : ℕ) :
    Matrix (RingLine (ZMod (e*d)) × RingLine (ZMod (e*d))) (principalReduction e d).ker ℂ :=
  fun xy g => if g.val • xy.1 = xy.2 then 1 else 0

def tangentLabel {e d : ℕ} (x y : RingLine (ZMod (e*d))) : Option (TangentLabel e) :=
  if h : ∃ g : (principalReduction e d).ker, g.val • x = y then
    some (smallLineImage x, tangentCoordinate h.choose (smallLineImage x).out)
  else none

def tangentTest {e d : ℕ} (i : TangentLabel e) (g : (principalReduction e d).ker) : ℂ :=
  if tangentCoordinate g i.1.out = i.2 then 1 else 0

theorem principal_columns_factor {e d : ℕ} [NeZero e] [NeZero d] (hed : e ∣ d) :
    principalColumns e d =
      (fun xy i => if tangentLabel xy.1 xy.2 = some i then (1 : ℂ) else 0 :
        Matrix (RingLine (ZMod (e*d)) × RingLine (ZMod (e*d))) (TangentLabel e) ℂ) *
        (fun i g => tangentTest i g) := by
  classical
  ext xy g
  change (if g.val • xy.1 = xy.2 then (1:ℂ) else 0) =
    ∑ i : TangentLabel e, (if tangentLabel xy.1 xy.2 = some i then 1 else 0) * tangentTest i g
  by_cases h : ∃ k : (principalReduction e d).ker, k.val • xy.1 = xy.2
  · have he : (g.val • xy.1 = xy.2) ↔
        tangentCoordinate g (smallLineImage xy.1).out = tangentCoordinate h.choose (smallLineImage xy.1).out := by
      exact (Iff.intro (fun eq => eq.trans h.choose_spec.symm) (fun eq => eq.trans h.choose_spec)).trans
        (principal_action_code hed g h.choose xy.1)
    rw [Finset.sum_eq_single (smallLineImage xy.1, tangentCoordinate h.choose (smallLineImage xy.1).out)]
    · simp [tangentLabel,h,he,tangentTest]
    · intro i _ hi
      simp [tangentLabel,h,Ne.symm hi]
    · simp
  · have hn : g.val • xy.1 ≠ xy.2 := fun he => h ⟨g,he⟩
    simp [tangentLabel,h,hn]

theorem principal_coefficient_rank {e d : ℕ} [NeZero e] [NeZero d] (hed : e ∣ d) :
    (principalColumns e d).rank ≤ e^2 * e.divisors.card := by
  rw [principal_columns_factor hed]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  change Fintype.card (RingLine (ZMod e) × ZMod e) ≤ _
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod e), ZMod.card]
  calc
    _ ≤ (e*e.divisors.card)*e := Nat.mul_le_mul_right _ (ring_line_card e)
    _ = _ := by ring

end
end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable section
local instance (α : Type*) [Finite α] : Fintype α := Fintype.ofFinite α

theorem mixed_principal_rank {e d : ℕ} [NeZero e] [NeZero d] (hed : e ∣ d)
    {G X : Type*} [Fintype G] [Fintype X] [DecidableEq X]
    (P : G → Matrix X X ℂ) (f : G → (principalReduction e d).ker) :
    (flatCoefficients (fun g (x y : X × RingLine (ZMod (e*d))) =>
      P g x.1 y.1 * principalColumns e d (x.2,y.2) (f g))).rank ≤
        (Fintype.card X)^2 * (e^2 * e.divisors.card) := by
  let A : Matrix (RingLine (ZMod (e*d)) × RingLine (ZMod (e*d))) (TangentLabel e) ℂ :=
    fun xy i => if tangentLabel xy.1 xy.2 = some i then 1 else 0
  let B : Matrix (TangentLabel e) G ℂ := fun i g => tangentTest i (f g)
  have hc (xy) (g : G) : principalColumns e d xy (f g) = (A*B) xy g := by
    rw [principal_columns_factor hed]
    rfl
  simp_rw [hc]
  refine (product_coefficient_rank P A B).trans (Nat.mul_le_mul_left _ ?_)
  change Fintype.card (RingLine (ZMod e) × ZMod e) ≤ _
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod e), ZMod.card]
  calc
    _ ≤ (e*e.divisors.card)*e := Nat.mul_le_mul_right _ (ring_line_card e)
    _ = _ := by ring

end
end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable section
local instance (α : Type*) [Finite α] : Fintype α := Fintype.ofFinite α

def motionColumns {H R : Type*} [CommRing R] (g : H → SL(2,R)) :
    Matrix (RingLine R × RingLine R) H ℂ :=
  fun xy h => if g h • xy.1=xy.2 then 1 else 0

theorem composite_motion_rank {r e d : ℕ} [NeZero r] [NeZero e] [NeZero d]
    (hc : r.Coprime (e*d)) (hed : e ∣ d)
    {H : Type*} [Fintype H] (g : H → SL(2,ZMod (r*(e*d))))
    (hg : ∀ h, principalReduction e d (SpecialLinearGroup.map (largeReduction r (e*d)) (g h))=1) :
    (motionColumns g).rank ≤ (r*r.divisors.card)^2 * (e^2*e.divisors.card) := by
  classical
  let X := RingLine (ZMod r)
  let Y := RingLine (ZMod (e*d))
  let π := smallReduction r (e*d)
  let θ := largeReduction r (e*d)
  let f (h : H) : (principalReduction e d).ker := ⟨SpecialLinearGroup.map θ (g h),hg h⟩
  let P (h : H) : Matrix X X ℂ := fun x y => if SpecialLinearGroup.map π (g h) • x=y then 1 else 0
  let M := flatCoefficients (fun h (x y : X × Y) => P h x.1 y.1 * principalColumns e d (x.2,y.2) (f h))
  let b (xy : RingLine (ZMod (r*(e*d))) × RingLine (ZMod (r*(e*d)))) := (crtPoint xy.1,crtPoint xy.2)
  have hm : motionColumns g=M.submatrix b id := by
    ext xy h
    have hh : g h • xy.1=xy.2 ↔
        SpecialLinearGroup.map π (g h) • ringLineMap π xy.1=ringLineMap π xy.2 ∧
        SpecialLinearGroup.map θ (g h) • ringLineMap θ xy.1=ringLineMap θ xy.2 := by
      rw [← (crt_point_injective hc).eq_iff]
      change (_,_) = (_,_) ↔ _
      rw [Prod.ext_iff]
      simp only [ring_line_map_action,π,θ]
    change (if g h • xy.1=xy.2 then (1:ℂ) else 0) =
      (if SpecialLinearGroup.map π (g h) • ringLineMap π xy.1=ringLineMap π xy.2 then 1 else 0) *
      (if SpecialLinearGroup.map θ (g h) • ringLineMap θ xy.1=ringLineMap θ xy.2 then 1 else 0)
    split_ifs <;> simp_all
  rw [hm]
  refine (M.rank_submatrix_le b id).trans ((mixed_principal_rank hed P f).trans ?_)
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  change Fintype.card (RingLine (ZMod r)) ≤ r*r.divisors.card
  simpa only [← Nat.card_eq_fintype_card] using ring_line_card r

end
end BlomerPascadiResearch

end
