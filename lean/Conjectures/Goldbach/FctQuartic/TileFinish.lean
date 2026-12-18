import Conjectures.Goldbach.FctQuartic.TileCover
namespace Quartic.Tile

lemma modEight (a : ℕ) (ha : Odd a) : a^7 % 8 = a % 8 := by
  rw [Nat.pow_mod]; rw [Nat.odd_iff] at ha
  rcases (show a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 by omega) with h|h|h|h <;> rw [h]

theorem dyadic {a b y : ℕ} (ha : Odd a) (hb : 0 < b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (hu : a ≤ 524288) (hv : b ≤ 319557) (he : Split a b y 7) : False := by
  have hm := modEight a ha
  rw [Nat.odd_iff] at ha
  have hs : y^2 % 8 = 0 ∨ y^2 % 8 = 1 ∨ y^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt y (by decide : 0 < 8)
    interval_cases y % 8 <;> decide
  rcases he with h|h|h
  · change a^7+32*b^7=y^2 at h
    have ha' : xval 0 (a/8) 0 = (a:ℤ) := by unfold xval;omega
    have hb' : zval 0 b 0 = (b:ℤ) := by unfold zval;omega
    apply covered (u:=a/8) (v:=b) pass0 (by decide) (by decide) (by omega) (by omega) hy
    · rw [ha',hb'];exact_mod_cast h
    · rw [hb'];omega
    · rw [ha',hb'];simpa using hc
  · change a^7=y^2+32*b^7 at h
    have ha' : xval 0 (a/8) 0 = (a:ℤ) := by unfold xval;omega
    have hb' : zval 1015 (319725-b) 0 = -(b:ℤ) := by unfold zval;omega
    apply covered (u:=a/8) (v:=319725-b) pass1 (by decide) (by decide) (by omega) (by omega) hy
    · rw [ha',hb',show (-(b:ℤ))^7=-(b:ℤ)^7 by ring]
      rw [show (a:ℤ)^7=(y:ℤ)^2+32*(b:ℤ)^7 by exact_mod_cast h];ring
    · rw [hb'];omega
    · rw [ha',hb'];simpa using hc
  change 32*b^7=y^2+a^7 at h
  have ha' : xval 209 (65834-a/8) 0 = -(a:ℤ) := by unfold xval;omega
  have hb' : zval 0 b 0 = (b:ℤ) := by unfold zval;omega
  apply covered (u:=65834-a/8) (v:=b) pass2 (by decide) (by decide) (by omega) (by omega) hy
  · rw [ha',hb',show (-(a:ℤ))^7=-(a:ℤ)^7 by ring]
    rw [show 32*(b:ℤ)^7=(y:ℤ)^2+(a:ℤ)^7 by exact_mod_cast h];ring
  · rw [hb'];omega
  · rw [ha',hb'];simpa using hc

end Quartic.Tile
