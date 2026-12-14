import Conjectures.Goldbach.BealFourHeight.Short
namespace OAI.NumberTheory.Transcendence.Arith.Scl
open Rules
theorem cpLefalse0x0 (x y : ℝ) (hx : 0 < x) (h : x ≤ y) :
  L false x ≤ L false y := Rules.compareLe false false false 0 0 x y hx h
theorem cpLefalse0x1 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((2 : ℕ) : ℝ) * y)) :
  L false x ≤ (L false y + ((1 : ℕ) : ℝ) * L false 2) := Rules.compareLe false false false 0 1 x y hx h
theorem cpLefalse0x2 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((4 : ℕ) : ℝ) * y)) :
  L false x ≤ (L false y + ((2 : ℕ) : ℝ) * L false 2) := Rules.compareLe false false false 0 2 x y hx h
theorem cpLefalse0x4 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((16 : ℕ) : ℝ) * y)) :
  L false x ≤ (L false y + ((4 : ℕ) : ℝ) * L false 2) := Rules.compareLe false false false 0 4 x y hx h
theorem cpLefalse0x64 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((18446744073709551616 : ℕ) : ℝ) * y)) :
  L false x ≤ (L false y + ((64 : ℕ) : ℝ) * L false 2) := Rules.compareLe false false false 0 64 x y hx h
theorem cpLefalse0x8 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((256 : ℕ) : ℝ) * y)) :
  L false x ≤ (L false y + ((8 : ℕ) : ℝ) * L false 2) := Rules.compareLe false false false 0 8 x y hx h
theorem cpLefalse1x0 (x y : ℝ) (hx : 0 < x) (h : (((2 : ℕ) : ℝ) * x) ≤ y) :
  (L false x + ((1 : ℕ) : ℝ) * L false 2) ≤ L false y := Rules.compareLe false false false 1 0 x y hx h
theorem cpLefalse2x0 (x y : ℝ) (hx : 0 < x) (h : (((4 : ℕ) : ℝ) * x) ≤ y) :
  (L false x + ((2 : ℕ) : ℝ) * L false 2) ≤ L false y := Rules.compareLe false false false 2 0 x y hx h
theorem cpLefalse3x0 (x y : ℝ) (hx : 0 < x) (h : (((8 : ℕ) : ℝ) * x) ≤ y) :
  (L false x + ((3 : ℕ) : ℝ) * L false 2) ≤ L false y := Rules.compareLe false false false 3 0 x y hx h
theorem cpLefalse4x0 (x y : ℝ) (hx : 0 < x) (h : (((16 : ℕ) : ℝ) * x) ≤ y) :
  (L false x + ((4 : ℕ) : ℝ) * L false 2) ≤ L false y := Rules.compareLe false false false 4 0 x y hx h
theorem cpLefalse5x0 (x y : ℝ) (hx : 0 < x) (h : (((32 : ℕ) : ℝ) * x) ≤ y) :
  (L false x + ((5 : ℕ) : ℝ) * L false 2) ≤ L false y := Rules.compareLe false false false 5 0 x y hx h
theorem cpLetrue0x0 (x y : ℝ) (hx : 0 < x) (h : x ≤ y) :
  L true x ≤ L true y := Rules.compareLe true false false 0 0 x y hx h
theorem cpLetrue0x1 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((2 : ℕ) : ℝ) * y)) :
  L true x ≤ (L true y + ((1 : ℕ) : ℝ) * L true 2) := Rules.compareLe true false false 0 1 x y hx h
theorem cpLetrue0x2 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((4 : ℕ) : ℝ) * y)) :
  L true x ≤ (L true y + ((2 : ℕ) : ℝ) * L true 2) := Rules.compareLe true false false 0 2 x y hx h
theorem cpLetrue0x64 (x y : ℝ) (hx : 0 < x) (h : x ≤ (((18446744073709551616 : ℕ) : ℝ) * y)) :
  L true x ≤ (L true y + ((64 : ℕ) : ℝ) * L true 2) := Rules.compareLe true false false 0 64 x y hx h
theorem cpLtfalse0x0 (x y : ℝ) (hx : 0 < x) (h : x < y) :
  L false x < L false y := Rules.compareLt false false false 0 0 x y hx h
theorem cpLtfalse0x1 (x y : ℝ) (hx : 0 < x) (h : x < (((2 : ℕ) : ℝ) * y)) :
  L false x < (L false y + ((1 : ℕ) : ℝ) * L false 2) := Rules.compareLt false false false 0 1 x y hx h
theorem cpLtfalse0x4 (x y : ℝ) (hx : 0 < x) (h : x < (((16 : ℕ) : ℝ) * y)) :
  L false x < (L false y + ((4 : ℕ) : ℝ) * L false 2) := Rules.compareLt false false false 0 4 x y hx h
end OAI.NumberTheory.Transcendence.Arith.Scl
