import Mathlib.Data.Nat.Basic

-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.PackedBinaryRows


def combine : Nat → List Nat → Nat
  | _, [] => 0
  | m, c :: cs => (if m % 2 = 1 then c else 0) ^^^ combine (m / 2) cs


def checkRows (xs ys zs : List Nat) (rows : List (Nat × Nat × Nat)) : Bool :=
  rows.all fun (a, b, c) => (combine a xs ^^^ combine b ys ^^^ combine c zs) == 0


theorem checkRows_append (xs ys zs : List Nat) (rs ss : List (Nat × Nat × Nat)) :
    checkRows xs ys zs (rs ++ ss) = (checkRows xs ys zs rs && checkRows xs ys zs ss) := by
  simp [checkRows, List.all_append]

end Lucchini.PackedBinaryRows
