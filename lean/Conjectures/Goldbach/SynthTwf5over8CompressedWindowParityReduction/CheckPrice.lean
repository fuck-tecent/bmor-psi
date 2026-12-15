import Mathlib

/-! Integer upper sums for the alternating recursion.
The first column is the left endpoint in units 1/320, the second a
lower bin for the child. The five costs are in units of 10^(-14).
A,B refer to arbitrary later even and odd depths. C,D,E are
respectively the special cases of depth two, one and zero. -/

namespace Compressed.Price

structure Row where
  cut : ℕ
  back : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

abbrev Grid := ℕ → Row

def factor : ℕ := 100000000000000
def den : ℕ := 10000000

def span (l u : ℕ) := (u-l)*den + 320

def regular (l u x y v : ℕ) : Bool :=
  decide (y ≤ x) && decide (span l u * v ≤ den * (l - 320) * (x-y))

def early (l u x y b : ℕ) : Bool :=
  decide (y ≤ x) &&
  if l < 880 then
    decide (span l u * 96525100000000 * (u-320) ≤
      320 * (den*(x-y)*(u-320) + span l u*factor))
  else
    decide (span l u * (factor+b)*(u-320) ≤
      (den*(x-y)*(u-320) + span l u*factor)*(2*l-1280))

def lowerTest (l u x y b v : ℕ) : Bool :=
  if l < 960 then early l u x y b else regular l u x y v

def cap (u : ℕ) := (u-960) * 312500000000 + 10000000

def upperTest (l u x y v : ℕ) : Bool :=
  if l < 960 then decide (y ≤ x)
  else regular l u x y (if u ≤ 1040 then min (cap u) v else v)

def aligned (l u k r : ℕ) : Bool :=
  decide (640 ≤ l) && decide (l < u) &&
    decide (l < 880 → u ≤ 880) && decide (l < 960 → u ≤ 960) &&
    (if l < 960 then decide (k = 0) else decide (r + 320 ≤ l))

def check (g : Grid) (j : ℕ) : Bool :=
  let x := g j
  let y := g (j+1)
  let v := g x.back
  let l := x.cut
  let u := y.cut
  aligned l u x.back v.cut &&
    lowerTest l u x.a y.a (g 0).b v.b &&
    upperTest l u x.b y.b v.a &&
    regular l u x.c y.c v.b &&
    upperTest l u x.d y.d v.c &&
    regular l u x.e y.e v.d && decide (x.back ≤ j)

def checkRange (g : Grid) (j : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => check g (j+m) && checkRange g j m

lemma checkRange_spec {g : Grid} {j n : ℕ} (h : checkRange g j n = true) :
    ∀ i, j ≤ i → i < j+n → check g i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkRange,Bool.and_eq_true] at h
    intro i hi hi'
    rcases Nat.eq_or_lt_of_le (show i ≤ j+n by omega) with e|e
    · exact e.symm ▸ h.1
    · exact ih h.2 _ hi e

def Segment (g : Grid) (a b : ℕ) := ∀ i, a ≤ i → i < b → check g i = true

theorem Segment.concat {g : Grid} {a b c : ℕ}
    (h₁ : Segment g a b) (h₂ : Segment g b c) : Segment g a c := by
  intro i hi hi'
  exact (lt_or_ge i b).elim (fun h => h₁ i hi h) (fun h => h₂ i h hi')

structure Sound (g : Grid) (m : ℕ) : Prop where
  all : Segment g 0 m
  start : (g 0).cut = 640
  stop : 6400000 < (g m).cut
  b₀ : 4500000000000 ≤ (g 0).b
  b₁ : (g 0).b ≤ 4900000000000
  init : 311 ≤ m
  root : (g 311).cut = 951
  price : (g 311).e ≤ 1372200000000

end Compressed.Price
