import Conjectures.MolsTen.UuTargetKleinFour.Screen

namespace KTen.Fast
open Gate
abbrev Vec := Nat × Nat × Nat
abbrev F := Vec → Bool

def sw2 (low hi mask v : Nat) :=
  let g := Nat.land hi (Nat.lor v (Nat.sub (Nat.lor v hi) low))
  let t := Nat.land g (Nat.shiftRight g 36)
  Nat.land (Nat.land t (Nat.shiftRight t 72)) mask

def via (g : F) (nx n xy w low hi mask : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | z::zs, k =>
    let bits := sw2 low hi mask (Nat.land xy (Nat.mul z w))
    let rest := via g nx n xy w low hi mask zs (Nat.add k 1)
    bif Nat.beq bits 0 then rest else
      (pick n n 0 bits).all (fun t => g (Nat.mod t nx, t / nx, k)) && rest

def fast (xs ys zs : List Nat) (g : F) : Bool :=
  let nx := xs.length
  let n := Nat.mul nx ys.length
  let w := rep 144 n
  let low := rep 36 (4*n)
  via g nx n (prepare xs ys) w low (Nat.shiftLeft low 35) (Nat.shiftLeft w 35) zs 0

theorem test (n bits : Nat) (p : Nat → Bool) (rest : Bool) :
    (bif Nat.beq bits 0 then rest else (pick n n 0 bits).all p && rest) =
    ((pick n n 0 bits).all p && rest) := by
  by_cases h : bits = 0
  · subst bits
    cases n <;> simp [pick]
  · have h' : Nat.beq bits 0 = false := by
      exact Bool.eq_false_iff.mpr fun hb => h (Nat.beq_eq.mp hb)
    rw [h']
    rfl

theorem via_eq (g : F) (nx n xy : Nat) (zs : List Nat) (k : Nat) :
    via g nx n xy (rep 144 n) (rep 36 (4*n)) (Nat.shiftLeft (rep 36 (4*n)) 35)
      (Nat.shiftLeft (rep 144 n) 35) zs k =
    ((zs.zipIdx k).flatMap fun zk =>
      (survivors n xy zk.1).map fun t => (Nat.mod t nx, t / nx, zk.2)).all g := by
  induction zs generalizing k with
  | nil => rfl
  | cons z zs ih =>
    rw [via,List.zipIdx_cons,List.flatMap_cons,List.all_append,List.all_map]
    dsimp only
    rw [test,ih]
    rfl

theorem fast_eq (xs ys zs : List Nat) (g : F) :
    fast xs ys zs g = (screen xs ys zs).all g := by
  exact via_eq g xs.length (xs.length*ys.length) (prepare xs ys) zs 0

end KTen.Fast

