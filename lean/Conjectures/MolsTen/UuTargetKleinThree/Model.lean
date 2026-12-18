import Conjectures.MolsTen.UuTargetKleinFour.Strong

namespace KThree
open KTen

def flipPlace : Place → Place := ![5,4,6,7,1,0,2,3,11,10,9,8]

def turn3 (b : Bool) (p : Place) : Place :=
  if b then flipPlace p else p

def Equivalent3 (f g : FMap) : Prop :=
  ∃ (b : Bool) (π : Equiv.Perm Ax) (σ : Ax → Equiv.Perm Un),
    ∀ a p, g a p = σ a (f (π a) (turn3 b p))

def shade0 : Mark → Mark := ![0,2,1,3]
def shade1 : Mark → Mark := ![3,0,2,1]

def shade3 (h : Mark) (d : Fin 2) : Mark :=
  if d = 0 then shade0 h else shade1 h

structure Middle3 (f : FMap) (t : TMap) (c : ColMap) (m : MMap) : Prop where
  tint : ∀ a h d, c a (m a h d) = (shade3 h d).val
  left : ∀ a h d, Fresh f (a+1) h true (m a h d).1
  right : ∀ a h d, Fresh f (a+2) h true (m a h d).2
  leftNe : ∀ a h, (m a h 0).1 ≠ (m a h 1).1
  rightNe : ∀ a h, (m a h 0).2 ≠ (m a h 1).2
  apart : ∀ a h d j, (m a h d).2 ≠ (m (a+1) h j).1
  inject : ∀ a, Function.Injective (fun hd : Mark × Fin 2 => m a hd.1 hd.2)
  disj : ∀ a h d k, m a h d ≠ t a k

def midArm3 (m : MMap) (h : Mark) (q : Ax × Fin 2) : Triple :=
  arm q.1 (shade3 h q.2) (m q.1 h q.2)

def Low3 (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∀ h s : Mark, s ≠ h →
    ∃ (v : Ax → Mark) (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      v 0 = s ∧ Function.Injective v ∧ (∀ a, v a ≠ h) ∧
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (v a) ∨ l = topArm t (h+2) u a ∨
        l = midArm3 m (partner h) p a ∨ l = midArm3 m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Works3 (f : FMap) : Prop :=
  ∃ t c m, Paint f t c ∧ Middle3 f t c m ∧ Low3 t c m

def StrongLow3 (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∀ (h s : Mark) (i : Ax), s ≠ h →
    ∃ (v : Ax → Mark) (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      v i = s ∧ Function.Injective v ∧ (∀ a, v a ≠ h) ∧
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (v a) ∨ l = topArm t (h+2) u a ∨
        l = midArm3 m (partner h) p a ∨ l = midArm3 m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Strong3 (f : FMap) : Prop :=
  ∃ t c m, Paint f t c ∧ Middle3 f t c m ∧ StrongLow3 t c m

def klein3 : Fin 16 → Lab × Lab :=
  ![(2,2),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,3),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]

def Fixed3 (L : Ax → Lab × Lab → Lab) : Prop :=
  ∀ x : Fin 16, ∀ a : Ax, L a (klein3 x) = kleinVal x a

end KThree
