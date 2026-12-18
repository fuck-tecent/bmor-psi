import Conjectures.MolsTen.UuTargetKleinFour.Model

namespace KTen

def StrongLow (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∀ (h s : Mark) (i : Ax), s ≠ h →
    ∃ (v : Ax → Mark) (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      v i = s ∧ Function.Injective v ∧ (∀ a, v a ≠ h) ∧
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (v a) ∨ l = topArm t (h+2) u a ∨
        l = midArm m (partner h) p a ∨ l = midArm m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Strong (f : FMap) : Prop :=
  ∃ t c m, Paint f t c ∧ Middle f t c m ∧ StrongLow t c m

def IsArray (L : Ax → Lab × Lab → Lab) : Prop :=
  (∀ a : Ax, Function.Bijective (fun p : Lab × Lab => (p.1, L a p))) ∧
  (∀ a : Ax, Function.Bijective (fun p : Lab × Lab => (p.2, L a p))) ∧
  (∀ a e : Ax, a ≠ e → Function.Bijective (fun p : Lab × Lab => (L a p, L e p)))
def kleinVal : Fin 16 → Ax → Lab := fun x =>
  ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
    ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
def klein4 : Fin 16 → Lab × Lab :=
  ![(2,3),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,2),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
def Fixed (L : Ax → Lab × Lab → Lab) : Prop :=
  ∀ x : Fin 16, ∀ a : Ax, L a (klein4 x) = kleinVal x a

end KTen
