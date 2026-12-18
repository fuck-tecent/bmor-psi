import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorLogic

namespace LeinsterSelector
open BigOperators

abbrev Coord (k b I T U : ℕ) :=
  Unit ⊕ Fin k ⊕ Fin (k+1) ⊕ Fin b ⊕ Fin (I+1) ⊕ Fin T ⊕ Fin T ⊕ Fin U
abbrev Input (k b I T U : ℕ) := Coord k b I T U → F₂

variable {k b I T U : ℕ}

def gammaCoord : Coord k b I T U := Sum.inl ()
def lamCoord (l : Fin k) : Coord k b I T U := Sum.inr (Sum.inl l)
def pCoord (a : Fin (k+1)) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inl a))
def qCoord (d : Fin b) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
def vCoord (i : Fin (I+1)) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
def wCoord (t : Fin T) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))
def zetaCoord (s : Fin T) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))))
def unusedCoord (u : Fin U) : Coord k b I T U := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))))

def gamma (z : Input k b I T U) : F₂ := z gammaCoord
def lam (z : Input k b I T U) (l : Fin k) : F₂ := z (lamCoord l)
def p (z : Input k b I T U) (a : Fin (k+1)) : F₂ := z (pCoord a)
def q (z : Input k b I T U) (d : Fin b) : F₂ := z (qCoord d)
def v (z : Input k b I T U) (i : Fin (I+1)) : F₂ := z (vCoord i)
def w (z : Input k b I T U) (t : Fin T) : F₂ := z (wCoord t)
def zeta (z : Input k b I T U) (s : Fin T) : F₂ := z (zetaCoord s)
def unused (z : Input k b I T U) (u : Fin U) : F₂ := z (unusedCoord u)

def mkInput (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : Input k b I T U :=
  Sum.elim (fun _ => γ) (Sum.elim ls (Sum.elim ps (Sum.elim qs
    (Sum.elim vs (Sum.elim ws (Sum.elim ζ us))))))

@[simp] theorem gamma_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : gamma (mkInput γ ls ps qs vs ws ζ us)=γ := rfl
@[simp] theorem lam_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : lam (mkInput γ ls ps qs vs ws ζ us)=ls := rfl
@[simp] theorem p_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : p (mkInput γ ls ps qs vs ws ζ us)=ps := rfl
@[simp] theorem q_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : q (mkInput γ ls ps qs vs ws ζ us)=qs := rfl
@[simp] theorem v_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : v (mkInput γ ls ps qs vs ws ζ us)=vs := rfl
@[simp] theorem w_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : w (mkInput γ ls ps qs vs ws ζ us)=ws := rfl
@[simp] theorem zeta_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : zeta (mkInput γ ls ps qs vs ws ζ us)=ζ := rfl
@[simp] theorem unused_mk (γ : F₂) (ls : Fin k → F₂) (ps : Fin (k+1) → F₂)
    (qs : Fin b → F₂) (vs : Fin (I+1) → F₂) (ws ζ : Fin T → F₂)
    (us : Fin U → F₂) : unused (mkInput γ ls ps qs vs ws ζ us)=us := rfl

theorem mkInput_projections (z : Input k b I T U) :
    mkInput (gamma z) (lam z) (p z) (q z) (v z) (w z) (zeta z) (unused z)=z := by
  funext c
  rcases c with c | c | c | c | c | c | c | c <;> rfl

def Valid (z : Input k b I T U) : Prop :=
  ∃ a : Fin (k+1), ∃ d : Fin b, ∃ i : Fin (I+1), ∃ t : Fin T,
    p z=basis a ∧ q z=basis d ∧ v z=basis i ∧ w z=basis t ∧
      a.val*b+d.val ≤ k*b ∧ TailZero (zeta z) t ∧ ∀ u, unused z u=0

def selectedIndex (a : Fin (k+1)) (d : Fin b) : ℕ := k*b-a.val*b-d.val

def coordCount (k b I T U : ℕ) : ℕ := 1+k+(k+1)+b+(I+1)+2*T+U

theorem card_coord : Fintype.card (Coord k b I T U)=coordCount k b I T U := by
  simp [Coord,coordCount]
  omega

end LeinsterSelector
