import Conjectures.Goldbach.BealFourHeight.Arithmetic
namespace OAI.NumberTheory.Transcendence.Arith.Scl
open Pack
noncomputable section
abbrev qps {b d : Nat} := @Pack.Slots.cons b d
abbrev qpn (b : Nat) := @Pack.Slots.nil b
abbrev qpA {b c : ℕ} := @Pack.full b c
abbrev qpB {b c : ℕ} {s : Slots b c} {d : ℕ} {x : ℝ} {t : Slots b d} := @Pack.tail b c s d x t
abbrev qpC {b c : ℕ} {s : Slots b c} {k : ℕ} := @Pack.finish b c s k
abbrev qpD {e : Env} {k l : ℕ} {s t : Bool} := @Pack.sum e k l s t
abbrev qpE {e : Env} {k : ℕ} {s : Bool} := @Pack.mul e k s
abbrev qpF {e : Env} {x : ℝ} {k : ℕ} := @Pack.negM e x k
abbrev qpG {b c : ℕ} {s : Slots b c} {d : ℕ} {x : ℝ} {t : Slots b d} := @Pack.atomM b c s d x t
abbrev qpH {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.addM e x y k l
abbrev qpI {e : Env} {x : ℝ} {k : ℕ} := @Pack.scaleM e x k
abbrev qpJ {e : Env} {x : ℝ} {k : ℕ} := @Pack.rightM e x k
abbrev qpK {e : Env} {k : ℕ} := @Pack.natM e k
abbrev qpL {b c : ℕ} {s : Slots b c} {d : ℕ} {x : ℝ} {t : Slots b d} := @Pack.atomP b c s d x t
abbrev qpM {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.addP e x y k l
abbrev qpN {e : Env} {x : ℝ} {k : ℕ} := @Pack.scaleP e x k
abbrev qpO {e : Env} {x : ℝ} {k : ℕ} := @Pack.rightP e x k
abbrev qpP {e : Env} {k : ℕ} := @Pack.natP e k
abbrev qpQ {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.ofLE e x y k l
abbrev qpR {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.ofLT e x y k l
abbrev qpS {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.ofEq e x y k l
abbrev qpT {e : Env} {x y : ℝ} {k l : ℕ} := @Pack.ofEqRev e x y k l
abbrev qpX {b d : Nat} (t : Slots b d) := Pack.zeroM ⟨b,d,t⟩
abbrev qpY {b d : Nat} (t : Slots b d) := Pack.zeroP ⟨b,d,t⟩
abbrev qpZ {b d : Nat} (t : Slots b d) := Pack.empty ⟨b,d,t⟩
variable {b c : Nat} {slots : Slots b c} {k : Nat} {x y : ℝ} {kx ky : Nat}
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat)
include hx hy
theorem qpV {s : Bool} (h : Pass ⟨b, c, slots⟩ k s) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true) : x ≤ y :=
  Pack.concludeLE b c slots k x y kx ky hx hy n d s h

theorem qpW (h : Pass ⟨b, c, slots⟩ k true) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true) : x < y :=
  Pack.concludeLT b c slots k x y kx ky hx hy n d h
end
end OAI.NumberTheory.Transcendence.Arith.Scl
