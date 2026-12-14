import Conjectures.Goldbach.BealValuationHeight.ScaleLemmas

-- Inference of slot lists and word codes keeps the arithmetic certificates short.
namespace OAI.NumberTheory.Transcendence.Arith.SclHeight
open Pack

section
variable {b c d : ℕ} {s : Slots b c} {x : ℝ} {t : Slots b d}
def pc (y : ℝ) (u : Slots b d) := Slots.cons d y u
def pf (u : Slots b d) := full b d u
def pt (h : Suffix s (.cons d x t)) := tail b c s d x t h
def pa (h : Suffix s (.cons d x t)) := atomP b c s d x t h
def pm (h : Suffix s (.cons d x t)) := atomM b c s d x t h
end

section
variable {e : Env} {x y : ℝ} {k l : ℕ} {s t : Bool}
def ppSum (h : Pass e k s) (g : Pass e l t) := Pack.sum e k l s t h g
def ppMul (n : ℕ) (h : Pass e k s) := Pack.mul e k s n h
def ppLe (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x ≤ y) := ofLE e x y k l h g p
def ppLt (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x < y) := ofLT e x y k l h g p
def ppEq (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x = y) := ofEq e x y k l h g p
def ppRev (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : y = x) := ofEqRev e x y k l h g p
def ppSP (n : ℕ) (h : Word e x k) := scaleP e x k n h
def ppSM (n : ℕ) (h : Word e (RealTerm.neg x) k) := scaleM e x k n h
def ppAP (h : Word e x k) (g : Word e y l) := addP e x y k l h g
def ppAM (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) := addM e x y k l h g
end

end OAI.NumberTheory.Transcendence.Arith.SclHeight
