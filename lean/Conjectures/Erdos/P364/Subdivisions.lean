import Conjectures.Erdos.P364.Navigation
import Conjectures.Erdos.P364.Panels

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Chips.lean -/
section
namespace BealWork.Packed
open BealWork.Cone BealWork.Lattice


 
def fixed : Plan := ⟨8192,0,512,9,normalPlan.schedule⟩

structure Ticket where
  d : Bool
  a : ℕ
  x : ℕ
  c : ℕ

namespace Ticket

def b (t : Ticket) := shapeIndex t.a t.x t.c
def two (t : Ticket) := gauss 64 (genTwo t.b t.a t.x)
def three (t : Ticket) := gauss 64 (genThree t.b t.a t.x)

def check (t : Ticket) :=
  checkFan t.a 3 t.three && checkFan t.a 2 t.two && decide (sufficient (estimate t.b))

def pair {n : ℤ} (w : Cone.Pair n) (k : ℕ) :=
  if k = 0 then (w.u,w.u+w.v)
  else if k = 1 then (w.u+w.v,w.v) else (w.v,-w.u)

def panel (t : Ticket) (i j : ℕ) :=
  let u := pair (if t.d then t.three else t.two) i
  let v := pair (if t.d then t.two else t.three) j
  (if t.d then threePanel else twoPanel) t.a (estimate t.b) u.1 u.2 v.1 v.2

def Board (t : Ticket) (i j : ℕ) := ((t.panel i j).job fixed).Clean t.d

set_option maxHeartbeats 280000 in
lemma close {t : Ticket} (h : t.check = true)
    (h0 : t.Board 0 0) (h1 : t.Board 0 1) (h2 : t.Board 0 2)
    (h3 : t.Board 1 0) (h4 : t.Board 1 1) (h5 : t.Board 1 2)
    (h6 : t.Board 2 0) (h7 : t.Board 2 1) (h8 : t.Board 2 2) : Done t.d t.a t.x t.c := by
  intro P hp
  apply Batch.Clean.conclude _ (hp fixed)
  unfold latticeJob
  dsimp only
  have hv : (checkFan t.a 3 (gauss 64 (genThree (shapeIndex t.a t.x t.c) t.a t.x)) &&
      checkFan t.a 2 (gauss 64 (genTwo (shapeIndex t.a t.x t.c) t.a t.x)) &&
      decide (sufficient (estimate (shapeIndex t.a t.x t.c)))) = true := h
  rw [Batch.gateBy,ite_eq_left hv]
  unfold Board at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have g := ((h0.cat h1).cat h2).cat ((h3.cat h4).cat h5)
  have gg := g.cat ((h6.cat h7).cat h8)
  have ht : fixed.pack = 0 := rfl
  cases hd : t.d <;>
    simp only [panel,pair,hd,Bool.false_eq_true,↓reduceIte,allPanels,around,
      Plan.combine,ht,three,two,b,show ¬(1:ℕ)=0 by decide,show ¬(2:ℕ)=0 by decide,
      show ¬(2:ℕ)=1 by decide] at gg ⊢ <;> exact gg

lemma board_pass {t : Ticket} {i j : ℕ}
    (h : ((t.panel i j).job fixed).clearTest (fixed.solver t.d) = true) : t.Board i j :=
  Batch.clean_test (fixed.sound _) h

end Ticket

def Panel.H (z : Panel) := extent z.B.m z.q.a
def Panel.V (z : Panel) := extent z.B.m z.q.c

def Panel.rect (z : Panel) (r s : ℕ) : Patch :=
  if s = 0 then ⟨seg 1 r 2,seg 0 s 2⟩ else ⟨seg z.H r 2,seg z.V s 2⟩

def Patch.walkDown (p : Patch) : List Bool → Patch
  | [] => p
  | h::t => if h then (walkDown p t).last else (walkDown p t).first

def slab (z : Panel) (r s : ℕ) (w : List Bool) :=
  if z.q.eval r s % 2 = 1 then
    pieces z fixed (18-w.length) ((z.rect r s).walkDown w)
  else Batch.finished true

def Chip (t : Ticket) (i j r s : ℕ) (w : List Bool) :=
  (slab (t.panel i j) r s w).Clean t.d

variable {t : Ticket} {i j r s : ℕ} {w : List Bool}

lemma chip_pass
    (h : (slab (t.panel i j) r s w).clearTest (fixed.solver t.d) = true) :
    Chip t i j r s w := Batch.clean_test (fixed.sound _) h

lemma chip_split (h : w.length < 18 ∧
    fixed.limit < (((t.panel i j).rect r s).walkDown w).count)
    (h1 : Chip t i j r s (false::w)) (h2 : Chip t i j r s (true::w)) : Chip t i j r s w := by
  simp only [Chip,slab] at *
  split_ifs at * with he
  · have heq : 18-w.length = (18-(w.length+1))+1 := by omega
    rw [heq,pieces]
    split
    · exact Batch.Clean.done _
    rw [ite_eq_right (not_le.mpr h.2)]
    simp only [List.length_cons,Patch.walkDown,Bool.false_eq_true,↓reduceIte] at h1 h2
    exact h1.cat h2
  exact Batch.Clean.done _

def Panel.enough (z : Panel) := decide (encloses z.B.m z.q.a ∧ encloses z.B.m z.q.c)

lemma board_join (h : (t.panel i j).enough = true)
    (h1 : Chip t i j 1 2 []) (h2 : Chip t i j 1 1 [])
    (h3 : Chip t i j 2 1 []) (h4 : Chip t i j 1 0 []) : t.Board i j := by
  rw [Ticket.Board,Panel.job]
  unfold Panel.enough at h
  rw [Batch.gateBy,ite_eq_left h]
  exact (Batch.Clean.cat h1 h2).cat (Batch.Clean.cat h3 h4)

end BealWork.Packed
end

/- Ledger.lean -/
section
namespace BealWork.Packed


 
def cruise : Plan :=
  ⟨8192,0,512,9,[flight++flight,flight++flight,flight++flight++flight,[128,128,16,1,1,1,4,1,1,1,1,1,128,128,128,128,128,16,1,1,1,4,1,1,1,1,1,64,128,128,128,128], List.replicate 28 128 ++ [32,8,4,1,1,1,1,1,1,8,1,1,1,1,64]]⟩

abbrev Row (d : Bool) (a x : ℕ) := Column d a x a (ceilC 1536 a x)

def Horizontal (d : Bool) (a l r : ℕ) : Prop := ∀ x, l ≤ x → x < r → Row d a x
def Vertical (d : Bool) (l r : ℕ) : Prop := ∀ a, l ≤ a → a < r → Bank d 1536 a

variable {d : Bool} {a x l m r : ℕ}

lemma Horizontal.join (h : Horizontal d a l m) (g : Horizontal d a m r) :
    Horizontal d a l r := by
  intro x hx hx'
  rcases lt_or_ge x m with e|e
  · exact h x hx e
  exact g x e hx'

lemma Horizontal.one (h : Row d a x) : Horizontal d a x (x+1) := by
  intro j hj hj'
  rwa [show j=x by omega]

lemma Vertical.join (h : Vertical d l m) (g : Vertical d m r) :
    Vertical d l r := by
  intro a ha ha'
  rcases lt_or_ge a m with e|e
  · exact h a ha e
  exact g a e ha'

lemma Vertical.one (h : Horizontal d a 0 (a/2+1)) : Vertical d a (a+1) := by
  intro j hj hj'
  rw [show j=a by omega]
  intro x hx
  exact h x (by omega) (by omega)

lemma tables (h : Vertical false 1 46) (g : Vertical true 1 46) : Table 1536 := by
  intro d a hl hr
  cases d
  · exact h a hl (by omega)
  exact g a hl (by omega)

lemma table_pass (h : survey cruise d a x l r = true) : Column d a x l r := column_pass cruise h

lemma board_cruise {t : Ticket} {i j : ℕ}
    (h : ((t.panel i j).job fixed).clearTest (cruise.solver t.d) = true) : t.Board i j :=
  Batch.clean_test (cruise.sound _) h

lemma chip_cruise {t : Ticket} {i j r s : ℕ} {w : List Bool}
    (h : (slab (t.panel i j) r s w).clearTest (cruise.solver t.d) = true) :
    Chip t i j r s w := Batch.clean_test (cruise.sound _) h

end BealWork.Packed
end
