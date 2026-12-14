import Mathlib.Tactic.DefEqTransformations
import Conjectures.Erdos.P708.Part000

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.
-- Reconstruct the four SlimTables columns in blocks of 400 rows, one 64-bit limb per column.
namespace Erdos708.Slim

def limb (w i : Nat) := (w >>> (64*i)) % (2^64)

namespace PackedGrid

def pack (d0 d1 a0 a1 : Nat) :=
  d0 + ((d1 + ((a0 + (a1 <<< 64)) <<< 64)) <<< 64)

def initRow (n : Nat) := pack kl kh (800*S/n-kh) (up (800*S) n-kl)

def first := Nat.rec (motive := fun _ => Nat) (initRow 400)
  (fun i w => (w <<< 256) + initRow (401+i)) 400

def advance (n w lag : Nat) :=
  let lower := fun col other =>
    (n * limb w col - up (limb lag other + limb lag (other+4)) 2) / (n+1)
  let upper := fun col other =>
    up (n * limb w col + up S (3*400^2) - (limb lag other + limb lag (other+4))/2) (n+1)
  (w <<< 256) + pack (lower 0 3) (upper 1 2) (lower 2 1) (upper 3 0)

def next (base lag : Nat) := Nat.rec (motive := fun _ => Nat) (lag % 2^256)
  (fun i w => advance (base+i) w (lag >>> (256*(399-i)))) 400

def literal {value : Nat} (_ : value = value) := value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid800 : Nat := by
  have h := Eq.refl first
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid1200 : Nat := by
  have h := Eq.refl (next 800 grid800)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid1600 : Nat := by
  have h := Eq.refl (next 1200 grid1200)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid2000 : Nat := by
  have h := Eq.refl (next 1600 grid1600)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid2400 : Nat := by
  have h := Eq.refl (next 2000 grid2000)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid2800 : Nat := by
  have h := Eq.refl (next 2400 grid2400)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid3200 : Nat := by
  have h := Eq.refl (next 2800 grid2800)
  reduce at h
  exact literal h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid3600 : Nat := by
  have h := Eq.refl (next 3200 grid3200)
  reduce at h
  exact literal h

def block : Nat → Nat
  | 0 => grid1200
  | 1 => grid1600
  | 2 => grid2000
  | 3 => grid2400
  | 4 => grid2800
  | 5 => grid3200
  | 6 => grid3600
  | _ => 0

def entry (n col : Nat) :=
  limb (block ((n-801)/400)) (4*((3600-n) % 400)+col)

end PackedGrid

def D0 (n : Nat) := if n ≤ 800 then kl else PackedGrid.entry n 0
def D1 (n : Nat) := if n ≤ 800 then kh else PackedGrid.entry n 1
def A0 (n : Nat) := if n < 380 then 0 else if n ≤ 800 then 800*S/n-kh else PackedGrid.entry n 2
def A1 (n : Nat) := if n < 380 then 0 else if n ≤ 800 then up (800*S) n-kl else PackedGrid.entry n 3

end Erdos708.Slim
