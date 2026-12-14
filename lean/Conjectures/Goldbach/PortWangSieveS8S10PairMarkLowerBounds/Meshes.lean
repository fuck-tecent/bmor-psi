import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridDefs

/-! Uniform subdivisions. The third rectangle uses the second
large-mark allocation. -/
namespace PM.Grid

structure Mesh where
  n : ℕ
  a : ℕ
  b : ℕ
  dx : ℕ
  dy : ℕ
  far : Bool

def height (far : Bool) (s S t T : ℕ) : ℕ :=
  if far then
    let v := T + K
    min (594950*K) (min (549260*K + 3*s/10) (min (819700*K-v)
      (max (999800*K-2*v) (min (1240600*K-3*v) (1999600*K+s-7*v)))))
  else
    min (594950*K) (max (499900*K+t/2)
      (min (549250*K+3*s/10) (549278*K+s/2-S/5)))

namespace Mesh

def x (r : Mesh) (i : ℕ) := r.a + i*r.dx
def y (r : Mesh) (j : ℕ) := r.b + j*r.dy

def box (r : Mesh) (i j : ℕ) : Box :=
  let s := r.x i
  let S := r.x (i+1)
  let t := r.y j
  let T := r.y (j+1)
  ⟨s, S, t, T, height r.far s S t T⟩

def total (r : Mesh) : ℕ :=
  ∑ i ∈ Finset.range r.n, ∑ j ∈ Finset.range r.n, (r.box i j).score

end Mesh

def aa : Mesh := ⟨64, 90001*K, 90001*K, 64999*K/64, 64999*K/64, false⟩
def ab : Mesh := ⟨256, 90001*K, 155000*K, 64999*K/256, 80625*K/512, false⟩
def ac : Mesh := ⟨32, 90001*K, 390625*K/2, 64999*K/32, 73375*K/64, true⟩

end PM.Grid
