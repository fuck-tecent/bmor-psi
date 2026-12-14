import Conjectures.PlanarJacobian.WindowBranch2Certificate.Frontend
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ModelDataB
import Mathlib.Algebra.Algebra.Rat

namespace W2Check
abbrev UPoly := List (Nat × ℚ)
def eval {K : Type*} [Field K] [CharZero K] (u : K) : UPoly → K
  | [] => 0
  | (i,c)::l => (c : K)*u^i + eval u l

end W2Check
namespace W2Check
abbrev ParMon := Nat × Nat × Nat
abbrev ParPoly := List (ParMon × UPoly)
def pack (d : Nat) (xs : List (Nat × Int)) : UPoly := xs.map fun a => (a.1, ((a.2:ℚ)/d))
def getCoord (n : Nat) := let c := coordDataLookup n; pack c.1 c.2
def decode (l : List (ParMon × Nat)) : ParPoly := l.map fun e => (e.1,getCoord e.2)
def parMon {K : Type*} [Field K] (r s h : K) (m : ParMon) := r^m.1*s^m.2.1*h^m.2.2
def parVal {K : Type*} [Field K] [CharZero K] (u r s h : K) : ParPoly → K
  | [] => 0
  | (m,p)::l => eval u p * parMon r s h m + parVal u r s h l
def candP {K : Type*} [Field K] [CharZero K] (u r s h : K) (b i : Nat) : K :=
  parVal u r s h (decode (modelP[9*b+i]?.getD []))
def candQ {K : Type*} [Field K] [CharZero K] (u r s h : K) (b i : Nat) : K :=
  parVal u r s h (decode (modelQ[13*b+i]?.getD []))
end W2Check

namespace W2Check
abbrev Pair := (Nat × Nat) × (Nat × Nat)
def grid (k m : Nat) : List Pair := ((((List.range 3).flatMap fun b =>
  (List.range 9).map fun i => ((b,i),(k+1-b,m+1-i)))).filter fun ef =>
    let (b,i) := ef.1
    let (c,j) := ef.2
    b ≤ 2*i && b ≤ k+1 && i ≤ m+1 && c<4 && j<13 && 2*c ≤ 3*j && b*j ≠ i*c).dedup

def termWeight (e : Pair) : Int := (e.1.1:Int)*e.2.2-(e.1.2:Int)*e.2.1

theorem grid_eq_quick (k m : Nat) : (grid k m).toFinset = W2BranchRows.quick k m := by
  ext ⟨⟨b,i⟩,⟨c,j⟩⟩
  simp [grid,W2BranchRows.quick,W2BranchRows.ps,W2BranchRows.qs,W2BranchRows.mate,
    Prod.ext_iff,List.mem_flatMap,List.mem_map]
  grind

end W2Check
