import Conjectures.PlanarJacobian.WindowBranch2Certificate.ReceiptCore
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Terminal

namespace W2Projection
instance (n : Nat) : Decidable (validCoord n) := by unfold validCoord; infer_instance
theorem pEntries_good (b i : Nat) : ∀ t∈pEntries b i, validCoord t.2 := by
  have good : ∀ n : Fin 27, ∀ t∈(W2Check.modelP[n.val]?.getD []), validCoord t.2 := by decide +kernel
  intro t ht
  by_cases small:9*b+i<27
  · exact good ⟨9*b+i,small⟩ t ht
  · have sz:W2Check.modelP.size=27 := by decide
    have off:W2Check.modelP.size ≤ 9*b+i := by omega
    simp [pEntries,Array.getElem?_eq_none off] at ht

theorem qEntries_good (b i : Nat) : ∀ t∈qEntries b i, validCoord t.2 := by
  have good : ∀ n : Fin 52, ∀ t∈(W2Check.modelQ[n.val]?.getD []), validCoord t.2 := by decide +kernel
  intro t ht
  by_cases small:13*b+i<52
  · exact good ⟨13*b+i,small⟩ t ht
  · have sz:W2Check.modelQ.size=52 := by decide
    have off:W2Check.modelQ.size ≤ 13*b+i := by omega
    simp [qEntries,Array.getElem?_eq_none off] at ht

theorem value_terminal {K : Type*} [CommRing K] (u : K) (xs : ZP) :
    value u xs = W2Terminal.evalTerms xs u := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨n,c⟩:=hd
    change _+value u tl=_+W2Terminal.evalTerms tl u
    rw [ih]

def oneTarget : Grouped PM := [((0,0,0),[(0,(scaleD:Int)^2)])]
def weight0 : Int := -28112718070235029699984604359108842088549026125213633727153274209279492814637362155075995161133305891483200338435366308536015304517239976215837652633518080000
def wanted0 : Grouped PM := [((1,2,0),plusTerm weight0 (W2Terminal.w2Coeff 0)),((1,0,0),plusTerm weight0 (W2Terminal.w2Coeff 1)),((0,3,0),plusTerm weight0 (W2Terminal.w2Coeff 2)),((0,1,0),plusTerm weight0 (W2Terminal.w2Coeff 3)),((1,0,1),plusTerm weight0 (W2Terminal.w2Coeff 4)),((0,1,1),plusTerm weight0 (W2Terminal.w2Coeff 5)),((2,1,0),plusTerm weight0 (W2Terminal.w2Coeff 6)),((3,0,0),plusTerm weight0 (W2Terminal.w2Coeff 7))]
theorem wanted_value0 {K : Type*} [Field K] (u r s h : K) :
    groupedValue u (W2Check.parMon r s h) wanted0 = (weight0:K)*W2Terminal.w2Eqn 0 u r s h := by
  simp only [wanted0,groupedValue,value_plusTerm]
  simp only [value_terminal,W2Check.parMon]
  norm_num [W2Terminal.w2Eqn,W2Terminal.rows,W2Terminal.simple,W2Terminal.large,W2Terminal.low,
    W2Terminal.high,W2Terminal.A,W2Terminal.B,W2Terminal.D,
    W2Terminal.quart,W2Terminal.quadratic,W2Terminal.quadraticH] <;> ring
def weight1 : Int := -1012057850528461069199445756927918315187764940507690814177517871534061741326945037582735825800799012093395212183673187107296550962620639143770155494806650880000
def wanted1 : Grouped PM := [((1,2,0),plusTerm weight1 (W2Terminal.w2Coeff 8)),((1,0,0),plusTerm weight1 (W2Terminal.w2Coeff 9)),((0,3,0),plusTerm weight1 (W2Terminal.w2Coeff 10)),((0,1,0),plusTerm weight1 (W2Terminal.w2Coeff 11)),((1,0,1),plusTerm weight1 (W2Terminal.w2Coeff 12)),((0,1,1),plusTerm weight1 (W2Terminal.w2Coeff 13)),((2,1,0),plusTerm weight1 (W2Terminal.w2Coeff 14)),((3,0,0),plusTerm weight1 (W2Terminal.w2Coeff 15))]
theorem wanted_value1 {K : Type*} [Field K] (u r s h : K) :
    groupedValue u (W2Check.parMon r s h) wanted1 = (weight1:K)*W2Terminal.w2Eqn 1 u r s h := by
  simp only [wanted1,groupedValue,value_plusTerm]
  simp only [value_terminal,W2Check.parMon]
  norm_num [W2Terminal.w2Eqn,W2Terminal.rows,W2Terminal.simple,W2Terminal.large,W2Terminal.low,
    W2Terminal.high,W2Terminal.A,W2Terminal.B,W2Terminal.D,
    W2Terminal.quart,W2Terminal.quadratic,W2Terminal.quadraticH] <;> ring
def weight2 : Int := 168390811500554572856331243103150507449721071841728899424259894954672242061054903292790823514667519815207910338020804037400989474998994717435297973601765900033419854556954624000
def wanted2 : Grouped PM := [((4,0,0),plusTerm weight2 (W2Terminal.w2Coeff 16)),((3,1,0),plusTerm weight2 (W2Terminal.w2Coeff 17)),((2,2,0),plusTerm weight2 (W2Terminal.w2Coeff 18)),((2,0,0),plusTerm weight2 (W2Terminal.w2Coeff 19)),((2,0,1),plusTerm weight2 (W2Terminal.w2Coeff 20)),((1,3,0),plusTerm weight2 (W2Terminal.w2Coeff 21)),((1,1,0),plusTerm weight2 (W2Terminal.w2Coeff 22)),((1,1,1),plusTerm weight2 (W2Terminal.w2Coeff 23)),((0,4,0),plusTerm weight2 (W2Terminal.w2Coeff 24)),((0,2,0),plusTerm weight2 (W2Terminal.w2Coeff 25)),((0,2,1),plusTerm weight2 (W2Terminal.w2Coeff 26)),((0,0,0),plusTerm weight2 (W2Terminal.w2Coeff 27)),((0,0,1),plusTerm weight2 (W2Terminal.w2Coeff 28)),((0,0,2),plusTerm weight2 (W2Terminal.w2Coeff 29))]
theorem wanted_value2 {K : Type*} [Field K] (u r s h : K) :
    groupedValue u (W2Check.parMon r s h) wanted2 = (weight2:K)*W2Terminal.w2Eqn 2 u r s h := by
  simp only [wanted2,groupedValue,value_plusTerm]
  simp only [value_terminal,W2Check.parMon]
  norm_num [W2Terminal.w2Eqn,W2Terminal.rows,W2Terminal.simple,W2Terminal.large,W2Terminal.low,
    W2Terminal.high,W2Terminal.A,W2Terminal.B,W2Terminal.D,
    W2Terminal.quart,W2Terminal.quadratic,W2Terminal.quadraticH] <;> ring
def weight3 : Int := 22373353994015010211566119672506179242363025064005221543401878049887362093571282856716467835175850315583534005370536250717605957031116432482368459502785647857331507036160000
def wanted3 : Grouped PM := [((4,0,0),plusTerm weight3 (W2Terminal.w2Coeff 30)),((3,1,0),plusTerm weight3 (W2Terminal.w2Coeff 31)),((2,2,0),plusTerm weight3 (W2Terminal.w2Coeff 32)),((2,0,0),plusTerm weight3 (W2Terminal.w2Coeff 33)),((2,0,1),plusTerm weight3 (W2Terminal.w2Coeff 34)),((1,3,0),plusTerm weight3 (W2Terminal.w2Coeff 35)),((1,1,0),plusTerm weight3 (W2Terminal.w2Coeff 36)),((1,1,1),plusTerm weight3 (W2Terminal.w2Coeff 37)),((0,4,0),plusTerm weight3 (W2Terminal.w2Coeff 38)),((0,2,0),plusTerm weight3 (W2Terminal.w2Coeff 39)),((0,2,1),plusTerm weight3 (W2Terminal.w2Coeff 40)),((0,0,0),plusTerm weight3 (W2Terminal.w2Coeff 41)),((0,0,1),plusTerm weight3 (W2Terminal.w2Coeff 42)),((0,0,2),plusTerm weight3 (W2Terminal.w2Coeff 43))]
theorem wanted_value3 {K : Type*} [Field K] (u r s h : K) :
    groupedValue u (W2Check.parMon r s h) wanted3 = (weight3:K)*W2Terminal.w2Eqn 3 u r s h := by
  simp only [wanted3,groupedValue,value_plusTerm]
  simp only [value_terminal,W2Check.parMon]
  norm_num [W2Terminal.w2Eqn,W2Terminal.rows,W2Terminal.simple,W2Terminal.large,W2Terminal.low,
    W2Terminal.high,W2Terminal.A,W2Terminal.B,W2Terminal.D,
    W2Terminal.quart,W2Terminal.quadratic,W2Terminal.quadraticH] <;> ring
theorem published_root {K : Type*} [Field K] [CharZero K] (u : K)
    (h : w2qPublished0 (u^7)=0) : polynomialG (u^7)=0 := by
  unfold w2qPublished0 at h
  unfold polynomialG
  linear_combination h

end W2Projection
