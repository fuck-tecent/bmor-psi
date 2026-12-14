import Conjectures.PlanarJacobian.WindowBranch2Certificate.ModelShared
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ProjectionTable
import Mathlib.Tactic.FieldSimp

namespace W2Projection

def validCoord (i : Nat) : Prop :=
  let n := (W2Check.coordDataLookup i).1
  n ≠ 0 ∧ n ∣ scaleD

def coordNumer (i : Nat) : ZP :=
  let p := W2Check.coordDataLookup i
  plusTerm (Int.ofNat (scaleD/p.1)) p.2

theorem value_pack {K : Type*} [Field K] [CharZero K] (u : K) (d : Nat) (l : ZP) :
    W2Check.eval u (W2Check.pack d l) = value u l/(d:K) := by
  induction l with
  | nil => simp [W2Check.pack,W2Check.eval,value]
  | cons hd tl ih =>
    obtain ⟨e,a⟩:=hd
    change _ + W2Check.eval u (W2Check.pack d tl) = _
    rw [ih,value,add_div]
    push_cast
    ring

theorem value_coord {K : Type*} [Field K] [CharZero K] (u : K) (i : Nat)
    (h : validCoord i) :
    value u (coordNumer i)=(scaleD:K)*W2Check.eval u (W2Check.getCoord i) := by
  let p:=W2Check.coordDataLookup i
  obtain ⟨hn,hd⟩ := h
  have hK : (p.1:K)≠0 := by exact_mod_cast hn
  have hmul : ((scaleD/p.1:Nat):K)*(p.1:K)=(scaleD:K) := by
    exact_mod_cast Nat.div_mul_cancel hd
  change value u (plusTerm (Int.ofNat (scaleD/p.1)) p.2)=
    (scaleD:K)*W2Check.eval u (W2Check.pack p.1 p.2)
  rw [value_plusTerm,value_pack,←hmul]
  push_cast
  field_simp
  simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using (mul_comm ((scaleD/p.1:Nat):K) (value u p.2))

abbrev PM := W2Check.ParMon
abbrev Indices := List (PM × Nat)

def liftCoords : Indices → Grouped PM
  | [] => []
  | (m,i)::tl => (m,coordNumer i)::liftCoords tl

theorem model_lift {K : Type*} [Field K] [CharZero K] (u r s h : K) (l : Indices)
    (ok : ∀ a ∈ l, validCoord a.2) :
    groupedValue u (W2Check.parMon r s h) (liftCoords l) =
      (scaleD:K)*W2Check.parVal u r s h (W2Check.decode l) := by
  induction l with
  | nil => simp [liftCoords,groupedValue,W2Check.parVal,W2Check.decode]
  | cons hd tl ih =>
    obtain ⟨m,i⟩:=hd
    have hi:=ok (m,i) (List.mem_cons_self ..)
    have ht:=ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    rw [liftCoords,groupedValue,value_coord u i hi,ht]
    change _=(scaleD:K)*(W2Check.eval u (W2Check.getCoord i)*W2Check.parMon r s h m+
      W2Check.parVal u r s h (W2Check.decode tl))
    ring

def monoAdd (a b : PM) : PM := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

theorem monoAdd_value {K : Type*} [Field K] (r s h : K) (a b : PM) :
    W2Check.parMon r s h (monoAdd a b)=W2Check.parMon r s h a*W2Check.parMon r s h b := by
  simp only [monoAdd,W2Check.parMon,pow_add]
  ring

def leftProducts (w : Int) (m : PM) (p : ZP) : Grouped PM → Grouped PM
  | [] => []
  | (n,q)::tl => (monoAdd m n,plusTerm w (product p q))::leftProducts w m p tl

def groupedProduct (w : Int) : Grouped PM → Grouped PM → Grouped PM
  | [],_ => []
  | (m,p)::tl,v => leftProducts w m p v ++ groupedProduct w tl v

theorem grouped_append {K : Type*} [CommRing K] {M : Type*} (u : K) (v : M → K)
    (a b : Grouped M) :
    groupedValue u v (a++b)=groupedValue u v a+groupedValue u v b := by
  induction a with
  | nil => simp [groupedValue]
  | cons hd tl ih =>
    obtain ⟨m,p⟩:=hd
    simp only [List.cons_append,groupedValue,ih,add_assoc]

theorem leftProducts_value {K : Type*} [Field K] (u r s h : K) (w : Int) (m : PM) (p : ZP)
    (q : Grouped PM) :
    groupedValue u (W2Check.parMon r s h) (leftProducts w m p q) =
      (w:K)*value u p*W2Check.parMon r s h m*groupedValue u (W2Check.parMon r s h) q := by
  induction q with
  | nil => simp [leftProducts,groupedValue]
  | cons hd tl ih =>
    obtain ⟨n,b⟩:=hd
    rw [leftProducts,groupedValue,value_plusTerm,value_product,monoAdd_value,ih,groupedValue]
    ring

theorem groupedProduct_value {K : Type*} [Field K] (u r s h : K) (w : Int)
    (a b : Grouped PM) :
    groupedValue u (W2Check.parMon r s h) (groupedProduct w a b) =
      (w:K)*groupedValue u (W2Check.parMon r s h) a*groupedValue u (W2Check.parMon r s h) b := by
  induction a with
  | nil => simp [groupedProduct,groupedValue]
  | cons hd tl ih =>
    obtain ⟨m,p⟩:=hd
    rw [groupedProduct,grouped_append,leftProducts_value,ih,groupedValue]
    ring

def pEntries (b i : Nat) : Indices := (W2Check.modelP[9*b+i]?.getD [])
def qEntries (b i : Nat) : Indices := (W2Check.modelQ[13*b+i]?.getD [])

def inputGroups : List W2Check.Pair → Grouped PM
  | [] => []
  | e::tl =>
    groupedProduct (W2Check.termWeight e) (liftCoords (pEntries e.1.1 e.1.2))
        (liftCoords (qEntries e.2.1 e.2.2)) ++ inputGroups tl

theorem inputGroups_value {K : Type*} [Field K] [CharZero K] (u r s h : K)
    (hp : ∀ b i, ∀ t∈pEntries b i, validCoord t.2)
    (hq : ∀ b i, ∀ t∈qEntries b i, validCoord t.2) (xs : List W2Check.Pair) :
    groupedValue u (W2Check.parMon r s h) (inputGroups xs) = (scaleD:K)^2 *
      (xs.map (W2BranchRows.val (W2Check.candP u r s h) (W2Check.candQ u r s h))).sum := by
  induction xs with
  | nil => simp [inputGroups,groupedValue]
  | cons e tl ih =>
    rw [inputGroups,grouped_append,groupedProduct_value,model_lift _ _ _ _ _ (hp _ _),
      model_lift _ _ _ _ _ (hq _ _),ih]
    simp only [List.map_cons,List.sum_cons,W2BranchRows.val,W2Check.candP,W2Check.candQ,
      pEntries,qEntries]
    push_cast [W2Check.termWeight]
    ring

theorem row_groups {K : Type*} [Field K] [CharZero K] (u r s h : K)
    (hp : ∀ b i, ∀ t∈pEntries b i, validCoord t.2)
    (hq : ∀ b i, ∀ t∈qEntries b i, validCoord t.2) (k m : Nat) :
    groupedValue u (W2Check.parMon r s h) (inputGroups (W2Check.grid k m)) =
      (scaleD:K)^2 * W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) k m := by
  rw [inputGroups_value u r s h hp hq,W2BranchRows.row_eq_sparse,W2BranchRows.terms_eq_quick,
    ←W2Check.grid_eq_quick]
  congr 1
  exact (List.sum_toFinset _ (List.nodup_dedup _)).symm

end W2Projection
