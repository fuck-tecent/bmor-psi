import Conjectures.PlanarJacobian.WindowBranch2Certificate.InputBridge

namespace W2Projection

def negGroups {A : Type*} : Grouped A → Grouped A
  | [] => []
  | (m,p)::tl => (m,plusTerm (-1) p)::negGroups tl

theorem negGroups_value {K M : Type*} [CommRing K] (u : K) (v : M → K) (a : Grouped M) :
    groupedValue u v (negGroups a)= -groupedValue u v a := by
  induction a with
  | nil => simp [negGroups,groupedValue]
  | cons hd tl ih =>
    obtain ⟨m,p⟩:=hd
    rw [negGroups,groupedValue,value_plusTerm,ih,groupedValue]
    push_cast
    ring

theorem zCoeff_absent (j : Nat) (ls : ZP) (h : ∀ t∈ls, t.1≠j) : zCoeff j ls=0 := by
  induction ls with
  | nil => rfl
  | cons t tl ih =>
    obtain ⟨e,c⟩:=t
    simp [zCoeff,h (e,c) (List.mem_cons_self ..),ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem mod_move7 (r : Nat) (l : ZP) (t : Nat × Int) (ht : t∈move7 r l) :
    Nat.mod t.1 7=Nat.mod r 7 := by
  induction l with
  | nil => simp [move7] at ht
  | cons hd tl ih =>
    obtain ⟨k,c⟩:=hd
    rw [move7,List.mem_cons] at ht
    rcases ht with rfl|h
    · exact Nat.mul_add_mod_self_left 7 k r
    · exact ih h

theorem projectTab_off (e j : Nat) (h : Nat.mod e 7≠Nat.mod j 7) : projectTab e j=0 := by
  apply zCoeff_absent
  intro t ht eq
  have z:=mod_move7 (Nat.mod e 7) (rem5 (e/7)) t ht
  rw [eq] at z
  exact h (z.trans (Nat.mod_mod e 7)).symm

theorem projection_off (r j : Nat) (l : ZP) (h : ∀ t∈l, Nat.mod t.1 7 = r)
    (other : r ≠ Nat.mod j 7) : projection projectTab j l=0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨e,c⟩:=hd
    have ne : Nat.mod e 7 ≠ Nat.mod j 7 := by rw [h (e,c) (List.mem_cons_self ..)]; exact other
    rw [projection,projectTab_off e j ne,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    simp

theorem bucket_cert {K : Type*} [Field K] [CharZero K] (u : K)
    (hG : polynomialG (u^7)=0) (r : Nat) (l : ZP)
    (shape : ∀ t∈l, t.1<69 ∧ Nat.mod t.1 7 = r)
    (checks : ∀ j : Fin 5, projection projectTab (7*j.val+r) l=0) :
    value u l=0 := by
  apply projection_zero u scaleB (by norm_num [scaleB]) projectTab 35 l
  · exact fun t ht => projectTab_ok u hG t.1 (shape t ht).1
  · intro j hj
    by_cases eq:r=Nat.mod j 7
    · have hd : j/7<5 := by omega
      have coef := checks ⟨j/7,hd⟩
      have id : 7*(j/7)+r=j := by rw [eq]; exact Nat.div_add_mod j 7
      simpa only [id] using coef
    · exact projection_off r j l (fun t ht => (shape t ht).2) eq

def discrepancy (k m : Nat) (expected : Grouped PM) :=
  inputGroups (W2Check.grid k m) ++ negGroups expected

theorem from_buckets {K : Type*} [Field K] [CharZero K] (u r s h : K)
    (hp : ∀ b i, ∀ t∈pEntries b i, validCoord t.2)
    (hq : ∀ b i, ∀ t∈qEntries b i, validCoord t.2) (k m : Nat) (expected : Grouped PM)
    (mset : Finset PM) (covers : ∀ a∈discrepancy k m expected, a.1∈mset)
    (hz : ∀ t ∈ mset, value u (bucket t (discrepancy k m expected))=0) :
    (scaleD:K)^2 * W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) k m =
      groupedValue u (W2Check.parMon r s h) expected := by
  have hh := all_buckets_zero u (W2Check.parMon r s h) mset (discrepancy k m expected) covers hz
  rw [discrepancy,grouped_append,negGroups_value,row_groups u r s h hp hq] at hh
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh)

end W2Projection
