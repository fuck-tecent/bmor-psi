import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.OddBip
import Conjectures.Erdos.P556.OddEarlyLarge
import Conjectures.Erdos.P556.OddElevenOre
import Conjectures.Erdos.P556.OddFiveLong
import Conjectures.Erdos.P556.OddPaths
import Conjectures.Erdos.P556.OddSmallJoin
import Conjectures.Erdos.P556.OddTeenGrowth
import Conjectures.Erdos.P556.OddTenBound
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineLayerTables
section
namespace Erdos556.Nine.Gap

open Levels

def base (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,80,84,90,97,104,111,118,125,132,139,146,153,160,169] : List Nat)[n]?.getD 0

def five (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,81,90,95,100,106,113,122,128,134,142,150,159,166,174] : List Nat)[n]?.getD 0

def seven (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,69,74,79,84,90,95,103,109,116,122,129,136,143,152,159,167,175] : List Nat)[n]?.getD 0

def rows (n : Nat) : Bool :=
  if n < 9 then true else
    check five 5 (n-5) (five n-7) && check seven 7 (n-7) (seven n-15)

def denseTest (p : Nat → Nat) (ℓ b n : Nat) : Bool :=
  let m := n-ℓ
  allTo (fun u => decide (u < 4) || decide (ℓ = 7 ∧ m = 8 ∧ u = 8) ||
    decide (b+m+p u+4*(m-u) ≤ p n)) m

def baseTest (n : Nat) : Bool :=
  if n < 9 then decide (pairs n ≤ base n) else
    decide (base (n-1)+4 ≤ base n ∧ min (n*n/4) (4*n) ≤ base n) &&
    allTo (fun i => decide (i < 2) || decide (base i + base (n+1-i) ≤ base n)) (n-1) &&
    allTo (fun i => decide (i < 11) ||
      decide (i+2 + 3*(n-i) + base (n-i) ≤ base n)) n

def bridgeTest (n : Nat) : Bool :=
  decide (base n ≤ five n ∧ five n ≤ seven n) &&
    if n < 9 then true else
      decide (five (n-1)+4 ≤ five n ∧ seven (n-1)+4 ≤ seven n ∧
        7 ≤ five n ∧ 15 ≤ seven n) &&
      denseTest five 5 10 n && denseTest seven 7 23 n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem baseTable : allTo baseTest 33 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bridgeTable : allTo bridgeTest 33 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows0 : allTo rows 0 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows1 : allTo rows 1 = true := by
  rw [allTo, rows0, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows2 : allTo rows 2 = true := by
  rw [allTo, rows1, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows3 : allTo rows 3 = true := by
  rw [allTo, rows2, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows4 : allTo rows 4 = true := by
  rw [allTo, rows3, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows5 : allTo rows 5 = true := by
  rw [allTo, rows4, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows6 : allTo rows 6 = true := by
  rw [allTo, rows5, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows7 : allTo rows 7 = true := by
  rw [allTo, rows6, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows8 : allTo rows 8 = true := by
  rw [allTo, rows7, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows9 : allTo rows 9 = true := by
  rw [allTo, rows8, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows10 : allTo rows 10 = true := by
  rw [allTo, rows9, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows11 : allTo rows 11 = true := by
  rw [allTo, rows10, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows12 : allTo rows 12 = true := by
  rw [allTo, rows11, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows13 : allTo rows 13 = true := by
  rw [allTo, rows12, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows14 : allTo rows 14 = true := by
  rw [allTo, rows13, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows15 : allTo rows 15 = true := by
  rw [allTo, rows14, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows16 : allTo rows 16 = true := by
  rw [allTo, rows15, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows17 : allTo rows 17 = true := by
  rw [allTo, rows16, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows18 : allTo rows 18 = true := by
  rw [allTo, rows17, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows19 : allTo rows 19 = true := by
  rw [allTo, rows18, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows20 : allTo rows 20 = true := by
  rw [allTo, rows19, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows21 : allTo rows 21 = true := by
  rw [allTo, rows20, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows22 : allTo rows 22 = true := by
  rw [allTo, rows21, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows23 : allTo rows 23 = true := by
  rw [allTo, rows22, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows24 : allTo rows 24 = true := by
  rw [allTo, rows23, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows25 : allTo rows 25 = true := by
  rw [allTo, rows24, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows26 : allTo rows 26 = true := by
  rw [allTo, rows25, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows27 : allTo rows 27 = true := by
  rw [allTo, rows26, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows28 : allTo rows 28 = true := by
  rw [allTo, rows27, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows29 : allTo rows 29 = true := by
  rw [allTo, rows28, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows30 : allTo rows 30 = true := by
  rw [allTo, rows29, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows31 : allTo rows 31 = true := by
  rw [allTo, rows30, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows32 : allTo rows 32 = true := by
  rw [allTo, rows31, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows33 : allTo rows 33 = true := by
  rw [allTo, rows32, Bool.and_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem thin (m : Nat) (low : 9 ≤ m) (high : m ≤ 33) :
    (∀ H L E A, Layers five H L 5 (m-5) E A → E+A ≤ five m-7) ∧
    (∀ H L E A, Layers seven H L 7 (m-7) E A → E+A ≤ seven m-15) := by
  have row := extract rows33 high
  rw [rows,if_neg (by omega),Bool.and_eq_true] at row
  exact ⟨fun _ _ _ _ s => checkSound row.1 (Or.inl rfl) s,
    fun _ _ _ _ s => checkSound row.2 (Or.inr rfl) s⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem top : seven 33 = 175 := by decide +kernel

end Erdos556.Nine.Gap
end

-- NineCatalogue
section
namespace Erdos556.Nine.Gap

open Finset Six Levels

namespace Chords

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ℓ : Nat} [NeZero ℓ] {f : Fin ℓ → V}

abbrev Arc (ℓ : Nat) := Fin ℓ × Fin ℓ
abbrev Path (ℓ : Nat) := Nat × List (Fin ℓ)

structure Book (ℓ : Nat) where
  chords : List (Arc ℓ)
  short : Fin ℓ → List (Path ℓ)
  long : Fin ℓ → List (Path ℓ)

def cycleArcs (ℓ : Nat) : List (Arc ℓ) :=
  (List.finRange ℓ).map fun i => (i,next i)

def arcs (b : Book ℓ) : List (Arc ℓ) :=
  let E := cycleArcs ℓ ++ b.chords
  E ++ E.map Prod.swap

def covers (b : Book ℓ) : Bool :=
  decide (arcs b).Nodup && (List.finRange ℓ).all fun i =>
    (List.finRange ℓ).all fun j => i == j || (arcs b).contains (i,j)

def available (b : Book ℓ) (m : Nat) (i j : Fin ℓ) : Bool :=
  next i == j || next j == i ||
    (List.finRange b.chords.length).any fun k =>
      m.testBit k.val && (b.chords.get k == (i,j) || b.chords.get k == (j,i))

def valid (b : Book ℓ) (r : Nat) (j : Fin ℓ) (p : Path ℓ) : Bool :=
  p.2.length == r && p.2.head? == some 0 && p.2.getLast? == some j &&
    decide p.2.Nodup && decide (p.2.IsChain (fun x y => available b p.1 x y = true))

def genuine (b : Book ℓ) : Bool :=
  (List.finRange ℓ).all fun j =>
    (b.short j).all (valid b (ℓ-1) j) && (b.long j).all (valid b ℓ j)

def hit (r : List (Path ℓ)) (m : Nat) : Bool :=
  r.any fun a => (a.1 &&& m) == a.1

def rate (ℓ e : Nat) : Nat :=
  if ℓ = 5 then if 9 ≤ e then 1 else 2 else if 17 ≤ e then 2 else 3

def row (b : Book ℓ) (m e : Nat) : Bool :=
  (List.finRange ℓ).all (fun j => j.val == 0 || hit (b.short j) m) &&
  decide (((List.finRange ℓ).filter (fun j => !(hit (b.long j) m))).length ≤ rate ℓ e)

def search (b : Book ℓ) : Nat → Nat → Nat → Bool
  | 0, m, e => decide (e < (if ℓ = 5 then 8 else 16)) || row b m e
  | n+1, m, e => decide (e+n+1 < (if ℓ = 5 then 8 else 16)) ||
    (search b n (Nat.bit true m) (e+1) && search b n (Nat.bit false m) e)

def checked (b : Book ℓ) : Bool :=
  covers b && genuine b && search b b.chords.length 0 ℓ

def code : List Bool → Nat
  | [] => 0
  | b::r => Nat.bit b (code r)

def count : List Bool → Nat
  | [] => 0
  | b::r => count r + (if b then 1 else 0)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem decode {r : List Bool} (i : Fin r.length) :
    (code r).testBit i.val = r.get i := by
  induction r with
  | nil => exact Fin.elim0 i
  | cons b r ih =>
    obtain ⟨_|j,h⟩ := i
    · exact Nat.testBit_bit_zero _ _
    · rw [code,Nat.testBit_bit_succ]
      exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

omit [NeZero ℓ] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sound {b : Book ℓ} {s : List Bool} {r : List Bool}
    (ok : search b s.length (code r) (ℓ+count r) = true)
    (dense : (if ℓ = 5 then 8 else 16) ≤ ℓ+count (s++r)) :
    row b (code (s++r)) (ℓ+count (s++r)) = true := by
  induction s using List.reverseRecOn generalizing r with
  | nil =>
    simp only [List.nil_append] at dense ⊢
    simpa [search,not_lt.mpr dense] using ok
  | append_singleton s x ih =>
    have le (v w : List Bool) : count (v++w) ≤ count w + v.length := by
      induction v with
      | nil => simp
      | cons b v iv =>
        simp only [List.cons_append,List.length_cons,count]
        split <;> omega
    have bd := le (s++[x]) r
    simp only [List.length_append,List.length_singleton] at bd ok
    have n : ¬ ℓ + count r + s.length + 1 < (if ℓ = 5 then 8 else 16) := by omega
    rw [search,decide_eq_false n,Bool.false_or,Bool.and_eq_true] at ok
    rw [List.append_assoc,List.singleton_append] at dense ⊢
    apply ih _ dense
    cases x
    · simpa [code,count] using ok.2
    · simpa [code,count,Nat.add_assoc] using ok.1

def selected (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (e : Arc ℓ) :=
  decide (G.Adj (f e.1) (f e.2))

def bits (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (b : Book ℓ) :=
  b.chords.map (selected G f)

omit [DecidableEq V] [NeZero ℓ] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bitSum (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V)
    (a : List (Arc ℓ)) :
    (a.map (fun e => if G.Adj (f e.1) (f e.2) then 1 else 0)).sum =
    count (a.map (selected G f)) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.map_cons,List.sum_cons,ih,count,selected,decide_eq_true_eq]
    exact Nat.add_comm _ _

omit [NeZero ℓ] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edgeCount {b : Book ℓ} (ok : covers b = true)
    (fi : Function.Injective f) (image : univ.image f = C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    edges G C = ℓ+count (bits G f b) := by
  let val := fun e : Arc ℓ => if G.Adj (f e.1) (f e.2) then 1 else 0
  obtain ⟨nd,cover⟩ := Bool.and_eq_true _ _ |>.mp ok
  have ant : (univ : Finset (Fin ℓ)) ×ˢ (univ : Finset (Fin ℓ)) = (univ : Finset (Arc ℓ)) := by ext;simp
  have e : 2*edges G C = ∑ a : Arc ℓ, val a := by
    rw [←hand,←image,sum_image fi.injOn,←ant,sum_product]
    apply sum_congr rfl
    intro x _
    unfold d N
    rw [card_filter,sum_image fi.injOn]
  have cov : (∑ a : Arc ℓ, val a) = ((arcs b).map val).sum := by
    rw [←List.sum_toFinset _ (of_decide_eq_true nd)]
    symm
    apply sum_subset (subset_univ _)
    rintro ⟨i,j⟩ _ no
    have r := List.all_eq_true.mp (List.all_eq_true.mp cover i (List.mem_finRange _))
      j (List.mem_finRange _)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at r
    rcases r with rfl|m
    · simp
    · exact False.elim (no (List.mem_toFinset.mpr m))
  have sym : val ∘ Prod.swap = val := by
    funext x
    simp [val,SimpleGraph.adj_comm]
  have ring : ((cycleArcs ℓ).map val).sum = ℓ := by
    simp [cycleArcs,List.map_map,Function.comp_def,val,fe]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [e,cov]
  simp only [arcs,List.map_append,List.sum_append,List.map_map,sym,ring]
  unfold bits
  rw [←bitSum]
  change ℓ + ((b.chords).map val).sum + (ℓ + ((b.chords).map val).sum) = _
  exact (two_mul _).symm

omit [DecidableEq V] [NeZero ℓ] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem usable {b : Book ℓ} {m : Nat} (fe : ∀ i, G.Adj (f i) (f (next i)))
    (sub : m &&& code (bits G f b) = m) (i j : Fin ℓ) (ok : available b m i j) :
    G.Adj (f i) (f j) := by
  simp only [available,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    Bool.and_eq_true] at ok
  rcases ok with (h|h)|⟨k,_,bit,e⟩
  · rw [←h];exact fe i
  · rw [←h];exact (fe j).symm
  have v := congrArg (fun t : Nat => t.testBit k.val) sub
  simp only [Nat.testBit_and,bit,Bool.true_and] at v
  have w := decode (r:=bits G f b) ⟨k.val,by simp [bits]⟩
  simp only [bits,List.get_eq_getElem,List.getElem_map,selected] at w
  have edge : G.Adj (f (b.chords.get k).1) (f (b.chords.get k).2) := of_decide_eq_true
    (w.symm.trans v)
  rcases e with e|e
  · rw [e] at edge;exact edge
  · rw [e] at edge;exact edge.symm

structure Labeled (G : SimpleGraph V) (C : Finset V) (f : Fin ℓ → V) : Prop where
  inj : Function.Injective f
  image : univ.image f = C
  edge : ∀ i, G.Adj (f i) (f (next i))

omit [DecidableRel G.Adj] [NeZero ℓ] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Labeled.mem (s : Labeled G C f) (i : Fin ℓ) : f i ∈ C := by
  rw [←s.image]
  exact mem_image_of_mem _ (mem_univ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Labeled.path (s : Labeled G C f) {b : Book ℓ} {r : List (Path ℓ)}
    {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) (use : hit r (code (bits G f b))) :
    ∃ L : List V, L.Nodup ∧ L.length = n ∧ L.head? = some (f 0) ∧
      L.getLast? = some (f j) ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ C := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp use
  have v := List.all_eq_true.mp good _ hp
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨len,first⟩,last⟩,nd⟩,ch⟩ := v
  refine ⟨p.2.map f,nd.map s.inj,by simpa using len,by simp [first],by simp [last],
    List.isChain_map _ |>.mpr (ch.imp (usable s.edge (eq_of_beq e))),?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact s.mem _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Labeled.row (s : Labeled G C f) {b : Book ℓ} (ok : checked b)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    row b (code (bits G f b)) (edges G C) := by
  obtain ⟨⟨v,_⟩,e⟩ := (show (covers b = true ∧ genuine b = true) ∧
    search b b.chords.length 0 ℓ = true from by simpa only [checked,Bool.and_eq_true] using ok)
  rw [edgeCount v s.inj s.image s.edge] at dense ⊢
  have h := sound (s:=bits G f b) (r:=[]) (b:=b)
    (by simpa [bits,code,count] using e) (by simpa using dense)
  simpa using h

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem label (s : Rim G S C ℓ) {v : V} (vc : v ∈ C) :
    ∃ f : Fin ℓ → V, Labeled G C f ∧ f 0 = v := by
  obtain ⟨g,gi,gm,ge⟩ := s.cycle
  have onto : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ gi]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ vc : v ∈ univ.image g)
  let f := fun j => g (i+j)
  have fi : Function.Injective f := fun _ _ e => add_left_cancel (gi e)
  refine ⟨f,⟨fi,?_,?_⟩,by simp [f]⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ fi]
  · intro j
    have e := ge (i+j)
    rw [next_eq_add_one s.size,add_assoc] at e
    rw [next_eq_add_one s.size]
    exact e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Labeled.reject (s : Rim G S C ℓ) (lab : Labeled G C f)
    {b : Book ℓ} {r : List (Path ℓ)} {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) {x y : V} {P : List V}
    (len : P.length+n = ℓ+2) (nd : P.Nodup)
    (ch : P.IsChain G.Adj) (sub : ∀ z ∈ P, z ∈ S \ C)
    (first : P.head? = some x) (last : P.getLast? = some y)
    (xi : G.Adj x (f j)) (y0 : G.Adj y (f 0)) :
    ¬hit r (code (bits G f b)) := by
  intro use
  obtain ⟨L,dl,ll,hl,tl,cl,ml⟩ := lab.path good use
  have p : P ≠ [] := by intro e;simp [e] at first
  have l : L ≠ [] := by intro e;simp [e] at hl
  have nd' : (P++L).Nodup := List.nodup_append.mpr ⟨nd,dl,by
    intro z hz w hw e
    subst w
    exact (mem_sdiff.mp (sub _ hz)).2 (ml _ hw)⟩
  have ch' : (P++L).IsChain G.Adj := List.isChain_append.mpr
    ⟨ch,cl,by simp [last,hl,y0]⟩
  apply s.no
  rw [←len,←ll,←List.length_append]
  refine OddBip.close G nd' ch' ?_ (by rwa [List.head?_append_of_ne_nil _ p])
    (by rwa [List.getLast?_append_of_ne_nil _ l]) xi
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact (mem_sdiff.mp (sub _ h)).1
  · exact s.sub (ml _ h)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem unique {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (hx : x ∈ level (S \ C) (d G C) 1)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (z : V) (hz : z ∈ S \ C) (zx : G.Adj z x) (zy : G.Adj z y) : x = y := by
  by_contra ne
  obtain ⟨xu,xm⟩ := mem_filter.mp hx
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  obtain ⟨v,hv,vn⟩ := exists_mem_ne xm u
  obtain ⟨vc,xv⟩ := mem_filter.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
  have nj : ¬j.val = 0 := fun t => vn ((congrArg f (Fin.ext t)).trans e)
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have sh := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp valid j (List.mem_finRange _))).1
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).1
  have act := List.all_eq_true.mp r j (List.mem_finRange _)
  simp only [Bool.or_eq_true,beq_iff_eq,nj,false_or] at act
  refine lab.reject s (j:=j) sh (P:=[x,z,y]) (by have := s.size;simp;omega)
    (by simp [zx.ne.symm,ne,zy.ne]) (by simp [zx.symm,zy]) ?_ rfl rfl xv
    (by rwa [e]) act
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem close {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (xu : x ∈ S \ C)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (xy : G.Adj x y) : d G C x ≤ rate ℓ (edges G C) := by
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).2
  let L := (List.finRange ℓ).filter (fun j => !(hit (b.long j) (code (bits G f b))))
  have cap : L.length ≤ rate ℓ (edges G C) := of_decide_eq_true r
  have sub : N G C x ⊆ L.toFinset.image f := by
    intro v hv
    obtain ⟨vc,xv⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
    refine mem_image.mpr ⟨j,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩),rfl⟩
    have lg := (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp valid j (List.mem_finRange _))).2
    have no := lab.reject s (j:=j) lg (P:=[x,y]) (by simp;omega)
      (by simp [xy.ne]) (by simp [xy]) (by
        intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> assumption) rfl rfl xv (by rwa [e])
    simpa using no
  exact (card_le_card sub).trans (card_image_le.trans (L.toFinset_card_le.trans cap))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem build {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  have max := bound_edges G C
  rw [s.card] at max
  refine ⟨rate ℓ (edges G C),?_,?_,?_,unique ok s dense,close ok s dense⟩
  · unfold rate
    split <;> split <;> omega
  · intro eq
    rw [rate,if_pos eq]
    split <;> omega
  · rcases ord with rfl|rfl
    · change edges G C ≤ 10 at max
      simp only [rate,Ordinary.allowance,if_true]
      split <;> split <;> omega
    · change edges G C ≤ 21 at max
      simp only [rate,Ordinary.allowance,if_neg (by decide : ¬ (7:Nat)=5)]
      split <;> split <;> omega

end Chords
end Erdos556.Nine.Gap
end

-- OddFivePrice
section
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock

variable {c : Coloring 41} {g : Color} {B U K : Finset (Vertex 41)} {s : Vertex 41 → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cliquePath (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b)
    {a b : Vertex 41} (ma : a ∈ K) (mb : b ∈ K) (ne : a ≠ b) :
    route c g K a b 10 := by
  let C := (K.erase a).erase b
  let P := (a :: C.toList) ++ [b]
  have na : a ∉ C := by simp [C]
  have nb : b ∉ C := by simp [C]
  have sub : C ⊆ K := (erase_subset ..).trans (erase_subset ..)
  have inside : ∀ z ∈ P, z ∈ K := by
    intro z h
    simp only [P,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,mem_toList] at h
    rcases h with (rfl|m)|rfl
    · exact ma
    · exact sub m
    exact mb
  have nd : P.Nodup := by
    simp [P,List.nodup_append,na,nb,ne,C.nodup_toList]
  have ch : P.IsChain (c.colourGraph g).Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact full _ (inside _ (List.getElem_mem _)) _ (inside _ (List.getElem_mem _))
      (fun e => by have := nd.getElem_inj_iff.mp e;omega)
  have len : #C=8 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mb⟩),card_erase_of_mem ma,card]
  exact ⟨P,⟨nd,inside,ch,rfl,by rw [show P = (a :: C.toList) ++ [b] by rfl,List.getLast?_append];rfl⟩,by simp [P,len]⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem omitContact (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (sub : K ⊆ univ \ B) (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b) :
    ∃ z ∈ K, d (c.colourGraph g) B z = 0 := by
  by_contra! all
  have has (z) (hz : z ∈ K) : ∃ x ∈ B, (c.colourGraph g).Adj z x := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (all z hz))
    exact ⟨x,mem_filter.mp hx⟩
  choose! f hf h using has
  have inj : Set.InjOn (fun z => s (f z)) (K : Set (Vertex 41)) := by
    intro x hx y hy e
    by_contra ne
    by_cases eq : f x = f y
    · have r : route c g K x y (2*5) := cliquePath card full hx hy ne
      have out : f x ∉ K := fun m => (mem_sdiff.mp (sub m)).2 (hf x hx)
      have adj : (c.colourGraph g).Adj y (f x) := eq.symm ▸ h y hy
      exact avoid (r.one out (h x hx).symm.2 adj.symm.2)
    have r := p.paths _ (hf x hx) _ (hf y hy) eq (2*5-1) (by decide) (by decide)
      (iff_of_true e (by decide))
    exact avoid (r.two (by decide) (mem_sdiff.mp (sub hx)).2 (mem_sdiff.mp (sub hy)).2
      ne (h x hx).2 (h y hy).2 (full _ hx _ hy ne).2)
  have cap : #K ≤ 2 := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem saturated (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (size : #B=30)
    (out : ∀ z ∈ univ \ B, d (c.colourGraph g) B z ≤ 1) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B + 56 := by
  let G := c.colourGraph g
  let U := univ \ B
  have n : #U=11 := by simp [U,card_sdiff_of_subset (subset_univ B),size]
  have no : ¬Occurs G U 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have eq : univ \ U = B := by simp [U]
  have count : edges G univ = edges G B + edges G U + ∑ z ∈ U, d G B z := by
    have a := split_edges G (subset_univ U)
    rwa [eq] at a
  have cap (T : Finset (Vertex 41)) (h : T ⊆ U) :
      (∑ z ∈ T, d G B z) ≤ #T := by
    simpa using sum_le_sum (s:=T) (fun z hz => out z (h hz))
  obtain ⟨bound,hard⟩ := ex11 G n no
  change edges G U ≤ _ at bound
  change edges G univ ≤ edges G B + 56
  by_cases e : edges G U = 46
  · obtain ⟨x,mx,_,full⟩ := hard e
    obtain ⟨z,mz,dz⟩ := omitContact avoid p (show U.erase x ⊆ U from erase_subset ..)
      (by rw [card_erase_of_mem mx,n]) full
    have h : z ∈ U := (mem_erase.mp mz).2
    have a := cap (U.erase z) (erase_subset ..)
    rw [card_erase_of_mem h] at a
    have b := add_sum_erase U (d G B) h
    change d G B z = 0 at dz
    omega
  have := cap U Subset.rfl
  omega

def budget (n : ℕ) : ℕ :=
  if n=0 then 64 else ([1,4,7,10,14,18,23,29,35,42] : List ℕ)[30-n]?.getD 0

private def bill (t a : ℕ) : Bool :=
  decide (46 + peelCost (11+t-a) + a*(t-a) ≤
    peelCost 11 + 4*(11+t-a) + budget (30-t))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem test : allTo (fun t => if t=0 then true else allTo (bill t) t) 9 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem growth (avoid : ¬HasMonoCycle c 11)
    (lo : 21 ≤ #B) (p : Supply c g B s 5 5)
    (best : ∀ T : Finset (Vertex 41), #T ≤ 33 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + 5 * #B ≤ edges (c.colourGraph g) B + 5 * #T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      5 * #(univ \ B) + budget #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by decide) avoid
  obtain ⟨_,v⟩ := r.grow (by decide) avoid
  have bound : #C ≤ 30 := v.cap (by decide) (by decide) rfl avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u : #(univ \ A)+#A=41 := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have w : #(univ \ B)+#B=41 := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
  by_cases sat : #B = 30
  · have e : B=A := eq_of_subset_of_card_le ba (by omega)
    rw [←e] at first
    have h := saturated avoid p sat first
    rw [sat,show #(univ \ B)=11 by omega,show budget 30=1 by decide]
    omega
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + 5*#B ≤ edges G B + 5*#A := best A (by omega) r.bip.noOdd
  let U := univ \ A
  let a := #(A \ B)
  let t := 30-#B
  have exactU : #U = 11+t-a := by unfold U t a;omega
  have pay : edges G U + peelCost 11 ≤ 46 + peelCost #U := adaptive11 avoid g U (by unfold U;omega)
  have hi : a ≤ t := by unfold a t;omega
  have row := extract (i:=t) test (by unfold t;omega)
  rw [if_neg (show t≠0 by unfold t;omega)] at row
  have loss := extract row hi
  rw [bill,decide_eq_true_eq,←exactU,show 30-t=#B by unfold t;omega] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  unfold U t a G at *
  omega

end Erdos556.OddEarly.Five
end

-- OddMidTruncate
section
namespace Erdos556.OddMidTruncate
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddBlock OddEarly

variable {m k : ℕ} {c : Coloring m} {g : Color}
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, #T ≤ 8*k-7 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + OddMidLowRound.budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have smallA : #A ≤ 8*k-7 := (card_le_card ac).trans (by omega)
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A smallA r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    OddEarlyRound.adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := Erdos556.OddEarlyRound.peak_le (Erdos556.OddEarlyRound.price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ Erdos556.OddEarlyRound.peak (Erdos556.OddEarlyRound.price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [OddMidLowRound.budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofEmpty (hk : 6 ≤ k) (up : k ≤ 7) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), #B ≤ 8*k-7 → ¬OddIn (c.colourGraph g) B →
        edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=6 then 88 else 121)) : False := by
  apply Erdos556.OddMidLowRound.finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,short,best⟩ := bestShort G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  have r := supply67 hk up eq avoid st col short
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,s,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    · split
      · rename_i e;exact iff_of_true e (by omega)
      · rename_i e;exact iff_of_false e (by omega)
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T small h
      have p := best T small h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,OddMidLowRound.budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best

end Erdos556.OddMidTruncate
end

-- OddEarlyShort
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour

open Lift

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S A B X Y Z : Finset V} {x y : V} {s : V → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rowLoss (xb : X ⊆ B) (yb : Y ⊆ B) (zb : Z ⊆ B)
    (dx : 6 ≤ #X) (dy : 6 ≤ #Y)
    (miss : ∀ u ∈ X ∩ Z, ∀ v ∈ Y ∩ Z, u = v) :
    Finset.card Z + 5 ≤ #B ∧ (7 ≤ #X ∨ 7 ≤ #Y → #Z + 6 ≤ #B) ∧
      (8 ≤ #X → 8 ≤ #Y → #Z + 7 ≤ #B) := by
  have h : #(X ∪ Z) ≤ #B := card_le_card (union_subset xb zb)
  have k : #(Y ∪ Z) ≤ #B := card_le_card (union_subset yb zb)
  have e := card_union_add_card_inter X Z
  have f := card_union_add_card_inter Y Z
  by_cases hx : (X ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty] at e
    omega
  by_cases hy : (Y ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hy,card_empty] at f
    omega
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have cx : #(X ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ a _ hv).trans (miss _ b _ hv).symm
  have cy : #(Y ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ hu _ a).symm.trans (miss _ hu _ b)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rowPrice : ∀ a b : Fin 17, a.val+b.val ≤ 28 → 6 ≤ b.val →
    12 + a.val*(b.val-5) ≤ 5*(a.val+b.val+2) ∧
    b.val+7 + a.val*(b.val-6) ≤ 5*(a.val+b.val+2) ∧
    2*b.val + a.val*(b.val-7) ≤ 5*(a.val+b.val+2) := by decide +kernel

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem totalLoss (aa : #A ≤ 16) (bb : #B ≤ 16) (ab : #A+#B ≤ 28)
    (dx : 6 ≤ d G B x) (dy : 6 ≤ d G B y)
    (loss : ∀ z ∈ A, d G B z + 5 ≤ #B ∧
      (7 ≤ d G B x ∨ 7 ≤ d G B y → d G B z + 6 ≤ #B) ∧
      (8 ≤ d G B x → 8 ≤ d G B y → d G B z + 7 ≤ #B)) :
    d G B x + d G B y + (∑ z ∈ A, d G B z) ≤ 5*(#A+#B+2) := by
  have ex : d G B x ≤ #B := card_filter_le ..
  have ey : d G B y ≤ #B := card_filter_le ..
  obtain ⟨p,q,r⟩ := rowPrice ⟨#A,by omega⟩ ⟨#B,by omega⟩ ab (dx.trans ex)
  dsimp only at p q r
  by_cases both : 8 ≤ d G B x ∧ 8 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-7) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.2 both.1 both.2)
    omega
  by_cases one : 7 ≤ d G B x ∨ 7 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-6) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.1 one)
    omega
  have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-5) fun z hz =>
    Nat.le_sub_of_add_le ((loss z hz).1)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem samePath (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (same : s x = s y) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  let L := side s S (s x)
  let B := side s S (!s x)
  let A := (L.erase x).erase y
  have xl : x ∈ L := mem_filter.mpr ⟨hx,rfl⟩
  have yl : y ∈ L.erase x := mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hy,same.symm⟩⟩
  have card : #A + 2 = #L := by
    have a := card_erase_add_one yl
    have c := card_erase_add_one xl
    unfold A;omega
  have eq : #L + #B = #S := Lift.two S s (s x)
  have aa : #L ≤ 16 := lim _
  have bb : #B ≤ 16 := lim _
  have dx : 6 ≤ d G B x := by
    rw [show d G B x = d G S x from (opp b Subset.rfl hx rfl).symm]
    exact strict_degree G st _ hx
  have dy : 6 ≤ d G B y := by
    rw [show d G B y = d G S y from (opp b Subset.rfl hy same.symm).symm]
    exact strict_degree G st _ hy
  by_contra bad
  have miss (z : V) (hz : z ∈ A) (u : V) (hu : u ∈ N G B x ∩ N G B z)
      (v : V) (hv : v ∈ N G B y ∩ N G B z) : u = v := by
    by_contra uv
    obtain ⟨zy,zl⟩ := mem_erase.mp hz
    obtain ⟨zx,zl⟩ := mem_erase.mp zl
    obtain ⟨zs,_⟩ := mem_filter.mp zl
    obtain ⟨ub,xu⟩ := mem_filter.mp (mem_inter.mp hu).1
    obtain ⟨vb,yv⟩ := mem_filter.mp (mem_inter.mp hv).1
    obtain ⟨us,_⟩ := mem_filter.mp ub
    obtain ⟨vs,_⟩ := mem_filter.mp vb
    have zu := (mem_filter.mp (mem_inter.mp hu).2).2
    have zv := (mem_filter.mp (mem_inter.mp hv).2).2
    have xv : x ≠ v := fun e => b _ hy _ vs yv (same.symm.trans (congrArg s e))
    have uy : u ≠ y := fun e => b _ hx _ us xu (same.trans (congrArg s e.symm))
    apply bad
    refine ⟨[x,u,z,v,y],⟨?_,by simp [hx,us,zs,vs,hy],?_,rfl,rfl⟩,by simp,by simp⟩
    · simp [xu.ne,zx.symm,xv,ne,zu.ne.symm,uv,uy,zv.ne,zy,yv.ne.symm]
    simp [xu,zu.symm,zv,yv.symm]
  have total := totalLoss (A:=A) (by omega) bb (by omega) dx dy
    (fun z hz => rowLoss (filter_subset ..) (filter_subset ..) (filter_subset ..)
      dx dy (miss z hz))
  have e : edges G S = ∑ z ∈ L, d G B z := shore b Subset.rfl _
  rw [←add_sum_erase _ _ xl,←add_sum_erase _ _ yl] at e
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  unfold A at total card
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortSeed5 (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  by_cases same : s x = s y
  · exact samePath b st lo size lim hx hy ne same
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  have parity := Erdos556.OddEarly.Seed.even p b same
  by_contra! long
  exact fiveLong p b st size (by omega)

end Erdos556.OddEarly
end

-- NineOddBase
section
namespace Erdos556.Nine.Gap

open Finset SimpleGraph Six Levels OddBlock OddLinkage

namespace Thin
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n : Nat}

structure Ring (G : SimpleGraph V) (S : Finset V) (v : Fin n → V) : Prop where
  large : 11 ≤ n
  odd : n % 2 = 1
  inj : Function.Injective v
  mem : ∀ i, v i ∈ S
  step : ∀ i, G.Adj (v i) (v (next i))
  least : ∀ m : Nat, 5 ≤ m → m % 2=1 → m < n → ¬ Occurs G S m

section Cyclic
variable [NeZero n] {v : Fin n → V} {i j : Fin n} {x : V}

def rot (i : Fin n) (k : Nat) := i + Fin.ofNat n k

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem rot_zero (i : Fin n) : rot i 0=i := by simp [rot]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem rot_period (i : Fin n) : rot i n=i := by
  simp [rot]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rot_sum (i : Fin n) (a b : Nat) : rot (rot i a) b=rot i (a+b) := by
  unfold rot
  rw [add_assoc,EvenCore.ofAdd]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rot_distinct (i : Fin n) {a b : Nat} (ha : a<n) (hb : b<n)
    (eq : rot i a=rot i b) : a=b := by
  have e := congrArg Fin.val (add_left_cancel eq)
  simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem reverse_rot {h : Nat} (le : h≤n) (eq : rot i h=j) : rot j (n-h)=i := by
  rw [←eq,rot_sum,Nat.add_sub_of_le le,rot_period]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem dist (ne : i ≠ j) : ∃ h : Nat, 0<h ∧ h<n ∧ rot i h=j := by
  have e : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne e with lt|lt
  · exact ⟨j.val-i.val,by omega,by omega,OddLong.move (by omega) (Or.inl (by omega))⟩
  exact ⟨j.val+n-i.val,by omega,by omega,OddLong.move (by omega) (Or.inr (by omega))⟩

namespace Ring
variable (r : Ring G S v)
include r

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem stepRot (i : Fin n) (k : Nat) :
    G.Adj (v (rot i k)) (v (rot i (k+1))) := by
  have h := r.large
  have q := r.step (rot i k)
  rw [next_eq_add_one (by omega)] at q
  unfold rot at *
  rwa [add_assoc,←EvenCore.ofSucc (by omega)] at q

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chord {h : Nat} (hi : h<n) (eq : rot i h=j) (edge : G.Adj (v i) (v j)) :
    Occurs G S (h+1) := by
  refine occurs_nat G (w:=fun k => v (rot i k)) (fun _ _ => r.mem _) ?_
    (fun k _ => r.stepRot i k) ?_
  · exact fun a b ha hb e => rot_distinct i (by omega) (by omega) (r.inj e)
  simpa only [Nat.add_sub_cancel,rot_zero,eq] using
    (show G.Adj (v (rot i (h+1-1))) (v (rot i 0)) by
      rw [Nat.add_sub_cancel,eq,rot_zero];exact edge.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem outside {h : Nat} (hi : h<n) (eq : rot i h=j)
    (m : x ∈ S) (away : ∀ i, x ≠ v i) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    Occurs G S (h+2) := by
  let f := fun k => if k=0 then x else v (rot i (k-1))
  refine occurs_nat G (w:=f) ?_ ?_ ?_ ?_
  · intro k _;unfold f;split
    · exact m
    exact r.mem _
  · intro p q hp hq e
    unfold f at e
    split_ifs at e
    · omega
    · exact False.elim (away _ e)
    · exact False.elim (away _ e.symm)
    have := rot_distinct i (a:=p-1) (b:=q-1) (by omega) (by omega) (r.inj e)
    omega
  · intro k _
    by_cases z : k=0
    · subst k;simpa [f] using a
    have t := r.stepRot i (k-1)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at t
    simpa [f,z] using t
  simpa [f,eq] using (show G.Adj (v (rot i h)) x from eq.symm ▸ b.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near (ne : i ≠ j)
    (rel : G.Adj (v i) (v j) ∨
      ∃ x ∈ S, (∀ k, x ≠ v k) ∧ G.Adj x (v i) ∧ G.Adj x (v j)) :
    rot i 1=j ∨ rot i 2=j ∨ rot j 1=i ∨ rot j 2=i := by
  have l := r.large
  have p := r.odd
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  have rev := reverse_rot hi.le eq
  by_cases low : h≤2
  · rcases (show h=1 ∨ h=2 by omega) with e|e <;> rw [e] at eq <;> tauto
  by_cases high : n-h≤2
  · rcases (show n-h=1 ∨ n-h=2 by omega) with e|e <;> rw [e] at rev <;> tauto
  exfalso
  rcases rel with e|⟨x,m,a,e,f⟩
  · by_cases t : h % 2=0
    · exact r.least _ (by omega) (by omega) (by omega) (r.chord hi eq e)
    exact r.least _ (by omega) (by omega) (by omega) (r.chord (by omega) rev e.symm)
  by_cases t : h % 2=1
  · exact r.least _ (by omega) (by omega) (by omega) (r.outside hi eq m a e f)
  exact r.least _ (by omega) (by omega) (by omega) (r.outside (by omega) rev m a f e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem consecutive (ne : i ≠ j)
    (a : G.Adj (v i) (v (rot i 2))) (b : G.Adj (v j) (v (rot j 2))) :
    rot i 1=j ∨ rot j 1=i := by
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  by_cases left : h=1
  · exact Or.inl (left ▸ eq)
  by_cases right : n-h=1
  · exact Or.inr (right ▸ reverse_rot hi.le eq)
  have l := r.large
  have o := r.odd
  let t := fun k : Nat => if k < h-2+1 then k+2 else k+3
  have inb (k) (hk : k<n-2) : t k ≤ n := by unfold t;split <;> omega
  have endp : t (n-2-1)=n := by unfold t;split <;> omega
  have st : t 0=2 := by simp [t]
  have skip := r.stepRot i
  have lifted {p q} (hp : p<n-2) (hq : q<n-2)
      (e : v (rot i (t p))=v (rot i (t q))) : p=q := by
    have k := congrArg Fin.val (add_left_cancel (r.inj e))
    rw [Fin.val_ofNat,Fin.val_ofNat] at k
    have aa := inb p hp
    have bb := inb q hq
    have mod (a) (ha : a≤n) : a % n=if a=n then 0 else a := by
      split
      · subst a;exact Nat.mod_self _
      exact Nat.mod_eq_of_lt (by omega)
    rw [mod _ aa,mod _ bb] at k
    unfold t at k;split_ifs at k <;> omega
  exfalso
  apply r.least (n-2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun k => v (rot i (t k))) (fun _ _ => r.mem _)
    (fun _ _ p q e => lifted p q e) ?_ ?_
  · intro k hk
    by_cases cross : k=h-2
    · rw [show t k=h by unfold t;split <;> omega,
        show t (k+1)=h+2 by unfold t;split <;> omega,←rot_sum,eq]
      exact b
    rw [show t (k+1)=t k+1 by unfold t;split_ifs <;> omega]
    exact skip _
  rw [endp,st,rot_period]
  exact a

omit r in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem thin_pair {A : Finset (Fin n)} {a b : Nat}
    (p : ∀ y ∈ A, rot i a=y ∨ rot y b=i)
    (q : ∀ y ∈ A, ∀ z ∈ A, rot y (b+a) ≠ z) : #A ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  rcases p y hy with e|e <;> rcases p z hz with f|f
  · exact e.symm.trans f
  · exact False.elim (q z hz y hy (by rw [←rot_sum,f,e]))
  · exact False.elim (q y hy z hz (by rw [←rot_sum,e,f]))
  exact add_right_cancel (e.trans f.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem touches [DecidableEq V] [DecidableRel G.Adj] (m : x ∈ S)
    (away : ∀ k, x ≠ v k) : d G (univ.image v) x ≤ 3 := by
  let A := univ.filter fun i => G.Adj x (v i)
  have e : N G (univ.image v) x ⊆ A.image v := by
    intro y my
    obtain ⟨s,p⟩ := mem_filter.mp my
    obtain ⟨i,_,rfl⟩ := mem_image.mp s
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩
  apply ((card_le_card e).trans card_image_le).trans
  have l := r.large
  have no (i) (mi : i ∈ A) (j) (mj : j ∈ A) (f : rot i 3=j) : False :=
    r.least 5 (by decide) (by decide) (by omega) (r.outside (by omega) f m away
      (mem_filter.mp mi).2 (mem_filter.mp mj).2)
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  let B := A.filter fun j => rot i 1=j ∨ rot j 2=i
  let C := A.filter fun j => rot i 2=j ∨ rot j 1=i
  have sb : B ⊆ A := filter_subset ..
  have sc : C ⊆ A := filter_subset ..
  have b : #B ≤ 1 := thin_pair (i:=i) (a:=1) (b:=2) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sb h) _ (sb k))
  have c : #C ≤ 1 := thin_pair (i:=i) (a:=2) (b:=1) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sc h) _ (sc k))
  have sub : A.erase i ⊆ B ∪ C := by
    intro j mj
    obtain ⟨ne,h⟩ := mem_erase.mp mj
    have p := r.near ne.symm (Or.inr ⟨x,m,away,(mem_filter.mp mi).2,(mem_filter.mp h).2⟩)
    simp only [B,C,mem_union,mem_filter]
    change (j ∈ A ∧ _) ∨ (j ∈ A ∧ _)
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_erase_add_one mi
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chords [DecidableRel G.Adj] :
    #(univ.filter fun i => G.Adj (v i) (v (rot i 2))) ≤ 2 := by
  let K := univ.filter fun i => G.Adj (v i) (v (rot i 2))
  change #K ≤ 2
  by_cases empty : K=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  have l := r.large
  have adj (j k) (mj : j ∈ K) (mk : k ∈ K) (ne : j≠k) :=
    r.consecutive ne (mem_filter.mp mj).2 (mem_filter.mp mk).2
  have b : #(K.erase i) ≤ 1 := by
    apply thin_pair (i:=i) (a:=1) (b:=1)
    · exact fun j mj => adj i j mi (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm
    intro j mj k mk e
    have ne : j ≠ k := by
      intro f
      have := rot_distinct j (a:=2) (b:=0) (by omega) (by omega) (by rw [e,rot_zero,f])
      omega
    rcases adj j k (mem_erase.mp mj).2 (mem_erase.mp mk).2 ne with a|a
    · have := rot_distinct j (a:=1) (b:=2) (by omega) (by omega) (a.trans e.symm)
      omega
    have f : rot j 3=rot j 0 := by
      rw [show (3:Nat)=1+1+1 from rfl,←rot_sum,e,a,rot_zero]
    have := rot_distinct j (by omega) (by omega) f
    omega
  have := card_erase_add_one mi
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edgesCap [DecidableEq V] [DecidableRel G.Adj] : edges G (univ.image v) ≤ n+2 := by
  let D := fun i j => if rot i 1=j ∨ (rot i 2=j ∧ G.Adj (v i) (v (rot i 2))) then 1 else (0:Nat)
  have vertex (i) : (∑ j, D i j) ≤ 1+if G.Adj (v i) (v (rot i 2)) then 1 else 0 := by
    unfold D
    rw [sum_boole,Nat.cast_id]
    split
    · refine le_trans (card_le_card (t:={rot i 1,rot i 2}) ?_) (card_le_two)
      intro j mj
      rcases (mem_filter.mp mj).2 with e|⟨e,_⟩ <;> simp [e]
    rename_i no
    apply card_le_one.mpr
    intro j mj k mk
    have eq {t} (e : rot i 1=t ∨ rot i 2=t ∧ G.Adj (v i) (v (rot i 2))) : rot i 1=t :=
      e.resolve_right fun h => no h.2
    exact (eq (mem_filter.mp mj).2).symm.trans (eq (mem_filter.mp mk).2)
  have cost := sum_le_sum (s:=univ) fun i _ => vertex i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,
    sum_boole,Nat.cast_id] at cost
  have q : (∑ i, d G (univ.image v) (v i)) ≤ ∑ i, ∑ j, (D i j+D j i) := by
    apply sum_le_sum
    intro i _
    unfold d N
    rw [card_filter,sum_image r.inj.injOn]
    apply sum_le_sum
    intro j _
    by_cases e : G.Adj (v i) (v j)
    · have ne : i ≠ j := fun h => e.ne (congrArg v h)
      have ne' := r.near ne (Or.inl e)
      simp only [if_pos e]
      unfold D
      rcases ne' with a|a|a|a
      · rw [if_pos (Or.inl a)];omega
      · rw [if_pos (Or.inr ⟨a,by rwa [a]⟩)];omega
      · rw [if_pos (Or.inl a : rot j 1=i ∨ _ )];omega
      rw [if_pos (Or.inr ⟨a,by rw [a];exact e.symm⟩ : rot j 1=i ∨ _ )];omega
    rw [if_neg e];omega
  rw [←sum_image r.inj.injOn,hand] at q
  simp only [sum_add_distrib] at q
  have eq : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := sum_comm
  rw [eq] at q
  have := r.chords
  omega

end Ring
end Cyclic

variable [DecidableEq V] [DecidableRel G.Adj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem triangleEar (nc : NoCut G S) (tri : Occurs G S 3) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x) :
    ∃ l, 5 ≤ l ∧ l % 2=1 ∧ Occurs G S l := by
  obtain ⟨v,vi,vs,va⟩ := tri
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact vs _
  have card : #C=3 := by unfold C;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin]
  have full (i j : Fin 3) (ne : i≠j) : G.Adj (v i) (v j) := by
    have dich : ∀ a b : Fin 3, a ≠ b → next a=b ∨ next b=a := by decide
    rcases dich i j ne with e|e
    · rw [←e];exact va _
    rw [←e];exact (va _).symm
  obtain ⟨x,xs,xo⟩ := exists_mem_notMem_of_card_lt_card (show #C < #S by omega)
  obtain ⟨y,hy,yo⟩ := exists_mem_notMem_of_card_lt_card
    (show #C < #(N G S x) from card.trans_lt (lt_of_lt_of_le (by decide) (high x xs)))
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  obtain ⟨a,b,ea,eb,ds⟩ := two G nc sub (by omega) x y xs ys xy.ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  let P := a.reverse ++ b
  have hd : P.head?=some (v j) := by rw [show P=a.reverse ++ b from rfl,
    List.head?_append,List.head?_reverse,al];rfl
  have tl : P.getLast?=some (v i) := by
    unfold P;rw [List.getLast?_append,bl];rfl
  have ch : P.IsChain G.Adj := by
    apply (List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.symm)).append eb.chain
    rw [List.getLast?_reverse,ea.head,eb.head]
    simpa
  have nd : P.Nodup := (List.nodup_reverse.mpr ea.nd).append eb.nd
    (List.disjoint_left.mpr fun _ m => List.disjoint_left.mp ds (List.mem_reverse.mp m))
  have inside (z) (m : z ∈ P) : z ∈ S := by
    rcases List.mem_append.mp m with u|u
    · exact ea.inside _ (List.mem_reverse.mp u)
    exact eb.inside _ u
  have len : 4 ≤ P.length := by
    have size {u} {A : List V} (p : Exit G S C u A) (o : u ∉ C) : 2 ≤ A.length := by
      obtain ⟨L,h⟩ := List.head?_eq_some_iff.mp p.head
      have last := p.stop
      rw [h] at last ⊢
      cases L with
      | nil => exact False.elim (o (last u rfl))
      | cons => simp
    rw [show P=a.reverse ++ b from rfl,List.length_append,List.length_reverse]
    exact Nat.add_le_add (size ea xo) (size eb yo)
  by_cases odd : P.length % 2=1
  · exact ⟨_,by omega,odd,OddBip.close G nd ch inside hd tl (full _ _ ij.symm)⟩
  obtain ⟨k,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset (Fin 3)) < #(univ : Finset (Fin 3)) by
      rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at m
  have away : v k ∉ P := by
    intro e
    have kC : v k ∈ C := mem_image_of_mem _ (mem_univ k)
    rcases List.mem_append.mp e with a|b
    · exact m.2 (vi (Option.some.inj
        ((ea.interior _ (List.mem_reverse.mp a) kC).symm.trans al)))
    exact m.1 (vi (Option.some.inj ((eb.interior _ b kC).symm.trans bl)))
  have close := OddBip.close G (P:=v k::P) (List.nodup_cons.mpr ⟨away,nd⟩)
    (List.isChain_cons.mpr ⟨by rw [hd];simpa using full _ _ m.2,ch⟩)
    (fun z mz => by rcases List.mem_cons.mp mz with rfl|h;exact vs _;exact inside _ h)
    rfl (by rw [List.getLast?_cons,tl];rfl) (full _ _ m.1)
  exact ⟨_,by rw [List.length_cons];omega,by rw [List.length_cons];omega,close⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strictCard {A B : Finset V} (sub : A ⊆ B) (lt : #A < #B) : A ⊂ B :=
  ⟨sub,fun back => Nat.not_le.mpr lt (card_le_card back)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutSplit (cut : ¬ NoCut G S) :
    ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧ #A+#B=#S+1 ∧ edges G S=edges G A+edges G B := by
  unfold NoCut at cut
  push Not at cut
  obtain ⟨z,zs,A,B,na,nb,dis,eq,no⟩ := cut
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [eq] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [eq] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ah := card_pos.mpr na
  have bh := card_pos.mpr nb
  have sz := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have u : A ⊆ S := by
    intro a ha
    have m := mem_union_left B ha
    rw [eq] at m;exact (mem_erase.mp m).2
  have v : B ⊆ S := by
    intro b hb
    have m := mem_union_right A hb
    rw [eq] at m;exact (mem_erase.mp m).2
  refine ⟨insert z A,insert z B,Thin.strictCard (insert_subset zs u) (by omega),
    Thin.strictCard (insert_subset zs v) (by omega),by omega,?_⟩
  have e : S \ A=insert z B := by
    ext y
    by_cases yz : y=z
    · subst y;simp [zs,za]
    have t : y ∈ A ∪ B ↔ y ∈ S := by rw [eq];simp [yz]
    simp only [mem_sdiff,mem_insert,yz,false_or]
    exact ⟨fun h => (mem_union.mp (t.mpr h.1)).resolve_left h.2,
      fun h => ⟨v h,disjoint_right.mp dis h⟩⟩
  have f : insert z A \ A={z} := by ext y;simp;grind
  have same : (∑ a ∈ A, d G (insert z B) a) = ∑ a ∈ A, d G {z} a := by
    apply sum_congr rfl
    intro a ha
    unfold d
    congr 1
    ext b
    simp only [N,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => ⟨h.1.resolve_right (fun k => no a ha b k h.2),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have zero : edges G {z} = 0 := by simpa [pairs] using bound_edges G {z}
  rw [split_edges G u,e,same,split_edges G (subset_insert z A),f,zero]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem thinCycle (odd : OddIn G S) (nc : NoCut G S) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9) :
    ∃ C ⊆ S, 11 ≤ #C ∧ edges G S ≤ edges G (S \ C)+(#C+2)+3*(#S-#C) := by
  classical
  have existsOdd : ∃ l, 5 ≤ l ∧ l % 2=1 ∧ Occurs G S l := by
    obtain ⟨l,k,p,h⟩ := odd
    by_cases e : l=3
    · exact triangleEar nc (e ▸ h) big high
    exact ⟨l,by omega,p,h⟩
  let n := Nat.find existsOdd
  obtain ⟨lo,par,cyc⟩ : 5 ≤ n ∧ n % 2=1 ∧ Occurs G S n := Nat.find_spec existsOdd
  have large : 11 ≤ n := by
    have a : n ≠ 5 := fun e => five (e ▸ cyc)
    have b : n ≠ 7 := fun e => seven (e ▸ cyc)
    have c : n ≠ 9 := fun e => nine (e ▸ cyc)
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,inj,mem,step⟩ := cyc
  have r : Ring G S v := ⟨large,par,inj,mem,step,fun _ a b lt occ =>
    Nat.find_min existsOdd lt ⟨a,b,occ⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact mem _
  have card : #C=n := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  refine ⟨C,sub,by omega,?_⟩
  have bound : edges G C ≤ n+2 := r.edgesCap
  have cross : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x mx => r.touches (mem_sdiff.mp mx).1 ?_
    intro i e
    exact (mem_sdiff.mp mx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have decomp := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [sdiff_sdiff_self_left,inter_eq_right.mpr sub] at decomp
  omega

end Thin

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem baseBound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 33)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ base #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have table := Levels.extract baseTable small
    unfold baseTest at table
    by_cases short : #S < 9
    · rw [if_pos short,decide_eq_true_eq] at table
      exact (bound_edges G S).trans table
    rw [if_neg short] at table
    simp only [Bool.and_eq_true,decide_eq_true_eq] at table
    obtain ⟨⟨⟨del,cap⟩,split⟩,thin⟩ := table
    have sub (T : Finset V) (ts : T ⊂ S) : edges G T ≤ base #T := by
      have le := (card_lt_card ts).le.trans small
      have mono (m) (o : Occurs G T m) : Occurs G S m := by
        obtain ⟨v,i,a,e⟩ := o; exact ⟨v,i,fun j => ts.1 (a j),e⟩
      exact ih T ts le (fun e => five (mono _ e)) (fun e => seven (mono _ e))
        (fun e => nine (mono _ e)) (fun U h => bip U (h.trans ts.1))
    by_cases odd : OddIn G S
    case neg =>
      have a := OddBlock.mantel G odd
      exact le_trans (le_min (by omega) (bip S (Subset.refl _) odd)) cap
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,low⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,s,e⟩ := Thin.cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := Levels.extract split (show #A ≤ #S-1 by omega)
      rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
        show #S+1-#A=#B by omega] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,lo,pr⟩ := Thin.thinCycle odd nc (by omega) high five seven nine
    have w := Levels.extract thin (card_le_card cs)
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at w
    have u := sub (S \ C) (Thin.strictCard sdiff_subset
      (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at u
    omega

end Erdos556.Nine.Gap
end

-- NinePrune
section
namespace Erdos556.Nine.Gap

open Finset Six Levels

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C U : Finset V} {ℓ k : Nat} {a : V → Nat} {p : Nat → Nat}

def tall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  U.filter fun x => 4 ≤ d G U x

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem prune (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edges G U + (∑ x ∈ U, lost G U x) ≤
      edges G (tall G U) + 4*(#U - #(tall G U)) := by
  let D := U \ tall G U
  have sub : tall G U ⊆ U := filter_subset ..
  have ds : D ⊆ U := sdiff_subset
  have eq : U \ D = tall G U := Finset.sdiff_sdiff_eq_self sub
  have cnt : #D = #U - #(tall G U) := card_sdiff_of_subset sub
  have nil : ∀ x ∈ tall G U, lost G U x = 0 :=
    fun _ hx => Nat.sub_eq_zero_of_le (mem_filter.mp hx).2
  have pay : (∑ x ∈ D, (d G U x + lost G U x)) = 4*#D := by
    rw [sum_congr rfl (g:=fun _ => 4) (by
      intro x hx
      obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
      have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
      unfold lost
      omega)]
    simp [Nat.mul_comm]
  have part := split_edges G ds
  rw [eq] at part
  rw [sum_add_distrib] at pay
  have e : (∑ x ∈ D, d G U x) = 2*edges G D + ∑ x ∈ D, d G (tall G U) x := by
    simp only [split_d G ds,eq,sum_add_distrib,hand]
  rw [←sum_sdiff sub,sum_eq_zero nil,←cnt]
  change edges G U + ((∑ x ∈ D, lost G U x) + 0) ≤ _
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Ordinary.retains (s : Ordinary G U a ℓ k) (hu : 2 ≤ #U) :
    4 ≤ #(tall G U) := by
  let T := tall G U
  have sub : T ⊆ U := filter_subset ..
  have deg (z : V) (hz : z ∈ U) : d G U z ≤ d G T z + 1 := by
    rw [split_d G sub]
    apply Nat.add_le_add_left
    refine le_trans ?_ (s.sparsity z hz)
    apply card_le_card
    apply filter_subset_filter
    intro x hx
    obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
    have := s.degree _ xu
    have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
    exact mem_filter.mpr ⟨xu,by omega⟩
  by_cases ne : T.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have b := deg z (sub hz)
    have lo : 4 ≤ d G U z := (mem_filter.mp hz).2
    have sh : d G T z ≤ #(T.erase z) := by
      rw [←OddPaths.own_drop G z]
      exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hz] at sh
    change 4 ≤ #T
    omega
  rw [not_nonempty_iff_eq_empty.mp ne] at deg
  simp only [d,N,filter_empty,card_empty,Nat.zero_add] at deg
  have few : ∀ z ∈ U, d G U z ≤ 1 := deg
  have heavy (z) (hz : z ∈ U) : 4 ≤ a z := by
    have := few z hz;have := s.degree z hz;omega
  have huge (z) (hz : z ∈ U) : 5 ≤ a z := by
    have zz := heavy z hz
    by_cases e : 0 < d G U z
    · obtain ⟨y,hy⟩ := card_pos.mp e
      obtain ⟨yu,zy⟩ := mem_filter.mp hy
      have := heavy y yu
      have := s.close z hz y (mem_filter.mpr ⟨yu,by omega⟩) zy
      have := s.rate
      omega
    have := s.degree z hz
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hu
  have := huge _ hx;have := huge _ hy
  have := s.pair _ hx _ hy ne
  have := s.ord
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem direction (i j : Fin 7) :
    ∃ t : Fin 6, i + Fin.ofNat 7 t.val = j ∨ j + Fin.ofNat 7 t.val = i := by
  revert i j
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem detourEight {f : Fin 7 → V} (s : Rim G S C 7)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (size : #(S \ C) = 8)
    (δ : ∀ u ∈ S \ C, #(S \ C) + 2 ≤ 2*d G (S \ C) u)
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (ne : x ≠ y)
    (i : Fin 7) (r : Nat) (hr : r ≤ 5) (left : G.Adj x (f i))
    (right : G.Adj y (f (i + Fin.ofNat 7 r))) : False := by
  obtain ⟨g,gi,gm,gs,gt,ge⟩ :=
    OddPaths.williamson G δ hy hx ne.symm (q:=8-r) (by omega) (by omega)
  let v := fun j => f (i + Fin.ofNat 7 j)
  let w := fun j : Nat => if j ≤ r then v j else
    if h : j-1-r < 8-r then g ⟨j-1-r,h⟩ else x
  have one (j) (h : j ≤ r) : w j = v j := if_pos h
  have two (j) (h : r < j) (k : j < 9) : w j = g ⟨j-1-r,by omega⟩ := by
    simp only [w,if_neg h.not_ge,dif_pos (show j-1-r < 8-r by omega)]
  have sep (a : Nat) (b : Fin (8-r)) : v a ≠ g b :=
    fun e => (mem_sdiff.mp (gm b)).2 (e ▸ fm _)
  apply s.no
  apply occurs_nat G (w:=w)
  · intro j hj
    by_cases le : j ≤ r
    · rw [one _ le];exact s.sub (fm _)
    · rw [two _ (by omega) hj];exact (mem_sdiff.mp (gm _)).1
  · intro j k hj hk e
    by_cases a : j ≤ r <;> by_cases b : k ≤ r
    · rw [one _ a,one _ b] at e
      have eq := congrArg Fin.val (add_left_cancel (fi e))
      simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (show j < 7 by omega),
        Nat.mod_eq_of_lt (show k < 7 by omega)] using eq
    · rw [one _ a,two _ (by omega) hk] at e
      exact False.elim (sep _ _ e)
    · rw [two _ (by omega) hj,one _ b] at e
      exact False.elim (sep _ _ e.symm)
    · rw [two _ (by omega) hj,two _ (by omega) hk] at e
      have t : j-1-r = k-1-r := congrArg Fin.val (gi e)
      omega
  · intro j hj
    rcases lt_trichotomy j r with h|h|h
    · rw [one _ h.le,one _ h]
      have e := fe (i + Fin.ofNat 7 j)
      rw [next_eq_add_one (by decide),add_assoc,←EvenCore.ofSucc (by decide)] at e
      exact e
    · subst j
      rw [one _ le_rfl,two _ (by omega) hj,show
        (⟨r+1-1-r,by omega⟩ : Fin (8-r)) = ⟨0,by omega⟩ by ext;dsimp;omega,gs]
      exact right.symm
    · rw [two _ h (by omega),two _ (by omega) hj]
      exact ge _ _ (by dsimp;omega)
  · rw [one 0 (by omega),two (9-1) (by omega) (by omega),show
      (⟨9-1-1-r,by omega⟩ : Fin (8-r)) = ⟨8-r-1,by omega⟩ by ext;dsimp;omega,gt]
    simpa [v] using left

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eight (s : Rim G S C 7) (size : #(S \ C) = 8)
    (many : 26 ≤ edges G (S \ C)) : edges G S ≤ 56 := by
  let U := S \ C
  have δ : ∀ u ∈ U, #U + 2 ≤ 2*d G U u := by
    intro u hu
    have sub : {u} ⊆ U := singleton_subset_iff.mpr hu
    have h := split_edges G sub
    rw [sum_singleton,sdiff_singleton_eq_erase,OddPaths.own_drop] at h
    have lo := bound_edges G (U.erase u)
    rw [card_erase_of_mem hu,size] at lo
    have one := bound_edges G {u}
    rw [card_singleton] at one
    change edges G (U.erase u) ≤ 21 at lo
    change edges G {u} ≤ 0 at one
    change #U = 8 at size
    change 26 ≤ edges G U at many
    omega
  obtain ⟨f,fi,fm,fe⟩ := s.cycle
  have onto : univ.image f = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · simp [s.card,card_image_of_injective _ fi]
  have hit (x : V) (hx : x ∈ level U (d G C) 0) : ∃ i, G.Adj x (f i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨yc,xy⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ yc : y ∈ univ.image f)
    exact ⟨i,xy⟩
  have single : #(level U (d G C) 0) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨i,xi⟩ := hit x hx
    obtain ⟨j,yj⟩ := hit y hy
    have xu := (mem_filter.mp hx).1
    have yu := (mem_filter.mp hy).1
    obtain ⟨t,h|h⟩ := direction i j
    · rw [←h] at yj
      exact detourEight s fi fm fe size δ xu yu ne i t.val (by omega) xi yj
    · rw [←h] at xi
      exact detourEight s fi fm fe size δ yu xu (Ne.symm ne) j t.val (by omega) yj xi
  have eq : (∑ x ∈ level U (d G C) 0, d G C x) = ∑ x ∈ U, d G C x := by
    apply sum_subset (filter_subset ..)
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun e => no (mem_filter.mpr ⟨hx,e⟩))
  have b : (∑ x ∈ U, d G C x) ≤ 7 := by
    rw [←eq]
    have v := sum_le_sum (s:=level U (d G C) 0) (f:=d G C) (g:=fun _ => 7)
      (fun x _ => s.cap x)
    rw [sum_const,smul_eq_mul] at v
    omega
  have c := bound_edges G C
  have u := bound_edges G U
  rw [s.card] at c
  rw [size] at u
  change edges G C ≤ 21 at c
  change edges G U ≤ 28 at u
  have sub : U ⊆ S := sdiff_subset
  rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Catalogue.reduce (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (cat : Catalogue G S C ℓ k) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (test : denseTest p ℓ (if ℓ = 5 then 10 else 23) #S = true)
    (at15 : ℓ = 7 → p 15 = 56) : edges G S ≤ p #S := by
  let U := S \ C
  let T := tall G U
  have sub : U ⊆ S := sdiff_subset
  have sz : #U = #S-ℓ := by unfold U;rw [card_sdiff_of_subset s.sub,s.card]
  have ts : T ⊆ U := filter_subset ..
  have cnt : #T ≤ #U := card_le_card ts
  have minT : 4 ≤ #T := (cat.ordinary s ord small hd).retains (by change 2 ≤ #U;omega)
  have e : edges G S = edges G C + edges G U + ∑ x ∈ U, d G C x := by
    rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  have cost := cat.price s ord small hd
  change edges G C + (∑ x ∈ U, d G C x) ≤
    (if ℓ = 5 then 10 else 23) + #U + (∑ x ∈ U, lost G U x) at cost
  unfold denseTest at test
  simp only [←sz] at test
  have site := extract test cnt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at site
  rcases site with (bad|⟨rfl,eightU,eightT⟩)|bill
  · omega
  · have n : #S = 15 := by omega
    rw [n,at15 rfl]
    by_cases big : 26 ≤ edges G U
    · exact eight s eightU big
    have eq : T = U := eq_of_subset_of_card_le ts (by omega)
    have zero : (∑ x ∈ U, lost G U x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have xt : x ∈ T := eq.symm ▸ hx
      exact Nat.sub_eq_zero_of_le (mem_filter.mp xt).2
    rw [if_neg (by decide : ¬(7:Nat)=5)] at cost
    omega
  · have h := ih T ts
    have del : edges G U + (∑ x ∈ U, lost G U x) ≤ edges G T + 4*(#U-#T) := prune G U
    omega

end Erdos556.Nine.Gap
end

-- NineChordRows
section
namespace Erdos556.Nine.Gap.Chords

def book5 : Book 5 where
  chords := [(0,2),(0,3),(1,3),(1,4),(2,4)]
  short i := match i.val with
    | 1 => [(2,[0,3,2,1]),
        (16,[0,4,2,1]),
        (5,[0,2,3,1])]
    | 2 => [(0,[0,4,3,2])]
    | 3 => [(0,[0,1,2,3])]
    | 4 => [(16,[0,1,2,4]),
        (4,[0,1,3,4]),
        (9,[0,2,1,4])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,4,3,2,1])]
    | 2 => [(8,[0,1,4,3,2]),
        (4,[0,4,3,1,2])]
    | 3 => [(16,[0,1,2,4,3]),
        (8,[0,4,1,2,3])]
    | 4 => [(0,[0,1,2,3,4])]
    | _ => []

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem checked5 : checked book5 = true := by decide +kernel

def book7 : Book 7 where
  chords := [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6)]
  short i := match i.val with
    | 1 => [(8,[0,5,4,3,2,1]),
        (8192,[0,6,4,3,2,1]),
        (2048,[0,6,5,3,2,1]),
        (256,[0,6,5,4,2,1]),
        (16,[0,6,5,4,3,1]),
        (65,[0,2,3,4,5,1])]
    | 2 => [(0,[0,6,5,4,3,2])]
    | 3 => [(512,[0,1,2,5,4,3]),
        (128,[0,1,6,5,4,3]),
        (64,[0,6,5,1,2,3]),
        (256,[0,6,5,4,2,3]),
        (9216,[0,1,2,6,4,3]),
        (4128,[0,1,4,5,6,3])]
    | 4 => [(2048,[0,1,2,3,5,4]),
        (1024,[0,1,2,6,5,4]),
        (128,[0,6,1,2,3,4]),
        (512,[0,6,5,2,3,4]),
        (12288,[0,1,2,3,6,4]),
        (81,[0,2,3,1,5,4])]
    | 5 => [(0,[0,1,2,3,4,5])]
    | 6 => [(8192,[0,1,2,3,4,6]),
        (2048,[0,1,2,3,5,6]),
        (256,[0,1,2,4,5,6]),
        (16,[0,1,3,4,5,6]),
        (1,[0,2,3,4,5,6]),
        (1056,[0,1,4,3,2,6])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,6,5,4,3,2,1])]
    | 2 => [(128,[0,1,6,5,4,3,2]),
        (16,[0,6,5,4,3,1,2]),
        (4128,[0,1,4,5,6,3,2]),
        (8256,[0,1,5,6,4,3,2]),
        (2080,[0,6,5,3,4,1,2]),
        (4160,[0,6,3,4,5,1,2]),
        (1122,[0,3,4,1,5,6,2])]
    | 3 => [(1024,[0,1,2,6,5,4,3]),
        (32,[0,6,5,4,1,2,3]),
        (4352,[0,1,2,4,5,6,3]),
        (8704,[0,1,2,5,6,4,3]),
        (129,[0,2,1,6,5,4,3]),
        (132,[0,4,5,6,1,2,3]),
        (8257,[0,2,1,5,6,4,3]),
        (320,[0,6,5,1,2,4,3])]
    | 4 => [(4096,[0,1,2,3,6,5,4]),
        (64,[0,6,5,1,2,3,4]),
        (10240,[0,1,2,3,5,6,4]),
        (1040,[0,1,3,2,6,5,4]),
        (640,[0,1,6,5,2,3,4]),
        (130,[0,3,2,1,6,5,4]),
        (528,[0,6,5,2,1,3,4]),
        (3072,[0,1,2,6,5,3,4])]
    | 5 => [(8192,[0,1,2,3,4,6,5]),
        (128,[0,6,1,2,3,4,5]),
        (4352,[0,1,2,4,3,6,5]),
        (1056,[0,1,4,3,2,6,5]),
        (1040,[0,6,2,1,3,4,5]),
        (4128,[0,6,3,2,1,4,5]),
        (5120,[0,1,2,6,3,4,5])]
    | 6 => [(0,[0,1,2,3,4,5,6])]
    | _ => []

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem checked7 : checked book7 = true := by decide +kernel

end Erdos556.Nine.Gap.Chords

namespace Erdos556.Nine.Gap

open Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem catalogue {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S C : Finset V} {ℓ : Nat} (s : Rim G S C ℓ)
    (ord : ℓ = 5 ∨ ℓ = 7) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  rcases ord with rfl|rfl
  · exact Chords.build Chords.checked5 s (Or.inl rfl) dense
  · exact Chords.build Chords.checked7 s (Or.inr rfl) dense

end Erdos556.Nine.Gap
end

-- OddEarly
section
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap.Thin

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k β : Nat}

def BipCap (G : SimpleGraph V) [DecidableRel G.Adj] (k β : Nat) (S : Finset V) :=
  ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ k*#T+β

def Without (G : SimpleGraph V) (k : Nat) (S : Finset V) :=
  ∀ n : Nat, 5 ≤ n → n ≤ 2*k+1 → n % 2=1 → ¬Occurs G S n

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem BipCap.mono (h : BipCap G k β S) (sub : C ⊆ S) : BipCap G k β C :=
  fun T t => h T (t.trans sub)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Without.mono (h : Without G k S) (sub : C ⊆ S) : Without G k C := by
  rintro n lo hi par ⟨f,fi,fm,fe⟩
  exact h n lo hi par ⟨f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem removeOdd (lo : 5 ≤ k)
    (odd : OddIn G S) (nc : NoCut G S) (big : 2*k+1 ≤ #S)
    (deg : ∀ x ∈ S, k+1 ≤ d G S x) (none : Without G k S) :
    ∃ C ⊆ S, 2*k+3 ≤ #C ∧
      edges G S ≤ edges G (S \ C) + (#C+2 + 3*(#S-#C)) := by
  classical
  have has : ∃ n, 5 ≤ n ∧ n % 2=1 ∧ Occurs G S n := by
    obtain ⟨n,hn,par,cyc⟩ := odd
    by_cases e : n = 3
    · exact triangleEar nc (e ▸ cyc) (by omega) (fun x hx => by have := deg x hx;omega)
    exact ⟨n,by omega,par,cyc⟩
  let n := Nat.find has
  obtain ⟨nn,par,v,vi,vm,ve⟩ : 5 ≤ n ∧ n % 2=1 ∧ Occurs G S n := Nat.find_spec has
  have lower : 2*k+3 ≤ n := by
    have ne : ¬ n ≤ 2*k+1 := fun e => none n nn e par ⟨v,vi,vm,ve⟩
    omega
  let _ : NeZero n := ⟨by omega⟩
  have r : Ring G S v := ⟨by omega,par,vi,vm,ve,
    fun _ a b lt cyc => Nat.find_min has lt ⟨a,b,cyc⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have eq : #C = n := by simp [C,card_image_of_injective _ vi]
  have cost : edges G C ≤ n+2 := r.edgesCap
  have price : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => r.touches (mem_sdiff.mp hx).1 ?_
    intro i e
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  refine ⟨C,sub,by omega,?_⟩
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noShort (lo : 5 ≤ k) (hi : k ≤ 9)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : BipCap G k β S) :
    edges G S ≤ absolute k #S ∧ edges G S ≤ base k #S + β := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := atBase lo hi small
    unfold baseLine at line
    by_cases early : #S < 2*k+1
    · rw [if_pos early,decide_eq_true_eq] at line
      have := bound_edges G S
      omega
    rw [if_neg early] at line
    simp only [Bool.and_eq_true,decide_eq_true_eq] at line
    obtain ⟨⟨⟨lowQ,lowP,quarter,bcap⟩,cuts⟩,price⟩ := line
    have sub (T) (h : T ⊂ S) : edges G T ≤ absolute k #T ∧ edges G T ≤ base k #T + β :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases odd : OddIn G S
    case neg =>
      have a := mantel G odd
      have b := bip S (Subset.refl _) odd
      omega
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,c,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega

def Envelope (p : Nat → Nat) (m j P : Nat) := ∀ t ≤ m, p t + j*(m-t) ≤ P

structure Costs (H L : Nat → Nat) (ℓ m E A j P : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  rare : ∀ i, ℓ/2 < i → H i ≤ 1
  area : A = H 0 + prefixSum H (ℓ-1)
  budget : A + L 0 + prefixSum L (ℓ-1) ≤ ℓ*m
  edges : E ≤ P
  low : E + j*H 0 ≤ L 0 + P + min j (m-H 0)*(H 0-H 1)
  high : ∀ i, 1 ≤ i → E + j*H i ≤ L i + P

open Nine.Gap (Rim)

variable {p : Nat → Nat} {ℓ j P : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem costs (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) j P := by
  let a := d G C
  let U := S \ C
  let H := fun i => #(level U a i)
  let L := charge G U a
  have bound : ∀ x ∈ U, a x ≤ ℓ := fun x _ => r.cap x
  have hi (i) (pos : 1 ≤ i) : edges G U + j*H i ≤ L i + P := by
    have c : edges G U ≤ L i + p (#U-H i) := high_charge G ih i pos
    have h : H i ≤ #U := card_filter_le ..
    have b : p (#U-H i) + j*H i ≤ P := by
      have d : p (#U-H i) + j*(#U-(#U-H i)) ≤ P := price _ (Nat.sub_le ..)
      rwa [show #U-(#U-H i)=H i by omega] at d
    omega
  have lo : 1 ≤ ℓ := by have := r.size;omega
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area lo bound,?_,?_,?_,hi⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G a) U) lo bound] at b
    rw [add_comm,←add_assoc] at b
    exact b
  · have b := ih _ (Subset.refl _)
    have h := price _ le_rfl
    omega
  · change edges G U + j*H 0 ≤ L 0 + P + min j (#U-H 0)*(H 0-H 1)
    have h0 : H 0 ≤ #U := card_filter_le ..
    have h1 : H 1 ≤ H 0 := card_le_card (levelSub (by decide : 0 ≤ 1))
    rcases Nat.le_total j (#U-H 0) with e|e
    · have le : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
      have b := hi 1 (by decide)
      rw [min_eq_left e,Nat.mul_sub]
      have := Nat.mul_le_mul_left j h1
      omega
    · rw [min_eq_right e]
      have c : edges G U ≤ L 0 + (p (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) :=
        (low_charge G ih a).1
      have b : p (#U-H 0) + j*(#U-(#U-H 0)) ≤ P := price _ (Nat.sub_le ..)
      rw [show #U-(#U-H 0)=H 0 by omega] at c b
      omega

namespace Costs

variable {H L : Nat → Nat} {m E A : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem weak (s : Costs H L ℓ m E A j P) (d : Nat) (pos : 1 ≤ d) :
    H d ≤ H 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; exact le_rfl
    exact (s.mono d).trans (ih (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem count (s : Costs H L ℓ m E A j P) (d : Nat) :
    prefixSum H d ≤ min d (ℓ/2)*H 1 + (d-ℓ/2) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum]
    rcases lt_or_ge d (ℓ/2) with h|h
    · rw [min_eq_left h.le] at ih
      rw [min_eq_left h,Nat.succ_mul]
      have w := s.weak (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : ℓ/2 ≤ d+1)]
      have w := s.rare (d+1) (by omega)
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem raw (s : Costs H L ℓ m E A j P) :
    A ≤ H 0 + (ℓ/2)*H 1 + ℓ/2 := by
  have a := s.count (ℓ-1)
  have b := Nat.mul_le_mul_right (H 1) (min_le_right (ℓ-1) (ℓ/2))
  have := s.area
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem aggregate (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) (d : Nat) :
    j * prefixSum H d ≤ prefixSum L d + min d j * (P-E) + j * (d-j) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum,prefixSum,Nat.mul_add]
    rcases lt_or_ge d j with h|h
    · rw [min_eq_left h.le,Nat.sub_eq_zero_of_le h.le,Nat.mul_zero] at ih
      rw [min_eq_left h,Nat.succ_mul,Nat.sub_eq_zero_of_le h,Nat.mul_zero]
      have := s.high (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : j ≤ d+1),show d+1-j=d-j+1 by omega,Nat.mul_succ]
      have := Nat.mul_le_mul_left j (s.rare (d+1) (by omega))
      rw [Nat.mul_one] at this
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cash (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) :
    (j+1)*(A+E) ≤ (j+1)*P + ℓ*m + min j (m-H 0)*(H 0-H 1) + j*(ℓ-1-j) := by
  have a := s.aggregate wide (ℓ-1)
  have b := Nat.mul_le_mul_right (P-E) (min_le_right (ℓ-1) j)
  have c := congrArg (j*·) s.area
  rw [Nat.mul_add] at c
  have d := s.budget
  have e := s.edges
  have f := s.low
  have g : j*(P-E)+j*E=j*P := by rw [←Nat.mul_add,Nat.sub_add_cancel e]
  rw [Nat.mul_add,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
  omega

end Costs

def site (ℓ m j R z : Nat) : Bool :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  decide (y + ℓ/2*y + ℓ/2 ≤ R) ||
    decide (ℓ*m + z*(y-h) + j*(ℓ-1-j) < (j+1)*(R+1))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cashBound {H L : Nat → Nat} {m E A R : Nat} (s : Costs H L ℓ m E A j P)
    (wide : ℓ/2 ≤ j) (lo : 2 ≤ ℓ) (ok : allTo (site ℓ m j R) j = true) :
    E+A ≤ P+R := by
  let z := min j (m-H 0)
  let y := m-z
  have le : H 0 ≤ y := by unfold y z;have := s.top;omega
  have cap : H 1 ≤ y := (s.mono 0).trans le
  have test := extract ok (show z ≤ j from min_le_left ..)
  simp only [site,Bool.or_eq_true,decide_eq_true_eq] at test
  have e := s.edges
  have raw := s.raw
  by_contra bad
  rcases test with h|h
  · have := Nat.mul_le_mul_left (ℓ/2) cap
    unfold y at *
    omega
  have heavy : (R-y)/(ℓ/2) ≤ H 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm,Nat.mul_succ]
    omega
  have paid := s.cash wide
  have b := Nat.mul_le_mul_left z (show H 0-H 1 ≤ y-(R-y)/(ℓ/2) by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show P+(R+1) ≤ A+E by omega)
  rw [Nat.mul_add] at strict
  unfold y z at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem affine (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) (wide : ℓ/2 ≤ j) {R : Nat}
    (ok : allTo (site ℓ #(S \ C) j R) j = true) :
    edges G S ≤ edges G C + P + R := by
  have h := cashBound (costs r ih price) wide r.size ok
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near (r : Rim G S C ℓ) (long : 6 ≤ ℓ)
    (dense : pairs ℓ - (ℓ-4) < edges G C)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    let m := #(S \ C)
    edges G S + 1 ≤ pairs ℓ + p (m-1) + ℓ + m ∨
    ∃ u ≤ m, edges G S + u ≤ pairs ℓ + p u + 2*m := by
  have shape : Shape G (S \ C) (d G C) := by
    constructor
    · intro x hx y hy ne
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_limit G long r.card dense r.sub r.no xu yu ne dx dy
    · intro x hx y hy adj
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      exact heavy_zero G long r.card dense r.sub r.no xu hy dx adj
    · intro x hx y hy ne z hz xz yz
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_sep G long r.card dense r.sub r.no xu yu hz ne dx dy xz yz
  have a := bound_edges G C
  rw [r.card] at a
  have e := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self r.sub] at e
  rcases near_delete G ih shape (fun x _ => r.cap x) with b|⟨u,h,b⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨u,h,by omega⟩

end Erdos556.OddEarly
end

-- NineGlue
section
namespace Erdos556.Nine.Gap

open Finset SimpleGraph Six Levels OddBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ℓ : Nat} {S C : Finset V}

private def profile (ℓ : Nat) := if ℓ=5 then five else seven
private def prior (ℓ : Nat) := if ℓ=5 then base else five
private def inner (ℓ : Nat) := if ℓ=5 then 7 else 15

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem raiseRim (r : Rim G S C ℓ) (ord : ℓ=5 ∨ ℓ=7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile ℓ #T)
    (cat : (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G S C ℓ k) :
    edges G S ≤ profile ℓ #S := by
  have line := extract bridgeTable small
  rw [bridgeTest,if_neg (by omega)] at line
  simp only [Bool.and_eq_true,decide_eq_true_eq] at line
  by_cases dense : (if ℓ=5 then 8 else 16) ≤ edges G C
  · obtain ⟨_,book⟩ := cat dense
    apply Catalogue.reduce r ord low small hd book ih
    · rcases ord with rfl|rfl
      · exact line.2.1.2
      exact line.2.2
    rintro rfl;decide
  have cap : edges G C ≤ inner ℓ := by
    unfold inner;split_ifs at dense ⊢ <;> omega
  have room : inner ℓ ≤ profile ℓ #S := by
    rcases ord with rfl|rfl
    · exact line.2.1.1.2.2.1
    exact line.2.1.1.2.2.2
  have a := thin #S low small
  have test : ∀ H L E A, Layers (profile ℓ) H L ℓ #(S \ C) E A →
      E + A ≤ profile ℓ #S - inner ℓ := by
    rw [card_sdiff_of_subset r.sub,r.card]
    rcases ord with rfl|rfl
    · exact a.1
    exact a.2
  have bound := r.reduce (by omega) ih test
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem liftBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (ord : ℓ=5 ∨ ℓ=7) (S : Finset V) (small : #S ≤ 33)
    (miss : ¬Occurs G S (ℓ+2))
    (previous : ∀ T ⊆ S, ¬Occurs G T ℓ → edges G T ≤ prior ℓ #T) :
    edges G S ≤ profile ℓ #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := extract bridgeTable small
    rw [bridgeTest,Bool.and_eq_true,decide_eq_true_eq] at line
    by_cases present : Occurs G S ℓ
    case neg =>
      apply (previous S (Subset.refl _) present).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.2
    by_cases low : 9 ≤ #S
    case neg =>
      have a := extract baseTable small
      rw [baseTest,if_pos (by omega),decide_eq_true_eq] at a
      apply ((bound_edges G S).trans a).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.1.trans line.1.2
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile ℓ #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      rw [if_neg (by omega)] at line
      simp only [Bool.and_eq_true,decide_eq_true_eq] at line
      have del : profile ℓ (#S-1)+4 ≤ profile ℓ #S := by
        rcases ord with rfl|rfl
        · exact line.2.1.1.1
        exact line.2.1.1.2.1
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=ℓ := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C ℓ :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply raiseRim r ord low small high _ (cat r ord)
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Thin.strictCard (sub.trans sdiff_subset) (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem finalCap (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (S : Finset V) (small : #S ≤ 33) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ seven #S := by
  have sevenUp := liftBound G cat (ℓ:=7) (Or.inr rfl) S small nine
  have fiveUp (T : Finset V) (ts : T ⊆ S) (noSeven : ¬ Occurs G T 7) :
      edges G T ≤ prior 7 #T := by
    have lift := liftBound G cat (ℓ:=5) (Or.inl rfl) T ((card_le_card ts).trans small) noSeven
    have prev (U : Finset V) (ut : U ⊆ T) (noFive : ¬ Occurs G U 5) :
        edges G U ≤ prior 5 #U := by
      have us := ut.trans ts
      have n7 : ¬ Occurs G U 7 := by
        rintro ⟨v,inj,m,a⟩
        exact noSeven ⟨v,inj,fun i => ut (m i),a⟩
      have n9 : ¬ Occurs G U 9 := by
        rintro ⟨v,inj,m,a⟩
        exact nine ⟨v,inj,fun i => us (m i),a⟩
      rw [prior,if_pos rfl]
      exact baseBound G U ((card_le_card us).trans small) noFive n7 n9 (fun A au => bip A (au.trans us))
    have pp := lift prev
    rw [prior,if_neg (by decide : ¬(7:Nat)=5)]
    rw [profile,if_pos rfl] at pp
    exact pp
  have pp := sevenUp fiveUp
  rw [profile,if_neg (by decide : ¬(7:Nat)=5)] at pp
  exact pp

end Erdos556.Nine.Gap

namespace Erdos556.Nine
open Finset SimpleGraph Gap Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem alignment (c : Coloring 33) (g : Color) (S : Finset (Vertex 33)) :
    Core.e c g (Detour.restrict S) = edges (c.colourGraph g) S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : Core.e c g (Detour.restrict ∅)=0 := by
      apply Core.freeEdges
      intro i hi
      have m := Core.mem_verts.mp hi
      simp [Detour.restrict] at m
    simp [e,edges]
  | @insert x S hx ih =>
    let G := c.colourGraph g
    have t := split_edges G (show {x} ⊆ insert x S by simp)
    have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
    have rem : insert x S \ {x}=S := by ext i;simp;grind
    rw [rem,one,sum_singleton,Nat.add_zero] at t
    rw [Blocks.insertEdges _ _ hx,ih]
    exact t.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem emptyCap {c : Coloring 33} {g : Color} {B L R : Core.Mask 33}
    (s : Setup c g B L R) (empty : Core.size B=0)
    (T : Finset (Vertex 33)) (no : ¬OddBlock.OddIn (c.colourGraph g) T) :
    edges (c.colourGraph g) T ≤ 4*#T := by
  obtain ⟨side,proper⟩ := OddBip.bipOfNoOdd _ no
  have good : Core.Bip c g (Detour.restrict T) := by
    refine ⟨side,?_⟩
    intro i j ne mi mj e
    exact proper i (of_decide_eq_true mi) j (of_decide_eq_true mj) ⟨ne,e⟩
  have h := s.opt.best _ good
  have b := s.bound
  have a := s.split
  rw [show Core.size L=0 by omega,Nat.zero_mul] at b
  unfold Core.phi at h
  rw [empty,Detour.sizeRestrict,alignment] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_nine_of_catalogue (cat : ∀ {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S C : Finset V} {ℓ : Nat},
    Rim G S C ℓ → (ℓ=5 ∨ ℓ=7) → (if ℓ=5 then 8 else 16) ≤ edges G C →
      ∃ k, Catalogue G S C ℓ k) : RamseyCycle 9 33 := by
  intro c
  by_contra avoid
  obtain ⟨g,B,L,R,s⟩ := setup c
  rcases Blocks.residual s avoid with empty|big
  · have miss : ¬Occurs (c.colourGraph g) univ 9 := by
      rintro ⟨v,inj,_,adj⟩
      exact avoid ⟨v,g,fun _ _ e => inj e,fun i => (adj i).2⟩
    have limit := finalCap (c.colourGraph g) (cat _) univ (by simp) miss
      (fun T _ => emptyCap s empty T)
    rw [card_univ,Fintype.card_fin,top,←alignment,
      show Detour.restrict univ=Core.whole 33 by funext i;simp [Detour.restrict,Core.whole]] at limit
    exact Nat.not_le_of_lt (show 175 < _ from s.dense) limit
  exact largeImpossible s avoid big

end Erdos556.Nine
end
