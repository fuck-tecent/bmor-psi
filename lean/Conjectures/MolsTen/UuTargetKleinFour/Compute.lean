import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula
import Conjectures.MolsTen.UuTargetKleinFour.Verify

namespace KTen.Batch

def graphs (w : Packed) : Ax → Packed :=
  ![iso w.2.1 w.2.2, iso w.2.2 w.1, iso w.1 w.2.1]

def run (w : Packed) : Bool :=
  let f := farPack w
  let g := graphs w
  (tops f).all fun t => Front.checkTop f t g

def cut (i j pos width : Nat) : Bool :=
  (((farBatchIds i j).drop pos).take width).all run

def rest (i j pos : Nat) : Bool :=
  ((farBatchIds i j).drop pos).all run

def many (i a n : Nat) : Bool :=
  (List.range' a n).all fun j => rest i j 0

def Rows (i a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → rest i j 0 = true

theorem bind {i j p n : Nat} (h : cut i j p n = true) (t : rest i j (p+n) = true) :
    rest i j p = true := by
  have hm := List.take_append_drop n ((farBatchIds i j).drop p)
  have he := congrArg (fun z : List Packed => z.all run) hm
  change ((((farBatchIds i j).drop p).take n) ++ (((farBatchIds i j).drop p).drop n)).all run =
    ((farBatchIds i j).drop p).all run at he
  rw [List.all_append, List.drop_drop] at he
  unfold cut at h
  unfold rest at t ⊢
  rw [← he,h,t]
  rfl

theorem single {i j : Nat} (h : rest i j 0 = true) : Rows i j (j+1) := by
  intro r hr hs
  rw [show r = j by omega]
  exact h

theorem block {i a n : Nat} (h : many i a n = true) : Rows i a (a+n) := by
  intro j hj hk
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨hj,hk⟩)

theorem join {i a b c : Nat} (h : Rows i a b) (g : Rows i b c) : Rows i a c := by
  intro j ha hc
  rcases Nat.lt_or_ge j b with hb|hb
  · exact h j ha hb
  · exact g j hb hc

def Group (i : Nat) : Prop := Rows i 0 (farRows i)

theorem group {i n : Nat} (nRows : farRows i = n) (h : Rows i 0 n) : Group i := by
  unfold Group
  rwa [nRows]

theorem blank {i : Nat} (e : farRows i = 0) : Group i := by
  intro j _ hj
  omega

def Region (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → Group i

theorem reg {i : Nat} (h : Group i) : Region i (i+1) := by
  intro j ha hb
  rw [show j=i by omega]
  exact h

theorem union {a b c : Nat} (h : Region a b) (g : Region b c) : Region a c := by
  intro i ha hc
  rcases Nat.lt_or_ge i b with hb|hb
  · exact h i ha hb
  · exact g i hb hc

theorem total : farCount = 131 := by decide +kernel

theorem done (h : Region 0 131) (i j : Nat) (hi : i < farCount) (hj : j < farRows i)
    (w : Packed) (hw : w ∈ farBatchIds i j) : run w = true := by
  rw [total] at hi
  have h0 := h i (Nat.zero_le _) hi j (Nat.zero_le _) hj
  unfold rest at h0
  rw [List.drop_zero] at h0
  exact List.all_eq_true.mp h0 w hw

end KTen.Batch

