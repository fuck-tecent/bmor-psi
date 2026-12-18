import Conjectures.MolsTen.UuTargetKleinFour.Staged
import Conjectures.MolsTen.UuTargetKleinFour.Sparse
import Conjectures.MolsTen.UuTargetKleinFour.CarrierFormula
import Conjectures.MolsTen.UuTargetKleinFour.Screen
import Conjectures.MolsTen.UuTargetKleinFour.Recolor
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen.Front.Quick

-- Invert the column permutation, retaining six as the marker for an empty row.
def direct (s i : Nat) : Nat := Nat.mod (cell3 s i) 6
def stamp (s i : Nat) := Nat.shiftLeft i (Nat.mul 3 (direct s i))
def revMap (s : Nat) :=
  Nat.lor (Nat.lor (stamp s 1) (stamp s 2))
    (Nat.lor (Nat.lor (stamp s 3) (stamp s 4)) (Nat.lor (stamp s 5) (Nat.shiftLeft 6 18)))

-- For every matching, the six consecutive digits give the columns of its rows.
def dTable (k : Nat) :=
  bif Nat.beq k 0 then 0xdb6db6db608bb102ec283b110ec688b0235c40d70a15c44570aa1c46871521c60d51915406b508ad414b50d0d466851d21408cad032b284ad112b2a0ad182b08d8d03632858d11632a88d1a235488c19532254c1b1322c4c53133444cd81360ca9912a063a888ea660a98362645881ae222b8852e2343899a2274888195a225681b1a22c68531a34468d81a684a428e9423a5a829685842ae142b8550e16a8842959425642b1942c65511956065895162c45d11116345d811 else
  bif Nat.beq k 1 then 0xdb6db6db608b9502e52839510e568195a22508c75031d28475111d0a175085d2a075181d60c5591150635488d562155981508bb102ec283b110ec681b1a22c0a9710a5c54170aa1c46871521c06b508ad414b50d0d462951d05466851d21408cad032b284ad112b0a1ad086b2a0ad182b0a98d0a635418caa234688d522306c4c8b1314c4cd1131614cd81360ca9912a063a888ea621a9982a06b888ae214b88d0e262989d06266889d22206c688b1a14c68d11a16168d81a else
  bif Nat.beq k 2 then 0x539484e508b9502e52839510e565095a22505474851d08c75031d28475111d2a075181d60c5591150635488d56605414ec213b022ec40bb0a0ec443b1942c688b0155c21570235c40d70a15c44570d41c5487183546455052d434351d214054ac852b08cad032b284ad112b2a0ad182b0558c856308d8d03632858d11633508d52230654c895314c4cd1133604d8529684a428e9423a5a82961585a1611538550e175084295942564551954465581962545d11116345d811 else 0xdb6db6db64c195a0654c895a22508c75031d28475111d0a175085d2a075181d0cc5583152c45591150e15588552e05598154c1b1a06c4c8b1a22c08d71035c28571115c0a9710a5c2a8711a1c0cd5183542c55191540e9518a542e8519a1408cad032b284ad112b0a1ad086b2a0ad182b08d8d03632858d11630a98d0a632a88d1a230654c895306c4c8b130cca9832a2c4a9912a0e1a9886a2e0a9982a0cd8983622c58991620e9898a622e8899a2206568895a06c688b1a

-- Start the row with six absent values, then paint each of its four colors.
def fastDist (m p x : Nat) := Nat.mul 3 (cell3 m (cell3 p x))
def fastDraw (m p q r s x : Nat) :=
  Nat.land 262143 (Nat.xor 0x24924 (Nat.lor
    (Nat.lor (Nat.shiftLeft 4 (fastDist m p x)) (Nat.shiftLeft 5 (fastDist m q x)))
    (Nat.lor (Nat.shiftLeft 6 (fastDist m r x)) (Nat.shiftLeft 7 (fastDist m s x)))))

def quick (g : Packed) (t i : Nat) :=
  let row := g.2.1
  let col := revMap g.2.2
  let m := fun h => Nat.shiftRight (dTable g.1) (Nat.mul 18 (chosen g t i h))
  Gate.packD 18 ((List.range 6).map fun x =>
    fastDraw col (m 0) (m 1) (m 2) (m 3) (direct row x))

private theorem cell_bit (w i q : Nat) :
    (cell3 w i).testBit q = (decide (q < 3) && w.testBit (3*i+q)) := by
  change ((w >>> (3*i)) &&& (2^3-1)).testBit q = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_comm]

private theorem cell_or (w z i : Nat) :
    cell3 (Nat.lor w z) i = cell3 w i ||| cell3 z i := by
  apply Nat.eq_of_testBit_eq
  intro q
  change (cell3 (w ||| z) i).testBit q = _
  rw [cell_bit,Nat.testBit_or,Nat.testBit_or,cell_bit,cell_bit]
  by_cases h : q < 3 <;> simp [h]

private theorem cell_xor (w z i : Nat) :
    cell3 (Nat.xor w z) i = cell3 w i ^^^ cell3 z i := by
  apply Nat.eq_of_testBit_eq
  intro q
  change (cell3 (w ^^^ z) i).testBit q = _
  rw [cell_bit,Nat.testBit_xor,Nat.testBit_xor,cell_bit,cell_bit]
  by_cases h : q < 3 <;> simp [h]

private theorem cell_move (v i j : Nat) (hv : v < 8) :
    cell3 (Nat.shiftLeft v (3*i)) j = if i = j then v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  change (cell3 (v <<< (3*i)) j).testBit q = _
  rw [cell_bit,Nat.testBit_shiftLeft]
  by_cases hq : q < 3
  · rcases Nat.lt_trichotomy i j with h|rfl|h
    · have hu : v < 2^(3*j+q-3*i) :=
        Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 3 ≤ 3*j+q-3*i))
      simp [Nat.testBit_lt_two_pow hu,Nat.ne_of_lt h]
    · simp [hq]
    · simp [show ¬ (3*i ≤ 3*j+q) by omega,Nat.ne_of_gt h]
  · have hu : v < 2^q := Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 3 ≤ q))
    split <;> simp [hq,Nat.testBit_lt_two_pow hu]

private theorem cell_cut (v : Nat) (i : Un) :
    cell3 (Nat.land 262143 v) i.val = cell3 v i.val := by
  apply Nat.eq_of_testBit_eq
  intro q
  change (cell3 ((2^18-1) &&& v) i.val).testBit _ = _
  rw [cell_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one,cell_bit]
  by_cases hq : q < 3
  · simp [hq,show 3*i.val+q < 18 by omega]
  · simp [hq]

private theorem rev_of (s : Nat) (hs : Function.Injective (remap s)) (y : Un) :
    cell3 (revMap s) (remap s y).val = y.val := by
  have h (i : Nat) (hi : i < 6) : cell3 (stamp s i) (remap s y).val =
      if i = y.val then i else 0 := by
    change cell3 (Nat.shiftLeft i (3*(remap s ⟨i,hi⟩).val)) _ = _
    have he : (remap s ⟨i,hi⟩).val = (remap s y).val ↔ i = y.val :=
      ⟨fun ht => congrArg Fin.val (hs (Fin.ext ht)),fun ht => congrArg Fin.val
        (congrArg (remap s) (show (⟨i,hi⟩ : Un) = y from Fin.ext ht))⟩
    rw [cell_move i (remap s ⟨i,hi⟩).val (remap s y).val (by omega)]
    simp only [he]
  have hu : cell3 (Nat.shiftLeft 6 18) (remap s y).val = 0 := by
    rw [cell_move 6 6 _ (by decide),ite_eq_right (by omega)]
  unfold revMap
  simp only [cell_or,hu,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  fin_cases y <;> decide

private theorem rev_six (s : Nat) : cell3 (revMap s) 6 = 6 := by
  have h (i : Nat) (hi : i < 6) : cell3 (stamp s i) 6 = 0 := by
    change cell3 (Nat.shiftLeft i (3*(remap s ⟨i,hi⟩).val)) _ = _
    rw [cell_move i (remap s ⟨i,hi⟩).val 6 (by omega),ite_eq_right (by omega)]
  unfold revMap
  simp only [cell_or,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  rfl

private theorem inv_eq (s : Nat) (hs : Function.Bijective (remap s)) (y : Un)
    (p : Nat) (hp : p ≤ 6) : cell3 (revMap s) p = y.val ↔ p = (remap s y).val := by
  rcases Nat.lt_or_eq_of_le hp with h|rfl
  · obtain ⟨z,hz⟩ := hs.surjective ⟨p,h⟩
    have hf : (remap s z).val = p := congrArg Fin.val hz
    rw [← hf,rev_of s hs.injective z]
    exact ⟨fun ht => congrArg Fin.val (congrArg (remap s) (show z=y from Fin.ext ht)),
      fun ht => congrArg Fin.val (hs.injective (Fin.ext ht))⟩
  · rw [rev_six]; omega

def point (k p x : Nat) := cell3 (Nat.shiftRight (dTable k) (18*p)) x

set_option maxRecDepth 12288 in
set_option maxHeartbeats 100000000 in
private theorem pm_rows : ∀ (k : Fin 4) (p : Fin 82) (x : Un),
    point k.val p.val x.val ≤ 6 ∧
    get (pm k.val p.val) (6*x.val) 63 =
      if point k.val p.val x.val = 6 then 0 else 2 ^ point k.val p.val x.val := by
  decide +kernel

private theorem pm_field (k p : Nat) (hk : k < 4) (hp : p < 82) (x y : Un) :
    (pm k p).testBit (6*x.val+y.val) = true ↔ point k p x.val = y.val := by
  have he : get (pm k p) (6*x.val) 63 =
      if point k p x.val = 6 then 0 else 2 ^ point k p x.val :=
    (pm_rows ⟨k,hk⟩ ⟨p,hp⟩ x).2
  have hh := congrArg (fun n : Nat => n.testBit y.val) he
  change ((pm k p >>> (6*x.val)) &&& (2^6-1)).testBit y.val =
    (if point k p x.val = 6 then 0 else 2 ^ point k p x.val).testBit y.val at hh
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt,Bool.and_true] at hh
  rw [hh]
  split
  · simp; omega
  · simp [Nat.testBit_two_pow]

def laneAt (g : Packed) (t i : Nat) (m : Mark) :=
  Nat.shiftRight (dTable g.1) (Nat.mul 18 (chosen g t i m))

def blockAt (g : Packed) (t i : Nat) (m : Mark) (x : Un) :=
  Nat.shiftLeft (4+m.val) (fastDist (revMap g.2.2) (laneAt g t i m) (direct g.2.1 x.val))

private theorem block_eq (g : Packed) (t i : Nat) (c : Edge → Nat)
    (hw : Witness g t i c) (hs : Function.Bijective (remap g.2.2))
    (m : Mark) (e : Edge) :
    cell3 (blockAt g t i m e.1) e.2.val = if c e = m.val then 4+m.val else 0 := by
  let p := chosen g t i m
  let x := remap g.2.1 e.1
  let y := remap g.2.2 e.2
  let u := point g.1 p x.val
  have hu : u ≤ 6 := (pm_rows ⟨g.1,hw.shape⟩ ⟨p,hw.bound m⟩ x).1
  have ha : c e = m.val ↔ u = y.val :=
    (hw.paints m e).trans (pm_field g.1 p hw.shape (hw.bound m) x y)
  change cell3 (Nat.shiftLeft (4+m.val) (3*cell3 (revMap g.2.2) u)) e.2.val = _
  rw [cell_move _ _ _ (by omega)]
  simp only [inv_eq _ hs e.2 u hu,ha,y]

private theorem score : ∀ n : Fin 5,
    (4 ^^^ (((if n.val = 0 then 4 else 0) ||| (if n.val = 1 then 5 else 0)) |||
      ((if n.val = 2 then 6 else 0) ||| (if n.val = 3 then 7 else 0))) : Nat) = n.val := by decide

def paintRow (g : Packed) (t i x : Nat) :=
  let m := laneAt g t i
  fastDraw (revMap g.2.2) (m 0) (m 1) (m 2) (m 3) (direct g.2.1 x)

private theorem paint_eq (g : Packed) (t i : Nat) (c : Edge → Nat)
    (hw : Witness g t i c) (hs : Function.Bijective (remap g.2.2)) (e : Edge) :
    cell3 (paintRow g t i e.1.val) e.2.val = c e := by
  let q (h : Mark) := blockAt g t i h e.1
  have h (m : Mark) : cell3 (q m) e.2.val = if c e = m.val then 4+m.val else 0 :=
    block_eq g t i c hw hs m e
  have hbase : cell3 0x24924 e.2.val = 4 := by
    have aux : ∀ j : Un, cell3 0x24924 j.val = 4 := by decide
    exact aux _
  change cell3 (Nat.land 262143 (Nat.xor 0x24924
    (Nat.lor (Nat.lor (q 0) (q 1)) (Nat.lor (q 2) (q 3))))) e.2.val = _
  rw [cell_cut,cell_xor,hbase,cell_or,cell_or,cell_or,h 0,h 1,h 2,h 3]
  exact score ⟨c e,Nat.lt_of_le_of_lt (hw.colorBound e) (by decide)⟩

theorem quick_sound (g : Packed) (t i : Nat) (c : Edge → Nat)
    (hw : Witness g t i c) (hs : Function.Bijective (remap g.2.2)) : edgeAt (quick g t i) = c := by
  funext e
  let f := paintRow g t i
  have hm : ∀ w ∈ (List.range 6).map f, w < 2^18 := by
    intro w h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide : 262143 < 2^18)
  have hx : ((List.range 6).map f)[e.1.val]? = some (f e.1.val) := by simp
  rw [← paint_eq g t i c hw hs e]
  change cell3 (Gate.packD 18 ((List.range 6).map f)) (6*e.1.val+e.2.val) = cell3 (f e.1.val) e.2.val
  apply Nat.eq_of_testBit_eq
  intro q
  rw [cell_bit,cell_bit]
  by_cases hq : q < 3
  · rw [show 3*(6*e.1.val+e.2.val)+q=e.1.val*18+(3*e.2.val+q) by omega,
      Gate.pack_bit 18 hm hx (3*e.2.val+q) (by omega)]
  · simp [hq]

end KTen.Front.Quick

namespace KTen.Front

def poolAt (f t : Packed) (graphs : Ax → Packed) (a : Ax) : List (Nat × Nat) :=
  let g := graphs a
  Carrier.poolF (coord f (a+1)) (coord f (a+2)) (coord t a) (dir a) g.1 g.2.1 g.2.2

def fromPool (g : Packed) (t : Nat) (ps : List (Nat × Nat)) (i : Nat) : Nat :=
  Quick.quick g t (ps[i]?.getD (0,0)).1

def relAt (ps : List (Nat × Nat)) (i : Nat) : Nat := ((ps.map Prod.snd)[i]?).getD 0

def inspectAt (f t : Packed) (g0 g1 g2 : Packed) (xs ys zs : List (Nat × Nat)) (u : Packed) : Bool :=
  RunnerS.close f t (fromPool g0 t.1 xs u.1, fromPool g1 t.2.1 ys u.2.1,
    fromPool g2 t.2.2 zs u.2.2) (relAt xs u.1,relAt ys u.2.1,relAt zs u.2.2)

def checkTop (f t : Packed) (graphs : Ax → Packed) : Bool :=
  let xs := poolAt f t graphs 0
  let ys := poolAt f t graphs 1
  let zs := poolAt f t graphs 2
  Fast.staged (xs.map Prod.snd) (ys.map Prod.snd) (zs.map Prod.snd)
    (inspectAt f t (graphs 0) (graphs 1) (graphs 2) xs ys zs)

end KTen.Front
