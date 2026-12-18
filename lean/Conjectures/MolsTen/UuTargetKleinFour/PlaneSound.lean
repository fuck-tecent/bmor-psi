import Conjectures.MolsTen.UuTargetKleinFour.Witness
import Conjectures.MolsTen.UuTargetKleinFour.Wheel
import Conjectures.MolsTen.UuTargetKleinFour.Indices

namespace KTen.Front

private theorem get_one_eq_zero {x i : Nat} (h : x.testBit i = false) : get x i 1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  change ((x >>> i) &&& 1).testBit j = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hj : j = 0
  · simp [hj,h]
  · have hz : (1:Nat).testBit j = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hu => hj (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu)
    simp [hz]

theorem unused (f t : Packed) (c : ColMap) (m : MMap)
    (hm : Middle (decode f) (readT t) c m) (a : Ax) (h : Mark) (d : Fin 2) :
    get (used (coord t a)) (index (m a h d)) 1 = 0 := by
  have hd (j : Mark) :
      ((1:Nat) <<< slot (coord t a) j.val).testBit (index (m a h d)) = false := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,read_slot]
    exact Nat.testBit_two_pow_of_ne fun e => hm.disj a h d j (index_inj e.symm)
  apply get_one_eq_zero
  change (((1 <<< slot (coord t a) 0) ||| (1 <<< slot (coord t a) 1)) |||
    ((1 <<< slot (coord t a) 2) ||| (1 <<< slot (coord t a) 3)) : Nat).testBit _ = false
  rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_or]
  have H (i : Nat) (hi : i < 4) : ((1 : Nat) <<< slot (coord t a) i).testBit (index (m a h d)) = false := hd ⟨i,hi⟩
  rw [H 0 (by decide),H 1 (by decide),H 2 (by decide),H 3 (by decide)]; rfl

private theorem tile_size (a : Ax) :
    ∀ t ∈ tiles (dir a), t < 2^144 := by fin_cases a <;> decide +kernel
private theorem tile_sep (a : Ax) :
    (tiles (dir a)).Pairwise (fun u v => u &&& v = 0) := by fin_cases a <;> decide +kernel

theorem plane_bit (u e p w q : Nat) (hp : p < 82) (hq : q < 144)
    (hw : w < 2^144) (hwq : w.testBit q = true)
    (he : (get u (82*e) (2^82 - 1)).testBit p = true) :
    (planeBit u e * w).testBit (p*144+q) = true := by
  let z := get u (82*e) (2^82-1)
  have hz : z < 2^143 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 2^82-1 < 2^143)
  have hs : (z * Gate.rep 143 82).testBit (p*144+0) = true := by
    rw [show p*144+0=p*143+p by omega, Gate.bit_mulrep _ _ _ hz _ _ hp (by omega)]
    exact he
  change ((Gate.rep 144 82 &&& (z * Gate.rep 143 82)) * w).testBit _ = true
  rw [← Nat.one_mul (Gate.rep 144 82)]
  apply Gate.mult_gate 144 82 p q 1 w _ 0 hp hq (by decide) (by simpa using hw) _ (by decide) hs
  intro y _ hy
  have h : 1 &&& y = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 0
    · simp [hi,hy]
    · have hz' : (1:Nat).testBit i = false := Bool.eq_false_iff.mpr fun h =>
        hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      rw [hz'];rfl
  rwa [h,Nat.one_mul]

theorem weave_bit (u r s x y p q : Nat) (hp : p < 82) (hq : q < 144)
    (ls : List Nat) (k i w : Nat) (hw : w < 2^144) (hi : ls[i]? = some w)
    (hwq : w.testBit q = true)
    (he : (get u (82 * canonical r s (subEdge x y (k+i))) (2^82-1)).testBit p = true) :
    (weave u r s x y ls k).testBit (p*144+q) = true := by
  induction ls generalizing i k with
  | nil => simp at hi
  | cons v vs ih =>
    rw [weave]
    change ((_ * v) ||| weave u r s x y vs (k+1)).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      simp at hi; subst v
      left
      exact plane_bit _ _ _ _ _ hp hq hw hwq he
    | succ i =>
      right
      apply ih (k+1) i (by simpa using hi)
      rwa [show k+1+i=k+i.succ by omega]

theorem blocked_hit (u x y q : Nat) (ls : List Nat) (k : Nat)
    (hb : (blocked u x y ls k).testBit q = true) :
    ∃ i v, ls[i]? = some v ∧ v.testBit q = true ∧ get u (subEdge x y (k+i)) 1 ≠ 0 := by
  induction ls generalizing k with
  | nil => simp [blocked] at hb
  | cons v vs ih =>
    rw [blocked] at hb
    have tail (ht : (blocked u x y vs (k+1)).testBit q = true) :
        ∃ i w, (v::vs)[i]? = some w ∧ w.testBit q = true ∧ get u (subEdge x y (k+i)) 1 ≠ 0 := by
      obtain ⟨i,w,hw,hq,hg⟩ := ih (k+1) ht
      exact ⟨i+1,w,by simpa using hw,hq,by rwa [show k+(i+1)=k+1+i by omega]⟩
    by_cases he : get u (subEdge x y k) 1 = 0
    · rw [he] at hb
      exact tail hb
    · have hh : Nat.beq (get u (subEdge x y k) 1) 0 = false := by
        change (_ == (0:Nat)) = false
        simpa
      rw [hh] at hb
      change (v ||| blocked u x y vs (k+1)).testBit q = true at hb
      rw [Nat.testBit_or,Bool.or_eq_true] at hb
      exact hb.elim (fun hv => ⟨0,v,rfl,hv,he⟩) tail

theorem tile_index (a : Ax) (i j u v q : Nat)
    (hi : (tiles (dir a))[i]? = some u) (hj : (tiles (dir a))[j]? = some v)
    (hu : u.testBit q = true) (hv : v.testBit q = true) : i = j := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  by_contra hc
  have hz : (tiles (dir a))[i] &&& (tiles (dir a))[j] = 0 := by
    rcases Nat.lt_or_gt_of_ne hc with lt|gt
    · exact List.pairwise_iff_getElem.mp (tile_sep a) i j li lj lt
    · rw [Nat.and_comm]
      exact List.pairwise_iff_getElem.mp (tile_sep a) j i lj li gt
  have h := congrArg (fun z : Nat => z.testBit q) hz
  simp [hu,hv] at h

def stripe (f t g : Packed) (a : Ax) (h : Mark) : Column :=
  makeColumn g.2.1 g.2.2 (coord f (a+1)) (coord f (a+2)) (tiles (dir a))
    (coord t a) h.val (wheel g.1)

def shadeMask (p : Column) (w i : Nat) : Nat :=
  p.2.1 &&& (p.1 >>> (144*codeAt w i))

theorem mark_mask (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (d : Fin 2) (q : Nat) (hq : q < 144) (hd : MarkHit f m a h d q) :
    (shadeMask (stripe f t g a h) (wire g (coord t a) (shade h d)) i).testBit q = true := by
  obtain ⟨j,u,_,hj,he,hu⟩ := hd
  let r := coord f (a+1)
  let s := coord f (a+2)
  let X := openSet r h.val
  let Y := openSet s h.val
  let U := used (coord t a)
  let L := tiles (dir a)
  let p := chosen g (coord t a) i (shade h d)
  have idx : subEdge X Y j = index (m a h d) := he
  have deny : (blocked U X Y L 0).testBit q = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨k,v,hk,hv,hg⟩ := blocked_hit _ _ _ _ _ _ hb
    rw [Nat.zero_add,← tile_index a j k u v q hj hk hu hv,idx] at hg
    exact hg (unused f t c m hm a h d)
  have hmem : (hits g.1 (index (key g (m a h d)))).testBit p = true := by
    apply hits_sound _ _ _ hw.shape (index_lt _) (hw.bound _)
    exact (hw.paints _ _).mp (hm.tint a h d)
  change (((2^144 - 1) ^^^ blocked U X Y L 0) &&&
    (weave (wheel g.1).2.2.1 g.2.1 g.2.2 X Y L 0 >>> (144*p))).testBit q = true
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hq,deny,
    Nat.testBit_shiftRight,Nat.mul_comm 144 p]
  change (weave _ _ _ _ _ _ _).testBit _ = true
  refine weave_bit _ _ _ _ _ _ _ (hw.bound _) hq _ _ j u
    (tile_size a u (List.mem_of_getElem? hj)) hj hu ?_
  rw [Nat.zero_add,idx,canon_index]
  exact hmem

private theorem square_mask (x y v k : Nat) (hv : v < 36) (hk : k < 2)
    (h : (x.testBit (v+36*k) = true ∧ y.testBit (v+36*k+72) = true) ∨
         (y.testBit (v+36*k) = true ∧ x.testBit (v+36*k+72) = true)) :
    let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
    ((b ||| (b >>> 36)) &&& 0xfffffffff).testBit v = true := by
  let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
  have hx : b.testBit (v+36*k) = true := by
    simp only [b,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Bool.or_eq_true,
      Bool.and_eq_true_iff,show 72+(v+36*k)=v+36*k+72 by omega]
    exact h.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
  change ((b ||| (b >>> 36)) &&& (2^36-1)).testBit v = true
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hv,Bool.and_true,
    Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  rcases Nat.eq_zero_or_pos k with he|he
  · left; simpa [he] using hx
  · right; rwa [show 36+v=v+36*k by omega]

theorem meet_square (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (square (stripe f t g a h) (stripe f t g a (h+3)).2.2 i).testBit v = true := by
  obtain ⟨k,hk,he⟩ := hit
  let w := wire g (coord t a)
  let p := stripe f t g a h
  have h0 (d : Fin 2) (q : Nat) (hq : q < 144) (h' : MarkHit f m a h d q) :=
    mark_mask f t g c m a i hw hm h d q hq h'
  apply square_mask (shadeMask p (w h) i) (shadeMask p (w (h+3)) i) v k hv hk
  rcases he with ⟨he,hf⟩ | ⟨he,hf⟩
  · exact .inl ⟨h0 0 _ (by omega) he,h0 1 _ (by omega) hf⟩
  · exact .inr ⟨h0 1 _ (by omega) he,h0 0 _ (by omega) hf⟩

theorem relation_mask (s : Mark → Column) (i : Nat) (h : Mark) (v : Nat) (hv : v < 36)
    (he : (square (s h) (s (h+3)).2.2 i).testBit v = true) :
    (relation (s 0) (s 1) (s 2) (s 3) i).testBit (36*h.val+v) = true := by
  change (square (s 0) (s 3).2.2 i ||| (square (s 1) (s 0).2.2 i <<< 36 |||
    (square (s 2) (s 1).2.2 i <<< 72 ||| square (s 3) (s 2).2.2 i <<< 108))).testBit _ = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  fin_cases h
  · left; change (square (s 0) (s 3).2.2 i).testBit (0+v) = true; rwa [Nat.zero_add]
  · right; left
    change (_ <<< 36 : Nat).testBit (36*1+v) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 36*1+v-36=v by omega]
    exact he
  · right; right; left
    change (_ <<< 72 : Nat).testBit (36*2+v) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 36*2+v-72=v by omega]
    exact he
  · right; right; right
    change (_ <<< 108 : Nat).testBit (36*3+v) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 36*3+v-108=v by omega]
    exact he

theorem relation_bound (a b c d : Column) (i : Nat) : relation a b c d i < 2^144 := by
  have aux (x : Column) (y : Nat) : square x y i < 2^36 :=
    Nat.lt_succ_of_le Nat.and_le_right
  have shift (x : Column) (y k : Nat) (hk : k ≤ 108) : square x y i <<< k < 2^144 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (aux x y) (Nat.two_pow_pos k))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.or_lt_two_pow (Nat.lt_trans (aux a d.2.2) (by decide))
    (Nat.or_lt_two_pow (shift _ _ 36 (by decide))
      (Nat.or_lt_two_pow (shift _ _ 72 (by decide)) (shift _ _ 108 (by decide))))

theorem nonvoid_of_live (v : Nat) (hv : ∀ h : Mark, ∃ u, u < 36 ∧ v.testBit (36*h.val+u) = true) :
    nonvoid v = true := by
  have h : (Gate.swar (Gate.rep 36 4) v).testBit 35 = true := by
    apply Gate.swar_bit 1 v 0 (by decide)
    intro r hr
    obtain ⟨u,hu,ht⟩ := hv ⟨r,hr⟩
    exact ⟨u,hu,by simpa [Nat.mul_comm r] using ht⟩
  change ((Gate.swar (Gate.rep 36 4) v &&& 2^35) == 2^35) = true
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h' : i=35
  · simp [h',h]
  · simp [Ne.symm h']

def front (f t g : Packed) (a : Ax) : List (Nat × Nat) :=
  pool (coord f (a+1)) (coord f (a+2)) (coord t a) (dir a) g.1 g.2.1 g.2.2

def entry (f t g : Packed) (a : Ax) (i : Nat) :=
  let s := stripe f t g a
  relation (s 0) (s 1) (s 2) (s 3) i

theorem entry_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (entry f t g a i).testBit (36*h.val+v) = true :=
  relation_mask (stripe f t g a) i h v hv (meet_square _ _ _ _ _ _ _ hw hm _ _ hv hit)

theorem table_bound (a b c d : Column) : ∀ v ∈ (table a b c d).map Prod.snd, v < 2^144 := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hz
  change (bif nonvoid (relation a b c d i) then some (i,relation a b c d i) else none) = some z at hi
  cases h : nonvoid (relation a b c d i) <;> simp [h] at hi
  subst z; exact relation_bound a b c d i

theorem front_bound (f t g : Packed) (a : Ax) :
    ∀ v ∈ (front f t g a).map Prod.snd, v < 2^144 :=
  table_bound (stripe f t g a 0) (stripe f t g a 1) (stripe f t g a 2) (stripe f t g a 3)

theorem front_mem (f t g : Packed) (a : Ax) (d : Edge → Nat) (i : Nat)
    (hw : Witness g (coord t a) i d) (hl : nonvoid (entry f t g a i) = true) :
    (i,entry f t g a i) ∈ front f t g a := by
  let s := stripe f t g a
  change (i,entry _ _ _ _ _) ∈ table (s 0) (s 1) (s 2) (s 3)
  apply List.mem_filterMap.mpr
  refine ⟨i,?_,?_⟩
  · have hsmall (h : Mark) (j : Nat) (hj : j < 224) : codeAt (s h).2.2 j < 82 := by
      apply links_small g.1 (canonical g.2.1 g.2.2 (slot (coord t a) h.val)) j hw.shape _ hj
      rw [read_slot,canon_index]
      exact index_lt _
    have hn (x y : Mark) (hxy : x ≠ y) : codeAt (s x).2.2 i ≠ codeAt (s y).2.2 i :=
      fun h => hxy (hw.inject h)
    exact indices_mem _ _ _ _ _ hw.count (hsmall 0) (hsmall 1) (hsmall 2) (hsmall 3)
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide))
      (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 2 3 (by decide))
  · change (bif nonvoid (entry f t g a i) then some (i,entry f t g a i) else none) = _
    rw [hl];rfl

end KTen.Front
