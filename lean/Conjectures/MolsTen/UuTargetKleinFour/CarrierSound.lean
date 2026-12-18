import Conjectures.MolsTen.UuTargetKleinFour.PlaneSound
import Conjectures.MolsTen.UuTargetKleinFour.CarrierTable

namespace KTen.Front.Carrier

private theorem elt_lt (k e i : Nat) (he : e < 36) : pmElt k e i < 2^144 := by
  unfold pmElt
  dsimp only
  cases h : (pm k (codeAt (links k e) i)).testBit e with
  | false => exact Nat.two_pow_pos _
  | true =>
    apply Nat.xor_lt_two_pow
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 0xfffffffff < 2^144)
    · change (1:Nat) <<< e < _
      rw [Nat.shiftLeft_eq,Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (by omega)

theorem row_bit (k e i j : Nat) (hk : k < 4) (he : e < 36) (hi : i < 224) (hj : j < 36) :
    ((carrier k).getD e 0).testBit (144*i+j) = true ↔
      let w := pm k (codeAt (links k e) i)
      w.testBit e = true ∧ w.testBit j = true ∧ j ≠ e := by
  have hz : ∀ z ∈ (List.range 224).map (pmElt k e), z < 2^144 := by
    intro z h
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    exact elt_lt k e n he
  have h : ((List.range 224).map (pmElt k e))[i]? = some (pmElt k e i) := by simp [hi]
  rw [row_eq k e hk he,wordRow,Nat.mul_comm 144 i,Gate.pack_bit _ hz h j (by omega)]
  let w := pm k (codeAt (links k e) i)
  change (bif w.testBit e then w ^^^ (1 <<< e) else 0).testBit j = true ↔
    w.testBit e = true ∧ w.testBit j = true ∧ j ≠ e
  cases ha : w.testBit e with
  | false => simp
  | true =>
    simp only [Bool.cond_true,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    by_cases h : j = e
    · subst j; simp [ha]
    · simp [h,Ne.symm h]

def label (g : Packed) (t : Nat) (h : Mark) := canonical g.2.1 g.2.2 (slot t h.val)
def stripeC (g : Packed) (t : Nat) (h : Mark) := (carrier g.1).getD (label g t h) 0

private theorem label_eq (g t : Packed) (a : Ax) (h : Mark) :
    label g (coord t a) h = index (key g (readT t a h)) := by
  rw [label,read_slot,canon_index]

theorem row_spec (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (h : Mark) (e : Edge) :
    (stripeC g (coord t a) h).testBit (144*i+index (key g e)) = true ↔
      c a e = h.val ∧ e ≠ readT t a h := by
  have hi : Function.Injective (fun p => index (key g p)) := by
    intro p q he
    have hk : key g p = key g q := index_inj he
    exact Prod.ext (hg.rows.injective (congrArg Prod.fst hk))
      (hg.cols.injective (congrArg Prod.snd hk))
  have hz : label g (coord t a) h < 36 := by rw [label_eq]; exact index_lt _
  unfold stripeC
  rw [row_bit _ _ _ _ hw.shape hz hw.count (index_lt _)]
  change ((pm g.1 (chosen g (coord t a) i h)).testBit (label g (coord t a) h) = true ∧
    (pm g.1 (chosen g (coord t a) i h)).testBit (index (key g e)) = true ∧
    index (key g e) ≠ label g (coord t a) h) ↔ _
  rw [label_eq,← hw.paints,← hw.paints,hp.tint]
  have hz' : index (key g e) = index (key g (readT t a h)) ↔ e = readT t a h := hi.eq_iff
  simp [Ne,hz']

private theorem marker (i j : Nat) (hi : i < 224) (hj : j < 144) :
    (Gate.rep 144 224).testBit (144*i+j) = decide (j = 0) := by
  rw [Nat.mul_comm 144 i, ← Nat.one_mul (Gate.rep 144 224),
    Gate.bit_mulrep 144 224 1 (by decide) i j hi hj]
  change ((2:Nat)^0).testBit j = _
  simp only [Nat.testBit_two_pow,eq_comm]

private theorem marker0 (i : Nat) (hi : i < 224) :
    (Gate.rep 144 224).testBit (144*i) = true :=
  marker i 0 hi (by decide)

private theorem pair_pass (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (h j : Mark) (hne : h ≠ j) :
    ((stripeC g (coord t a) h) >>> (label g (coord t a) j)).testBit (144*i) = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  rw [Nat.testBit_shiftRight,Nat.add_comm,label_eq] at hn
  have he := ((row_spec f t g c a i hw hp hg h (readT t a j)).mp hn).1
  rw [hp.tint] at he
  exact hne (Fin.ext he.symm)

def valid (g : Packed) (t : Nat) :=
  let e := label g t
  let s := stripeC g t
  decidePairs (s 0) (s 1) (s 2) (e 1) (e 2) (e 3)

private theorem valid_at (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g) :
    (valid g (coord t a)).testBit (144*i) = true := by
  let m := Gate.rep 144 224
  let e := label g (coord t a)
  let s := stripeC g (coord t a)
  change (m ^^^ (m &&&
    ((((s 0 >>> e 1) ||| (s 0 >>> e 2)) ||| ((s 0 >>> e 3) ||| (s 1 >>> e 2))) |||
       ((s 1 >>> e 3) ||| (s 2 >>> e 3))))).testBit _ = true
  have h (u v : Mark) (hn : u ≠ v) : (s u >>> e v).testBit (144*i) = false :=
    pair_pass f t g c a i hw hp hg u v hn
  have hm : m.testBit (144*i) = true := marker0 i hw.count
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,hm,
    h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),h 1 2 (by decide),
    h 1 3 (by decide),h 2 3 (by decide)]
  rfl

private theorem markers_only (g : Packed) (t i j : Nat) (hi : i < 224)
    (hj : j ≤ 144*i) (hv : (valid g t).testBit j = true) :
    ∃ u, j = 144*u := by
  have h : (Gate.rep 144 224).testBit j = true := by
    let e := label g t
    let s := stripeC g t
    let p := ((s 0 >>> e 1) ||| (s 0 >>> e 2)) ||| ((s 0 >>> e 3) ||| (s 1 >>> e 2))
    let q := (s 1 >>> e 3) ||| (s 2 >>> e 3)
    change (Gate.rep 144 224 ^^^ (Gate.rep 144 224 &&& (p ||| q))).testBit j = true at hv
    rw [Nat.testBit_xor,Nat.testBit_and] at hv
    cases h : (Gate.rep 144 224).testBit j
    · rw [h] at hv; contradiction
    · rfl
  let u := j / 144
  let r := j % 144
  have he : j = 144*u+r := by dsimp [u,r]; omega
  have hu : u < 224 := by dsimp [u]; omega
  have hr : r < 144 := by dsimp [r]; omega
  rw [he,marker u r hu hr] at h
  exact ⟨u,by rw [he,of_decide_eq_true h,Nat.add_zero]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem power_locate : ∀ i : Fin 224, locateM (1 <<< (144*i.val)) = i.val := by decide +kernel

private theorem gather_aux (code gas z i : Nat) (hi : i < 224)
    (ht : z.testBit (144*i) = true)
    (hs : ∀ j, j ≤ 144*i → z.testBit j = true →
       ∃ u, 224 ≤ u+gas ∧ j = 144*u) :
    (i,get code (144*i) (2^144-1)) ∈ gatherM code gas z := by
  induction gas generalizing z with
  | zero =>
    obtain ⟨u,hu,he⟩ := hs _ (Nat.le_refl _) ht
    omega
  | succ n ih =>
    have hn : z ≠ 0 := by intro e; simp [e] at ht
    have hbe : Nat.beq z 0 = false := by
      cases z with
      | zero => contradiction
      | succ z => rfl
    have hex : ∃ k, z.testBit k = true := ⟨144*i,ht⟩
    let k := Nat.find hex
    have hk : z.testBit k = true := Nat.find_spec hex
    have hki : k ≤ 144*i := Nat.find_min' hex ht
    obtain ⟨u,hu,hku⟩ := hs k hki hk
    obtain ⟨hr,hq⟩ := MaskProof.peel z k hk (fun _ h => Nat.find_min hex h)
    rw [gatherM,hbe,Bool.cond_false]
    let w := locateM (z ^^^ (z &&& (z-1)))
    change _ ∈ (w,get code (144*w) (2^144-1)) :: gatherM code n (z &&& (z-1))
    rw [List.mem_cons]
    by_cases h : k = 144*i
    · left
      have hloc : locateM (1 <<< (144*i)) = i := power_locate ⟨i,hi⟩
      rw [Nat.shiftLeft_eq,Nat.one_mul] at hloc
      unfold w
      rw [hq,h,hloc]
    · right
      apply ih
      · rw [hr,ht]
        simp [show k < 144*i by omega]
      · intro j hj hv
        rw [hr,Bool.and_eq_true_iff] at hv
        have hkj := of_decide_eq_true hv.1
        obtain ⟨v,_,he⟩ := hs j hj hv.2
        exact ⟨v,by omega,he⟩

theorem gather_mem (code z i : Nat) (hi : i < 224)
    (hv : z.testBit (144*i) = true)
    (hs : ∀ j, j ≤ 144*i → z.testBit j = true → ∃ u, j = 144*u) :
    (i,get code (144*i) (2^144-1)) ∈ gatherM code 224 z := by
  refine gather_aux code 224 z i hi hv ?_
  intro j hj hz
  obtain ⟨u,he⟩ := hs j hj hz
  exact ⟨u,by omega,he⟩

private theorem gather_small (code gas z : Nat) :
    ∀ v ∈ (gatherM code gas z).map Prod.snd, v < 2^144 := by
  induction gas generalizing z with
  | zero => simp [gatherM]
  | succ n ih =>
    rw [gatherM]
    cases hz : Nat.beq z 0 with
    | true => simp
    | false =>
      let t := z &&& (z-1)
      let w := locateM (z ^^^ t)
      change ∀ v ∈ ((w,get code (144*w) (2^144-1)) :: gatherM code n t).map Prod.snd, v < 2^144
      intro v h
      rw [List.map_cons,List.mem_cons] at h
      rcases h with rfl|h
      · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 2^144-1 < 2^144)
      · exact ih t v h

theorem gather_bound (code z : Nat) :
    ∀ v ∈ (gatherM code 224 z).map Prod.snd, v < 2^144 :=
  gather_small code 224 z

private theorem lane (z e i q w : Nat) (hi : i < 224) (hq : q < 144)
    (hw : w < 2^144) (hwq : w.testBit q = true)
    (he : z.testBit (144*i+e) = true) :
    (scatter z e * w).testBit (144*i+q) = true := by
  have hs : (z >>> e).testBit (i*144+0) = true := by
    rw [Nat.testBit_shiftRight,Nat.add_zero,Nat.add_comm e,Nat.mul_comm i]
    exact he
  change ((Gate.rep 144 224 &&& (z >>> e)) * w).testBit _ = true
  rw [Nat.mul_comm 144 i,← Nat.one_mul (Gate.rep 144 224)]
  apply Gate.mult_gate 144 224 i q 1 w _ 0 hi hq (by decide) (by simpa using hw) _ (by decide) hs
  intro y _ hy
  have h : 1 &&& y = 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j = 0
    · simp [hj,hy]
    · have hz : (1:Nat).testBit j = false := Bool.eq_false_iff.mpr fun h =>
        hj (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      rw [hz]; rfl
  rwa [h,Nat.one_mul]

def chunk (pad u : Nat) := if u = 0 then pad else Nat.shiftRight pad (1152*u)
def tile (pad v : Nat) := if v = 0 then Nat.land pad (2^144-1) else get pad (144*v) (2^144-1)

private theorem tile_match : ∀ (a : Ax) (j : Fin 16),
    (tiles (dir a))[j.val]? = some (tile (chunk (pads (dir a)) (j.val / 4)) (j.val % 4)) := by
  decide +kernel

private theorem tile_lt (p v : Nat) : tile p v < 2^144 := by
  unfold tile
  split <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 2^144-1 < 2^144)

private theorem near_ok : ∀ (x y : Un) (i : Mark),
    cell3 (get near (12*ix x.val y.val) 4095) i.val < 6 := by decide +kernel

private theorem open_ok (u h i : Nat) (hi : i < 4) : cell3 (openSet u h) i < 6 := by
  have H (x y : Nat) : cell3 (get near (12*ix (x % 6) (y % 6)) 4095) i < 6 :=
    near_ok (Fin.ofNat 6 x) (Fin.ofNat 6 y) ⟨i,hi⟩
  unfold openSet
  dsimp only
  exact H _ _

private theorem edge_code (r s x y h j : Nat) (hj : j < 16) :
    rowDig r (openSet x h) (j/4) + colDig s (openSet y h) (j % 4) =
      canonical r s (box x y h j) := by
  let u := cell3 (openSet x h) (j/4)
  let v := cell3 (openSet y h) (j % 4)
  have hu : u < 6 := open_ok x h (j/4) (by omega)
  have hv : v < 6 := open_ok y h (j % 4) (by omega)
  change ix ((cell3 r u) % 6) ((cell3 s v) % 6) =
    ix ((cell3 r (((6*u+v)/6) % 6)) % 6) ((cell3 s ((6*u+v) % 6)) % 6)
  rw [show ((6*u+v)/6) % 6 = u by omega, show (6*u+v) % 6 = v by omega]

private theorem row_promote (word u s y v pad q : Nat) (hv : v < 4)
    (hb : (scatter word (u + colDig s y v) * tile pad v).testBit q = true) :
    (paintRow word u (colDig s y 0) (colDig s y 1) (colDig s y 2) (colDig s y 3) pad).testBit q = true := by
  unfold paintRow
  change ((_ ||| _) ||| (_ ||| _) : Nat).testBit q = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  rcases show v=0 ∨ v=1 ∨ v=2 ∨ v=3 by omega with rfl|rfl|rfl|rfl
  · exact .inl (.inl hb)
  · exact .inl (.inr hb)
  · exact .inr (.inl hb)
  · exact .inr (.inr hb)

private theorem weave_promote (word r s x y u v pad q : Nat) (hu : u < 4) (hv : v < 4)
    (hb : (scatter word (rowDig r x u + colDig s y v) * tile (chunk pad u) v).testBit q = true) :
    (weaveB word r s x y pad).testBit q = true := by
  have h := row_promote word (rowDig r x u) s y v (chunk pad u) q hv hb
  unfold weaveB
  dsimp only
  change ((_ ||| _) ||| (_ ||| _) : Nat).testBit q = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  rcases show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega with rfl|rfl|rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

def plane (f t g : Packed) (a : Ax) (h h' : Mark) :=
  weaveB (stripeC g (coord t a) h') g.2.1 g.2.2
    (openSet (coord f (a+1)) h.val) (openSet (coord f (a+2)) h.val) (pads (dir a))

theorem mark_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (d : Fin 2) (q : Nat) (hq : q < 144) (hd : MarkHit f m a h d q) :
    (plane f t g a h (shade h d)).testBit (144*i+q) = true := by
  obtain ⟨j,w,hj,ht,he,hu⟩ := hd
  have hx : (tiles (dir a))[j]? =
      some (tile (chunk (pads (dir a)) (j/4)) (j % 4)) := tile_match a ⟨j,hj⟩
  rw [ht,Option.some.injEq] at hx
  rw [hx] at hu
  unfold plane
  refine weave_promote _ _ _ _ _ (j/4) (j % 4) _ _ (by omega) (by omega) ?_
  apply lane _ _ i q _ hw.count hq (tile_lt _ _) hu
  rw [edge_code _ _ _ _ _ _ hj,he,canon_index]
  exact (row_spec f t g c a i hw hp hg (shade h d) (m a h d)).mpr
    ⟨hm.tint a h d,hm.disj a h d (shade h d)⟩

private theorem square_hit (x y i v k : Nat) (hi : i < 224) (hv : v < 36) (hk : k < 2)
    (h : (x.testBit (144*i+(v+36*k)) = true ∧ y.testBit (144*i+(v+36*k+72)) = true) ∨
         (y.testBit (144*i+(v+36*k)) = true ∧ x.testBit (144*i+(v+36*k+72)) = true)) :
    let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
    ((b ||| (b >>> 36)) &&& (0xfffffffff * Gate.rep 144 224)).testBit (144*i+v) = true := by
  let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
  have hx : b.testBit (144*i+(v+36*k)) = true := by
    simp only [b,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Bool.or_eq_true,
      Bool.and_eq_true_iff,show 72+(144*i+(v+36*k))=144*i+(v+36*k+72) by omega]
    exact h.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
  have hm : (0xfffffffff * Gate.rep 144 224).testBit (144*i+v) = true := by
    rw [Nat.mul_comm 144 i,Gate.bit_mulrep _ _ _ (by decide) _ _ hi (by omega)]
    change ((2:Nat)^36-1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hv]
  change ((b ||| (b >>> 36)) &&& (0xfffffffff * Gate.rep 144 224)).testBit (144*i+v) = true
  rw [Nat.testBit_and,hm,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  rcases Nat.eq_zero_or_pos k with he|he
  · left; simpa [he] using hx
  · right; rwa [show 36+(144*i+v)=144*i+(v+36*k) by omega]

def portion (f t g : Packed) (a : Ax) (h : Mark) :=
  lineC g.2.1 g.2.2 (openSet (coord f (a+1)) h.val) (openSet (coord f (a+2)) h.val)
    (pads (dir a)) (stripeC g (coord t a) h) (stripeC g (coord t a) (h+3))

theorem meet_line (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (portion f t g a h).testBit (144*i+v) = true := by
  obtain ⟨k,hk,he⟩ := hit
  have h0 (d : Fin 2) (q : Nat) (hq : q < 144) (h' : MarkHit f m a h d q) :=
    mark_hit f t g c m a i hw hp hg hm h d q hq h'
  apply square_hit (plane f t g a h h) (plane f t g a h (h+3)) i v k hw.count hv hk
  rcases he with ⟨he,hf⟩ | ⟨he,hf⟩
  · exact .inl ⟨h0 0 (v+36*k) (by omega) he,h0 1 (v+36*k+72) (by omega) hf⟩
  · exact .inr ⟨h0 1 (v+36*k) (by omega) he,h0 0 (v+36*k+72) (by omega) hf⟩

def code (f t g : Packed) (a : Ax) : Nat :=
  let s := stripeC g (coord t a)
  mega (coord f (a+1)) (coord f (a+2)) g.2.1 g.2.2 (pads (dir a)) (s 0) (s 1) (s 2) (s 3)

private theorem line_bit (f t g : Packed) (a : Ax) (i : Nat) (h : Mark) (v : Nat)
    (hh : (portion f t g a h).testBit (144*i+v) = true) :
    (code f t g a).testBit (144*i+(36*h.val+v)) = true := by
  let s := portion f t g a
  change ((s 0 ||| (s 1 <<< 36)) ||| ((s 2 <<< 72) ||| (s 3 <<< 108))).testBit _ = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  fin_cases h
  · left; left; change (s 0).testBit (144*i+(0+v)) = true; rwa [Nat.zero_add]
  · left; right
    change (s 1 <<< 36).testBit (144*i+(36+v)) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 144*i+(36+v)-36=144*i+v by omega]
    exact hh
  · right; left
    change (s 2 <<< 72).testBit (144*i+(72+v)) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 144*i+(72+v)-72=144*i+v by omega]
    exact hh
  · right; right
    change (s 3 <<< 108).testBit (144*i+(108+v)) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 144*i+(108+v)-108=144*i+v by omega]
    exact hh

def entry (f t g : Packed) (a : Ax) (i : Nat) := get (code f t g a) (144*i) (2^144-1)

private theorem entry_bit (f t g : Packed) (a : Ax) (i q : Nat) (hq : q < 144) :
    (entry f t g a i).testBit q = (code f t g a).testBit (144*i+q) := by
  change ((code f t g a >>> (144*i)) &&& (2^144-1)).testBit q = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true]

theorem entry_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (entry f t g a i).testBit (36*h.val+v) = true := by
  rw [entry_bit _ _ _ _ _ _ (by omega)]
  exact line_bit f t g a i h v (meet_line f t g c m a i hw hp hg hm h v hv hit)

theorem strict_eq {α : Type} (x : Nat) (f : Nat → α) : strict x f = f x := by
  cases x <;> rfl

def front (f t g : Packed) (a : Ax) : List (Nat × Nat) :=
  poolF (coord f (a+1)) (coord f (a+2)) (coord t a) (dir a) g.1 g.2.1 g.2.2

def enabled (f t g : Packed) (a : Ax) :=
  (Gate.swar (Gate.rep 36 896) (code f t g a) >>> 35) &&& valid g (coord t a)

private theorem front_eq (f t g : Packed) (a : Ax) :
    front f t g a = gatherM (code f t g a) 224 (enabled f t g a) := by
  unfold front poolF
  simp only [strict_eq]
  rfl

theorem front_bound (f t g : Packed) (a : Ax) :
    ∀ v ∈ (front f t g a).map Prod.snd, v < 2^144 := by
  rw [front_eq]
  exact gather_bound _ _

theorem front_mem (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hl : ∀ h : Mark, ∃ u, u < 36 ∧ (entry f t g a i).testBit (36*h.val+u) = true) :
    (i,entry f t g a i) ∈ front f t g a := by
  rw [front_eq]
  apply gather_mem (code f t g a) (enabled f t g a) i hw.count
  · unfold enabled
    rw [Nat.testBit_and,Nat.testBit_shiftRight,valid_at f t g c a i hw hp hg,
      Bool.and_true,show 35+144*i=i*144+35 by omega]
    apply Gate.swar_bit 224 (code f t g a) i hw.count
    intro r hr
    obtain ⟨u,hu,hb⟩ := hl ⟨r,hr⟩
    change (entry f t g a i).testBit (36*r+u) = true at hb
    rw [entry_bit _ _ _ _ _ _ (by omega)] at hb
    exact ⟨u,hu,by rwa [show (i*4+r)*36+u=144*i+(36*r+u) by omega]⟩
  · intro j hj hz
    unfold enabled at hz
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at hz
    exact markers_only g (coord t a) i j hw.count hj hz.2

end KTen.Front.Carrier
