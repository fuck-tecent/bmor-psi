import Conjectures.MolsTen.UuTargetKleinThree.Split
import Conjectures.MolsTen.UuTargetKleinFour.CarrierSound

namespace KThree.Carrier
open KTen KTen.Front KTen.Front.Carrier

def mega3 (x y r s pad a b c d : Nat) : Nat :=
  let q := lineC r s (openSet x 0) (openSet y 0) pad a d
  let u := lineC r s (openSet x 1) (openSet y 1) pad c a
  let v := lineC r s (openSet x 2) (openSet y 2) pad b c
  let z := lineC r s (openSet x 3) (openSet y 3) pad d b
  Nat.lor (Nat.lor q (Nat.shiftLeft u 36))
    (Nat.lor (Nat.shiftLeft v 72) (Nat.shiftLeft z 108))

def poolCore3 (x y trans k r s a b c d : Nat) : List (Nat × Nat) :=
  let w := carrier k
  let a₀ := w.getD a 0
  let a₁ := w.getD b 0
  let a₂ := w.getD c 0
  let a₃ := w.getD d 0
  let cd := mega3 x y r s (pads trans) a₀ a₁ a₂ a₃
  let compatible := decidePairs a₀ a₁ a₂ b c d
  let alive := Nat.shiftRight (Gate.swar (Gate.rep 36 896) cd) 35
  gatherM cd 224 (Nat.land alive compatible)

def poolF3 (x y t trans k r s : Nat) : List (Nat × Nat) :=
  strict (canonical r s (slot t 0)) fun a =>
  strict (canonical r s (slot t 1)) fun b =>
  strict (canonical r s (slot t 2)) fun c =>
  strict (canonical r s (slot t 3)) fun d =>
  poolCore3 x y trans k r s a b c d

private theorem marker (i j : Nat) (hi : i < 224) (hj : j < 144) :
    (Gate.rep 144 224).testBit (144*i+j) = decide (j = 0) := by
  rw [Nat.mul_comm 144 i, ← Nat.one_mul (Gate.rep 144 224),
    Gate.bit_mulrep 144 224 1 (by decide) i j hi hj]
  change ((2:Nat)^0).testBit j = _
  simp only [Nat.testBit_two_pow, eq_comm]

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
  have hlbl : label g (coord t a) j = index (key g (readT t a j)) := by
    rw [label, read_slot, canon_index]
  rw [Nat.testBit_shiftRight, Nat.add_comm, hlbl] at hn
  have he := ((row_spec f t g c a i hw hp hg h (readT t a j)).mp hn).1
  rw [hp.tint] at he
  exact hne (Fin.ext he.symm)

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
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hm,
    h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
    h 1 3 (by decide), h 2 3 (by decide)]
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
    rw [Nat.testBit_xor, Nat.testBit_and] at hv
    cases h : (Gate.rep 144 224).testBit j
    · rw [h] at hv; contradiction
    · rfl
  let u := j / 144
  let r := j % 144
  have he : j = 144*u+r := by dsimp [u, r]; omega
  have hu : u < 224 := by dsimp [u]; omega
  have hr : r < 144 := by dsimp [r]; omega
  rw [he, marker u r hu hr] at h
  exact ⟨u, by rw [he, of_decide_eq_true h, Nat.add_zero]⟩

private theorem lane (z e i q w : Nat) (hi : i < 224) (hq : q < 144)
    (hw : w < 2^144) (hwq : w.testBit q = true)
    (he : z.testBit (144*i+e) = true) :
    (scatter z e * w).testBit (144*i+q) = true := by
  have hs : (z >>> e).testBit (i*144+0) = true := by
    rw [Nat.testBit_shiftRight, Nat.add_zero, Nat.add_comm e, Nat.mul_comm i]
    exact he
  change ((Gate.rep 144 224 &&& (z >>> e)) * w).testBit _ = true
  rw [Nat.mul_comm 144 i, ← Nat.one_mul (Gate.rep 144 224)]
  apply Gate.mult_gate 144 224 i q 1 w _ 0 hi hq (by decide) (by simpa using hw) _ (by decide) hs
  intro y _ hy
  have h : 1 &&& y = 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j = 0
    · simp [hj, hy]
    · have hz : (1:Nat).testBit j = false := Bool.eq_false_iff.mpr fun h =>
        hj (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      rw [hz]; rfl
  rwa [h, Nat.one_mul]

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
    near_ok (Fin.ofNat 6 x) (Fin.ofNat 6 y) ⟨i, hi⟩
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
  simp only [Nat.testBit_or, Bool.or_eq_true]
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
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rcases show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega with rfl|rfl|rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem mark3_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle3 (decode f) (readT t) c m)
    (h : Mark) (d : Fin 2) (q : Nat) (hq : q < 144) (hd : MarkHit f m a h d q) :
    (plane f t g a h (shade3 h d)).testBit (144*i+q) = true := by
  obtain ⟨j, w, hj, ht, he, hu⟩ := hd
  have hx : (tiles (dir a))[j]? =
      some (tile (chunk (pads (dir a)) (j/4)) (j % 4)) := tile_match a ⟨j, hj⟩
  rw [ht, Option.some.injEq] at hx
  rw [hx] at hu
  unfold plane
  refine weave_promote _ _ _ _ _ (j/4) (j % 4) _ _ (by omega) (by omega) ?_
  apply lane _ _ i q _ hw.count hq (tile_lt _ _) hu
  rw [edge_code _ _ _ _ _ _ hj, he, canon_index]
  exact (row_spec f t g c a i hw hp hg (shade3 h d) (m a h d)).mpr
    ⟨hm.tint a h d, hm.disj a h d (shade3 h d)⟩

private theorem square_hit (x y i v k : Nat) (hi : i < 224) (hv : v < 36) (hk : k < 2)
    (h : (x.testBit (144*i+(v+36*k)) = true ∧ y.testBit (144*i+(v+36*k+72)) = true) ∨
         (y.testBit (144*i+(v+36*k)) = true ∧ x.testBit (144*i+(v+36*k+72)) = true)) :
    let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
    ((b ||| (b >>> 36)) &&& (0xfffffffff * Gate.rep 144 224)).testBit (144*i+v) = true := by
  let b := ((x >>> 72) &&& y) ||| ((y >>> 72) &&& x)
  have hx : b.testBit (144*i+(v+36*k)) = true := by
    simp only [b, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
      Bool.and_eq_true_iff, show 72+(144*i+(v+36*k))=144*i+(v+36*k+72) by omega]
    exact h.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
  have hm : (0xfffffffff * Gate.rep 144 224).testBit (144*i+v) = true := by
    rw [Nat.mul_comm 144 i, Gate.bit_mulrep _ _ _ (by decide) _ _ hi (by omega)]
    change ((2:Nat)^36-1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hv]
  change ((b ||| (b >>> 36)) &&& (0xfffffffff * Gate.rep 144 224)).testBit (144*i+v) = true
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  rcases Nat.eq_zero_or_pos k with he|he
  · left; simpa [he] using hx
  · right; rwa [show 36+(144*i+v)=144*i+(v+36*k) by omega]

def portion3 (f t g : Packed) (a : Ax) (h : Mark) : Nat :=
  lineC g.2.1 g.2.2 (openSet (coord f (a+1)) h.val) (openSet (coord f (a+2)) h.val)
    (pads (dir a)) (stripeC g (coord t a) (shade3 h 0)) (stripeC g (coord t a) (shade3 h 1))

theorem meet3_line (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle3 (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (portion3 f t g a h).testBit (144*i+v) = true := by
  obtain ⟨k, hk, he⟩ := hit
  have h0 (d : Fin 2) (q : Nat) (hq : q < 144) (h' : MarkHit f m a h d q) :=
    mark3_hit f t g c m a i hw hp hg hm h d q hq h'
  apply square_hit (plane f t g a h (shade3 h 0)) (plane f t g a h (shade3 h 1)) i v k hw.count hv hk
  rcases he with ⟨he, hf⟩ | ⟨he, hf⟩
  · exact .inl ⟨h0 0 (v+36*k) (by omega) he, h0 1 (v+36*k+72) (by omega) hf⟩
  · exact .inr ⟨h0 1 (v+36*k) (by omega) he, h0 0 (v+36*k+72) (by omega) hf⟩

def code3 (f t g : Packed) (a : Ax) : Nat :=
  let s := stripeC g (coord t a)
  mega3 (coord f (a+1)) (coord f (a+2)) g.2.1 g.2.2 (pads (dir a)) (s 0) (s 1) (s 2) (s 3)

private theorem line3_bit (f t g : Packed) (a : Ax) (i : Nat) (h : Mark) (v : Nat)
    (hh : (portion3 f t g a h).testBit (144*i+v) = true) :
    (code3 f t g a).testBit (144*i+(36*h.val+v)) = true := by
  let s := portion3 f t g a
  change ((s 0 ||| (s 1 <<< 36)) ||| ((s 2 <<< 72) ||| (s 3 <<< 108))).testBit _ = true
  simp only [Nat.testBit_or, Bool.or_eq_true]
  fin_cases h
  · left; left; change (s 0).testBit (144*i+(0+v)) = true; rwa [Nat.zero_add]
  · left; right
    change (s 1 <<< 36).testBit (144*i+(36+v)) = true
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, show 144*i+(36+v)-36=144*i+v by omega]
    exact hh
  · right; left
    change (s 2 <<< 72).testBit (144*i+(72+v)) = true
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, show 144*i+(72+v)-72=144*i+v by omega]
    exact hh
  · right; right
    change (s 3 <<< 108).testBit (144*i+(108+v)) = true
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, show 144*i+(108+v)-108=144*i+v by omega]
    exact hh

def entry3 (f t g : Packed) (a : Ax) (i : Nat) : Nat :=
  get (code3 f t g a) (144*i) (2^144-1)

private theorem entry3_bit (f t g : Packed) (a : Ax) (i q : Nat) (hq : q < 144) :
    (entry3 f t g a i).testBit q = (code3 f t g a).testBit (144*i+q) := by
  change ((code3 f t g a >>> (144*i)) &&& (2^144-1)).testBit q = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hq, Bool.and_true]

theorem entry3_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hm : Middle3 (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (entry3 f t g a i).testBit (36*h.val+v) = true := by
  rw [entry3_bit _ _ _ _ _ _ (by omega)]
  exact line3_bit f t g a i h v (meet3_line f t g c m a i hw hp hg hm h v hv hit)

def front3 (f t g : Packed) (a : Ax) : List (Nat × Nat) :=
  poolF3 (coord f (a+1)) (coord f (a+2)) (coord t a) (dir a) g.1 g.2.1 g.2.2

def enabled3 (f t g : Packed) (a : Ax) : Nat :=
  (Gate.swar (Gate.rep 36 896) (code3 f t g a) >>> 35) &&& valid g (coord t a)

private theorem front3_eq (f t g : Packed) (a : Ax) :
    front3 f t g a = gatherM (code3 f t g a) 224 (enabled3 f t g a) := by
  unfold front3 poolF3
  simp only [strict_eq]
  rfl

theorem front3_bound (f t g : Packed) (a : Ax) :
    ∀ v ∈ (front3 f t g a).map Prod.snd, v < 2^144 := by
  rw [front3_eq]
  exact gather_bound _ _

theorem front3_mem (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Witness g (coord t a) i (c a)) (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (hl : ∀ h : Mark, ∃ u, u < 36 ∧ (entry3 f t g a i).testBit (36*h.val+u) = true) :
    (i, entry3 f t g a i) ∈ front3 f t g a := by
  rw [front3_eq]
  apply gather_mem (code3 f t g a) (enabled3 f t g a) i hw.count
  · unfold enabled3
    rw [Nat.testBit_and, Nat.testBit_shiftRight, valid_at f t g c a i hw hp hg,
      Bool.and_true, show 35+144*i=i*144+35 by omega]
    apply Gate.swar_bit 224 (code3 f t g a) i hw.count
    intro r hr
    obtain ⟨u, hu, hb⟩ := hl ⟨r, hr⟩
    change (entry3 f t g a i).testBit (36*r+u) = true at hb
    rw [entry3_bit _ _ _ _ _ _ (by omega)] at hb
    exact ⟨u, hu, by rwa [show (i*4+r)*36+u=144*i+(36*r+u) by omega]⟩
  · intro j hj hz
    unfold enabled3 at hz
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hz
    exact markers_only g (coord t a) i j hw.count hj hz.2

end KThree.Carrier
