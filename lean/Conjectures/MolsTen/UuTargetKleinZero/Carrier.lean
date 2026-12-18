import Conjectures.MolsTen.UuTargetKleinZero.Palette

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Pool
open KTen KTen.Front KTen.Front.Carrier KZero.Palette


private theorem marker (i j : Nat) (hi : i < 224) (hj : j < 144) :
    (Gate.rep 144 224).testBit (144*i+j) = decide (j = 0) := by
  rw [Nat.mul_comm 144 i, ← Nat.one_mul (Gate.rep 144 224),
    Gate.bit_mulrep 144 224 1 (by decide) i j hi hj]
  change ((2:Nat)^0).testBit j = _
  simp only [Nat.testBit_two_pow, eq_comm]

private theorem marker0 (i : Nat) (hi : i < 224) :
    (Gate.rep 144 224).testBit (144*i) = true :=
  marker i 0 hi (by decide)

def ok (g : Packed) (t : Nat) (a : Ax) :=
  let e := label g t
  Eval.valid a.val g.1 (e 0) (e 1) (e 2) (e 3)

private theorem twin_ok (x y b c d i : Nat) (hi : i < 224)
    (h01 : (x >>> b).testBit (144*i) = false)
    (h02 : (x >>> c).testBit (144*i) = true)
    (h13 : (y >>> d).testBit (144*i) = true) :
    (Eval.twin x y b c d).testBit (144*i) = true := by
  simp only [Eval.twin,Nat.xor_eq,Nat.land_eq,Nat.shiftRight_eq',Nat.testBit_xor,Nat.testBit_and,
    marker0 i hi,h01,h02,h13]
  rfl

private theorem usual_ok (s : Mark → Nat) (e : Mark → Nat) (i : Nat) (hi : i < 224)
    (h : ∀ u v : Mark, u ≠ v → (s u >>> e v).testBit (144*i) = false) :
    (decidePairs (s 0) (s 1) (s 2) (e 1) (e 2) (e 3)).testBit (144*i) = true := by
  simp only [decidePairs,Nat.xor_eq,Nat.land_eq,Nat.shiftRight_eq',Nat.lor_eq,Nat.testBit_xor,
    Nat.testBit_and,Nat.testBit_or,marker0 i hi,h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]
  rfl

theorem valid_at (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i) (hp : Paint0 (decode f) (readT t) c) :
    (ok g (coord t a) a).testBit (144*i) = true := by
  let e := label g (coord t a)
  let s := stripeC g (coord t a)
  have fit (h j : Mark) (hs : a ≠ 0 ∨ h.val < 2) :
      (s h >>> e j).testBit (144*i) = true ↔ cap a j = h ∧ j ≠ h := by
    have hl : e j = index (key g (readT t a j)) := label_eq _ _ _ _
    rw [Nat.testBit_shiftRight,Nat.add_comm,hl,show s h = stripeC g (coord t a) h from rfl,
      hw.row h hs _,hp.tint,Fin.ext_iff,ne_eq,(hp.inject a).eq_iff]
  by_cases ha : a = 0
  · have h01 : (s 0 >>> e 1).testBit (144*i) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,fit 0 1 (by right; decide),ha]
      decide
    have h02 : (s 0 >>> e 2).testBit (144*i) = true :=
      (fit 0 2 (by right; decide)).mpr (by rw [ha]; decide)
    have h13 : (s 1 >>> e 3).testBit (144*i) = true :=
      (fit 1 3 (by right; decide)).mpr (by rw [ha]; decide)
    have H : Nat.beq a.val 0 = true := by rw [ha]; rfl
    unfold ok Eval.valid
    simp only [H,Bool.cond_true]
    exact twin_ok _ _ _ _ _ _ hw.count h01 h02 h13
  · have H : Nat.beq a.val 0 = false :=
      Bool.eq_false_iff.mpr fun e => ha (Fin.ext (Nat.beq_eq.mp e))
    unfold ok Eval.valid
    simp only [H,Bool.cond_false]
    have h (u v : Mark) (hn : u ≠ v) : (s u >>> e v).testBit (144*i) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,fit u v (Or.inl ha),cap,ite_eq_right ha]
      exact fun hh => hn hh.1.symm
    exact usual_ok s e i hw.count h

open KTen.Gate in
private theorem twin_only (a b x y z k : Nat)
    (h : (Eval.twin a b x y z).testBit k = true) : (rep 144 224).testBit k = true := by
  unfold Eval.twin at h
  dsimp only at h
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true_iff] at h
  have H := h.1
  rw [Nat.xor_eq, Nat.testBit_xor, Nat.land_eq, Nat.testBit_and] at H
  cases ht : (rep 144 224).testBit k with
  | false => rw [ht] at H; contradiction
  | true => rfl

open KTen.Gate in
private theorem mask_good3 (a b c x y z : Nat) :
    ∀ i, (decidePairs a b c x y z).testBit i = true → (rep 144 224).testBit i = true := by
  intro i h
  unfold decidePairs at h
  dsimp only at h
  rw [Nat.xor_eq, Nat.testBit_xor, Nat.land_eq, Nat.testBit_and] at h
  cases ht : (rep 144 224).testBit i with
  | false => rw [ht] at h; contradiction
  | true => rfl

open KTen.Gate in
private theorem marker_only (q : Bool) (a b c x y z k : Nat)
    (h : (bif q then Eval.twin a b x y z else decidePairs a b c x y z).testBit k = true) :
    (rep 144 224).testBit k = true := by
  cases q
  · rw [Bool.cond_false] at h
    exact mask_good3 _ _ _ _ _ _ k h
  · rw [Bool.cond_true] at h
    exact twin_only _ _ _ _ _ k h

open KTen.Gate in
theorem visible (i j t u : Nat) : Dense.Visible (Eval.bound0 i j t u) := by
  unfold Eval.bound0 Eval.stored
  simp only [strict_eq]
  intro k hk
  unfold Eval.table at hk
  dsimp only at hk
  rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true_iff] at hk
  unfold Eval.valid at hk
  exact marker_only (Nat.beq u 0) _ _ _ _ _ _ _ hk.1

def stripe (g : Packed) (t : Nat) (a : Ax) (h : Mark) : Nat :=
  if a = 0 then Eval.spare g.1 (Palette.block g t) (if h = 2 then Eval.lo else Eval.hi)
  else stripeC g t h

theorem stripe_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i) (hm : Middle0 (decode f) (readT t) c m) (h : Mark) (d : Fin 2) :
    (stripe g (coord t a) a (shade0 a h d)).testBit (144*i+index (key g (m a h d))) = true := by
  by_cases ha : a = 0
  · subst a
    fin_cases d
    · exact hw.left rfl _ (hm.tint 0 h 0)
    · exact hw.right rfl _ (hm.tint 0 h 1)
  · rw [stripe,ite_eq_right ha]
    exact (hw.row _ (Or.inl ha) _).mpr ⟨hm.tint a h d,hm.disj a h d _⟩

def plane0 (f t g : Packed) (a : Ax) (h h' : Mark) :=
  weaveB (stripe g (coord t a) a h') g.2.1 g.2.2
    (openSet (coord f (a+1)) h.val) (openSet (coord f (a+2)) h.val) (pads (dir a))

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

theorem mark0_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i)
    (hm : Middle0 (decode f) (readT t) c m)
    (h : Mark) (d : Fin 2) (q : Nat) (hq : q < 144) (hd : MarkHit f m a h d q) :
    (plane0 f t g a h (shade0 a h d)).testBit (144*i+q) = true := by
  obtain ⟨j, w, hj, ht, he, hu⟩ := hd
  have hx : (tiles (dir a))[j]? =
      some (tile (chunk (pads (dir a)) (j/4)) (j % 4)) := tile_match a ⟨j, hj⟩
  rw [ht, Option.some.injEq] at hx
  rw [hx] at hu
  unfold plane0
  refine weave_promote _ _ _ _ _ (j/4) (j % 4) _ _ (by omega) (by omega) ?_
  apply lane _ _ i q _ hw.count hq (tile_lt _ _) hu
  rw [edge_code _ _ _ _ _ _ hj, he, canon_index]
  exact stripe_hit f t g c m a i hw hm h d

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

def portion0 (f t g : Packed) (a : Ax) (h : Mark) : Nat :=
  lineC g.2.1 g.2.2 (openSet (coord f (a+1)) h.val) (openSet (coord f (a+2)) h.val)
    (pads (dir a)) (stripe g (coord t a) a (shade0 a h 0)) (stripe g (coord t a) a (shade0 a h 1))

theorem meet0_line (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i)
    (hm : Middle0 (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (portion0 f t g a h).testBit (144*i+v) = true := by
  obtain ⟨k, hk, he⟩ := hit
  have h0 (d : Fin 2) (q : Nat) (hq : q < 144) (h' : MarkHit f m a h d q) :=
    mark0_hit f t g c m a i hw hm h d q hq h'
  apply square_hit (plane0 f t g a h (shade0 a h 0)) (plane0 f t g a h (shade0 a h 1)) i v k hw.count hv hk
  rcases he with ⟨he, hf⟩ | ⟨he, hf⟩
  · exact .inl ⟨h0 0 (v+36*k) (by omega) he, h0 1 (v+36*k+72) (by omega) hf⟩
  · exact .inr ⟨h0 1 (v+36*k) (by omega) he, h0 0 (v+36*k+72) (by omega) hf⟩

def code0 (f t g : Packed) (a : Ax) : Nat :=
  let e := label g (coord t a)
  Eval.word (coord f (a+1)) (coord f (a+2)) a.val g.1 g.2.1 g.2.2 (e 0) (e 1) (e 2) (e 3)

def mix (s : Mark → Nat) : Nat :=
  Nat.lor (Nat.lor (s 0) (Nat.shiftLeft (s 1) 36))
      (Nat.lor (Nat.shiftLeft (s 2) 72) (Nat.shiftLeft (s 3) 108))

theorem mix_bit (s : Mark → Nat) (i : Nat) (h : Mark) (v : Nat)
    (hh : (s h).testBit (144*i+v) = true) :
    (mix s).testBit (144*i+(36*h.val+v)) = true := by
  unfold mix
  simp only [Nat.lor_eq,Nat.shiftLeft_eq']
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

theorem code_spec_0 (f t g : Packed) :
    code0 f t g 0 = mix (portion0 f t g 0) := by
  unfold code0 Eval.word
  dsimp only
  rw [show Nat.beq (0 : Ax).val 0 = true by rfl,Bool.cond_true]
  unfold Eval.band mix
  dsimp only
  apply congrArg₂ Nat.lor
  · apply congrArg₂ Nat.lor
    · apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 36)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
  · apply congrArg₂ Nat.lor
    · apply congrArg (fun x => Nat.shiftLeft x 72)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 108)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl

theorem code_spec_1 (f t g : Packed) :
    code0 f t g 1 = mix (portion0 f t g 1) := by
  unfold code0 Eval.word
  dsimp only
  rw [show Nat.beq (1 : Ax).val 0 = false by rfl,Bool.cond_false]
  rw [show Nat.beq (1 : Ax).val 1 = true by rfl,Bool.cond_true]
  unfold Eval.cycle mix
  dsimp only
  apply congrArg₂ Nat.lor
  · apply congrArg₂ Nat.lor
    · apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 36)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
  · apply congrArg₂ Nat.lor
    · apply congrArg (fun x => Nat.shiftLeft x 72)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 108)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl

theorem code_spec_2 (f t g : Packed) :
    code0 f t g 2 = mix (portion0 f t g 2) := by
  unfold code0 Eval.word
  dsimp only
  rw [show Nat.beq (2 : Ax).val 0 = false by rfl,Bool.cond_false]
  rw [show Nat.beq (2 : Ax).val 1 = false by rfl,Bool.cond_false]
  unfold Eval.cycle mix
  dsimp only
  apply congrArg₂ Nat.lor
  · apply congrArg₂ Nat.lor
    · apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 36)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
  · apply congrArg₂ Nat.lor
    · apply congrArg (fun x => Nat.shiftLeft x 72)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl
    · apply congrArg (fun x => Nat.shiftLeft x 108)
      apply congrArg₂ (lineC _ _ _ _ _)
      · rfl
      · rfl

private theorem line0_bit (f t g : Packed) (a : Ax) (i : Nat) (h : Mark) (v : Nat)
    (hh : (portion0 f t g a h).testBit (144*i+v) = true) :
    (code0 f t g a).testBit (144*i+(36*h.val+v)) = true := by
  have he : code0 f t g a = mix (portion0 f t g a) := by
    fin_cases a
    · exact code_spec_0 f t g
    · exact code_spec_1 f t g
    · exact code_spec_2 f t g
  rw [he]
  exact mix_bit _ _ _ _ hh

def entry0 (f t g : Packed) (a : Ax) (i : Nat) : Nat :=
  get (code0 f t g a) (144*i) (2^144-1)

private theorem entry0_bit (f t g : Packed) (a : Ax) (i q : Nat) (hq : q < 144) :
    (entry0 f t g a i).testBit q = (code0 f t g a).testBit (144*i+q) := by
  change ((code0 f t g a >>> (144*i)) &&& (2^144-1)).testBit q = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hq, Bool.and_true]

theorem entry0_hit (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i)
    (hm : Middle0 (decode f) (readT t) c m)
    (h : Mark) (v : Nat) (hv : v < 36) (hit : Meet f m a h v) :
    (entry0 f t g a i).testBit (36*h.val+v) = true := by
  rw [entry0_bit _ _ _ _ _ _ (by omega)]
  exact line0_bit f t g a i h v (meet0_line f t g c m a i hw hm h v hv hit)


def stored (f t g : Packed) (a : Ax) :=
  Eval.stored (coord f (a+1)) (coord f (a+2)) (coord t a) a.val g.1 g.2.1 g.2.2

theorem present (f t g : Packed) (c : ColMap) (a : Ax) (i : Nat)
    (hw : Cert t g c a i) (hp : Paint0 (decode f) (readT t) c)
    (hl : ∀ h : Mark, ∃ u, u < 36 ∧ (entry0 f t g a i).testBit (36*h.val+u) = true) :
    KTen.Support.Present (stored f t g a) i (entry0 f t g a i) := by
  unfold stored Eval.stored
  simp only [strict_eq]
  refine ⟨hw.count,?_,rfl⟩
  change (ok g (coord t a) a &&& (Gate.swar (Gate.rep 36 896) (code0 f t g a) >>> 35)).testBit _ = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, valid_at f t g c a i hw hp,
    Bool.true_and, show 35+144*i=i*144+35 by omega]
  apply Gate.swar_bit 224 (code0 f t g a) i hw.count
  intro r hr
  obtain ⟨u, hu, hb⟩ := hl ⟨r, hr⟩
  change (entry0 f t g a i).testBit (36*r+u) = true at hb
  rw [entry0_bit _ _ _ _ _ _ (by omega)] at hb
  exact ⟨u, hu, by rwa [show (i*4+r)*36+u=144*i+(36*r+u) by omega]⟩

end KZero.Pool
