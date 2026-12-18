import Conjectures.MolsTen.UuTargetKleinZero.Split
import Conjectures.MolsTen.UuTargetKleinZero.Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Palette
open KTen KTen.Front KTen.Front.Carrier KZero.Eval

def Ordered (g : Packed) (c : Edge → Nat) : Prop :=
  ∃ (e f : Edge) (u v : Un), c e = 2 ∧ c f = 3 ∧
    key g e = (0,u) ∧ key g f = (0,v) ∧ u < v

theorem orient {f t g : Packed} {c : ColMap} {m : MMap}
    (hp : Paint0 (decode f) (readT t) c)
    (hm : Middle0 (decode f) (readT t) c m) (hl : Low0 (readT t) c m)
    (hg : IsoOk f.2.1 f.2.2 g) :
    ∃ c' m', Paint0 (decode f) (readT t) c' ∧ Middle0 (decode f) (readT t) c' m' ∧
      Low0 (readT t) c' m' ∧ Ordered g (c' 0) := by
  obtain ⟨d,hd,he⟩ := Color.lift_onto hg (c 0) (hp.bound 0) (hp.missing 0) (hp.proper 0)
  obtain ⟨u,hu⟩ := Color.row_onto hd 0 2
  obtain ⟨v,hv⟩ := Color.row_onto hd 0 3
  have huv : u ≠ v := by intro h; rw [h,hv] at hu; contradiction
  obtain ⟨a,ha⟩ := hg.rows.surjective 0
  obtain ⟨b,hb⟩ := hg.cols.surjective u
  obtain ⟨p,hp'⟩ := hg.cols.surjective v
  have h2 : c 0 (a,b) = 2 := by rw [← he]; dsimp only; rw [ha,hb]; exact hu
  have h3 : c 0 (a,p) = 3 := by rw [← he]; dsimp only; rw [ha,hp']; exact hv
  have hbu : key g (a,b) = (0,u) := Prod.ext ha hb
  have hpv : key g (a,p) = (0,v) := Prod.ext ha hp'
  by_cases H : u < v
  · exact ⟨c,m,hp,hm,hl,_,_,_,_,h2,h3,hbu,hpv,H⟩
  obtain ⟨c',m',h1,h2',h3',h23,h32⟩ := Transport0.reflip hp hm hl
  exact ⟨c',m',h1,h2',h3',_,_,_,_,h32 _ h3,h23 _ h2,hpv,hbu,lt_of_le_of_ne (le_of_not_gt H) huv.symm⟩

theorem label_eq (g t : Packed) (a : Ax) (h : Mark) :
    label g (coord t a) h = index (key g (readT t a h)) := by
  rw [label,read_slot,canon_index]

theorem witness (f t g : Packed) (c : ColMap) (a : Ax)
    (hp : Paint0 (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (z : Nat) (u : Mark → Edge) (hu : ∀ h, c a (u h) = h.val)
    (hz : ∀ h, label g z h = index (key g (u h))) :
    ∃ i : Nat, Witness g z i (c a) := by
  obtain ⟨d,hd,he⟩ := Color.lift_onto hg (c a) (hp.bound a) (hp.missing a) (hp.proper a)
  let canonicalPaint := fun e : Edge => d e.1 e.2
  have hd' : EdgePaint g.1 canonicalPaint := by
    refine ⟨fun e => hd.bound _ _, fun e => hd.miss _ _,?_⟩
    intro e u hl hv h
    rcases e with ⟨x,y⟩
    rcases u with ⟨r,s⟩
    change x = r ∨ y = s at h
    rcases h with rfl|rfl
    · exact Prod.ext rfl (hd.row x y s hl hv)
    · exact Prod.ext (hd.col x r y hl hv) rfl
  obtain ⟨i,j,l,n,r,hq,hc,hr⟩ := color_sound g.1 canonicalPaint hg.shape hd'
  obtain ⟨v,hv,hw⟩ := wheel_sound _ _ _ _ _ hg.shape hq
  have hbits (m : Mark) (e : Edge) :
      c a e = m.val ↔ (pm g.1 (r m)).testBit (index (key g e)) = true := by
    rw [← he e]
    exact hc.2.2 m _ _
  have eq : chosen g z v = r := by
    funext m
    change codeAt (links g.1 (label g z m)) v = _
    rw [hz]
    exact hw _ (hr m) _ (index_lt _) ((hbits m _).mp (hu m))
  refine ⟨v, hg.shape, hv, ?_,?_, hp.bound a,?_⟩
  · rw [eq]
    exact hc.2.1
  · rw [eq]
    exact hc.1
  · rw [eq]
    exact hbits


def encode (u : Mark → Edge) := Top.word (index (u 0)) (index (u 1)) (index (u 2)) (index (u 3))

theorem label_encode (g : Packed) (u : Mark → Edge) (h : Mark) :
    label g (encode u) h = index (key g (u h)) := by
  have he : get (encode u) (Nat.mul 6 h.val) 63 = index (u h) := Top.digit (fun _ => u) 0 h
  unfold label slot
  rw [he,show Nat.mod (index (u h)) 36 = index (u h) from Nat.mod_eq_of_lt (index_lt _),canon_index]

theorem row_at {x y : Nat} {g : Packed} {c : Edge → Nat} {z i : Nat}
    (hg : IsoOk x y g) (hw : Witness g z i c)
    (h : Mark) (u e : Edge) (hu : c u = h.val) (hz : label g z h = index (key g u)) :
    (stripeC g z h).testBit (144*i+index (key g e)) = true ↔
      c e = h.val ∧ e ≠ u := by
  have hi : Function.Injective (fun p => index (key g p)) := by
    intro p q he
    have hk : key g p = key g q := index_inj he
    exact Prod.ext (hg.rows.injective (congrArg Prod.fst hk))
      (hg.cols.injective (congrArg Prod.snd hk))
  have hlt : label g z h < 36 := by rw [hz]; exact index_lt _
  unfold stripeC
  rw [row_bit _ _ _ _ hw.shape hlt hw.count (index_lt _)]
  change ((pm g.1 (chosen g z i h)).testBit (label g z h) = true ∧
    (pm g.1 (chosen g z i h)).testBit (index (key g e)) = true ∧
    index (key g e) ≠ label g z h) ↔ _
  rw [hz,← hw.paints,← hw.paints,hu]
  have hne : index (key g e) = index (key g u) ↔ e = u := hi.eq_iff
  simp [Ne,hne]

theorem whole_at {g : Packed} {c : Edge → Nat} {z i : Nat}
    (hw : Witness g z i c) (h : Mark) (u e : Edge)
    (hu : c u = h.val) (hz : label g z h = index (key g u)) :
    (whole g.1 (label g z h)).testBit (144*i+index (key g e)) = true ↔ c e = h.val := by
  have hlt : label g z h < 36 := by rw [hz]; exact index_lt _
  have hbit (k j : Nat) (hk : k < 36) (hj : j < 36) :
      (Gate.rep 144 224 <<< k).testBit (144*i+j) = decide (k = j) := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm (Gate.rep 144 224),Nat.mul_comm 144 i,
      Gate.bit_mulrep _ _ _ (Nat.pow_lt_pow_right (by decide) (by omega)) _ _ hw.count (by omega),
      Nat.testBit_two_pow]
  rw [whole,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq',
    hbit _ _ hlt (index_lt _),row_bit _ _ _ _ hw.shape hlt hw.count (index_lt _)]
  change (((pm g.1 (chosen g z i h)).testBit (label g z h) = true ∧
    (pm g.1 (chosen g z i h)).testBit (index (key g e)) = true ∧
    index (key g e) ≠ label g z h) ∨ _) ↔ _
  rw [decide_eq_true_eq]
  have hx : (pm g.1 (chosen g z i h)).testBit (label g z h) = true := by
    rw [hz]; exact (hw.paints h u).mp hu
  by_cases H : index (key g e) = label g z h
  · have hy := (hw.paints h e).mpr (H.symm ▸ hx)
    simp [H,hy]
  · simp only [hx,← hw.paints, H,Ne.symm H, ne_eq, not_false_eq_true, true_and,and_true,or_false]

theorem mux_bit (w e x y i j : Nat) (hi : i < 224) (hj : j < 144) :
    (mux w e x y).testBit (144*i+j) =
      (bif w.testBit (144*i+e) then y.testBit (144*i+j) else x.testBit (144*i+j)) := by
  have hs : Dense.Travel.Sparse (scatter w e) := by
    intro p q hq hb
    rw [scatter,Nat.land_eq,Nat.testBit_and,Dense.rep_bit p q hq] at hb
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
  have hsc : (scatter w e).testBit (144*i) = w.testBit (144*i+e) := by
    have hm : (Gate.rep 144 224).testBit (144*i) = true := by
      simpa [hi] using Dense.rep_bit i 0 (by decide)
    rw [scatter,Nat.land_eq,Nat.testBit_and,hm,Bool.true_and,Nat.shiftRight_eq',
      Nat.testBit_shiftRight,Nat.add_comm]
  simp only [mux,Nat.mul_eq,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and,
    Dense.Travel.fill_bit _ i j hs hj,hsc]
  cases w.testBit (144*i+e) <;> cases x.testBit (144*i+j) <;> cases y.testBit (144*i+j) <;> rfl

theorem spare_bit (k w i j : Nat) (hi : i < 224) (hj : j < 144) (ls : List Nat)
    (hn : pick w i ls ≠ 0) :
    (spare k w ls).testBit (144*i+j) = (whole k (pick w i ls)).testBit (144*i+j) := by
  induction ls with
  | nil => exact (hn rfl).elim
  | cons e es ih =>
    rw [spare,mux_bit _ _ _ _ _ _ hi hj,pick]
    rw [pick] at hn
    cases he : w.testBit (144*i+e)
    · rfl
    · rw [he] at hn
      exact ih hn

def block (g : Packed) (t : Nat) := Eval.blocked g.1 (label g t 0) (label g t 1)

theorem block_bit {f t g : Packed} {c : ColMap} {z i : Nat}
    (hp : Paint0 (decode f) (readT t) c) (hg : IsoOk f.2.1 f.2.2 g)
    (hw : Witness g z i (c 0)) (h0 : label g z 0 = label g t.1 0)
    (h1 : label g z 1 = label g t.1 1) (e : Edge) :
    (block g t.1).testBit (144*i+index (key g e)) = true ↔ c 0 e ≠ 2 ∧ c 0 e ≠ 3 := by
  have ht : ∀ k : Mark, Iso.target k.val < 2^144 := by decide
  have hv : ∀ (k : Mark) (x y : Un), (Iso.target k.val).testBit (ix x.val y.val) = true ↔
      VoidEdge k.val x y := by unfold VoidEdge; decide +kernel
  have missing : (Iso.target g.1).testBit (index (key g e)) = true ↔ c 0 e = 4 := by
    rw [hp.missing]
    refine (hv ⟨g.1,hg.shape⟩ _ _).trans ?_
    dsimp only [key]
    rw [hg.image]
    simp only [Prod.ext_iff]
    rfl
  have hb : (Iso.target g.1 * Gate.rep 144 224).testBit (144*i+index (key g e)) =
      (Iso.target g.1).testBit (index (key g e)) := by
    rw [Nat.mul_comm 144 i]
    exact Gate.bit_mulrep _ _ _ (ht ⟨g.1,hg.shape⟩) _ _ hw.count (lt_trans (index_lt _) (by decide))
  have htop (h : Mark) : label g t.1 h = index (key g (readT t 0 h)) := label_eq _ _ 0 _
  have e0 := whole_at hw 0 _ e (hp.tint 0 0) (h0.trans (htop 0))
  have e1 := whole_at hw 1 _ e (hp.tint 0 1) (h1.trans (htop 1))
  rw [h0] at e0
  rw [h1] at e1
  simp only [block,Eval.blocked,Nat.lor_eq,Nat.mul_eq,Nat.testBit_or,Bool.or_eq_true,hb,missing,e0,e1]
  have := hp.bound 0 e
  change (c 0 e = 4 ∨ c 0 e = 0 ∨ c 0 e = 1) ↔ _
  omega


def chooseBy (u v : Un) : List Nat → Nat
  | [] => 0
  | x::xs => bif decide (x ≠ u.val ∧ x ≠ v.val) then chooseBy u v xs else x

theorem picked (w i : Nat) (u v : Un) (hu : 0 < u) (hv : u < v)
    (hw : ∀ x : Un, w.testBit (144*i+x.val) = true ↔ x ≠ u ∧ x ≠ v) :
    pick w i lo = u.val ∧ pick w i hi = v.val := by
  have same (ls : List Nat) (hs : ∀ x ∈ ls, x < 6) : pick w i ls = chooseBy u v ls := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      have hx : w.testBit (144*i+x) = decide (x ≠ u.val ∧ x ≠ v.val) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        simpa only [ne_eq,Fin.ext_iff] using hw ⟨x,hs x (by simp)⟩
      rw [pick,chooseBy,hx,ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))]
  rw [same lo (by decide), same hi (by decide)]
  exact (show ∀ a b : Un, 0 < a → a < b → chooseBy a b lo = a.val ∧
    chooseBy a b hi = b.val from by decide) u v hu hv

theorem pick_pair {f t g : Packed} {c : ColMap} {i : Nat}
    (hp : Paint0 (decode f) (readT t) c) (hg : IsoOk f.2.1 f.2.2 g)
    (hb : ∀ e, (block g t.1).testBit (144*i+index (key g e)) = true ↔ c 0 e ≠ 2 ∧ c 0 e ≠ 3)
    {e p : Edge} {u v : Un} (he : c 0 e = 2) (hp' : c 0 p = 3)
    (hu : key g e = (0,u)) (hv : key g p = (0,v)) (huv : u < v) :
    0 < u ∧ pick (block g t.1) i lo = u.val ∧ pick (block g t.1) i hi = v.val := by
  obtain ⟨d,hd,hc⟩ := Color.lift_onto hg (c 0) (hp.bound 0) (hp.missing 0) (hp.proper 0)
  have hc' (q : Edge) : d (key g q).1 (key g q).2 = c 0 q := hc q
  have du := (hc' e).trans he
  have dv := (hc' p).trans hp'
  rw [hu] at du
  rw [hv] at dv
  change d 0 u = 2 at du
  change d 0 v = 3 at dv
  have h0 : 0 < u := by
    have ne : u ≠ 0 := by
      intro hx
      have h4 := (hd.miss 0 u).mpr (Or.inl hx)
      rw [du] at h4
      contradiction
    exact lt_of_le_of_ne (Fin.zero_le u) ne.symm
  refine ⟨h0,picked _ _ _ _ h0 huv ?_⟩
  intro x
  obtain ⟨a,ha⟩ := hg.rows.surjective 0
  obtain ⟨b,hb'⟩ := hg.cols.surjective x
  have hab : key g (a,b) = (0,x) := Prod.ext ha hb'
  have h := hb (a,b)
  rw [← hc',hab] at h
  have h2 : d 0 x = 2 ↔ x = u :=
    ⟨fun h => hd.row _ _ _ (by rw [h]; decide) (h.trans du.symm),fun h => h.symm ▸ du⟩
  have h3 : d 0 x = 3 ↔ x = v :=
    ⟨fun h => hd.row _ _ _ (by rw [h]; decide) (h.trans dv.symm),fun h => h.symm ▸ dv⟩
  change (block g t.1).testBit (144*i+index (0,x)) = true ↔ d 0 x ≠ 2 ∧ d 0 x ≠ 3 at h
  rw [show index (0,x) = x.val from by change 0+x.val = x.val; omega,ne_eq,ne_eq,h2,h3] at h
  exact h

def ink (g : Packed) (t : Nat) (a : Ax) (i : Nat) :=
  if a = 0 then Eval.colors g t i false else Quick.quick g t i

structure Cert (t g : Packed) (c : ColMap) (a : Ax) (i : Nat) : Prop where
  count : i < 224
  row : ∀ h : Mark, a ≠ 0 ∨ h.val < 2 → ∀ e : Edge,
    (stripeC g (coord t a) h).testBit (144*i+index (key g e)) = true ↔
      c a e = h.val ∧ e ≠ readT t a h
  free : a = 0 → ∀ e : Edge,
    (block g t.1).testBit (144*i+index (key g e)) = true ↔ c 0 e ≠ 2 ∧ c 0 e ≠ 3
  left : a = 0 → ∀ e : Edge, c 0 e = 2 →
    (spare g.1 (block g t.1) lo).testBit (144*i+index (key g e)) = true
  right : a = 0 → ∀ e : Edge, c 0 e = 3 →
    (spare g.1 (block g t.1) hi).testBit (144*i+index (key g e)) = true
  read : edgeAt (ink g (coord t a) a i) = c a

theorem get_cert {f t g : Packed} {c : ColMap} (a : Ax)
    (hp : Paint0 (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (ho : a = 0 → Ordered g (c 0)) :
    ∃ i, Cert t g c a i := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨e,p,u,v,he,hp',hu,hv,huv⟩ := ho rfl
    let r : Mark → Edge := ![readT t 0 0,readT t 0 1,e,p]
    have hr (h : Mark) : c 0 (r h) = h.val := by
      fin_cases h
      · exact hp.tint 0 0
      · exact hp.tint 0 1
      · exact he
      · exact hp'
    let z := encode r
    have hz (h : Mark) : label g z h = index (key g (r h)) := label_encode _ _ _
    obtain ⟨i,hw⟩ := witness f t g c 0 hp hg z r hr hz
    have h0 : label g z 0 = label g t.1 0 := (hz 0).trans (label_eq g t 0 0).symm
    have h1 : label g z 1 = label g t.1 1 := (hz 1).trans (label_eq g t 0 1).symm
    have hb := block_bit hp hg hw h0 h1
    obtain ⟨hpos,hlo,hhi⟩ := pick_pair hp hg hb he hp' hu hv huv
    have h2 : label g z 2 = u.val := by
      rw [hz]
      change index (key g e) = _
      rw [hu]; change 0+u.val = _; omega
    have h3 : label g z 3 = v.val := by
      rw [hz]
      change index (key g p) = _
      rw [hv]; change 0+v.val = _; omega
    refine ⟨i,hw.count,?_,fun _ => hb,?_,?_,?_⟩
    · intro h hs x
      have hh : h = 0 ∨ h = 1 := (show ∀ h : Mark, h.val < 2 → h = 0 ∨ h = 1 from by decide) h (hs.resolve_left (fun h => h rfl))
      have hr' : r h = readT t 0 h := by rcases hh with rfl|rfl <;> rfl
      have hlabel : label g z h = label g (coord t 0) h :=
        (hz h).trans (by rw [hr',label_eq])
      have H := row_at hg hw h (r h) x (hr h) (hz h)
      unfold stripeC at *
      rw [hlabel,hr'] at H
      exact H
    · intro _ x hx
      rw [spare_bit _ _ _ _ hw.count (lt_trans (index_lt _) (by decide)) _ (by rw [hlo]; exact Nat.ne_of_gt hpos),
        hlo,← h2]
      exact (whole_at hw 2 _ x he (hz 2)).mpr hx
    · intro _ x hx
      rw [spare_bit _ _ _ _ hw.count (lt_trans (index_lt _) (by decide)) _ (by rw [hhi]; exact Nat.ne_of_gt (lt_trans hpos huv)),
        hhi,← h3]
      exact (whole_at hw 3 _ x hp' (hz 3)).mpr hx
    · have H : labels g t.1 i false = label g z := by
        change (![label g t.1 0,label g t.1 1,pick (block g t.1) i lo,
          pick (block g t.1) i hi] : Mark → Nat) = _
        rw [hlo,hhi,← h0,← h1,← h2,← h3]
        funext h; fin_cases h <;> rfl
      change edgeAt (recover g (labels g t.1 i false) i) = _
      rw [H]
      exact Quick.quick_sound g z i _ hw hg.cols
  · have hr (h : Mark) : c a (readT t a h) = h.val := by rw [hp.tint,cap,ite_eq_right ha]
    obtain ⟨i,hw⟩ := witness f t g c a hp hg (coord t a) (readT t a) hr (label_eq g t a)
    refine ⟨i,hw.count,fun h _ e => row_at hg hw h _ e (hr h) (label_eq _ _ _ _),
      fun h => (ha h).elim,fun h => (ha h).elim,fun h => (ha h).elim,?_⟩
    rw [ink,ite_eq_right ha]
    exact Quick.quick_sound g _ i _ hw hg.cols

end KZero.Palette
