import Conjectures.MolsTen.UuTargetKleinFour.FastCore

namespace KTen.Support
open Front Gate Fast

def foldHalf (w d : Nat) : Nat :=
  Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 d) 1)) (Nat.shiftRight w d)

def collapse (w : Nat) : Nat :=
  foldHalf (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf
    (foldHalf w 18432) 9216) 4608) 2304) 1152) 576) 288) 144

def aliveData (p : Nat × Nat) : Nat :=
  Nat.land p.1 (Nat.mul p.2 (2^144-1))

def union (p : Nat × Nat) : Nat := collapse (aliveData p)

def swap (w mask d : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land w mask) d) (Nat.land (Nat.shiftRight w d) mask)

def flip (w : Nat) : Nat :=
  Nat.lor (Nat.land w 0x810204081810204081810204081810204081)
    (Nat.lor (swap w 0x20408102020408102020408102020408102 5) (Nat.lor (swap w 0x810204000810204000810204000810204 10)
      (Nat.lor (swap w 0x20408000020408000020408000020408 15) (Nat.lor (swap w 0x810000000810000000810000000810 20) (swap w 0x20000000020000000020000000020 25)))))

def compose (x y : Nat) : Nat := times 1 1 x y

def select (p : Nat × Nat) (allowed : Nat) : Nat × Nat :=
  let w := rep 144 224
  let z := swar (rep 36 896) (Nat.land p.1 (Nat.mul allowed w))
  (p.1, Nat.land p.2 (Nat.shiftRight z 35))

def finish (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  Dense.dense a b c (inspectAt f t g0 g1 g2 (Dense.view a) (Dense.view b) (Dense.view c))

def check (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  bif Nat.beq a.2 0 || Nat.beq b.2 0 || Nat.beq c.2 0 then true else
    let x := union a
    let y := union b
    let c' := select c (compose x y)
    bif Nat.beq c'.2 0 then true else
      let z := union c'
      let a' := select a (compose z (flip y))
      bif Nat.beq a'.2 0 then true else
        let b' := select b (compose (flip x) z)
        bif Nat.beq b'.2 0 then true else finish f t g0 g1 g2 a' b' c'

def joined (i j k x y z : Nat) : Bool :=
  check (farAxis i,farAxis j,farAxis k) (x,y,z) (iso j k) (iso k i) (iso i j)
    (Dense.bound j k x 0) (Dense.bound k i y 0) (Dense.bound i j z 1)

end KTen.Support

namespace KTen.Support
open Front Gate

private theorem visible_sparse (p : Nat × Nat) (hp : Dense.Visible p) :
    Dense.Travel.Sparse p.2 := by
  intro j q hq hb
  have ht := hp _ hb
  rw [Dense.rep_bit j q hq,decide_eq_true_eq] at ht
  exact ht

private theorem fold_hit (w d k : Nat) (hk : k < 2*d) (hw : w.testBit k = true) :
    (foldHalf w d).testBit (k % d) = true := by
  unfold foldHalf
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true_iff]
  by_cases h : k < d
  · left
    change (w &&& (((1 : Nat) <<< d) - 1)).testBit (k % d) = true
    rw [Nat.mod_eq_of_lt h,Nat.testBit_and,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true h,hw]; rfl
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt (show k-d<d by omega),
      Nat.shiftRight_eq',Nat.testBit_shiftRight,show d+(k-d)=k by omega]
    exact hw

theorem collapse_hit (w k : Nat) (hk : k < 32256) (hw : w.testBit k = true) :
    (collapse w).testBit (k % 144) = true := by
  have h1 := fold_hit w 18432 k (by omega) hw
  have h2 := fold_hit (foldHalf w 18432) 9216 (k % 18432)
    (Nat.mod_lt _ (by decide : (0:Nat) < 18432)) h1
  rw [Nat.mod_mod_of_dvd _ (by decide : (9216:Nat) ∣ 18432)] at h2
  have h3 := fold_hit (foldHalf (foldHalf w 18432) 9216) 4608 (k % 9216)
    (Nat.mod_lt _ (by decide : (0:Nat) < 9216)) h2
  rw [Nat.mod_mod_of_dvd _ (by decide : (4608:Nat) ∣ 9216)] at h3
  have h4 := fold_hit (foldHalf (foldHalf (foldHalf w 18432) 9216) 4608) 2304 (k % 4608)
    (Nat.mod_lt _ (by decide : (0:Nat) < 4608)) h3
  rw [Nat.mod_mod_of_dvd _ (by decide : (2304:Nat) ∣ 4608)] at h4
  have h5 := fold_hit (foldHalf (foldHalf (foldHalf (foldHalf w 18432) 9216) 4608) 2304) 1152 (k % 2304)
    (Nat.mod_lt _ (by decide : (0:Nat) < 2304)) h4
  rw [Nat.mod_mod_of_dvd _ (by decide : (1152:Nat) ∣ 2304)] at h5
  have h6 := fold_hit (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf w 18432) 9216) 4608) 2304) 1152) 576 (k % 1152)
    (Nat.mod_lt _ (by decide : (0:Nat) < 1152)) h5
  rw [Nat.mod_mod_of_dvd _ (by decide : (576:Nat) ∣ 1152)] at h6
  have h7 := fold_hit (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf w 18432) 9216) 4608) 2304) 1152) 576) 288 (k % 576)
    (Nat.mod_lt _ (by decide : (0:Nat) < 576)) h6
  rw [Nat.mod_mod_of_dvd _ (by decide : (288:Nat) ∣ 576)] at h7
  have h8 := fold_hit (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf (foldHalf w 18432) 9216) 4608) 2304) 1152) 576) 288) 144 (k % 288)
    (Nat.mod_lt _ (by decide : (0:Nat) < 288)) h7
  rw [Nat.mod_mod_of_dvd _ (by decide : (144:Nat) ∣ 288)] at h8
  exact h8

structure Present (p : Nat × Nat) (i v : Nat) : Prop where
  ix : i < 224
  mark : p.2.testBit (144*i) = true
  code : v = Dense.Travel.chunk p.1 i

theorem Present.ne_zero {p : Nat × Nat} {i v : Nat} (h : Present p i v) :
    p.2 ≠ 0 := by
  intro hz
  have hm := h.mark
  rw [hz,Nat.zero_testBit] at hm
  contradiction

theorem Present.beq_zero {p : Nat × Nat} {i v : Nat} (h : Present p i v) :
    Nat.beq p.2 0 = false :=
  Bool.eq_false_iff.mpr fun hb => h.ne_zero (Nat.eq_of_beq_eq_true hb)

theorem view_iff (p : Nat × Nat) (hp : Dense.Visible p) (i v : Nat) :
    (i,v) ∈ Dense.view p ↔ Present p i v := by
  rcases p with ⟨code,z⟩
  obtain ⟨ws,hv,he⟩ := Dense.marks_of z hp
  subst z
  have markBit : (Dense.marks ws).testBit (144*i) = decide (i ∈ ws) := by
    simpa only [Nat.add_zero,eq_self_iff_true,true_and] using
      Dense.marks_bit ws hv i 0 (by decide)
  unfold Dense.view
  dsimp only
  rw [Dense.gather_marks ws hv code]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have he' : j=i := congrArg Prod.fst he
    subst j
    exact ⟨hv.2 i hj,by rw [markBit]; exact decide_eq_true hj,
      (congrArg Prod.snd he).symm⟩
  · intro h
    have hm := h.mark
    change (Dense.marks ws).testBit (144*i) = true at hm
    rw [markBit,decide_eq_true_eq] at hm
    exact List.mem_map.mpr ⟨i,hm,by simpa only [Dense.Travel.chunk] using congrArg (fun w => (i,w)) h.code.symm⟩

theorem union_hit (p : Nat × Nat) (hp : Dense.Visible p) (i v q : Nat)
    (present : Present p i v) (hq : q < 144) (hv : v.testBit q = true) :
    (union p).testBit q = true := by
  have hv' := hv
  rw [present.code,Dense.Travel.chunk_bit _ _ _ hq] at hv'
  have ha : (aliveData p).testBit (144*i+q) = true := by
    unfold aliveData
    rw [Nat.land_eq,Nat.testBit_and,Nat.mul_eq,Dense.Travel.fill_bit _ _ _ (visible_sparse p hp) hq,
      present.mark,hv']; rfl
  have hi := present.ix
  have hc := collapse_hit (aliveData p) (144*i+q) (by omega) ha
  simpa only [union,show (144*i+q) % 144 = q by omega] using hc

theorem select_visible (p : Nat × Nat) (allowed : Nat) (hp : Dense.Visible p) :
    Dense.Visible (select p allowed) := by
  intro i h
  unfold select at h
  dsimp only at h
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true_iff] at h
  exact hp i h.1

theorem select_retains (p : Nat × Nat) (allowed i v : Nat)
    (ha : allowed < 2^144) (present : Present p i v)
    (support : ∀ h : Nat, h < 4 → ∃ s : Nat, s < 36 ∧
      v.testBit (36*h+s) = true ∧ allowed.testBit (36*h+s) = true) :
    Present (select p allowed) i v := by
  let a := Nat.land p.1 (Nat.mul allowed (rep 144 224))
  have hm := present.ix
  have hs : ∀ r : Nat, r < 4 → ∃ s : Nat, s < 36 ∧
      a.testBit ((i*4+r)*36+s) = true := by
    intro r hr
    obtain ⟨s,hs,hv,hb⟩ := support r hr
    have hh : 36*r+s < 144 := by omega
    rw [present.code,Dense.Travel.chunk_bit _ _ _ hh] at hv
    refine ⟨s,hs,?_⟩
    dsimp only [a]
    rw [show (i*4+r)*36+s = i*144+(36*r+s) by omega,
      Nat.land_eq,Nat.testBit_and,Bool.and_eq_true_iff]
    refine ⟨by simpa only [Nat.mul_comm i 144] using hv,?_⟩
    rwa [Nat.mul_eq,Gate.bit_mulrep 144 224 allowed ha i (36*r+s) hm hh]
  refine ⟨present.ix,?_,present.code⟩
  change (p.2 &&& ((swar (rep 36 896) a) >>> 35)).testBit (144*i) = true
  rw [Nat.testBit_and,Bool.and_eq_true_iff,Nat.testBit_shiftRight,
    show 35+144*i = i*144+35 by omega]
  exact ⟨present.mark,Gate.swar_bit 224 a i hm hs⟩

end KTen.Support

namespace KTen.Support
open Gate

private theorem support_outer_bound (my x y j : Nat) :
    (outer (rep 6 24) my x y j) < 2^144 := by
  have hcap : rep 6 24 * 63 < 2^144 := by
    rw [rep_eq]
    decide +kernel
  unfold outer
  simp only [Nat.land_eq,Nat.mul_eq]
  exact Nat.lt_of_le_of_lt Nat.and_le_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 63 Nat.and_le_left) hcap)

theorem compose_bound (x y : Nat) : compose x y < 2^144 := by
  simp only [compose,times,Nat.mul_one,Nat.lor_eq]
  exact Nat.or_lt_two_pow (support_outer_bound _ _ _ _)
    (Nat.or_lt_two_pow (support_outer_bound _ _ _ _)
      (Nat.or_lt_two_pow (support_outer_bound _ _ _ _)
        (Nat.or_lt_two_pow (support_outer_bound _ _ _ _)
          (Nat.or_lt_two_pow (support_outer_bound _ _ _ _) (support_outer_bound _ _ _ _)))))

private def supportFlipMask : Nat → Nat
  | 0 => 0x810204081810204081810204081810204081
  | 1 => 0x20408102020408102020408102020408102
  | 2 => 0x810204000810204000810204000810204
  | 3 => 0x20408000020408000020408000020408
  | 4 => 0x810000000810000000810000000810
  | 5 => 0x20000000020000000020000000020
  | _ => 0

private theorem supportFlipMask_hit :
    ∀ (h : Fin 4) (i j : Fin 6), i.val ≤ j.val →
      (supportFlipMask (j.val-i.val)).testBit (36*h.val+6*i.val+j.val) = true := by
  decide +kernel

private theorem support_swap_up (w m d t : Nat)
    (hw : w.testBit t = true) (hm : m.testBit t = true) :
    (swap w m d).testBit (t+d) = true := by
  rw [swap,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true_iff]
  left
  rw [Nat.shiftLeft_eq',Nat.testBit_shiftLeft,decide_eq_true (show d ≤ t+d by omega),Bool.true_and,
    show t+d-d = t by omega,Nat.land_eq,Nat.testBit_and]
  exact Bool.and_eq_true_iff.mpr ⟨hw,hm⟩

private theorem support_swap_down (w m d t : Nat)
    (hw : w.testBit (t+d) = true) (hm : m.testBit t = true) :
    (swap w m d).testBit t = true := by
  rw [swap,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true_iff]
  right
  rw [Nat.land_eq,Nat.testBit_and,Nat.shiftRight_eq',Nat.testBit_shiftRight,Nat.add_comm d t]
  exact Bool.and_eq_true_iff.mpr ⟨hw,hm⟩

private theorem support_flip_swap (w r k : Nat) (hr : 0 < r) (hr' : r < 6)
    (hw : (swap w (supportFlipMask r) (5*r)).testBit k = true) :
    (flip w).testBit k = true := by
  have hd : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · change (swap w 0x20408102020408102020408102020408102 5).testBit k = true at hw
    simp only [flip,Nat.lor_eq,Nat.testBit_or,hw,Bool.true_or,Bool.or_true]
  · change (swap w 0x810204000810204000810204000810204 10).testBit k = true at hw
    simp only [flip,Nat.lor_eq,Nat.testBit_or,hw,Bool.true_or,Bool.or_true]
  · change (swap w 0x20408000020408000020408000020408 15).testBit k = true at hw
    simp only [flip,Nat.lor_eq,Nat.testBit_or,hw,Bool.true_or,Bool.or_true]
  · change (swap w 0x810000000810000000810000000810 20).testBit k = true at hw
    simp only [flip,Nat.lor_eq,Nat.testBit_or,hw,Bool.true_or,Bool.or_true]
  · change (swap w 0x20000000020000000020000000020 25).testBit k = true at hw
    simp only [flip,Nat.lor_eq,Nat.testBit_or,hw,Bool.or_true]

theorem flip_hit (w h i j : Nat) (hh : h < 4) (hi : i < 6) (hj : j < 6)
    (hw : w.testBit (36*h+6*i+j) = true) :
    (flip w).testBit (36*h+6*j+i) = true := by
  rcases Nat.lt_trichotomy i j with hij|hij|hji
  · have hm := supportFlipMask_hit ⟨h,hh⟩ ⟨i,hi⟩ ⟨j,hj⟩ (show i ≤ j by omega)
    have hs := support_swap_up w (supportFlipMask (j-i)) (5*(j-i)) (36*h+6*i+j) hw hm
    rw [show 36*h+6*i+j+5*(j-i) = 36*h+6*j+i by omega] at hs
    exact support_flip_swap w (j-i) _ (by omega) (by omega) hs
  · subst j
    have hm := supportFlipMask_hit ⟨h,hh⟩ ⟨i,hi⟩ ⟨i,hi⟩ (Nat.le_refl i)
    have hdiag : (0x810204081810204081810204081810204081 : Nat).testBit (36*h+6*i+i) = true := by
      simpa only [Nat.sub_self,supportFlipMask] using hm
    rw [flip,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true_iff]
    left
    rw [Nat.land_eq,Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨hw,hdiag⟩
  · have hm := supportFlipMask_hit ⟨h,hh⟩ ⟨j,hj⟩ ⟨i,hi⟩ (show j ≤ i by omega)
    have hw' : w.testBit (36*h+6*j+i+5*(i-j)) = true := by
      rwa [show 36*h+6*j+i+5*(i-j) = 36*h+6*i+j by omega]
    exact support_flip_swap w (i-j) _ (by omega) (by omega)
      (support_swap_down w (supportFlipMask (i-j)) (5*(i-j)) (36*h+6*j+i) hw' hm)

end KTen.Support

namespace KTen.Support

def Links (x y z : Nat) : Prop :=
  ∀ h : Nat, h < 4 → ∃ i j k : Nat, i < 6 ∧ j < 6 ∧ k < 6 ∧
    x.testBit (36*h+6*i+j) = true ∧ y.testBit (36*h+6*j+k) = true ∧
    z.testBit (36*h+6*i+k) = true

private theorem compose_hit (x y h i j k : Nat)
    (hh : h < 4) (hi : i < 6) (hj : j < 6) (hk : k < 6)
    (hx : x.testBit (36*h+6*i+j) = true)
    (hy : y.testBit (36*h+6*j+k) = true) :
    (compose x y).testBit (36*h+6*i+k) = true := by
  have a : x.testBit (h*36+(i*6+j)) = true := by
    simpa only [Nat.mul_comm h 36,Nat.mul_comm i 6,Nat.add_assoc] using hx
  have b : y.testBit (h*36+(j*6+k)) = true := by
    simpa only [Nat.mul_comm h 36,Nat.mul_comm j 6,Nat.add_assoc] using hy
  have q := Gate.times_mem 1 1 h x y i j k (by simpa using hh) hi hj hk a b
  simpa only [compose,Nat.mul_comm h 36,Nat.mul_comm i 6,Nat.add_assoc] using q

private theorem union_at (p : Nat × Nat) (u v r a b : Nat) (hp : Dense.Visible p)
    (pre : Present p u v) (hr : r < 4) (ha : a < 6) (hb : b < 6)
    (hit : v.testBit (36*r+6*a+b) = true) :
    (union p).testBit (36*r+6*a+b) = true :=
  union_hit p hp u v (36*r+6*a+b) pre (by omega) hit

theorem tri_kept (a b c : Nat × Nat) (i j k x y z : Nat)
    (ha : Dense.Visible a) (hb : Dense.Visible b) (hc : Dense.Visible c)
    (pa : Present a i x) (pb : Present b j y) (pc : Present c k z)
    (ht : Links x y z) :
    let u := union a
    let v := union b
    let c' := select c (compose u v)
    let w := union c'
    let a' := select a (compose w (flip v))
    let b' := select b (compose (flip u) w)
    Present a' i x ∧ Present b' j y ∧ Present c' k z := by
  let u := union a
  let v := union b
  let c' := select c (compose u v)
  let w := union c'
  have pc' : Present c' k z := by
    apply select_retains c (compose u v) k z (compose_bound u v) pc
    intro r hr
    obtain ⟨la,mi,ri,lm,mm,rm,hx,hy,hz⟩ := ht r hr
    refine ⟨6*la+ri,by omega,by simpa only [Nat.add_assoc] using hz,?_⟩
    simpa only [Nat.add_assoc] using compose_hit u v r la mi ri hr lm mm rm
      (union_at a i x r la mi ha pa hr lm mm hx) (union_at b j y r mi ri hb pb hr mm rm hy)
  have hc' : Dense.Visible c' := select_visible c _ hc
  have pa' : Present (select a (compose w (flip v))) i x := by
    apply select_retains a (compose w (flip v)) i x (compose_bound w (flip v)) pa
    intro r hr
    obtain ⟨la,mi,ri,lm,mm,rm,hx,hy,hz⟩ := ht r hr
    refine ⟨6*la+mi,by omega,by simpa only [Nat.add_assoc] using hx,?_⟩
    have hv : (flip v).testBit (36*r+6*ri+mi) = true :=
      flip_hit v r mi ri hr mm rm (union_at b j y r mi ri hb pb hr mm rm hy)
    simpa only [Nat.add_assoc] using compose_hit w (flip v) r la ri mi hr lm rm mm
      (union_at c' k z r la ri hc' pc' hr lm rm hz) hv
  have pb' : Present (select b (compose (flip u) w)) j y := by
    apply select_retains b (compose (flip u) w) j y (compose_bound (flip u) w) pb
    intro r hr
    obtain ⟨la,mi,ri,lm,mm,rm,hx,hy,hz⟩ := ht r hr
    refine ⟨6*mi+ri,by omega,by simpa only [Nat.add_assoc] using hy,?_⟩
    have hu : (flip u).testBit (36*r+6*mi+la) = true :=
      flip_hit u r la mi hr lm mm (union_at a i x r la mi ha pa hr lm mm hx)
    simpa only [Nat.add_assoc] using compose_hit (flip u) w r mi la ri hr mm lm rm hu
      (union_at c' k z r la ri hc' pc' hr lm rm hz)
  exact ⟨pa',pb',pc'⟩

theorem check_through (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) (i j k x y z : Nat)
    (ha : Dense.Visible a) (hb : Dense.Visible b) (hc : Dense.Visible c)
    (pa : Present a i x) (pb : Present b j y) (pc : Present c k z) (ht : Links x y z) :
    let u := union a
    let v := union b
    let c' := select c (compose u v)
    let w := union c'
    let a' := select a (compose w (flip v))
    let b' := select b (compose (flip u) w)
    check f t g0 g1 g2 a b c = finish f t g0 g1 g2 a' b' c' := by
  have h := tri_kept a b c i j k x y z ha hb hc pa pb pc ht
  dsimp only at h ⊢
  unfold check
  simp only [pa.beq_zero,pb.beq_zero,pc.beq_zero,h.1.beq_zero,h.2.1.beq_zero,h.2.2.beq_zero,
    Bool.false_or,Bool.cond_false]

end KTen.Support

namespace KTen.SupportBatch

def run (w : Packed) : Bool :=
  (tops (farPack w)).all fun t =>
    Support.joined w.1 w.2.1 w.2.2 t.1 t.2.1 t.2.2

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

theorem total : farCount = 131 := KTen.Batch.total

def one (i j k : Nat) (t : Packed) : Bool :=
  KTen.Batch.forceN t.1 fun x =>
    KTen.Batch.forceN t.2.1 fun y =>
      KTen.Batch.forceN t.2.2 fun z =>
        Support.joined i j k x y z

def raw (i j k : Nat) : Bool :=
  (Reject.upper i j k).all (one i j k)

def check (w : Packed) : Bool :=
  KTen.Batch.forceN w.1 fun i =>
    KTen.Batch.forceN w.2.1 fun j =>
      KTen.Batch.forceN w.2.2 fun k => raw i j k

theorem check_eq (w : Packed) : check w = run w := by
  rcases w with ⟨i,j,k⟩
  unfold check
  simp only [KTen.Batch.forceN_eq]
  unfold raw run
  rw [Reject.upper_eq, Speed.upper_eq]
  have ho : one i j k = fun t => Support.joined i j k t.1 t.2.1 t.2.2 := by
    funext t
    simp only [one, KTen.Batch.forceN_eq]
  rw [ho]
  rfl

def load (i j p n : Nat) :=
  (((KTen.Batch.IndexCache.cachedBatchIds i j).drop p).take n).all check

def tail (i j p : Nat) := ((KTen.Batch.IndexCache.cachedBatchIds i j).drop p).all check

def batch (i a n : Nat) := (List.range' a n).all fun j => tail i j 0

theorem loaded {i j p n : Nat} (h : load i j p n = true) : cut i j p n = true := by
  unfold load at h
  simp only [KTen.Batch.IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

theorem completed {i j p : Nat} (h : tail i j p = true) : rest i j p = true := by
  unfold tail at h
  simp only [KTen.Batch.IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

theorem batched {i a n : Nat} (h : batch i a n = true) : many i a n = true := by
  unfold batch tail at h
  simp only [KTen.Batch.IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

theorem done (h : Region 0 131) (i j : Nat) (hi : i < farCount) (hj : j < farRows i)
    (w : Packed) (hw : w ∈ farBatchIds i j) : run w = true := by
  rw [total] at hi
  have h0 := h i (Nat.zero_le _) hi j (Nat.zero_le _) hj
  unfold rest at h0
  rw [List.drop_zero] at h0
  exact List.all_eq_true.mp h0 w hw

end KTen.SupportBatch

