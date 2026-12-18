import Conjectures.Erdos.P364.Unimodular

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Face.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def climb (d : Bool) (n : ℕ) (x : Tape) :=
  let edge := below n x.a &&& above n x.d
  if d then edge &&& (le0 n x.b ||| ge0 n x.c) else edge

def still (d : Bool) (n : ℕ) (x : Tape) :=
  let pos := (above n x.a &&& ge0 n x.d) ||| (ge0 n x.a &&& above n x.d)
  let neg := (below n x.a &&& le0 n x.d) ||| (le0 n x.a &&& below n x.d)
  (pos &&& (if d then ge0 n x.b &&& ge0 n x.c else ge0 n x.b)) |||
  (neg &&& (if d then le0 n x.b &&& le0 n x.c else le0 n x.b))

def aimed (d : Bool) (n : ℕ) (x : Tape) :=
  climb d n x ||| climb d n (revTape d x)

def face (d : Bool) (n : ℕ) (x : Tape) :=
  pick n (lane n 0 (climb d n x)) x (revTape d x)

variable {n i m : ℕ} {d : Bool} {x : Tape} {f : Form} {u v : ℤ}

lemma lane_zero (hi : i<n) (m : ℕ) :
    IsOn i (lane n 0 m) ↔ flag i m = true := by
  rw [(lane_switch n _ _).flag_iff.symm,lane,bits,Nat.shiftRight_zero,flag_and,flag_all hi,
    Bool.and_true]

lemma climb_spec (hi : i<n) (h : Reads i x u v f) :
    flag i (climb (cubic f) n x) = true ↔ f.Rising := by
  have hh := h.coeff
  cases f with
  | two q =>
    simp only [climb,cubic,Bool.false_eq_true,↓reduceIte,Form.Rising,flag_and,
      Bool.and_eq_true,below_spec hi hh.1,above_spec hi hh.2.2]
  | three a b c e =>
    simp only [climb,cubic,↓reduceIte,Form.Rising,flag_and,flag_or,Bool.or_eq_true,
      Bool.and_eq_true,below_spec hi hh.1,above_spec hi hh.2.2.2,le0_spec hi hh.2.1,
      ge0_spec hi hh.2.2.1,and_assoc]

lemma still_spec (hi : i<n) (h : Reads i x u v f)
    (hs : flag i (still (cubic f) n x) = true) : f.skip = true := by
  have hh := h.coeff
  rw [Form.skip,Bool.or_eq_true]
  cases f with
  | two q =>
    simp only [still,cubic,Bool.false_eq_true,↓reduceIte,flag_or,flag_and,Bool.or_eq_true,
      Bool.and_eq_true,above_spec hi hh.1,above_spec hi hh.2.2,ge0_spec hi hh.1,
      ge0_spec hi hh.2.1,ge0_spec hi hh.2.2,below_spec hi hh.1,below_spec hi hh.2.2,
      le0_spec hi hh.1,le0_spec hi hh.2.1,le0_spec hi hh.2.2] at hs
    simp only [Bool.and_eq_true,Form.nonnegative,Form.flipSign,Form.mid,decide_eq_true_eq,
      Quad.flipSign,Quad.mid]
    rcases hs with h|h
    · left; exact ⟨by omega,decide_eq_true (by omega)⟩
    · right; exact ⟨by omega,decide_eq_true (by omega)⟩
  | three a b c e =>
    simp only [still,cubic,↓reduceIte,flag_or,flag_and,Bool.or_eq_true,
      Bool.and_eq_true,above_spec hi hh.1,above_spec hi hh.2.2.2,ge0_spec hi hh.1,
      ge0_spec hi hh.2.1,ge0_spec hi hh.2.2.1,ge0_spec hi hh.2.2.2,
      below_spec hi hh.1,below_spec hi hh.2.2.2,le0_spec hi hh.1,
      le0_spec hi hh.2.1,le0_spec hi hh.2.2.1,le0_spec hi hh.2.2.2] at hs
    simp only [Bool.and_eq_true,Form.nonnegative,Form.flipSign,Form.mid,decide_eq_true_eq]
    rcases hs with h|h
    · left; exact ⟨by omega,decide_eq_true (by omega)⟩
    · right; exact ⟨by omega,decide_eq_true (by omega)⟩

lemma OpenLane.not_still (hi : i<n) (h : OpenLane d i x) :
    flag i (still d n x) = false := by
  obtain ⟨u,v,f,rfl,h,r⟩ := h
  apply Bool.eq_false_iff.mpr
  intro e
  have hh := still_spec hi r e
  rw [h.keep] at hh
  contradiction

theorem OpenLane.aimed (hi : i<n) (h : OpenLane d i x) (ha : flag i (Packed.aimed d n x) = true) :
    Possible d i (face d n x) := by
  obtain ⟨u,v,f,rfl,h,r⟩ := h
  unfold face
  by_cases he : flag i (climb (cubic f) n x) = true
  · exact ⟨u,v,f,rfl,h.climb ((climb_spec hi r).mp he),
      r.mark.take_left hi (lane_switch _ _ _) ((lane_zero hi _).mpr he) _⟩
  rw [Packed.aimed,flag_or,Bool.or_eq_true] at ha
  have hh := ha.resolve_left he
  have hr := climb_spec hi r.revTape
  rw [reverse_type] at hr
  exact ⟨v,u,f.reverse,reverse_type f,h.reverse.climb (hr.mp hh),
    r.revTape.mark.take_right hi (lane_switch _ _ _) (mt (lane_zero hi _).mp he) x⟩

end BealWork.Packed
end

/- Fork.lean -/
section
namespace BealWork.Packed
open BealWork.Cone
variable {n i r : ℕ} {x : Tape} {f : Form} {u v : ℤ} {d : Bool}

lemma Reads.toWest (h : Reads i x u v f) (hi : i<n) (hr : r ≤ 128)
    (hp : (f.west r).Entry u (r*u+v)) :
    Mark i (goWest (cubic f) n r x) u (r*u+v) (f.west r) := by
  have h1 := hp.hu
  have h2 := hp.hv
  have ht := hp.short
  have hs : r*u+v < span := by unfold gate at ht; unfold span; omega
  refine ⟨h.left.compact,(length_line h.left h.right hr).toReduced h2.le hs,?_⟩
  have hh := h.coeff
  have hb := hp.bounded
  have hz := h.west_value hr
  cases f with
  | two q =>
    rw [Form.west,Form.Bounded] at hb
    simp only [Form.eval,Quad.eval,mul_one,one_pow] at hz
    have h' := line_step (start_line hh.1 r) (start_line hh.2.1 r) hr (by decide)
    exact ⟨hh.1.compact,recolor hi h' (by decide) hb.2.1,tinted hi hz hb.2.2⟩
  | three a b c d =>
    rw [Form.west,Form.Bounded] at hb
    simp only [Form.eval,mul_one,one_pow] at hz
    have h' := line_step (start_line hh.1 r) (start_line hh.2.1 r) hr (by decide)
    have hy := two_line hh.1 hh.2.1 hh.2.2.1 hr
    rw [show a*(r:ℤ)^2 + 2*b*r+c=(r:ℤ)^2*a+2*r*b+c by ring] at hy
    exact ⟨hh.1.compact,recolor hi h' (by decide) hb.2.1,recolor hi hy (by decide) hb.2.2.1,
      tinted hi hz hb.2.2.2⟩

lemma Reads.toEast (h : Reads i x u v f) (hi : i<n) (hr : r ≤ 128)
    (hp : (f.east r).Entry (u+r*v) v) :
    Mark i (goEast (cubic f) n r x) (u+r*v) v (f.east r) := by
  have h1 := hp.hu
  have h2 := hp.hv
  have ht := hp.short
  have hs : u+r*v < span := by unfold gate at ht; unfold span; omega
  refine ⟨((length_line h.right h.left hr).value (add_comm _ _)).toReduced h1.le hs,
    h.right.compact,?_⟩
  have hh := h.coeff
  have hb := hp.bounded
  cases f with
  | two q =>
    rw [east_two] at hb ⊢
    rw [Form.Bounded] at hb
    have h' := line_step (start_line hh.2.2 r) (start_line hh.2.1 r) hr (by decide)
    exact ⟨recolor hi (two_line hh.2.2 hh.2.1 hh.1 hr) (by decide : 2 ≤ 3) hb.1,
      recolor hi h' (by decide) hb.2.1,hh.2.2.compact⟩
  | three a b c d =>
    rw [east_three] at hb ⊢
    rw [Form.Bounded] at hb
    have h' := line_step (start_line hh.2.2.2 r) (start_line hh.2.2.1 r) hr (by decide)
    exact ⟨recolor hi (three_line hh.2.2.2 hh.2.2.1 hh.2.1 hh.1 hr) (by decide : 3 ≤ 3) hb.1,
      recolor hi (two_line hh.2.2.2 hh.2.2.1 hh.2.1 hr) (by decide) hb.2.1,
      recolor hi h' (by decide) hb.2.2.1,hh.2.2.2.compact⟩


def realign (n : ℕ) (x : Tape) := pick n (ones width n) x x
def splitL (d : Bool) (n : ℕ) (x : Tape) := realign n (goWest d n 1 x)
def splitR (d : Bool) (n : ℕ) (x : Tape) := realign n (goEast d n 1 x)

lemma Mark.realign (hi : i<n) (h : Mark i x u v f) : Reads i (Packed.realign n x) u v f := by
  have hs : Switch n (ones width n) := by
    constructor
    · intro t; rw [ones_small (by decide)]; split <;> decide
    · intro t ht
      rw [ones_small (by decide),ite_eq_right (by omega : ¬ t<n)]
  exact h.take_left hi hs ((hs.flag_iff).mp (flag_all hi)) x

lemma unit_alarm (hi : i<n) (h : Reads i x u v f) (he : unitValue f.mid) :
    flag i (alarm (cubic f) n x) = true := by
  have hw : ¬ IsOn i (wSign (cubic f) n 1 x) := by
    rw [wSign,west_iff hi (mult_le (by decide)) (h.west_value (by decide)),Nat.cast_one,
      Form.eval_mid]
    unfold unitValue at he
    omega
  have hv : IsOn i (eSign (cubic f) n 1 x) := by
    by_contra hm
    have hr := (east_iff hi (mult_le (by decide : 1≤128)) (h.east_value (by decide))).mp hm
    rw [Nat.cast_one,Form.eval_mid] at hr
    unfold unitValue at he
    omega
  apply IsOn.flagged
  unfold IsOn at hv ⊢
  rw [alarm,digit_xor,(wSwitch _ _ _ _).off hw,hv,Nat.zero_xor]

theorem OpenLane.fork (hi : i<n) (h : OpenLane d i x) :
    flag i (alarm d n x) = true ∨ OpenLane d i (splitL d n x) ∨ OpenLane d i (splitR d n x) := by
  obtain ⟨u,v,f,rfl,h,r⟩ := h
  rcases h.branch with e|e|e
  · exact .inl (unit_alarm hi r e)
  · right; left
    have he : (f.west (↑(1:ℕ))).Entry u ((↑(1:ℕ))*u+v) := by simpa using e
    exact ⟨_,_,_,west_type _ _,he,(r.toWest hi (by decide) he).realign hi⟩
  right; right
  have he : (f.east (↑(1:ℕ))).Entry (u+(↑(1:ℕ))*v) v := by simpa using e
  exact ⟨_,_,_,east_type _ _,he,(r.toEast hi (by decide) he).realign hi⟩

end BealWork.Packed
end

/- Moving.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

abbrev Query := ℕ → ℕ → Tape → ℕ
abbrev State := ℕ → Tape → Prop

def Sound (P : State) (f : Query) := ∀ {n i m x}, i < n → flag i m = true → P i x →
    flag i (f n m x) = true

def Carries (i : ℕ) (x : Tape) (j : ℕ) (y : Tape) : Prop :=
  ∀ {u v : ℤ} {f : Form}, Reads i x u v f → Reads j y u v f

def Stable (P : State) := ∀ {i x j y}, Carries i x j y → P i x → P j y

variable {d : Bool} {i j k r n m : ℕ} {x y : Tape}

lemma stable_possible (d : Bool) : Stable (Possible d) := by
  rintro i x j y h ⟨u,v,f,he,hf,hr⟩
  exact ⟨u,v,f,he,hf,h hr⟩

def fall (r x : ℕ) := x >>> (width*r)
def push (r x : ℕ) := x <<< (width*r)
lemma flag_fall (i r x : ℕ) : flag i (fall r x) = flag (r+i) x := by
  rw [flag,flag,fall,Nat.testBit_shiftRight,Nat.mul_add]

lemma flag_push (i r x : ℕ) :
    flag i (push r x) = (decide (r ≤ i) && flag (i-r) x) := by
  simp only [push,flag,Nat.testBit_shiftLeft,Nat.mul_sub]
  have h : width*i ≥ width*r ↔ r ≤ i := by unfold width; omega
  simp [h]

lemma digit_fall (i r x : ℕ) : digit width (fall r x) i = digit width x (r+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit,fall,Nat.testBit_shiftRight,Nat.mul_add,Nat.add_assoc]

def slide (r : ℕ) (x : Tape) : Tape :=
  ⟨fall r x.a,fall r x.b,fall r x.c,fall r x.d,fall r x.u,fall r x.v⟩

lemma move_raw {u : ℤ} {a : ℕ} (hr : r ≤ i) (h : Raw i a u) :
    Raw (i-r) (fall r a) u := by
  constructor
  · intro l
    rw [digit_fall]
    exact h.small _
  rw [digit_fall,Nat.add_sub_of_le hr,h.exact']

lemma carries_slide (hr : r ≤ i) (x : Tape) : Carries i x (i-r) (slide r x) := by
  intro u v f h
  refine ⟨move_raw hr h.left,move_raw hr h.right,?_⟩
  have hh := h.coeff
  cases f with
  | two q => exact ⟨move_raw hr hh.1,move_raw hr hh.2.1,move_raw hr hh.2.2⟩
  | three a b c d =>
    exact ⟨move_raw hr hh.1,move_raw hr hh.2.1,move_raw hr hh.2.2.1,move_raw hr hh.2.2.2⟩

lemma choose_lane (hi : i<n) (m : ℕ) : IsOn i (lane n 0 m) ↔ flag i m = true := by
  rw [← (lane_switch n _ _).flag_iff,lane,bits,Nat.shiftRight_zero,flag_and,flag_all hi,
    Bool.and_true]

def drift (n m r a : ℕ) := choose n (lane n 0 m) (fall r a) a
def driftTape (n m r : ℕ) (x : Tape) :=
  pick n (lane n 0 m) (slide r x) x

lemma stays (hi : i<n) (he : flag i m = false) (x : Tape) (r : ℕ) :
    Carries i x i (driftTape n m r x) := by
  intro u v f h
  exact h.mark.take_right hi (lane_switch _ _ _) (by rw [choose_lane hi,he];decide) _

lemma moves (hi : i<n) (hr : r ≤ i) (he : flag (i-r) m = true) (x : Tape) :
    Carries i x (i-r) (driftTape n m r x) := by
  intro u v f h
  have hj : i-r < n := by omega
  exact (carries_slide hr x h).mark.take_left hj (lane_switch _ _ _) ((choose_lane hj m).mpr he) _

end BealWork.Packed
end

/- Braid.lean -/
section
namespace BealWork.Packed



 
def swapStep (k z : ℕ) (run : ℕ → Query) : Query := fun n m x =>
  let r := 2^k
  let traveling := m &&& lane n k z
  let hold := m ^^^ traveling
  let land := fall r traveling
  bif (Nat.beq (push r land) traveling && Nat.beq (land &&& hold) 0) then
    let ans := run (drift n land r z) n (land ||| hold) (driftTape n land r x)
    (ans &&& hold) ||| (push r ans &&& traveling)
  else m

variable {P : State} {f : Query}

lemma sound_swap (hp : Stable P) (k z : ℕ) {run : ℕ → Query} (hs : ∀ y, Sound P (run y)) :
    Sound P (swapStep k z run) := by
  intro n i m x hi hm h
  let r := 2^k
  let traveling := m &&& lane n k z
  let hold := m ^^^ traveling
  let land := fall r traveling
  let go := run (drift n land r z)
  let ans := go n (land ||| hold) (driftTape n land r x)
  change flag i (bif (Nat.beq (push r land) traveling && Nat.beq (land &&& hold) 0)
    then ((ans &&& hold) ||| (push r ans &&& traveling)) else m) = true
  cases hc : (Nat.beq (push r land) traveling && Nat.beq (land &&& hold) 0) with
  | false => exact hm
  | true =>
    change flag i ((ans &&& hold) ||| (push r ans &&& traveling)) = true
    rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at hc
    rw [flag_or,Bool.or_eq_true,flag_and,flag_and]
    cases ht : flag i traveling with
    | false =>
      left
      have hy : flag i hold = true := by rw [show hold=m ^^^ traveling from rfl,flag_xor,ht,hm];rfl
      have hl : flag i land = false := by
        have ho := congrArg (flag i) hc.2
        rwa [flag_and,hy,Bool.and_true,flag_zero] at ho
      rw [Bool.and_eq_true]
      refine ⟨hs _ hi ?_ (hp (stays hi hl x r) h),hy⟩
      rw [flag_or,hy,Bool.or_true]
    | true =>
      right
      have he := congrArg (flag i) hc.1
      rw [flag_push,ht,Bool.and_eq_true,decide_eq_true_eq] at he
      have hj : i-r < n := lt_of_le_of_lt (Nat.sub_le _ _) hi
      have ha : flag (i-r) ans = true := by
        apply hs _ hj _ (hp (moves hi he.1 he.2 x) h)
        rw [flag_or,he.2,Bool.true_or]
      rw [flag_push,decide_eq_true he.1,ha]
      rfl

def trim (n : ℕ) (x : Tape) := pick n (ones width n) x x
def shorten (c : ℕ) (f : Query) : Query := fun _n m x =>
  bif Nat.beq (fall c m) 0 then f c m (trim c x) else m

lemma trim_carries {i n : ℕ} (hi : i<n) (x : Tape) : Carries i x i (trim n x) := by
  have hs : Switch n (ones width n) := by
    constructor
    · intro t; rw [ones_small (by decide)]; split <;> decide
    · intro t ht; rw [ones_small (by decide),ite_eq_right (by omega : ¬ t<n)]
  intro u v f h
  exact h.mark.take_left hi hs ((hs.flag_iff).mp (flag_all hi)) _

lemma sound_shorten (hp : Stable P) (c : ℕ) (hs : Sound P f) : Sound P (shorten c f) := by
  intro n i m x hi hm h
  unfold shorten
  cases hc : Nat.beq (fall c m) 0 with
  | false => exact hm
  | true =>
    have hr : i<c := by
      by_contra! hh
      rw [Nat.beq_eq] at hc
      have he := congrArg (flag (i-c)) hc
      rw [flag_fall,Nat.add_sub_of_le hh,hm,flag_zero] at he
      contradiction
    exact hs hr hm (hp (trim_carries hr x) h)

def plait (f : Query) (n c : ℕ) : ℕ → ℕ → ℕ → Query
  | 0, _, _ => shorten c f
  | t+1, k, z =>
    if 2^k < n then swapStep k z (plait f n c t (k+1)) else shorten c f

lemma sound_plait (hp : Stable P) (hs : Sound P f) (n c t k z : ℕ) :
    Sound P (plait f n c t k z) := by
  induction t generalizing k z with
  | zero => exact sound_shorten hp c hs
  | succ t ih =>
    rw [plait]
    split
    · exact sound_swap hp k z (ih (k+1))
    exact sound_shorten hp c hs

def braid (f : Query) : Query := fun n m x =>
  bif Nat.beq m 0 then 0 else
  let b := ones width n
  let z := (b ^^^ (m &&& b))*b
  let c := n-((fall (n-1) z) % (2^width))
  plait f n c 22 0 z n m x

theorem sound_braid (hp : Stable P) (hs : Sound P f) : Sound P (braid f) := by
  intro n i m x hi hm h
  unfold braid
  cases he : Nat.beq m 0 with
  | true => rw [Nat.beq_eq] at he; rw [he,flag_zero] at hm; contradiction
  | false => exact sound_plait hp hs _ _ _ _ _ hi hm h

end BealWork.Packed
end

/- Pursue.lean -/
section
namespace BealWork.Packed


 
def march (d : Bool) (next : Query) (n m : ℕ) : List ℕ → Tape → ℕ
  | [], x => next n (m &&& pending n x) x
  | r::rs, x =>
    if r = 1 then (m &&& alarm d n x) ||| march d next n m rs (step d n x)
    else if r ≤ 128 then march d next n m rs (shift d n r x)
    else m

def pursue (d : Bool) : List (List ℕ) → Query
  | [] => fun _ m _ => m
  | s::ss => braid (fun n m x => march d (pursue d ss) n m s x)

variable {d : Bool} {next : Query}

lemma sound_march (hs : Sound (Possible d) next) (s : List ℕ) :
    Sound (Possible d) (fun n m x => march d next n m s x) := by
  intro n i m x hi hm h
  change flag i (march d next n m s x) = true
  induction s generalizing x with
  | nil =>
    rw [march]
    exact hs hi (by rw [flag_and,Bool.and_eq_true]; exact ⟨hm,h.pending hi⟩) h
  | cons r rs ih =>
    rw [march]
    split
    · rw [flag_or,Bool.or_eq_true]
      rcases h.step hi with ha|ha
      · exact .inl (by rw [flag_and,hm,ha.flagged];rfl)
      exact .inr (ih ha)
    split
    · exact ih (h.shift hi (by assumption))
    exact hm

theorem sound_pursue (d : Bool) (ss : List (List ℕ)) :
    Sound (Possible d) (pursue d ss) := by
  induction ss with
  | nil => exact fun _ h _ => h
  | cons s ss ih =>
    rw [pursue]
    exact sound_braid (stable_possible _) (sound_march ih s)

end BealWork.Packed
end

/- Scout.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

lemma stable_open (d : Bool) : Stable (OpenLane d) := by
  rintro i x j y h ⟨u,v,f,he,hf,hr⟩
  exact ⟨u,v,f,he,hf,h hr⟩

variable {n i : ℕ} {x : Tape} {d : Bool} {f : Query}

lemma OpenLane.pending (hi : i<n) (h : OpenLane d i x) :
    flag i (Packed.pending n x) = true := by
  obtain ⟨u,v,f,_,hp,h⟩ := h
  have he := (h.left.add h.right (by decide)).add
    (Wire.fixed hi (by decide : top-gate < 2^width)) (by decide)
  have hh : u+v+((top-gate:ℕ):ℤ) < (2:ℤ)^79 := by
    have hs := hp.short
    unfold top gate at *
    omega
  have hn : ¬ IsOn i (lane n 79 (x.u+x.v+fill width n (top-gate))) := by
    rw [bit_gate hi (by decide) he (by omega)]
    omega
  apply IsOn.flagged
  rw [IsOn,Packed.pending,digit_xor,ones_small (by decide),ite_eq_left hi,
    (lane_switch _ _ _).off hn,Nat.xor_zero]


def forkBoth (d : Bool) (f : Query) : Query := fun n m x =>
  (m &&& alarm d n x) ||| f n m (splitL d n x) ||| f n m (splitR d n x)

lemma sound_fork (h : Sound (OpenLane d) f) : Sound (OpenLane d) (forkBoth d f) := by
  intro n i m x hi hm hx
  rw [forkBoth,flag_or,Bool.or_eq_true,flag_or,Bool.or_eq_true,flag_and]
  rcases hx.fork hi with e|e|e
  · exact .inl (.inl (by rw [hm,e]; rfl))
  · exact .inl (.inr (h hi hm e))
  · exact .inr (h hi hm e)

def separate (d : Bool) (ss : List (List ℕ)) (f : Query) : Query := fun n m x =>
  let work := m &&& pending n x
  let straight := aimed d n x
  let both := work &&& invMask n (still d n x ||| straight)
  pursue d ss n (work &&& straight) (face d n x) ||| f n both x

lemma sound_separate (ss : List (List ℕ)) (h : Sound (OpenLane d) f) :
    Sound (OpenLane d) (separate d ss f) := by
  intro n i m x hi hm hx
  unfold separate
  dsimp only
  rw [flag_or,Bool.or_eq_true]
  cases e : flag i (aimed d n x) with
  | true =>
    left
    apply sound_pursue d ss hi _ (hx.aimed hi e)
    rw [flag_and,flag_and,hm,hx.pending hi,e]
    rfl
  | false =>
    right
    apply h hi _ hx
    rw [flag_and,flag_and,hm,hx.pending hi,flag_inv hi,flag_or,hx.not_still hi,e]
    rfl

def scout (d : Bool) (ss : List (List ℕ)) : ℕ → Query
  | 0 => separate d ss (fun _ m _ => m)
  | t+1 => separate d ss (braid (forkBoth d (scout d ss t)))

theorem sound_scout (d : Bool) (ss : List (List ℕ)) (t : ℕ) :
    Sound (OpenLane d) (scout d ss t) := by
  induction t with
  | zero => exact sound_separate ss (fun _ h _ => h)
  | succ t ih => exact sound_separate ss (sound_braid (stable_open _) (sound_fork ih))

end BealWork.Packed
end

/- Glue.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def glue (n x y : ℕ) := (x &&& fill width n (span-1)) ||| push n y

variable {i n x y : ℕ} {u : ℤ}

lemma head_flag (hi : i<n) (x y : ℕ) : flag i (glue n x y) = flag i x := by
  have hh : flag i (fill width n (span-1)) = true := by
    rw [flag_digit,filled (by decide) (by decide : span-1 < 2^width) hi]
    decide
  rw [glue,flag_or,flag_and,hh,Bool.and_true,flag_push,decide_eq_false (by omega : ¬ n ≤ i)]
  simp

lemma tail_flag (n i x y : ℕ) : flag (n+i) (glue n x y) = flag i y := by
  have he : flag (n+i) (fill width n (span-1)) = false := by
    apply unset
    rw [digit_fill (by decide) (by decide : span-1 < 2^width),
      ite_eq_right (by omega : ¬ n+i < n)]
  rw [glue,flag_or,flag_and,he,Bool.and_false,Bool.false_or,flag_push,
    decide_eq_true (by omega : n ≤ n+i),Bool.true_and,Nat.add_sub_cancel_left]

lemma head_push (hi : i<n) (y : ℕ) : digit width (push n y) i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,push,Nat.testBit_shiftLeft]
  by_cases e : k<width
  · have : ¬width*i+k ≥ width*n := by unfold width at *; omega
    simp [this]
  simp [e]

lemma tail_push (n y i : ℕ) : digit width (push n y) (n+i) = digit width y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit,push,Nat.testBit_shiftLeft,Nat.mul_add,Nat.add_assoc,
    Nat.add_sub_cancel_left,decide_eq_true (by omega : width*n+(width*i+k) ≥ width*n),Bool.true_and]

lemma head_digit (hi : i<n) (x y : ℕ) : digit width (glue n x y) i = digit width x i % span := by
  rw [glue,digit_or,head_push hi,Nat.or_zero,digit_and,filled (by decide)
    (by decide : span-1 < 2^width) hi,Nat.and_two_pow_sub_one_eq_mod]

lemma tail_digit (n i x y : ℕ) : digit width (glue n x y) (n+i) = digit width y i := by
  rw [glue,digit_or,tail_push,digit_and,digit_fill (by decide)
    (by decide : span-1 < 2^width),ite_eq_right (by omega : ¬ n+i < n),Nat.and_zero,Nat.zero_or]


 
def glueN (n m x y : ℕ) := glue n x (y &&& fill width m (span-1))

lemma glueN_left (hi : i<n) (x y m : ℕ) : flag i (glueN n m x y) = flag i x :=
  head_flag hi _ _

lemma glueN_right {m : ℕ} (hi : i < m) (x y n : ℕ) : flag (n+i) (glueN n m x y) = flag i y := by
  rw [glueN,tail_flag,flag_and]
  have ht : flag i (fill width m (span-1)) = true := by
    rw [flag_digit,filled (by decide) (by decide : span-1 < 2^width) hi];decide
  rw [ht,Bool.and_true]

def attach (n m : ℕ) (x y : Tape) : Tape :=
  ⟨glueN n m x.a y.a,glueN n m x.b y.b,glueN n m x.c y.c,glueN n m x.d y.d,
    glueN n m x.u y.u,glueN n m x.v y.v⟩

lemma small_glueN (n m x y : ℕ) : Small width (glueN n m x y) (span-1) := by
  intro i
  rcases lt_or_ge i n with h|h
  · rw [glueN,head_digit h]
    have := Nat.mod_lt (digit width x i) (by decide : 0<span)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [glueN,tail_digit]
  exact small_mask (small_fill (by decide) (by decide : span-1<2^width) _) _ j

lemma Raw.beginning (hi : i<n) (h : Raw i x u) (m y : ℕ) : Raw i (glueN n m x y) u := by
  refine ⟨small_glueN _ _ _ _,?_⟩
  rw [glueN,head_digit hi,Nat.mod_eq_of_lt ((h.small i).trans_lt (by decide : span-1 < span)),h.exact']

lemma Raw.ending {m : ℕ} (hi : i < m) (h : Raw i y u) (n x : ℕ) :
    Raw (n+i) (glueN n m x y) u := by
  refine ⟨small_glueN _ _ _ _,?_⟩
  rw [glueN,tail_digit,digit_and,filled (by decide) (by decide : span-1 < 2^width) hi,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ((h.small i).trans_lt (by decide : span-1 < span)),h.exact']

lemma begin_attach (hi : i<n) (m : ℕ) (x y : Tape) : Carries i x i (attach n m x y) := by
  intro u v f h
  refine ⟨h.left.beginning hi _ _,h.right.beginning hi _ _,?_⟩
  have he := h.coeff
  cases f with
  | two q => exact ⟨he.1.beginning hi _ _,he.2.1.beginning hi _ _,he.2.2.beginning hi _ _⟩
  | three a b c d => exact ⟨he.1.beginning hi _ _,he.2.1.beginning hi _ _,
      he.2.2.1.beginning hi _ _,he.2.2.2.beginning hi _ _⟩

lemma end_attach {m : ℕ} (hi : i < m) (n : ℕ) (x y : Tape) :
    Carries i y (n+i) (attach n m x y) := by
  intro u v f h
  refine ⟨h.left.ending hi _ _,h.right.ending hi _ _,?_⟩
  have he := h.coeff
  cases f with
  | two q => exact ⟨he.1.ending hi _ _,he.2.1.ending hi _ _,he.2.2.ending hi _ _⟩
  | three a b c d => exact ⟨he.1.ending hi _ _,he.2.1.ending hi _ _,
      he.2.2.1.ending hi _ _,he.2.2.2.ending hi _ _⟩

end BealWork.Packed
end

/- Batch.lean -/
section
namespace BealWork.Packed

structure Batch where
  n : ℕ
  ready : Bool
  tape : Tape
  work : ℕ
  axes : ℕ
  retry : ℕ → Bool

namespace Batch
def Needs (d : Bool) (a : Batch) (i : ℕ) :=
  flag i a.axes = true ∨ (flag i a.work = true ∧ OpenLane d i a.tape)


 
def Detects (d : Bool) (a : Batch) (P : Prop) : Prop :=
  ¬P → a.ready = true → ∃ i, i < a.n ∧ a.Needs d i ∧
    ∀ m, flag i m = true → a.retry m = true → False

def finallyCheck (a : Batch) (m : ℕ) := Nat.beq m 0 || a.retry m
def check (a : Batch) (f : Query) :=
  a.ready && a.finallyCheck (a.axes ||| f a.n a.work a.tape)

def cat (a b : Batch) : Batch :=
  ⟨a.n+b.n,a.ready && b.ready,attach a.n b.n a.tape b.tape,
    glueN a.n b.n a.work b.work,glueN a.n b.n a.axes b.axes,
    fun m => a.finallyCheck (m &&& ones width a.n) && b.finallyCheck (fall a.n m)⟩

def finished (p : Bool) : Batch := ⟨0,p,⟨0,0,0,0,0,0⟩,0,0,fun _ => true⟩
def gateBy (p : Bool) (a : Batch) : Batch := if p then a else finished false

variable {P : Prop} {a b : Batch} {d : Bool} {i m : ℕ} {f : Query}

lemma retry_of_flag (hm : flag i m = true) (ht : a.finallyCheck m = true) :
    a.retry m = true := by
  rw [finallyCheck,Bool.or_eq_true,Nat.beq_eq] at ht
  rcases ht with rfl|h
  · rw [flag_zero] at hm
    contradiction
  exact h

lemma Detects.conclude (ha : a.Detects d P) (hs : Sound (OpenLane d) f)
    (h : a.check f = true) : P := by
  by_contra hp
  rw [check,Bool.and_eq_true] at h
  obtain ⟨i,hi,hn,hr⟩ := ha hp h.1
  have hm : flag i (a.axes ||| f a.n a.work a.tape) = true := by
    rw [flag_or,Bool.or_eq_true]
    exact hn.imp_right (fun h => hs hi h.1 h.2)
  exact hr _ hm (retry_of_flag hm h.2)

lemma Detects.head (ha : a.Detects d P) (b : Batch) : (a.cat b).Detects d P := by
  intro hp h
  change (a.ready && b.ready) = true at h
  obtain ⟨i,hi,hn,hr⟩ := ha hp (Bool.and_eq_true_iff.mp h).1
  refine ⟨i,hi.trans_le (Nat.le_add_right _ _),?_,?_⟩
  · simp only [Needs,cat,glueN_left hi]
    exact hn.imp_right (fun h => ⟨h.1,stable_open d (begin_attach hi _ _ _) h.2⟩)
  intro m hm hg
  simp only [cat,Bool.and_eq_true] at hg
  have hh : flag i (m &&& ones width a.n) = true := by
    rw [flag_and,hm,flag_all hi];rfl
  exact hr _ hh (retry_of_flag hh hg.1)

lemma Detects.tail (hb : b.Detects d P) (a : Batch) : (a.cat b).Detects d P := by
  intro hp h
  change (a.ready && b.ready) = true at h
  obtain ⟨i,hi,hn,hr⟩ := hb hp (Bool.and_eq_true_iff.mp h).2
  refine ⟨a.n+i,Nat.add_lt_add_left hi _,?_,?_⟩
  · simp only [Needs,cat,glueN_right hi]
    exact hn.imp_right (fun h => ⟨h.1,stable_open d (end_attach hi _ _ _) h.2⟩)
  intro m hm hg
  simp only [cat,Bool.and_eq_true] at hg
  have hh : flag i (fall a.n m) = true := by rw [flag_fall,hm]
  exact hr _ hh (retry_of_flag hh hg.2)

lemma Detects.guard {p : Bool} (ha : p = true → a.Detects d P) : (gateBy p a).Detects d P := by
  unfold gateBy
  split
  · exact ha (by assumption)
  intro _ h
  contradiction

lemma done {p : Bool} (h : p = true → P) : (finished p).Detects d P :=
  fun hn hp => (hn (h hp)).elim

def drain (a : Batch) (f : Query) := finished (a.check f)
lemma Detects.drain (h : a.Detects d P) (hs : Sound (OpenLane d) f) :
    (a.drain f).Detects d P := done (h.conclude hs)

def cap (a : Batch) (l : ℕ) (f : Query) := if l ≤ a.n then a.drain f else a
lemma Detects.cap (h : a.Detects d P) (l : ℕ) (hs : Sound (OpenLane d) f) :
    (a.cap l f).Detects d P := by
  unfold Batch.cap
  split
  · exact h.drain hs
  exact h

end Batch
end BealWork.Packed
end

/- Clean.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def LocalOpen (d : Bool) (i : ℕ) (x : Tape) :=
  ∃ u v f, cubic f = d ∧ f.Entry u v ∧ Mark i x u v f

def Batch.Live (d : Bool) (a : Batch) (i : ℕ) :=
  flag i a.axes = true ∨ (flag i a.work = true ∧ LocalOpen d i a.tape)

def Batch.Clean (d : Bool) (a : Batch) :=
  a.ready = true ∧ ∃ m, a.finallyCheck (m &&& ones width a.n) = true ∧
    ∀ i, i < a.n → a.Live d i → flag i m = true

def Batch.clearTest (a : Batch) (f : Query) :=
  a.ready && a.finallyCheck ((a.axes ||| f a.n a.work (realign a.n a.tape)) &&& ones width a.n)

variable {n m i j a b x y : ℕ} {d : Bool} {P : Prop} {T U : Batch} {z w : Tape} {v : ℤ}

theorem Batch.Clean.conclude (h : T.Clean d) (ht : T.Detects d P) : P := by
  by_contra hp
  obtain ⟨hr,m,hm,hf⟩ := h
  obtain ⟨k,hk,he,hs⟩ := ht hp hr
  have hl : T.Live d k := by
    rcases he with h|⟨h,u,v,f,h1,h2,h3⟩
    · exact .inl h
    exact .inr ⟨h,u,v,f,h1,h2,h3.mark⟩
  have hx : flag k (m &&& ones width T.n) = true := by rw [flag_and,hf k hk hl,flag_all hk];rfl
  exact hs _ hx (retry_of_flag hx hm)

theorem Batch.clean_test {f : Query} (hf : Sound (OpenLane d) f)
    (h : T.clearTest f = true) : T.Clean d := by
  rw [clearTest,Bool.and_eq_true] at h
  refine ⟨h.1,_,h.2,?_⟩
  intro k hk he
  rw [flag_or,Bool.or_eq_true]
  rcases he with h|⟨h,u,v,g,h1,h2,h3⟩
  · exact .inl h
  exact .inr (hf hk h ⟨u,v,g,h1,h2,h3.realign hk⟩)

lemma digit_ext (h : ∀ i, digit width x i = digit width y i) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro k
  have he := congrArg (fun m : ℕ => m.testBit (k % width)) (h (k/width))
  simpa only [digit_bit,decide_eq_true (Nat.mod_lt k (by decide : 0<width)),
    Bool.true_and,Nat.div_add_mod] using he

lemma fall_digit (n m i : ℕ) : digit width (fall n m) i = digit width m (n+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit,fall,Nat.testBit_shiftRight,Nat.mul_add,Nat.add_assoc]

lemma clip_left (n m a b : ℕ) :
    ((glue n a b &&& ones width (n+m)) &&& ones width n) = a &&& ones width n := by
  apply digit_ext
  intro i
  simp only [digit_and,ones_small (by decide : 0<width)]
  by_cases hi : i<n
  · rw [ite_eq_left hi,ite_eq_left (by omega : i<n+m),head_digit hi,
      show span = 2^56 from rfl,show (1:ℕ) = 2^1-1 from rfl]
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    change digit width a i % (2^56) % 2 % 2 = digit width a i % 2
    omega
  simp [hi]

lemma clip_right (n m a b : ℕ) :
    fall n (glue n a b &&& ones width (n+m)) = b &&& ones width m := by
  apply digit_ext
  intro i
  rw [fall_digit,digit_and,digit_and,ones_small (by decide),ones_small (by decide),
    tail_digit]
  simp only [Nat.add_lt_add_iff_left]

lemma Reduced.front (hi : i<n) (h : Reduced i (glueN n m x y) v) :
    Reduced i x v := by
  unfold Reduced at *
  rw [glueN,head_digit hi,Int.natCast_emod,Int.emod_emod] at h
  exact h

lemma Reduced.back (hi : i < m) (h : Reduced (n+i) (glueN n m x y) v) :
    Reduced i y v := by
  unfold Reduced at *
  rw [glueN,tail_digit,digit_and,filled (by decide) (by decide : span-1<2^width) hi,
    Nat.and_two_pow_sub_one_eq_mod,Int.natCast_emod,Int.emod_emod] at h
  exact h

lemma LocalOpen.front (hi : i<n) (h : LocalOpen d i (attach n m z w)) : LocalOpen d i z := by
  obtain ⟨a,b,f,ht,he,g⟩ := h
  refine ⟨a,b,f,ht,he,g.left.front hi,g.right.front hi,?_⟩
  have hh := g.coeff
  cases f with
  | two q => exact ⟨hh.1.front hi,hh.2.1.front hi,hh.2.2.front hi⟩
  | three a b c d => exact ⟨hh.1.front hi,hh.2.1.front hi,hh.2.2.1.front hi,hh.2.2.2.front hi⟩

lemma LocalOpen.back (hi : i < m) (h : LocalOpen d (n+i) (attach n m z w)) : LocalOpen d i w := by
  obtain ⟨a,b,f,ht,he,g⟩ := h
  refine ⟨a,b,f,ht,he,g.left.back hi,g.right.back hi,?_⟩
  have hh := g.coeff
  cases f with
  | two q => exact ⟨hh.1.back hi,hh.2.1.back hi,hh.2.2.back hi⟩
  | three a b c d => exact ⟨hh.1.back hi,hh.2.1.back hi,hh.2.2.1.back hi,hh.2.2.2.back hi⟩

lemma Batch.Clean.cat (h : T.Clean d) (g : U.Clean d) : (T.cat U).Clean d := by
  obtain ⟨ht,a,ha,h1⟩ := h
  obtain ⟨hu,b,hb,h2⟩ := g
  refine ⟨by simp [Batch.cat,ht,hu],glue T.n a b,?_,?_⟩
  · rw [finallyCheck,Bool.or_eq_true]
    right
    simp only [Batch.cat,clip_left,clip_right,ha,hb,Bool.and_self]
  intro k hk he
  change k < T.n+U.n at hk
  rcases lt_or_ge k T.n with e|e
  · rw [head_flag e]
    apply h1 k e
    simp only [Live,Batch.cat,glueN_left e] at he
    exact he.imp_right (fun h => ⟨h.1,h.2.front e⟩)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  have hi : i<U.n := by omega
  rw [tail_flag]
  apply h2 i hi
  simp only [Live,Batch.cat,glueN_right hi] at he
  exact he.imp_right (fun h => ⟨h.1,h.2.back hi⟩)

lemma Batch.Clean.done (d : Bool) : (Batch.finished true).Clean d := by
  exact ⟨rfl,0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

end BealWork.Packed
end

/- Hurdle.lean -/
section
namespace BealWork.Packed
open BealWork.Cone


 
def strong (p : Bool) (n e x : ℕ) :=
  if p then onWest n e x else invMask n (offEast n e x)

def wall (p d : Bool) (n r : ℕ) (x : Tape) :=
  let z := if d then x.c else x.b
  strong p n 1 x.d &&& strong p n ((r+1)^1) (mix r z x.d) &&&
    (if d then strong p n ((r+1)^2) (poly2 r x.b x.c x.d) else ones width n) &&&
    strong p n (mult d r) (westValue d r x)

def crossWall (d : Bool) (n r : ℕ) (x : Tape) :=
  lane n 0 (wall true d n r x ||| wall false d n r x)

variable {i n r z e : ℕ} {x : Tape} {f : Form} {u v : ℤ} {d p : Bool}

lemma strong_spec (p : Bool) (hi : i<n) (he : e ≤ 129^3) (h : Wide i z e u) :
    flag i (strong p n e z) = true ↔ (if p then 2 ≤ u else u ≤ -2) := by
  cases p
  · rw [strong,ite_eq_right (by decide : ¬ false = true),flag_inv hi,Bool.not_eq_true',
      ← Bool.not_eq_true,(show Switch n (offEast n e z) from lane_switch _ _ _).flag_iff,east_iff hi he h]
    <;> rfl
  rw [strong,ite_eq_left rfl,(show Switch n (onWest n e z) from lane_switch _ _ _).flag_iff,west_iff hi he h]
  <;> rfl

set_option maxHeartbeats 1900000 in
lemma wall_spec (p : Bool) (hi : i<n) (hr : r ≤ 128) (h : Reads i x u v f)
    (he : flag i (wall p (cubic f) n r x) = true) :
    (if p then f else f.flipSign).guardWest r = true := by
  have h1 : (r+1)^1 ≤ 129^3 := (Nat.pow_le_pow_left (by omega : r+1 ≤ 129) 1).trans (by decide)
  have h2 : (r+1)^2 ≤ 129^3 := mult_le (d:=false) hr
  have hv := strong_spec p hi (mult_le hr) (h.west_value hr)
  have hh := h.coeff
  rw [wall,flag_and,Bool.and_eq_true,hv,flag_and,Bool.and_eq_true,flag_and,Bool.and_eq_true] at he
  cases f with
  | two q =>
    have ha := strong_spec p hi (by decide) (widen hh.2.2)
    have hb := strong_spec p hi h1 (asWide (line_step (start_line hh.2.1 r)
      (start_line hh.2.2 r) hr (by decide)) (by decide))
    simp only [cubic,Bool.false_eq_true,↓reduceIte,ha,hb,Form.eval,Quad.eval,one_pow,mul_one] at he
    cases p <;> simp only [Bool.false_eq_true,↓reduceIte,Form.flipSign,Quad.flipSign,
      Form.guardWest,decide_eq_true_eq,neg_mul,mul_neg] at he ⊢ <;> omega
  | three a b c d =>
    have ha := strong_spec p hi (by decide) (widen hh.2.2.2)
    have hb := strong_spec p hi h1 (asWide (line_step (start_line hh.2.2.1 r)
      (start_line hh.2.2.2 r) hr (by decide)) (by decide))
    have hc := strong_spec p hi h2 (asWide (two_line hh.2.1 hh.2.2.1 hh.2.2.2 hr) (by decide))
    rw [show b*(r:ℤ)^2+2*c*r+d=(r:ℤ)^2*b+2*r*c+d by ring] at hc
    simp only [cubic,↓reduceIte,ha,hb,hc,Form.eval,one_pow,mul_one] at he
    cases p <;> simp only [Bool.false_eq_true,↓reduceIte,Form.flipSign,
      Form.guardWest,decide_eq_true_eq,neg_mul,mul_neg] at he ⊢ <;> omega

lemma crossWall_spec (hi : i<n) (hr : r ≤ 128) (h : Reads i x u v f)
    (he : IsOn i (crossWall (cubic f) n r x)) :
    f.fence r = true := by
  rw [crossWall,lane_zero hi,flag_or,Bool.or_eq_true] at he
  rw [Form.fence,Bool.or_eq_true]
  exact he.imp (fun e => wall_spec true hi hr h e) (fun e => wall_spec false hi hr h e)

def stride (d : Bool) (n r : ℕ) (x : Tape) :=
  pick n (crossWall d n r x) (goWest d n r x) x

lemma OpenLane.stride (hi : i<n) (hr : r ≤ 128) (hr' : 0<r) (h : OpenLane d i x) :
    OpenLane d i (Packed.stride d n r x) := by
  obtain ⟨u,v,f,rfl,h,q⟩ := h
  by_cases he : IsOn i (crossWall (cubic f) n r x)
  · obtain ⟨j,k,hj,hk,hq,hf,hb⟩ := h.point
    have hj' := Form.past_fence hj hk (by positivity : (0:ℤ) < r) hf (crossWall_spec hi hr q he)
    have hp : (f.west r).Entry u (r*u+v) := by
      have h1 := h.hu
      have h2 := h.hv
      refine ⟨h1,by positivity,j-r*k,k,sub_pos.mpr hj',hk,?_,?_,hb.west (by positivity)⟩
      · linarith only [hq]
      rwa [Form.west_eval]
    exact ⟨_,_,_,west_type f _,hp,(q.toWest hi hr hp).take_left hi (lane_switch _ _ _) he _⟩
  exact ⟨_,_,_,rfl,h,q.mark.take_right hi (lane_switch _ _ _) he _⟩

lemma OpenLane.back (h : OpenLane d i x) : OpenLane d i (revTape d x) := by
  obtain ⟨u,v,f,rfl,h,q⟩ := h
  exact ⟨v,u,f.reverse,reverse_type f,h.reverse,q.revTape⟩

def swing (d : Bool) (n r : ℕ) (x : Tape) := stride d n r (revTape d (stride d n r x))

lemma OpenLane.swing (hi : i<n) (hr : r ≤ 128) (hr' : 0<r) (h : OpenLane d i x) :
    OpenLane d i (Packed.swing d n r x) := ((h.stride hi hr hr').back).stride hi hr hr'

end BealWork.Packed
end

/- Double.lean -/
section
namespace BealWork.Packed


 
def doubled (d : Bool) (f : Query) : Query := fun n m x =>
  let y := attach n n (splitL d n x) (splitR d n x)
  let r := f (n+n) (glueN n n m m) y
  m &&& (alarm d n x ||| r ||| fall n r)

variable {d : Bool} {f : Query}
lemma sound_doubled (h : Sound (OpenLane d) f) : Sound (OpenLane d) (doubled d f) := by
  intro n i m x hi hm hx
  unfold doubled
  dsimp only
  rw [flag_and,hm,Bool.true_and,flag_or,flag_fall,Bool.or_eq_true,flag_or,Bool.or_eq_true]
  rcases hx.fork hi with e|e|e
  · exact .inl (.inl e)
  · left;right
    apply h (by omega) _ (stable_open d (begin_attach hi _ _ _) e)
    rwa [glueN_left hi]
  right
  apply h (by omega) _ (stable_open d (end_attach hi _ _ _) e)
  rwa [glueN_right hi]

def widenGap (d : Bool) (f : Query) : Query := fun n m x =>
  f n m (swing d n 4 (swing d n 16 x))

lemma sound_widenGap (h : Sound (OpenLane d) f) : Sound (OpenLane d) (widenGap d f) :=
  fun hi hm hx => h hi hm ((hx.swing hi (by decide) (by decide)).swing hi (by decide) (by decide))

def explore (d : Bool) (ss : List (List ℕ)) : ℕ → Query
  | 0 => separate d ss (fun _ m _ => m)
  | t+1 => separate d ss (braid (widenGap d (doubled d (explore d ss t))))

theorem sound_explore (d : Bool) (ss : List (List ℕ)) (t : ℕ) :
    Sound (OpenLane d) (explore d ss t) := by
  induction t with
  | zero => exact sound_separate ss (fun _ h _ => h)
  | succ t ih =>
    exact sound_separate ss (sound_braid (stable_open _) (sound_widenGap (sound_doubled ih)))

end BealWork.Packed
end

/- Pool.lean -/
section
namespace BealWork.Packed

structure Pool where
  n : ℕ
  m : ℕ
  x : Tape
  unpack : ℕ → ℕ

abbrev Collect := ℕ → ℕ → Tape → Pool

def Pool.blank (r : ℕ) : Pool := ⟨0,0,⟨0,0,0,0,0,0⟩,fun _ => r⟩
def Pool.map (p : Pool) (f : ℕ → ℕ) : Pool := ⟨p.n,p.m,p.x,fun r => f (p.unpack r)⟩
def Pool.run (p : Pool) (f : Query) := p.unpack (f p.n p.m p.x)
def Pool.test (g : Collect) (f : Query) : Query := fun n m x => (g n m x).run f

def Pool.exchange (k z : ℕ) (run : ℕ → Collect) : Collect := fun n m x =>
  let r := 2^k
  let traveling := m &&& lane n k z
  let hold := m ^^^ traveling
  let land := fall r traveling
  bif (Nat.beq (push r land) traveling && Nat.beq (land &&& hold) 0) then
    let next := run (drift n land r z) n (land ||| hold) (driftTape n land r x)
    next.map (fun ans => (ans &&& hold) ||| (push r ans &&& traveling))
  else blank m

def Pool.cut (c : ℕ) (g : Collect) : Collect := fun _n m x =>
  bif Nat.beq (fall c m) 0 then g c m (trim c x) else blank m

def Pool.weave (g : Collect) (n c : ℕ) : ℕ → ℕ → ℕ → Collect
  | 0, _, _ => cut c g
  | t+1, k, z =>
    if 2^k < n then exchange k z (weave g n c t (k+1)) else cut c g

def Pool.compact (g : Collect) : Collect := fun n m x =>
  bif Nat.beq m 0 then blank 0 else
  let b := ones width n
  let z := (b ^^^ (m &&& b))*b
  let c := n-((fall (n-1) z) % (2^width))
  weave g n c 22 0 z n m x

namespace Pool
lemma test_exchange (k z : ℕ) (run : ℕ → Collect) (f : Query) :
    test (exchange k z run) f = swapStep k z (fun i => test (run i) f) := by
  funext n m x
  unfold test exchange swapStep
  dsimp only
  cases hc : (Nat.beq (push (2^k) (fall (2^k) (m &&& lane n k z))) (m &&& lane n k z) &&
      Nat.beq (fall (2^k) (m &&& lane n k z) &&& (m ^^^ (m &&& lane n k z))) 0) <;> rfl

lemma test_cut (c : ℕ) (g : Collect) (f : Query) :
    test (cut c g) f = shorten c (test g f) := by
  funext n m x
  unfold test cut shorten
  cases Nat.beq (fall c m) 0 <;> rfl

lemma test_weave (g : Collect) (n c t k z : ℕ) (f : Query) :
    test (weave g n c t k z) f = plait (test g f) n c t k z := by
  induction t generalizing k z with
  | zero => exact test_cut c g f
  | succ t ih =>
    rw [weave,plait]
    split
    · rw [test_exchange];simp only [ih]
    exact test_cut c g f

lemma test_compact (g : Collect) (f : Query) : test (compact g) f = braid (test g f) := by
  funext n m x
  unfold compact braid test
  dsimp only
  cases Nat.beq m 0 with
  | true => rfl
  | false =>
    dsimp only [Bool.cond_false]
    exact congrFun (congrFun (congrFun (test_weave g n _ 22 0 _ f) n) m) x
end Pool
end BealWork.Packed
end

/- Gathered.lean -/
section
namespace BealWork.Packed

def beside (n m : ℕ) (x : Tape) (p : Pool) : Pool :=
  ⟨n+p.n,glueN n p.n m p.m,attach n p.n x p.x,
    fun r => (m &&& r) ||| p.unpack (fall n r)⟩

def beyond (n m : ℕ) (x : Tape) (f : Query) : Query := fun k q y =>
  fall n (f (n+k) (glueN n k m q) (attach n k x y))

lemma sound_beyond {f : Query} {d : Bool} (n m : ℕ) (x : Tape) (hf : Sound (Possible d) f) :
    Sound (Possible d) (beyond n m x f) := by
  intro k i q y hi hm h
  rw [beyond,flag_fall]
  apply hf (by omega) _ (stable_possible d (end_attach hi _ _ _) h)
  rwa [glueN_right hi]

def classify (d : Bool) (tail : Collect) : Collect := fun n m x =>
  let work := m &&& pending n x
  let straight := aimed d n x
  let both := work &&& invMask n (still d n x ||| straight)
  beside n (work &&& straight) (face d n x) (tail n both x)

def forkPool (d : Bool) (tail : Collect) : Collect := fun n m x =>
  let y := attach n n (splitL d n x) (splitR d n x)
  let p := tail (n+n) (glueN n n m m) y
  p.map (fun r => m &&& (alarm d n x ||| r ||| fall n r))

def lanePool (d : Bool) : ℕ → Collect
  | 0 => classify d (fun _ m _ => Pool.blank m)
  | t+1 => classify d (Pool.compact (fun n m x =>
    forkPool d (lanePool d t) n m (swing d n 4 (swing d n 16 x))))

def routeAll (d : Bool) (ss : List (List ℕ)) (k : ℕ) : Query :=
  Pool.test (lanePool d k) (pursue d ss)

def SafePool (d : Bool) (g : Collect) : Prop :=
  ∀ f, Sound (Possible d) f → Sound (OpenLane d) (Pool.test g f)

lemma safe_classify {d : Bool} {g : Collect} (hg : SafePool d g) : SafePool d (classify d g) := by
  intro f hf n i m x hi hm hx
  let work := m &&& pending n x
  let good := work &&& aimed d n x
  let hard := work &&& invMask n (still d n x ||| aimed d n x)
  let y := face d n x
  let p := g n hard x
  let r := f (n+p.n) (glueN n p.n good p.m) (attach n p.n y p.x)
  change flag i ((good &&& r) ||| p.unpack (fall n r)) = true
  rw [flag_or,Bool.or_eq_true]
  cases e : flag i (aimed d n x) with
  | true =>
    have he : flag i good = true := by
      dsimp only [good,work]
      rw [flag_and,flag_and,hm,hx.pending hi,e];rfl
    left
    rw [flag_and,he,Bool.true_and]
    apply hf (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) _
      (stable_possible d (begin_attach hi _ _ _) (hx.aimed hi e))
    rwa [glueN_left hi]
  | false =>
    have he : flag i hard = true := by
      dsimp only [hard,work]
      rw [flag_and,flag_and,hm,hx.pending hi,flag_inv hi,flag_or,hx.not_still hi,e];rfl
    right
    exact hg _ (sound_beyond n good y hf) hi he hx

theorem safe_lanePool (d : Bool) (t : ℕ) : SafePool d (lanePool d t) := by
  induction t with
  | zero => exact safe_classify (by intro _ _ _ _ _ _ _ h _; exact h)
  | succ t ih =>
    rw [lanePool]
    apply safe_classify
    intro f hf
    rw [Pool.test_compact]
    exact sound_braid (stable_open d) (sound_widenGap (sound_doubled (ih f hf)))

theorem sound_routeAll (d : Bool) (ss : List (List ℕ)) (t : ℕ) :
    Sound (OpenLane d) (routeAll d ss t) :=
  safe_lanePool d t _ (sound_pursue d ss)

end BealWork.Packed
end

/- ExactHit.lean -/
section
namespace BealWork.Cone.Form

lemma Rising.before_zero {f : Form} (h : f.Rising) (he : f.mid=0) :
    f.left.skip = true := by
  rw [skip,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true,decide_eq_true_eq]
  cases f with
  | two q =>
    rw [Form.left,flipSign,nonnegative,decide_eq_true_eq,mid]
    simp only [Rising,mid,Quad.left,Quad.flipSign,Quad.mid] at *
    omega
  | three a b c d =>
    rw [Form.left,flipSign,nonnegative,decide_eq_true_eq,mid]
    simp only [Rising,mid] at h he
    omega

lemma Rising.after_zero {f : Form} (h : f.Rising) (he : f.mid=0) :
    f.right.skip = true := by
  rw [skip,Bool.or_eq_true]
  left
  rw [Bool.and_eq_true,decide_eq_true_eq]
  cases f with
  | two q =>
    rw [Form.right,nonnegative,decide_eq_true_eq,mid]
    simp only [Rising,mid,Quad.right,Quad.mid] at *
    omega
  | three a b c d =>
    rw [Form.right,nonnegative,decide_eq_true_eq,mid]
    simp only [Rising,mid] at h he
    omega

lemma Rising.not_zero {f : Form} (h : f.Rising) {j k : ℤ} (hj : 0<j) (hk : 0<k)
    (hu : unitValue (f.eval j k)) : f.mid ≠ 0 := by
  intro he
  rcases lt_trichotomy k j with hw|hw|hw
  · have ht : unitValue (f.left.eval (j-k) k) := by rwa [eval_left]
    have hh := not_skip (sub_pos.mpr hw) hk ht
    rw [h.before_zero he] at hh
    contradiction
  · subst k
    have hv : f.eval j j = 0 := by
      cases f with
      | two q =>
        rw [show (two q).eval j j = (two q).mid*j^2 by simp only [eval,mid,Quad.eval,Quad.mid];ring,
          he,zero_mul]
      | three a b c d =>
        rw [show (three a b c d).eval j j = (three a b c d).mid*j^3 by simp only [eval,mid];ring,
          he,zero_mul]
    unfold unitValue at hu
    omega
  have ht : unitValue (f.right.eval j (k-j)) := by rwa [eval_right]
  have hh := not_skip hj (sub_pos.mpr hw) ht
  rw [h.after_zero he] at hh
  contradiction

end BealWork.Cone.Form

namespace BealWork.Packed
open BealWork.Cone

def exactAlarm (d : Bool) (n : ℕ) (x : Tape) :=
  alarm d n x &&& westValue d 1 x

variable {n i : ℕ} {x : Tape} {f : Form} {u v : ℤ} {d : Bool}

lemma exact_hit {s p : ℕ} (h : Wide i p s v) (hv : unitValue v) : flag i p = true := by
  rw [flag_digit,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
  have := h.exact'
  unfold unitValue at hv
  unfold bias at this
  omega

lemma Possible.move (hi : i<n) (h : Possible d i x) :
    flag i (exactAlarm d n x) = true ∨ Possible d i (Packed.step d n x) := by
  obtain ⟨u,v,f,rfl,h,p⟩ := h
  by_cases hw : IsOn i (wSign (cubic f) n 1 x)
  · have hp := west_ok hi (by decide) h p hw
    exact .inr ⟨_,_,_,west_type f _,hp,
      (p.west hi (by decide) hp).take_left hi (wSwitch _ _ _ _) hw _⟩
  by_cases he : IsOn i (eSign (cubic f) n 1 x)
  · left
    have hm : unitValue f.mid := by
      obtain ⟨j,k,hj,hk,_,hu,_⟩ := h.point
      have hz := h.rise.not_zero hj hk hu
      rw [wSign,west_iff hi (mult_le (by decide)) (p.west_value (by decide)),Nat.cast_one,
        Form.eval_mid] at hw
      have h' : ¬ f.eval 1 (↑(1:ℕ)) ≤ -2 :=
        fun g => (east_iff hi (mult_le (by decide : 1≤128)) (p.east_value (by decide))).mpr g he
      rw [Nat.cast_one,Form.eval_mid] at h'
      unfold unitValue
      omega
    rw [exactAlarm,flag_and,unit_alarm hi p hm,Bool.true_and]
    exact exact_hit (p.west_value (by decide)) (by rwa [Nat.cast_one,Form.eval_mid])
  have hp := east_ok hi (by decide) h p he
  exact .inr ⟨_,_,_,east_type f _,hp,
    (p.east hi (by decide) hp).take_right hi (wSwitch _ _ _ _) hw _⟩

end BealWork.Packed
end

/- Sail.lean -/
section
namespace BealWork.Packed

def race (d : Bool) (next : Query) (n m : ℕ) : List ℕ → Tape → ℕ
  | [], x => next n (m &&& pending n x) x
  | r::rs, x =>
    if r = 1 then (m &&& exactAlarm d n x) ||| race d next n m rs (step d n x)
    else if r ≤ 128 then race d next n m rs (shift d n r x)
    else m

def sail (d : Bool) : List (List ℕ) → Query
  | [] => fun _ m _ => m
  | s::ss => braid (fun n m x => race d (sail d ss) n m s x)

variable {d : Bool} {next : Query}

lemma sound_race (hs : Sound (Possible d) next) (s : List ℕ) :
    Sound (Possible d) (fun n m x => race d next n m s x) := by
  intro n i m x hi hm h
  change flag i (race d next n m s x) = true
  induction s generalizing x with
  | nil =>
    rw [race]
    exact hs hi (by rw [flag_and,Bool.and_eq_true]; exact ⟨hm,h.pending hi⟩) h
  | cons r rs ih =>
    rw [race]
    split
    · rw [flag_or,Bool.or_eq_true]
      rcases h.move hi with ha|ha
      · exact .inl (by rw [flag_and,hm,ha];rfl)
      exact .inr (ih ha)
    split
    · exact ih (h.shift hi (by assumption))
    exact hm

theorem sound_sail (d : Bool) (ss : List (List ℕ)) :
    Sound (Possible d) (sail d ss) := by
  induction ss with
  | nil => exact fun _ h _ => h
  | cons s ss ih =>
    rw [sail]
    exact sound_braid (stable_possible _) (sound_race ih s)


def flotilla (d : Bool) (ss : List (List ℕ)) (k : ℕ) : Query :=
  Pool.test (lanePool d k) (sail d ss)

theorem sound_flotilla (d : Bool) (ss : List (List ℕ)) (k : ℕ) :
    Sound (OpenLane d) (flotilla d ss k) :=
  safe_lanePool d k _ (sound_sail d ss)

end BealWork.Packed
end

/- Wind.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

variable {f : Form} {u v : ℤ} {i n r : ℕ} {x : Tape}

lemma turnValid (h : Valid u v f) : Valid v u f.turn := by
  obtain ⟨j,k,hj,hk,hl,he,hb⟩ := h.point
  refine ⟨h.hv,h.hu,h.rise.turn,k,j,hk,hj,by rwa [add_comm],?_,?_⟩
  · rw [Form.eval_turn]; unfold unitValue at *; omega
  intro a b ha hb'
  rw [Form.eval_turn,abs_neg]
  exact hb b a hb' ha

def runUp (f : Form) : ℕ → ℕ → ℕ
  | 0, r => r
  | t+1, r => if 2 ≤ f.eval (8*r : ℕ) 1 then runUp f t (8*r) else r

lemma runUp_ok (h : 2 ≤ f.eval r 1) (t : ℕ) : 2 ≤ f.eval (runUp f t r) 1 := by
  induction t generalizing r with
  | zero => exact h
  | succ t ih =>
    rw [runUp]
    split
    · exact ih (by assumption)
    exact h

def tooFar (u : ℤ) := gate/u.toNat

lemma past_end (h : Valid u v f) : ¬ 2 ≤ f.eval (tooFar u) 1 := by
  intro e
  have hl := (h.west e).short
  have hu := h.hu
  have hv := h.hv
  have hg : gate < (tooFar u + 1)*u.toNat :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < u.toNat)).mp (Nat.lt_succ_self _)
  have hh : (gate:ℤ) < ((tooFar u:ℤ)+1)*u := by
    conv_rhs => rhs;rw [← Int.toNat_of_nonneg hu.le]
    exact_mod_cast hg
  rw [add_mul,one_mul] at hh
  omega

def wind : ℕ → ℤ → ℤ → Form → Bool
  | 0,_,_,_ => false
  | t+1,u,v,f =>
    if (gate:ℤ) ≤ u+v then true
    else if 2 ≤ f.mid then
      if 2 ≤ f.eval (tooFar u) 1 then true else
      let r := runUp f 8 1
      wind t u (r*u+v) (f.west r)
    else if f.mid ≤ -2 then wind t v u f.turn
    else decide (f.mid=0)

theorem wind_no (h : Valid u v f) (t : ℕ) : wind t u v f = false := by
  induction t generalizing u v f with
  | zero => rfl
  | succ t ih =>
    have hp := h.short
    rw [wind,ite_eq_right (by omega : ¬(gate:ℤ) ≤ u+v)]
    split
    · rename_i e
      rw [ite_eq_right (past_end h)]
      have h1 : 2 ≤ f.eval (↑(1:ℕ)) 1 := by rwa [Nat.cast_one,Form.eval_mid]
      exact ih (h.west (runUp_ok h1 8))
    split
    · exact ih (turnValid h)
    obtain ⟨j,k,hj,hk,_,hu,_⟩ := h.point
    exact decide_eq_false (h.rise.not_zero hj hk hu)

def openOne (i x : ℕ) := (Int.ofNat ((fall i x) % span))-bias
def measureOne (i x : ℕ) := (Int.ofNat ((fall i x) % span))

def windOne (t : ℕ) (d : Bool) (x : Tape) (i : ℕ) :=
  let a := openOne i x.a
  let b := openOne i x.b
  let c := openOne i x.c
  let e := openOne i x.d
  let f := if d then Form.three a b c e else Form.two ⟨a,b,e⟩
  wind t (measureOne i x.u) (measureOne i x.v) f

lemma measureOne_spec {z : ℕ} (h : Raw i z v) : measureOne i z = v := by
  have he := digit_fall 0 i z
  rw [Nat.add_zero] at he
  have hh : digit width z i < span := (h.small i).trans_lt (by decide)
  have hf : fall i z % span = digit width z i := by
    rw [← he] at hh ⊢
    rw [digit,pow_zero,Nat.div_one] at hh ⊢
    rw [← Nat.mod_mod_of_dvd (fall i z) (by decide : span ∣ 2^width),Nat.mod_eq_of_lt hh]
  rw [measureOne,hf]
  exact h.exact'

lemma openOne_spec {z : ℕ} (h : Signed i z v) : openOne i z = v := by
  change measureOne i z - (bias:ℤ) = v
  rw [measureOne_spec h,add_sub_cancel_left]

lemma windOne_no {d : Bool} (h : Possible d i x) (t : ℕ) :
    windOne t d x i = false := by
  obtain ⟨u,v,f,rfl,h,p⟩ := h
  have hc := p.coeff
  simp only [windOne,measureOne_spec p.left,measureOne_spec p.right]
  cases f with
  | two q =>
    simp only [cubic,Bool.false_eq_true,↓reduceIte,openOne_spec hc.1,
      openOne_spec hc.2.1,openOne_spec hc.2.2]
    exact wind_no h t
  | three a b c d =>
    simp only [cubic,↓reduceIte,openOne_spec hc.1,
      openOne_spec hc.2.1,openOne_spec hc.2.2.1,openOne_spec hc.2.2.2]
    exact wind_no h t

end BealWork.Packed
end

/- Settle.lean -/
section
namespace BealWork.Packed

def remain (test : ℕ → Bool) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let rest := remain test m i
    bif (!(Nat.beq (Nat.mod (fall i m) 2) 0) && !(test i))
      then rest ||| push i 1 else rest

lemma remain_spec {m i n : ℕ} {test : ℕ → Bool} (hi : i<n)
    (hm : flag i m = true) (ht : test i = false) : flag i (remain test m n) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [remain]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
    · cases e : (!(Nat.beq (Nat.mod (fall n m) 2) 0) && !(test n)) with
      | false => exact ih he
      | true =>
        change flag i (remain test m n ||| push n 1) = true
        rw [flag_or,ih he,Bool.true_or]
    subst n
    have hl := flag_fall 0 i m
    rw [Nat.add_zero,hm] at hl
    rw [flag,mul_zero,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq] at hl
    have hh : Nat.beq (Nat.mod (fall i m) 2) 0 = false := by
      change Nat.beq (fall i m % 2) 0 = false
      rw [hl]; rfl
    rw [hh,ht]
    change flag i (remain test m i ||| push i 1) = true
    rw [flag_or,flag_push,decide_eq_true (le_refl i),Nat.sub_self]
    simp [flag]

def lastRun (d : Bool) (k : ℕ) : Query := fun n m x =>
  if n ≤ 2048 then remain (windOne k d x) m n else m

lemma sound_lastRun (d : Bool) (k : ℕ) : Sound (Possible d) (lastRun d k) := by
  intro n i m x hi hm h
  unfold lastRun
  split
  · exact remain_spec hi hm (windOne_no h k)
  exact hm

def drainAll (d : Bool) : List (List ℕ) → Query
  | [] => braid (lastRun d 120)
  | s::ss => braid (fun n m x => race d (drainAll d ss) n m s x)

lemma sound_drainAll (d : Bool) (ss : List (List ℕ)) :
    Sound (Possible d) (drainAll d ss) := by
  induction ss with
  | nil => exact sound_braid (stable_possible _) (sound_lastRun _ _)
  | cons s ss ih =>
    rw [drainAll]
    exact sound_braid (stable_possible _) (sound_race ih s)

def settle (d : Bool) (ss : List (List ℕ)) (k : ℕ) : Query :=
  Pool.test (lanePool d k) (drainAll d ss)

theorem sound_settle (d : Bool) (ss : List (List ℕ)) (k : ℕ) :
    Sound (OpenLane d) (settle d ss k) :=
  safe_lanePool d k _ (sound_drainAll d ss)

end BealWork.Packed
end
