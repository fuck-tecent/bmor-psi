import Conjectures.Erdos.P364.Digits
import Conjectures.Erdos.P364.Geometry

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Rise.lean -/
section
namespace BealWork.Cone.Form

def turn : Form → Form
  | .two q => .two ⟨-q.c,-q.b,-q.a⟩
  | .three a b c d => .three (-d) (-c) (-b) (-a)

def Rising : Form → Prop
  | .two q => q.a ≤ -2 ∧ 2 ≤ q.c
  | .three a b c d => a ≤ -2 ∧ 2 ≤ d ∧ (b ≤ 0 ∨ 0 ≤ c)

lemma eval_turn (f : Form) (j k : ℤ) : f.turn.eval k j = - f.eval j k := by
  cases f <;> simp only [eval,turn,Quad.eval] <;> ring

lemma mid_turn (f : Form) : f.turn.mid = - f.mid := by
  rw [← eval_mid,eval_turn,eval_mid]

lemma turn_turn (f : Form) : f.turn.turn = f := by
  cases f <;> simp [turn]

lemma turn_left (f : Form) : f.turn.left.turn = f.right := by
  cases f <;> simp [turn,left,right,Quad.left,Quad.right,Quad.mid] <;> ring_nf; simp

lemma Rising.turn {f : Form} (h : f.Rising) : f.turn.Rising := by
  cases f <;> simp only [Form.turn,Rising] at * <;> omega

lemma Rising.left {f : Form} (h : f.Rising) (hm : 2 ≤ f.mid) :
    f.left.Rising := by
  cases f <;> simp only [Rising,Form.left,mid,Quad.left,Quad.mid] at * <;> omega

lemma Rising.skip_right {f : Form} (h : f.Rising) (hm : 2 ≤ f.mid) :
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
    simp only [Rising,mid] at h hm
    omega

lemma Rising.step {f : Form} (h : f.Rising) (hm : 2 ≤ f.mid)
    {j k : ℤ} (hj : 0 < j) (hk : 0 < k) (hu : unitValue (f.eval j k)) :
    k < j := by
  rcases lt_trichotomy k j with l|e|r
  · exact l
  · subst k
    have hle : 2 ≤ f.eval j j := by
      cases f with
      | two q =>
        rw [show (two q).eval j j = (two q).mid*j^2 by simp only [eval,mid,Quad.eval,Quad.mid]; ring]
        exact hm.trans (le_mul_of_one_le_right (by omega) (one_le_pow₀ (by omega)))
      | three a b c d =>
        rw [show (three a b c d).eval j j = (three a b c d).mid*j^3 by
          simp only [eval,mid]; ring]
        exact hm.trans (le_mul_of_one_le_right (by omega) (one_le_pow₀ (by omega)))
    unfold unitValue at hu
    omega
  have ht : unitValue (f.right.eval j (k-j)) := by rwa [eval_right]
  have hv := not_skip hj (by omega : 0 < k-j) ht
  rw [h.skip_right hm] at hv
  contradiction

private lemma decline_quad {a b d r : ℤ} (ha : a ≤ -2) (hb : a+b ≤ 0) (hd : d ≤ 1)
    (hr : 0 ≤ r) : a*r^2+2*(a+b)*r+d ≤ 1 := by
  have h1 : a*r^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg r)
  have h2 : 2*(a+b)*r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hr
  omega

private lemma decline_cube {a b c d r : ℤ} (ha : a ≤ -2) (hb : b ≤ 0)
    (hc : c ≤ 0) (hd : d ≤ 1) (hr : 0 ≤ r) : a*r^3+3*b*r^2+3*c*r+d ≤ 1 := by
  have h1 : a*r^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (pow_nonneg hr _)
  have h2 : 3*b*r^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)
  have h3 : 3*c*r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hr
  omega

lemma Rising.previous {f : Form} (h : f.Rising) {r : ℤ} (hr : 0 ≤ r)
    (he : 2 ≤ f.left.eval r 1) : 2 ≤ f.mid := by
  by_contra! hm
  have hs : f.left.eval r 1 ≤ 1 := by
    cases f with
    | two q =>
      rw [Form.left] at he ⊢
      simp only [Rising,mid,eval,Quad.left,Quad.eval,Quad.mid,mul_one,one_pow] at *
      exact decline_quad (a:=q.a) (b:=q.b) (d:=q.a+2*q.b+q.c) h.1 (by omega) (by omega) hr
    | three a b c d =>
      rw [Form.left] at he ⊢
      simp only [Rising,mid,eval,mul_one,one_pow] at *
      exact decline_cube (a:=a) (b:=a+b) (c:=a+2*b+c) (d:=a+3*b+3*c+d)
        h.1 (by omega) (by omega) (by omega) hr
  omega

end BealWork.Cone.Form
end

/- Jump.lean -/
section
namespace BealWork.Cone.Form

def west (r : ℤ) : Form → Form
  | .two q => .two ⟨q.a,r*q.a+q.b,q.a*r^2+2*q.b*r+q.c⟩
  | .three a b c d =>
    .three a (r*a+b) (r^2*a+2*r*b+c) (a*r^3+3*b*r^2+3*c*r+d)

def east (r : ℤ) (f : Form) := (f.turn.west r).turn

lemma west_zero (f : Form) : f.west 0 = f := by
  cases f <;> simp [west]

lemma west_succ (f : Form) (r : ℤ) : f.west (r+1) = f.left.west r := by
  cases f <;> simp [left,west,Quad.left,Quad.mid] <;> ring_nf <;> simp

lemma west_eval (f : Form) (r j k : ℤ) : (f.west r).eval (j-r*k) k = f.eval j k := by
  cases f <;> simp only [west,eval,Quad.eval] <;> ring

lemma east_eval (f : Form) (r j k : ℤ) : (f.east r).eval j (k-r*j) = f.eval j k := by
  rw [east,eval_turn,west_eval,eval_turn,neg_neg]

lemma Rising.jump {f : Form} (h : f.Rising) {r : ℕ} (he : 2 ≤ f.eval r 1)
    {j k : ℤ} (hj : 0 < j) (hk : 0 < k) (hu : unitValue (f.eval j k)) :
    r*k < j ∧ (f.west r).Rising := by
  induction r generalizing f j with
  | zero => simpa [west_zero] using And.intro hj h
  | succ r ih =>
    rw [Nat.cast_succ] at he ⊢
    have ht : 2 ≤ f.left.eval r 1 := by
      rw [← eval_left f ((r:ℤ)+1) 1,add_sub_cancel_right] at he
      exact he
    have hm := h.previous (by positivity : (0:ℤ) ≤ r) ht
    have hl := h.step hm hj hk hu
    have hp : unitValue (f.left.eval (j-k) k) := by rwa [eval_left]
    have hh := ih (h.left hm) ht (by omega) hp
    rw [west_succ,add_mul,one_mul]
    exact ⟨by omega,hh.2⟩

lemma Rising.jump_east {f : Form} (h : f.Rising) {r : ℕ} (he : f.eval 1 r ≤ -2)
    {j k : ℤ} (hj : 0 < j) (hk : 0 < k) (hu : unitValue (f.eval j k)) :
    r*j < k ∧ (f.east r).Rising := by
  have hv : 2 ≤ f.turn.eval r 1 := by rw [eval_turn]; omega
  have hw : unitValue (f.turn.eval k j) := by rw [eval_turn]; unfold unitValue at *; omega
  have hh := h.turn.jump hv hk hj hw
  exact ⟨hh.1,hh.2.turn⟩

end BealWork.Cone.Form
end

/- Fence.lean -/
section
namespace BealWork.Cone.Form

def guardWest (r : ℤ) : Form → Bool
  | .two q => decide (2 ≤ q.c ∧ 2 ≤ r*q.b+q.c ∧ 2 ≤ q.a*r^2+2*q.b*r+q.c)
  | .three a b c d => decide (2 ≤ d ∧ 2 ≤ r*c+d ∧ 2 ≤ r^2*b+2*r*c+d ∧
      2 ≤ a*r^3+3*b*r^2+3*c*r+d)

variable {j k r : ℤ} {f : Form}

set_option maxHeartbeats 1400000 in
lemma guardWest_high (hj : 0<j) (hk : 0<k) (hr : 0<r) (he : j ≤ r*k)
    (hg : f.guardWest r = true) : 2 ≤ f.eval j k := by
  have hv : 0 ≤ r*k-j := by omega
  cases f with
  | two q =>
    rw [guardWest,decide_eq_true_eq] at hg
    obtain ⟨ha,hb,hc⟩ := hg
    have h : r^2*(2*k^2) ≤ r^2*(two q).eval j k := by
      rw [eval,Quad.eval]
      linear_combination (r*k-j)^2*ha + (2*j*(r*k-j))*hb + j^2*hc
    have hl := (mul_le_mul_iff_right₀ (show 0 < r^2 by positivity)).mp h
    exact le_trans (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hl
  | three a b c d =>
    rw [guardWest,decide_eq_true_eq] at hg
    obtain ⟨ha,hb,hc,hd⟩ := hg
    have h : r^3*(2*k^3) ≤ r^3*(three a b c d).eval j k := by
      rw [eval]
      linear_combination (r*k-j)^3*ha + (3*j*(r*k-j)^2)*hb + (3*j^2*(r*k-j))*hc + j^3*hd
    have hl := (mul_le_mul_iff_right₀ (show 0 < r^3 by positivity)).mp h
    exact le_trans (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hl

def fence (r : ℤ) (f : Form) := f.guardWest r || f.flipSign.guardWest r

lemma past_fence (hj : 0<j) (hk : 0<k) (hr : 0<r) (hu : unitValue (f.eval j k))
    (hf : f.fence r = true) : r*k < j := by
  by_contra! he
  rw [fence,Bool.or_eq_true] at hf
  unfold unitValue at hu
  rcases hf with h|h
  · have := guardWest_high hj hk hr he h
    omega
  have := guardWest_high hj hk hr he h
  rw [neg_eval] at this
  omega

def leaps (f : Form) : ℕ → ℤ → ℤ
  | 0,r => r
  | n+1,r => if f.fence (8*r) then leaps f n (8*r) else r

lemma leaps_fence (n : ℕ) (hr : 0<r) (h : f.fence r = true) :
    0 < f.leaps n r ∧ f.fence (f.leaps n r) = true := by
  induction n generalizing r with
  | zero => exact ⟨hr,h⟩
  | succ n ih =>
    rw [leaps]
    split
    · exact ih (by positivity) (by assumption)
    exact ⟨hr,h⟩

end BealWork.Cone.Form

namespace BealWork.Cone

def Quad.slide (r : ℤ) (q : Quad) := Quad.mk q.a (r*q.a+q.b) (q.a*r^2+2*q.b*r+q.c)
def Quad.swap (q : Quad) := Quad.mk q.c q.b q.a

variable {j k r : ℤ} {q : Quad}
lemma Quad.swap_eval (q : Quad) (j k : ℤ) : q.swap.eval k j = q.eval j k := by
  simp only [swap,eval];ring
lemma Quad.slide_eval (q : Quad) (r j k : ℤ) : (q.slide r).eval (j-r*k) k = q.eval j k := by
  simp only [slide,eval];ring

lemma Quad.Positive.swap (h : q.Positive) : q.swap.Positive := ⟨h.last,h.middle,h.first⟩
lemma Quad.Positive.slide (h : q.Positive) (hr : 0<r) : (q.slide r).Positive := by
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨ha,?_,?_⟩ <;> simp only [Quad.slide] <;> positivity

lemma PrimitiveCoord.swap (h : PrimitiveCoord j k) : PrimitiveCoord k j :=
  fun d h1 h2 => h d h2 h1

lemma PrimitiveCoord.slide (h : PrimitiveCoord j k) (r : ℤ) : PrimitiveCoord (j-r*k) k := by
  intro d h1 h2
  exact h d (by simpa using dvd_add h1 (dvd_mul_of_dvd_right h2 r)) h2

end BealWork.Cone
end

/- Survive.lean -/
section
namespace BealWork.Cone.Form

def Boxed (M j k : ℤ) (f : Form) := ∀ x y : ℤ, |x| ≤ j → |y| ≤ k → |f.eval x y| < M

def Bounded (M : ℤ) : Form → Prop
  | .two q => |q.a| < M ∧ |q.b| < M ∧ |q.c| < M
  | .three a b c d => |a| < M ∧ |b| < M ∧ |c| < M ∧ |d| < M

variable {M j k u v t r : ℤ} {f : Form}

lemma Boxed.bound (h : f.Boxed M j k) (hj : 0 < j) (hk : 0 < k) : f.Bounded M := by
  have ha := h 1 0 (by norm_num; omega) (by norm_num; omega)
  have hb := h 0 1 (by norm_num; omega) (by norm_num; omega)
  have hp := h 1 1 (by norm_num; omega) (by norm_num; omega)
  have hm := h 1 (-1) (by norm_num; omega) (by norm_num; omega)
  cases f with
  | two q =>
    norm_num [Bounded,eval,Quad.eval,abs_lt] at ha hb hp hm ⊢
    omega
  | three a b c d =>
    norm_num [Bounded,eval,abs_lt] at ha hb hp hm ⊢
    omega

lemma Boxed.west (h : f.Boxed M j k) (hr : 0 ≤ r) :
    (f.west r).Boxed M (j-r*k) k := by
  intro x y hx hy
  have he := f.west_eval r (x+r*y) y
  rw [add_sub_cancel_right] at he
  rw [he]
  refine h _ _ ((abs_add_le _ _).trans ?_) hy
  rw [abs_mul,abs_of_nonneg hr]
  have := mul_le_mul_of_nonneg_left hy hr
  omega

lemma Boxed.east (h : f.Boxed M j k) (hr : 0 ≤ r) :
    (f.east r).Boxed M j (k-r*j) := by
  intro x y hx hy
  have he := f.east_eval r x (y+r*x)
  rw [add_sub_cancel_right] at he
  rw [he]
  refine h _ _ hx ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_of_nonneg hr]
  have := mul_le_mul_of_nonneg_left hx hr
  omega

structure Holds (M t u v : ℤ) (f : Form) : Prop where
  hu : 0 < u
  hv : 0 < v
  rise : f.Rising
  point : ∃ j k : ℤ, 0 < j ∧ 0 < k ∧ u*j+v*k ≤ t ∧ unitValue (f.eval j k) ∧ f.Boxed M j k

lemma Holds.bounded (h : f.Holds M t u v) : f.Bounded M := by
  obtain ⟨j,k,hj,hk,_,_,hb⟩ := h.point
  exact hb.bound hj hk

lemma Holds.short (h : f.Holds M t u v) : u+v ≤ t := by
  obtain ⟨j,k,hj,hk,hq,_,_⟩ := h.point
  exact le_trans (add_le_add (le_mul_of_one_le_right h.hu.le (by omega))
    (le_mul_of_one_le_right h.hv.le (by omega))) hq

lemma Holds.west (h : f.Holds M t u v) {r : ℕ} (he : 2 ≤ f.eval r 1) :
    (f.west r).Holds M t u (r*u+v) := by
  obtain ⟨j,k,hj,hk,hq,hf,hb⟩ := h.point
  have ht := h.rise.jump he hj hk hf
  have h1 := h.hu
  have h2 := h.hv
  refine ⟨h1,by positivity,ht.2,j-r*k,k,by omega,hk,?_,?_,hb.west (by positivity)⟩
  · linarith only [hq]
  rwa [west_eval]

lemma Holds.east (h : f.Holds M t u v) {r : ℕ} (he : f.eval 1 r ≤ -2) :
    (f.east r).Holds M t (u+r*v) v := by
  obtain ⟨j,k,hj,hk,hq,hf,hb⟩ := h.point
  have ht := h.rise.jump_east he hj hk hf
  have h1 := h.hu
  have h2 := h.hv
  refine ⟨by positivity,h2,ht.2,j,k-r*j,hj,by omega,?_,?_,hb.east (by positivity)⟩
  · linarith only [hq]
  rwa [east_eval]

end BealWork.Cone.Form
end

/- Color.lean -/
section
namespace BealWork.Packed

abbrev Raw (i x : ℕ) (v : ℤ) := Wire i x (span-1) v
abbrev Signed (i x : ℕ) (v : ℤ) := Raw i x (bias+v)
abbrev Wide (i x s : ℕ) (v : ℤ) := Wire i x (2^78) ((s:ℤ)*bias+v)
def Reduced (i x : ℕ) (v : ℤ) : Prop := (digit width x i : ℤ) % span = v

variable {i x y n m s h r : ℕ} {v u : ℤ}

lemma Wire.toReduced (ha : Wire i x h v) (hv : 0 ≤ v) (hu : v < span) :
    Reduced i x v := by rw [Reduced,ha.exact',Int.emod_eq_of_lt hv hu]

lemma Wire.compact (ha : Raw i x v) : Reduced i x v := by
  have hv := ha.small i
  have hh : (digit width x i : ℤ) < span := by unfold span at *; omega
  rw [Reduced,← ha.exact',Int.emod_eq_of_lt (Int.natCast_nonneg _) hh]

lemma Reduced.left (h : Reduced i x v) (hi : i<n) (hm : Switch n m) (he : IsOn i m) (y : ℕ) :
    Raw i (choose n m x y) v := by
  refine ⟨choose_small hm _ _,?_⟩
  rw [choose_digit hm,ite_eq_left hi,ite_eq_left he,Int.natCast_emod]
  exact h

lemma Reduced.right (h : Reduced i y v) (hi : i<n) (hm : Switch n m) (he : ¬ IsOn i m) (x : ℕ) :
    Raw i (choose n m x y) v := by
  refine ⟨choose_small hm _ _,?_⟩
  rw [choose_digit hm,ite_eq_left hi,ite_eq_right he,Int.natCast_emod]
  exact h

def tint (n s x : ℕ) := if s % 2 = 0 then x + fill width n bias else x

lemma tinted (hi : i<n) (ha : Wide i x s v) (hv : |v| < bias) :
    Reduced i (tint n s x) (bias+v) := by
  have hh := abs_lt.mp hv
  unfold Reduced tint
  split_ifs with he
  · have hl := ha.add (Wire.fixed hi (by decide : bias < 2^width)) (by decide)
    rw [hl.exact']
    norm_num [bias,span] at hh ⊢
    omega
  rw [ha.exact']
  norm_num [bias,span] at hh ⊢
  omega

def onWest (n s x : ℕ) := lane n 79 (x+fill width n (top-s*bias-2))
def offEast (n s x : ℕ) := lane n 79 (x+fill width n (top-s*bias+1))

lemma west_iff (hi : i<n) (hs : s ≤ 129^3) (ha : Wide i x s v) :
    IsOn i (onWest n s x) ↔ 2 ≤ v := by
  have hv := ha.small i
  have he := ha.exact'
  let z := top-s*bias-2
  have hw : s*bias+2 ≤ top := by unfold top bias; omega
  have hz : z < 2^width := by unfold z top width; omega
  have hu : 2^78+z < 2^width := by unfold z top width; omega
  have hg := ha.add (Wire.fixed hi hz) hu
  have hh : (s:ℤ)*bias + v + z = top + v - 2 := by
    unfold z top bias at *
    omega
  have hl := hg.value hh
  have htop : (top:ℤ)+v-2 < 2^(79+1) := by
    unfold top bias at *
    omega
  rw [onWest,bit_gate hi (by decide) hl htop]
  unfold top
  omega

lemma east_iff (hi : i<n) (hs : s ≤ 129^3) (ha : Wide i x s v) :
    ¬ IsOn i (offEast n s x) ↔ v ≤ -2 := by
  have hv := ha.small i
  have he := ha.exact'
  let z := top-s*bias+1
  have hw : s*bias+2 ≤ top := by unfold top bias; omega
  have hz : z < 2^width := by unfold z top width; omega
  have hu : 2^78+z < 2^width := by unfold z top width; omega
  have hg := ha.add (Wire.fixed hi hz) hu
  have hh : (s:ℤ)*bias + v + z = top + v + 1 := by
    unfold z top bias at *
    omega
  have hl := hg.value hh
  have htop : (top:ℤ)+v+1 < 2^(79+1) := by
    unfold top bias at *
    omega
  rw [offEast,bit_gate hi (by decide) hl htop]
  unfold top
  omega

end BealWork.Packed
end

/- Polar.lean -/
section
namespace BealWork.Packed

def mix (r x y : ℕ) := if r = 1 then x+y else x*r+y
def poly2 (r a b c : ℕ) := mix r (mix r a b) (mix r b c)
def poly3 (r a b c d : ℕ) := mix r (poly2 r a b c) (poly2 r b c d)

abbrev Line (i x r e : ℕ) (v : ℤ) :=
  Wire i x (129^e*span) (((r:ℤ)+1)^e*bias + v)

variable {a b c d i x y r e : ℕ} {s t u v : ℤ}

lemma start_line (h : Wire i x (span-1) (bias+v)) (r : ℕ) : Line i x r 0 v :=
  h.weaken (by decide) (by simp)

lemma line_step (hx : Line i x r e s) (hy : Line i y r e t)
    (hr : r ≤ 128) (he : e ≤ 2) : Line i (mix r x y) r (e+1) (r*s+t) := by
  have h1 : 129^e*span*128 < 2^width := by interval_cases e <;> decide
  have h2 : 129^e*span*128+129^e*span < 2^width := by interval_cases e <;> decide
  have h3 : 129^e*span*128+129^e*span ≤ 129^(e+1)*span := by interval_cases e <;> decide
  rw [show mix r x y = x*r+y by unfold mix; by_cases h : r=1 <;> simp [h]]
  exact ((hx.times hr h1).add hy h2).weaken h3 (by rw [pow_succ];ring)

lemma two_line (ha : Wire i a (span-1) (bias+s)) (hb : Wire i b (span-1) (bias+t))
    (hc : Wire i c (span-1) (bias+u)) (hr : r ≤ 128) :
    Line i (poly2 r a b c) r 2 (s*r^2+2*t*r+u) := by
  have x := line_step (start_line ha r) (start_line hb r) hr (by decide)
  have y := line_step (start_line hb r) (start_line hc r) hr (by decide)
  exact (line_step x y hr (by decide)).value (by ring)

lemma three_line (ha : Wire i a (span-1) (bias+s)) (hb : Wire i b (span-1) (bias+t))
    (hc : Wire i c (span-1) (bias+u)) (hd : Wire i d (span-1) (bias+v)) (hr : r ≤ 128) :
    Line i (poly3 r a b c d) r 3 (s*r^3+3*t*r^2+3*u*r+v) := by
  exact (line_step (two_line ha hb hc hr) (two_line hb hc hd hr) hr (by decide)).value (by ring)

lemma length_line (hx : Wire i x (span-1) s) (hy : Wire i y (span-1) t)
    (hr : r ≤ 128) : Wire i (mix r x y) (129*span) (r*s+t) := by
  rw [show mix r x y = x*r+y by unfold mix; by_cases h : r=1 <;> simp [h]]
  exact ((hx.times hr (by decide)).add hy (by decide)).weaken (by decide) (by ring)

end BealWork.Packed
end

/- Tape.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def cubic : Form → Bool
  | .two _ => false
  | .three _ _ _ _ => true

structure Tape where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  u : ℕ
  v : ℕ

def prongs (P : ℕ → ℕ → ℤ → Prop) (i : ℕ) (x : Tape) : Form → Prop
  | .two q => P i x.a (bias+q.a) ∧ P i x.b (bias+q.b) ∧ P i x.d (bias+q.c)
  | .three a b c d => P i x.a (bias+a) ∧ P i x.b (bias+b) ∧
      P i x.c (bias+c) ∧ P i x.d (bias+d)

structure Reads (i : ℕ) (x : Tape) (u v : ℤ) (f : Form) : Prop where
  left : Raw i x.u u
  right : Raw i x.v v
  coeff : prongs Raw i x f

structure Mark (i : ℕ) (x : Tape) (u v : ℤ) (f : Form) : Prop where
  left : Reduced i x.u u
  right : Reduced i x.v v
  coeff : prongs Reduced i x f

abbrev Valid (u v : ℤ) (f : Form) := f.Holds bias (gate-1) u v
def Possible (d : Bool) (i : ℕ) (x : Tape) : Prop :=
  ∃ u v f, cubic f = d ∧ Valid u v f ∧ Reads i x u v f

variable {n i m r e : ℕ} {x y : Tape} {f : Form} {u v : ℤ}

lemma Reads.mark (h : Reads i x u v f) : Mark i x u v f := by
  refine ⟨h.left.compact,h.right.compact,?_⟩
  have hh := h.coeff
  cases f with
  | two q => exact ⟨hh.1.compact,hh.2.1.compact,hh.2.2.compact⟩
  | three a b c d =>
    exact ⟨hh.1.compact,hh.2.1.compact,hh.2.2.1.compact,hh.2.2.2.compact⟩

def pick (n m : ℕ) (x y : Tape) : Tape :=
  ⟨choose n m x.a y.a, choose n m x.b y.b, choose n m x.c y.c, choose n m x.d y.d,
    choose n m x.u y.u, choose n m x.v y.v⟩

lemma Mark.take_left (h : Mark i x u v f) (hi : i<n) (hm : Switch n m) (he : IsOn i m) (y : Tape) :
    Reads i (pick n m x y) u v f := by
  refine ⟨h.left.left hi hm he y.u,h.right.left hi hm he y.v,?_⟩
  have hh := h.coeff
  cases f with
  | two q => exact ⟨hh.1.left hi hm he y.a,hh.2.1.left hi hm he y.b,hh.2.2.left hi hm he y.d⟩
  | three a b c d =>
    exact ⟨hh.1.left hi hm he y.a,hh.2.1.left hi hm he y.b,hh.2.2.1.left hi hm he y.c,
      hh.2.2.2.left hi hm he y.d⟩

lemma Mark.take_right (h : Mark i y u v f) (hi : i<n) (hm : Switch n m) (he : ¬ IsOn i m)
    (x : Tape) : Reads i (pick n m x y) u v f := by
  refine ⟨h.left.right hi hm he x.u,h.right.right hi hm he x.v,?_⟩
  have hh := h.coeff
  cases f with
  | two q => exact ⟨hh.1.right hi hm he x.a,hh.2.1.right hi hm he x.b,hh.2.2.right hi hm he x.d⟩
  | three a b c d =>
    exact ⟨hh.1.right hi hm he x.a,hh.2.1.right hi hm he x.b,hh.2.2.1.right hi hm he x.c,
      hh.2.2.2.right hi hm he x.d⟩

lemma asWide {a : ℕ} {s : ℤ} (h : Line i a r e s) (he : e ≤ 3) :
    Wide i a ((r+1)^e) s := by
  apply h.weaken
  · interval_cases e <;> decide
  · push_cast
    rfl

lemma recolor {a : ℕ} {s : ℤ} (hi : i<n) (h : Line i a r e s) (he : e ≤ 3) (hv : |s|<bias) :
    Reduced i (tint n ((r+1)^e) a) (bias+s) :=
  tinted hi (asWide h he) hv

end BealWork.Packed
end

/- Travel.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def mult (d : Bool) (r : ℕ) := (r+1)^(if d then 3 else 2)
def westValue (d : Bool) (r : ℕ) (x : Tape) :=
  if d then poly3 r x.a x.b x.c x.d else poly2 r x.a x.b x.d
def eastValue (d : Bool) (r : ℕ) (x : Tape) :=
  if d then poly3 r x.d x.c x.b x.a else poly2 r x.d x.b x.a

def goWest (d : Bool) (n r : ℕ) (x : Tape) : Tape :=
  ⟨x.a, tint n ((r+1)^1) (mix r x.a x.b),
    (if d then tint n ((r+1)^2) (poly2 r x.a x.b x.c) else 0),
    tint n (mult d r) (westValue d r x), x.u, mix r x.u x.v⟩
def goEast (d : Bool) (n r : ℕ) (x : Tape) : Tape :=
  ⟨tint n (mult d r) (eastValue d r x),
    (if d then tint n ((r+1)^2) (poly2 r x.d x.c x.b)
       else tint n ((r+1)^1) (mix r x.d x.b)),
    (if d then tint n ((r+1)^1) (mix r x.d x.c) else 0),
    x.d, mix r x.v x.u, x.v⟩

variable {n i r : ℕ} {x : Tape} {f : Form} {u v : ℤ}

lemma mult_le {d : Bool} (hr : r ≤ 128) : mult d r ≤ 129^3 := by
  have hh : r+1 ≤ 129 := by omega
  cases d
  · exact (Nat.pow_le_pow_left hh 2).trans (by decide)
  · exact Nat.pow_le_pow_left hh 3

lemma Reads.west_value (h : Reads i x u v f) (hr : r ≤ 128) :
    Wide i (westValue (cubic f) r x) (mult (cubic f) r) (f.eval r 1) := by
  have hh := h.coeff
  cases f with
  | two q =>
    simp only [Form.eval,Quad.eval,mul_one,one_pow]
    exact asWide (two_line hh.1 hh.2.1 hh.2.2 hr) (by first | decide | norm_num [cubic])
  | three a b c d =>
    simp only [Form.eval,mul_one,one_pow]
    exact asWide (three_line hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hr) (by first | decide | norm_num [cubic])

lemma Reads.east_value (h : Reads i x u v f) (hr : r ≤ 128) :
    Wide i (eastValue (cubic f) r x) (mult (cubic f) r) (f.eval 1 r) := by
  have hh := h.coeff
  cases f with
  | two q =>
    rw [show (Form.two q).eval 1 r = q.c*r^2+2*q.b*r+q.a by simp [Form.eval,Quad.eval];ring]
    exact asWide (two_line hh.2.2 hh.2.1 hh.1 hr) (by first | decide | norm_num [cubic])
  | three a b c d =>
    rw [show (Form.three a b c d).eval 1 r = d*r^3+3*c*r^2+3*b*r+a by simp [Form.eval];ring]
    exact asWide (three_line hh.2.2.2 hh.2.2.1 hh.2.1 hh.1 hr) (by first | decide | norm_num [cubic])

lemma Reads.west (h : Reads i x u v f) (hi : i<n) (hr : r ≤ 128)
    (hp : Valid u (r*u+v) (f.west r)) :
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

lemma east_two (q : Quad) (r : ℤ) :
    (Form.two q).east r = Form.two ⟨q.c*r^2+2*q.b*r+q.a,r*q.c+q.b,q.c⟩ := by
  simp [Form.east,Form.turn,Form.west]
  ring_nf
  simp

lemma east_three (a b c d r : ℤ) :
    (Form.three a b c d).east r =
      Form.three (d*r^3+3*c*r^2+3*b*r+a) (d*r^2+2*c*r+b) (r*d+c) d := by
  simp [Form.east,Form.turn,Form.west]
  ring_nf
  simp

lemma Reads.east (h : Reads i x u v f) (hi : i<n) (hr : r ≤ 128)
    (hp : Valid (u+r*v) v (f.east r)) :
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
    exact ⟨recolor hi (two_line hh.2.2 hh.2.1 hh.1 hr) (by first | decide | norm_num [cubic]) hb.1,
      recolor hi h' (by decide) hb.2.1,hh.2.2.compact⟩
  | three a b c d =>
    rw [east_three] at hb ⊢
    rw [Form.Bounded] at hb
    have h' := line_step (start_line hh.2.2.2 r) (start_line hh.2.2.1 r) hr (by decide)
    exact ⟨recolor hi (three_line hh.2.2.2 hh.2.2.1 hh.2.1 hh.1 hr) (by first | decide | norm_num [cubic]) hb.1,
      recolor hi (two_line hh.2.2.2 hh.2.2.1 hh.2.1 hr) (by first | decide | norm_num [cubic]) hb.2.1,
      recolor hi h' (by decide) hb.2.2.1,hh.2.2.2.compact⟩

end BealWork.Packed
end

/- Entry.lean -/
section
namespace BealWork.Cone.Form
open BealWork.Packed

def reverse : Form → Form
  | .two q => .two ⟨q.c,q.b,q.a⟩
  | .three a b c d => .three d c b a

lemma reverse_eval (f : Form) (j k : ℤ) : f.reverse.eval j k = f.eval k j := by
  cases f <;> simp only [reverse,eval,Quad.eval] <;> ring

structure Entry (u v : ℤ) (f : Form) : Prop where
  hu : 0 < u
  hv : 0 < v
  point : ∃ j k : ℤ, 0 < j ∧ 0 < k ∧ u*j+v*k ≤ (gate:ℤ)-1 ∧
    unitValue (f.eval j k) ∧ f.Boxed bias j k

variable {u v : ℤ} {f : Form}

lemma Entry.short (h : f.Entry u v) : u+v ≤ (gate:ℤ)-1 := by
  obtain ⟨j,k,hj,hk,hq,_,_⟩ := h.point
  exact le_trans (add_le_add (le_mul_of_one_le_right h.hu.le (by omega))
    (le_mul_of_one_le_right h.hv.le (by omega))) hq

lemma Entry.bounded (h : f.Entry u v) : f.Bounded bias := by
  obtain ⟨j,k,hj,hk,_,_,hb⟩ := h.point
  exact hb.bound hj hk

lemma Entry.reverse (h : f.Entry u v) : f.reverse.Entry v u := by
  obtain ⟨j,k,hj,hk,hq,hf,hb⟩ := h.point
  refine ⟨h.hv,h.hu,k,j,hk,hj,by rwa [add_comm],by rwa [reverse_eval],?_⟩
  intro x y hx hy
  rw [reverse_eval]
  exact hb y x hy hx

lemma Entry.keep (h : f.Entry u v) : f.skip = false := by
  obtain ⟨j,k,hj,hk,_,hf,_⟩ := h.point
  exact not_skip hj hk hf

lemma Entry.climb (h : f.Entry u v) (hh : f.Rising) : Valid u v f :=
  ⟨h.hu,h.hv,hh,h.point⟩

lemma Entry.branch (h : f.Entry u v) :
    unitValue f.mid ∨ (f.west 1).Entry u (1*u+v) ∨ (f.east 1).Entry (u+1*v) v := by
  obtain ⟨j,k,hj,hk,hl,hf,hb⟩ := h.point
  have h1 := h.hu
  have h2 := h.hv
  rcases lt_trichotomy k j with he|he|he
  · right; left
    refine ⟨h1,by omega,j-1*k,k,by omega,hk,?_,?_,hb.west (by decide)⟩
    · linarith only [hl]
    rwa [west_eval]
  · subst k
    have hu : j ∣ f.eval j j := by
      cases f with
      | two q =>
        refine ⟨q.a*j + 2*q.b*j + q.c*j,?_⟩
        simp only [Form.eval,Quad.eval]
        ring
      | three a b c d =>
        refine ⟨a*j^2 + 3*b*j^2 + 3*c*j^2 + d*j^2,?_⟩
        simp only [Form.eval]
        ring
    have hu' : j ∣ 1 := by
      rcases hf with e|e
      · rwa [e] at hu
      rwa [e,dvd_neg] at hu
    have hle := Int.le_of_dvd (by decide : (0:ℤ)<1) hu'
    rw [show j=1 by omega,eval_mid] at hf
    exact .inl hf
  right; right
  refine ⟨by omega,h2,j,k-1*j,hj,by omega,?_,?_,hb.east (by decide)⟩
  · linarith only [hl]
  rwa [east_eval]

end BealWork.Cone.Form

namespace BealWork.Packed
open BealWork.Cone

def OpenLane (d : Bool) (i : ℕ) (x : Tape) :=
  ∃ u v f, cubic f = d ∧ f.Entry u v ∧ Reads i x u v f

def revTape (d : Bool) (x : Tape) : Tape :=
  ⟨x.d,if d then x.c else x.b,x.b,x.a,x.v,x.u⟩

lemma reverse_type (f : Form) : cubic f.reverse = cubic f := by cases f <;> rfl

variable {x : Tape} {i : ℕ} {u v : ℤ} {f : Form}

lemma Reads.revTape (h : Reads i x u v f) :
    Reads i (Packed.revTape (cubic f) x) v u f.reverse := by
  refine ⟨h.right,h.left,?_⟩
  have he := h.coeff
  cases f with
  | two q => exact ⟨he.2.2,he.2.1,he.1⟩
  | three a b c d => exact ⟨he.2.2.2,he.2.2.1,he.2.1,he.1⟩

end BealWork.Packed
end

/- Route.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def wSign (d : Bool) (n r : ℕ) (x : Tape) := onWest n (mult d r) (westValue d r x)
def eSign (d : Bool) (n r : ℕ) (x : Tape) := offEast n (mult d r) (eastValue d r x)

def shift (d : Bool) (n r : ℕ) (x : Tape) :=
  pick n (wSign d n r x) (goWest d n r x) (pick n (eSign d n r x) x (goEast d n r x))

def step (d : Bool) (n : ℕ) (x : Tape) :=
  pick n (wSign d n 1 x) (goWest d n 1 x) (goEast d n 1 x)
def alarm (d : Bool) (n : ℕ) (x : Tape) := wSign d n 1 x ^^^ eSign d n 1 x

variable {n i r : ℕ} {d : Bool} {x : Tape} {f : Form} {u v : ℤ}

lemma wSwitch (d : Bool) (n r : ℕ) (x : Tape) : Switch n (wSign d n r x) :=
  lane_switch _ _ _
lemma eSwitch (d : Bool) (n r : ℕ) (x : Tape) : Switch n (eSign d n r x) :=
  lane_switch _ _ _

lemma west_type (f : Form) (r : ℤ) : cubic (f.west r) = cubic f := by cases f <;> rfl
lemma east_type (f : Form) (r : ℤ) : cubic (f.east r) = cubic f := by cases f <;> rfl

lemma west_ok (hi : i<n) (hr : r ≤ 128) (h : Valid u v f) (p : Reads i x u v f)
    (he : IsOn i (wSign (cubic f) n r x)) :
    Valid u (r*u+v) (f.west r) :=
  h.west ((west_iff hi (mult_le hr) (p.west_value hr)).mp he)

lemma east_ok (hi : i<n) (hr : r ≤ 128) (h : Valid u v f) (p : Reads i x u v f)
    (he : ¬ IsOn i (eSign (cubic f) n r x)) :
    Valid (u+r*v) v (f.east r) :=
  h.east ((east_iff hi (mult_le hr) (p.east_value hr)).mp he)

theorem Possible.shift (hi : i<n) (hr : r ≤ 128) (h : Possible d i x) :
    Possible d i (Packed.shift d n r x) := by
  obtain ⟨u,v,f,rfl,h,p⟩ := h
  by_cases hw : IsOn i (wSign (cubic f) n r x)
  · have hp := west_ok hi hr h p hw
    exact ⟨_,_,_,west_type f _,hp,(p.west hi hr hp).take_left hi (wSwitch _ _ _ _) hw _⟩
  by_cases he : IsOn i (eSign (cubic f) n r x)
  · have hh := (p.mark.take_left hi (eSwitch _ _ _ _) he (goEast (cubic f) n r x)).mark
    exact ⟨u,v,f,rfl,h,hh.take_right hi (wSwitch _ _ _ _) hw _⟩
  have hp := east_ok hi hr h p he
  have hh := ((p.east hi hr hp).take_right hi (eSwitch _ _ _ _) he x).mark
  exact ⟨_,_,_,east_type f _,hp,hh.take_right hi (wSwitch _ _ _ _) hw _⟩

lemma Switch.off {m : ℕ} (hm : Switch n m) (he : ¬ IsOn i m) : digit width m i = 0 := by
  unfold IsOn at he
  have := hm.bit i
  omega

theorem Possible.step (hi : i<n) (h : Possible d i x) :
    IsOn i (alarm d n x) ∨ Possible d i (Packed.step d n x) := by
  obtain ⟨u,v,f,rfl,h,p⟩ := h
  by_cases hw : IsOn i (wSign (cubic f) n 1 x)
  · have hp := west_ok hi (by decide) h p hw
    exact .inr ⟨_,_,_,west_type f _,hp,
      (p.west hi (by decide) hp).take_left hi (wSwitch _ _ _ _) hw _⟩
  by_cases he : IsOn i (eSign (cubic f) n 1 x)
  · left
    unfold IsOn at he ⊢
    rw [alarm,digit_xor,(wSwitch _ _ _ _).off hw,he,Nat.zero_xor]
  have hp := east_ok hi (by decide) h p he
  exact .inr ⟨_,_,_,east_type f _,hp,
    (p.east hi (by decide) hp).take_right hi (wSwitch _ _ _ _) hw _⟩

end BealWork.Packed
end

/- Chase.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def flag (i p : ℕ) := p.testBit (width*i)

lemma flag_digit {i p : ℕ} : flag i p = (digit width p i).testBit 0 := by
  rw [flag,digit_bit,decide_eq_true (by decide : 0<width),Nat.add_zero,Bool.true_and]

lemma IsOn.flagged {i p : ℕ} (h : IsOn i p) : flag i p = true := by
  rw [flag_digit,h]
  decide

lemma unset {i p : ℕ} (h : digit width p i = 0) : flag i p = false := by
  rw [flag_digit,h]
  decide

def pending (n : ℕ) (x : Tape) :=
  ones width n ^^^ lane n 79 (x.u+x.v+fill width n (top-gate))

variable {d : Bool} {i n : ℕ} {x : Tape}

lemma Possible.pending (hi : i<n) (h : Possible d i x) :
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

def chase (d : Bool) (n : ℕ) : List ℕ → Tape → ℕ
  | [], x => pending n x
  | r::rs, x =>
    if r = 1 then alarm d n x ||| chase d n rs (step d n x)
    else if r ≤ 128 then chase d n rs (shift d n r x)
    else ones width n

theorem Possible.chase (hi : i<n) (h : Possible d i x) (rs : List ℕ) :
    flag i (Packed.chase d n rs x) = true := by
  induction rs generalizing x with
  | nil => exact h.pending hi
  | cons r rs ih =>
    rw [Packed.chase]
    split
    · rw [flag,Nat.testBit_or,Bool.or_eq_true]
      exact (h.step hi).imp IsOn.flagged ih
    split
    · exact ih (h.shift hi (by assumption))
    exact IsOn.flagged (by rw [IsOn,ones_small (by decide),ite_eq_left hi])

theorem clear {rs : List ℕ} (hi : i<n) (hc : flag i (chase d n rs x) = false) :
    ¬ Possible d i x := by
  intro h
  rw [h.chase hi] at hc
  contradiction

end BealWork.Packed
end

/- Signals.lean -/
section
namespace BealWork.Packed

variable {i n x m : ℕ} {s : ℤ}

lemma flag_and (i x y : ℕ) : flag i (x &&& y) = (flag i x && flag i y) :=
  Nat.testBit_and _ _ _
lemma flag_or (i x y : ℕ) : flag i (x ||| y) = (flag i x || flag i y) :=
  Nat.testBit_or _ _ _
lemma flag_xor (i x y : ℕ) : flag i (x ^^^ y) = (flag i x ^^ flag i y) :=
  Nat.testBit_xor _ _ _
lemma flag_zero (i : ℕ) : flag i 0 = false := by simp [flag]
lemma flag_all (hi : i<n) : flag i (ones width n) = true :=
  IsOn.flagged (by rw [IsOn,ones_small (by decide),ite_eq_left hi])

def invMask (n m : ℕ) := ones width n ^^^ m
lemma flag_inv (hi : i<n) (m : ℕ) : flag i (invMask n m) = !flag i m := by
  rw [invMask,flag_xor,flag_all hi]
  cases flag i m <;> rfl

lemma Switch.flag_iff (h : Switch n m) : flag i m = true ↔ IsOn i m := by
  refine ⟨fun e => ?_,IsOn.flagged⟩
  by_contra hh
  rw [unset (h.off hh)] at e
  contradiction

lemma flag_lane {k r : ℕ} (hi : i<n) (hk : k<width) (hh : Wire i x r s)
    (hu : s < (2:ℤ)^(k+1)) :
    flag i (lane n k x) = true ↔ (2:ℤ)^k ≤ s := by
  rw [(lane_switch n k x).flag_iff,bit_gate hi hk hh hu]

def above (n x : ℕ) := onWest n 1 x
def below (n x : ℕ) := invMask n (offEast n 1 x)
def ge0 (n x : ℕ) := lane n 55 x
def le0 (n x : ℕ) := invMask n (lane n 56 (x + fill width n (bias-1)))
def near (n x : ℕ) := invMask n (above n x ||| below n x)

lemma widen (h : Signed i x s) : Wide i x 1 s :=
  h.weaken (by decide) (by simp)
lemma above_spec (hi : i<n) (h : Signed i x s) :
    flag i (above n x) = true ↔ 2 ≤ s := by
  rw [above,onWest,(lane_switch _ _ _).flag_iff]
  exact west_iff hi (by decide : 1 ≤ 129^3) (widen h)
lemma below_spec (hi : i<n) (h : Signed i x s) :
    flag i (below n x) = true ↔ s ≤ -2 := by
  rw [below,flag_inv hi,Bool.not_eq_true']
  rw [← Bool.not_eq_true,offEast,(lane_switch _ _ _).flag_iff]
  exact east_iff hi (by decide : 1 ≤ 129^3) (widen h)

lemma ge0_spec (hi : i<n) (h : Signed i x s) :
    flag i (ge0 n x) = true ↔ 0 ≤ s := by
  have hs := h.small i
  have hd := h.exact'
  have he : (bias:ℤ)+s < 2^(55+1) := by unfold span at hs; omega
  rw [ge0,flag_lane hi (by decide) h he]
  unfold bias
  omega

lemma le0_spec (hi : i<n) (h : Signed i x s) :
    flag i (le0 n x) = true ↔ s ≤ 0 := by
  have hs := h.small i
  have hd := h.exact'
  have ha := h.add (Wire.fixed hi (by decide : bias-1 < 2^width)) (by decide)
  have he : (bias:ℤ)+s+((bias-1:ℕ):ℤ) < 2^(56+1) := by unfold span bias at *; omega
  rw [le0,flag_inv hi,Bool.not_eq_true',← Bool.not_eq_true,flag_lane hi (by decide) ha he]
  unfold bias
  omega

lemma near_spec (hi : i<n) (h : Signed i x s) :
    flag i (near n x) = true ↔ -1 ≤ s ∧ s ≤ 1 := by
  rw [near,flag_inv hi,Bool.not_eq_true',← Bool.not_eq_true,
    flag_or,Bool.or_eq_true,above_spec hi h,below_spec hi h]
  omega

end BealWork.Packed
end

/- NormBox.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice

variable {b a x c j k D E : ℤ} {u w t v : O b}

private lemma norm_pow (p : O b) (e : ℕ) : (p^e).norm = p.norm^e :=
  map_pow (Zsqrtd.normMonoidHom : O b →* ℤ) p e

lemma bounded_real {z : ℤ} (hb : 0 ≤ b) (ha : 0 < a)
    (ht : t.norm ≤ a^3*D) (hv : v.norm ≤ a^2*E)
    (htop : D^2*E^3 < (2^55)^2) (he : a^6*z = (t^2*(star v)^3).re) : |z| < 2^55 := by
  have h1 (p : O b) : p.re^2 ≤ p.norm := by
    rw [Zsqrtd.norm_def]
    have hp : 0 ≤ b*p.im^2 := mul_nonneg hb (sq_nonneg _)
    linarith only [hp]
  have hn (p : O b) : 0 ≤ p.norm := Zsqrtd.norm_nonneg (by omega) p
  have hh : (a^6)^2*z^2 < (a^6)^2*(2^55)^2 := by
    calc
      _ = (a^6*z)^2 := (mul_pow _ _ _).symm
      _ ≤ (t^2*(star v)^3).norm := by rw [he]; exact h1 _
      _ = t.norm^2*v.norm^3 := by rw [Zsqrtd.norm_mul,norm_pow,norm_pow,Zsqrtd.norm_conj]
      _ ≤ (a^3*D)^2 * (a^2*E)^3 := mul_le_mul
        (pow_le_pow_left₀ (hn _) ht _) (pow_le_pow_left₀ (hn _) hv _) (pow_nonneg (hn _) _) (sq_nonneg _)
      _ = (a^6)^2*(D^2*E^3) := by ring
      _ < _ := mul_lt_mul_of_pos_left htop (by positivity)
  have hs := (mul_lt_mul_iff_right₀ (show (0:ℤ) < (a^6)^2 by positivity)).mp hh
  exact (sq_lt_sq.mp hs).trans_eq (abs_of_pos (by positivity))

lemma lin_rectangle {i l : ℤ} {e : ℕ} (h : Adjacent a x e u w)
    (hi : |i| ≤ j) (hl : |l| ≤ k) :
    (lin u w i l).norm ≤ (lin u w j k).norm := by
  rw [lin_norm,lin_norm]
  have h1 := h.first
  have h2 := h.last
  have h3 := h.cross
  have hi' := (abs_nonneg i).trans hi
  have hl' := (abs_nonneg l).trans hl
  have hpow : i^2 ≤ j^2 := by simpa using pow_le_pow_left₀ (abs_nonneg i) hi 2
  have hpow' : l^2 ≤ k^2 := by simpa using pow_le_pow_left₀ (abs_nonneg l) hl 2
  have hm : i*l ≤ j*k := calc
    _ ≤ |i*l| := le_abs_self _
    _ = |i| * |l| := abs_mul _ _
    _ ≤ _ := mul_le_mul hi hl (abs_nonneg _) hi'
  have hh := mul_le_mul_of_nonneg_left hm h3
  have hu := mul_le_mul_of_nonneg_left hpow h1.le
  have hv := mul_le_mul_of_nonneg_left hpow' h2.le
  linarith only [hh,hu,hv]

lemma boxed_two (hb : 0 ≤ b) (s : Shape b a x c) (h : Adjacent a x 3 u w)
    (hv : v ∈ J b a x ^ 2) (hn : v.norm = a^2*E)
    (hs : (lin u w j k).norm = a^3*D)
    (htop : D^2*E^3 < (2^55)^2) : (second a v u w).Boxed (2^55) j k := by
  intro t r ht hr
  exact bounded_real hb s.pos ((lin_rectangle h ht hr).trans_eq hs) hn.le htop
    (second_eval s hv h t r)

lemma boxed_three (hb : 0 ≤ b) (s : Shape b a x c) (h : Adjacent a x 2 u w)
    (ht : t ∈ J b a x ^ 3) (hn : t.norm = a^3*D)
    (hs : (lin u w j k).norm = a^2*E)
    (htop : D^2*E^3 < (2^55)^2) : (third a t u w).Boxed (2^55) j k := by
  intro t' r ht' hr
  exact bounded_real hb s.pos hn.le ((lin_rectangle h ht' hr).trans_eq hs) htop
    (third_eval s ht h t' r)

end BealWork.Cone
end

/- Lengths.lean -/
section
namespace BealWork.Cone
open BealWork.Packed

lemma lower_two {m q M : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hl : m ≤ M) (h : m^3*q^2 ≤ M^5) : m^2*q ≤ M^3 := by
  have hM := hm.trans hl
  refine le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity) ?_
  calc
    _ = (m^3*q^2)*m := by ring
    _ ≤ M^5*M := mul_le_mul h hl hm (by positivity)
    _ = _ := by ring

lemma lower_three {m q M : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hl : m ≤ M) (h : m^2*q^3 ≤ M^5) : m^2*q ≤ M^3 := by
  have hM := hm.trans hl
  refine le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity) ?_
  calc
    _ = (m^2*q^3)*m^4 := by ring
    _ ≤ M^5*M^4 := mul_le_mul h (pow_le_pow_left₀ hm hl _) (by positivity) (by positivity)
    _ = _ := by ring

def Weighted (M : ℤ) (q : Quad) (A C : ℤ) : Prop :=
  0 < A ∧ 0 < C ∧ 2*A^2*M^3 < (gate:ℤ)^2*q.a ∧ 2*C^2*M^3 < (gate:ℤ)^2*q.c

lemma weighted_short {m M j k A C : ℤ} {q : Quad} (hp : q.Positive) (hw : Weighted M q A C)
    (hm : 0 < m) (hM : 0 < M) (hj : 0 < j) (hk : 0 < k)
    (h : m^2*q.eval j k ≤ M^3) : A*m*j+C*m*k ≤ (gate:ℤ)-1 := by
  obtain ⟨hA,hC,hu,hv⟩ := hw
  have he : (A*m*j+C*m*k)^2*M^3 < (gate:ℤ)^2*M^3 := by
    have hp' := hp.middle
    calc
      _ ≤ (2*A^2*M^3)*(m*j)^2 + (2*C^2*M^3)*(m*k)^2 := by
        linear_combination (M^3)*sq_nonneg (A*m*j-C*m*k)
      _ < (gate:ℤ)^2*q.a*(m*j)^2 + (gate:ℤ)^2*q.c*(m*k)^2 :=
        by exact add_lt_add (mul_lt_mul_of_pos_right hu (by positivity)) (mul_lt_mul_of_pos_right hv (by positivity))
      _ ≤ (gate:ℤ)^2*(m^2*q.eval j k) := by
        unfold Quad.eval
        have hg : 0 ≤ 2*(gate:ℤ)^2*m^2*q.b*j*k := by positivity
        linarith only [hg]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hl := (mul_lt_mul_iff_left₀ (show 0 < M^3 by positivity)).mp he
  have hh := sq_lt_sq.mp hl
  rw [abs_of_pos (by decide : (0:ℤ) < gate)] at hh
  have := lt_of_le_of_lt (le_abs_self _) hh
  omega

lemma can_search {m M j k A C : ℤ} {q : Quad} {f : Form}
    (hp : q.Positive) (hw : Weighted M q A C)
    (hm : 0 < m) (hM : 0 < M) (hj : 0 < j) (hk : 0 < k)
    (h : m^2*q.eval j k ≤ M^3) (hh : f.Rising) (hu : unitValue (f.eval j k))
    (hb : f.Boxed bias j k) : f.Holds bias (gate-1) (A*m) (C*m) := by
  exact ⟨mul_pos hw.1 hm,mul_pos hw.2.1 hm,hh,j,k,hj,hk,
    weighted_short hp hw hm hM hj hk h,hu,hb⟩

end BealWork.Cone
end

/- Tensor.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice
variable {b a x c : ℤ} {p r u w v : O b}

def row2 (a : ℤ) (p r u w : O b) : Form :=
  .three (coeff a p r u u u) (coeff a p r u u w)
    (coeff a p r u w w) (coeff a p r w w w)
def row3 (a : ℤ) (p r u w v : O b) : Form :=
  .two ⟨coeff a p p u w v, coeff a p r u w v, coeff a r r u w v⟩

lemma row2_eval (s : Shape b a x c) (hp : p ∈ J b a x ^ 3)
    (hr : r ∈ J b a x ^ 3) (h : Adjacent a x 2 u w) (j k : ℤ) :
    (row2 a p r u w).eval j k =
      coeff a p r (lin u w j k) (lin u w j k) (lin u w j k) := by
  have ha : 0 < a := s.pos
  have he := lin_mem h.hu h.hv j k
  apply mul_left_cancel₀ (show a^6 ≠ 0 by positivity)
  rw [coeff_scale s hp hr he he he]
  have hex : p*r*star (lin u w j k * lin u w j k * lin u w j k) =
      ((j^3 : ℤ) : O b)*((p*r)*star (u*u*u)) +
      ((3*j^2*k : ℤ) : O b)*((p*r)*star (u*u*w)) +
      ((3*j*k^2 : ℤ) : O b)*((p*r)*star (u*w*w)) +
      ((k^3 : ℤ) : O b)*((p*r)*star (w*w*w)) := by
    simp only [lin,star_add,star_mul,star_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [hex]
  simp only [Zsqrtd.re_add,mul_re,Form.eval,row2]
  linear_combination j^3 * coeff_scale s hp hr h.hu h.hu h.hu +
    3*j^2*k * coeff_scale s hp hr h.hu h.hu h.hv +
    3*j*k^2 * coeff_scale s hp hr h.hu h.hv h.hv + k^3 * coeff_scale s hp hr h.hv h.hv h.hv

lemma row3_eval (s : Shape b a x c) (h : Adjacent a x 3 p r)
    (hu : u ∈ J b a x ^ 2) (hw : w ∈ J b a x ^ 2) (hv : v ∈ J b a x ^ 2)
    (j k : ℤ) :
    (row3 a p r u w v).eval j k = coeff a (lin p r j k) (lin p r j k) u w v := by
  have ha : 0 < a := s.pos
  have he := lin_mem h.hu h.hv j k
  apply mul_left_cancel₀ (show a^6 ≠ 0 by positivity)
  rw [coeff_scale s he he hu hw hv]
  have hex : (lin p r j k * lin p r j k)*star (u*w*v) =
      ((j^2 : ℤ) : O b)*((p*p)*star (u*w*v)) +
      ((2*j*k : ℤ) : O b)*((p*r)*star (u*w*v)) +
      ((k^2 : ℤ) : O b)*((r*r)*star (u*w*v)) := by
    simp only [lin,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [hex]
  simp only [Zsqrtd.re_add,mul_re,Form.eval,row3,Quad.eval]
  linear_combination j^2 * coeff_scale s h.hu h.hu hu hw hv +
    2*j*k * coeff_scale s h.hu h.hv hu hw hv + k^2 * coeff_scale s h.hv h.hv hu hw hv

structure Sheet where
  cubic : Bool
  a : Form
  b : Form
  c : Form
  d : Form

def Sheet.eval (z : Sheet) (j k : ℤ) : Form :=
  if z.cubic then .three (z.a.eval j k) (z.b.eval j k) (z.c.eval j k) (z.d.eval j k)
  else .two ⟨z.a.eval j k, z.b.eval j k, z.d.eval j k⟩

def twoSheet (a : ℤ) (u w p r : O b) : Sheet :=
  ⟨false,row2 a p p u w,row2 a p r u w,row2 a p r u w,row2 a r r u w⟩
def threeSheet (a : ℤ) (p r u w : O b) : Sheet :=
  ⟨true,row3 a p r u u u,row3 a p r u u w,row3 a p r u w w,row3 a p r w w w⟩

lemma two_sheet (s : Shape b a x c) (h : Adjacent a x 2 u w)
    (g : Adjacent a x 3 p r) (j k : ℤ) :
    (twoSheet a u w p r).eval j k = second a (lin u w j k) p r := by
  simp only [twoSheet,Sheet.eval,Bool.false_eq_true,↓reduceIte,second,
    row2_eval s g.hu g.hu h,row2_eval s g.hu g.hv h,row2_eval s g.hv g.hv h]

lemma three_sheet (s : Shape b a x c) (h : Adjacent a x 3 p r)
    (g : Adjacent a x 2 u w) (j k : ℤ) :
    (threeSheet a p r u w).eval j k = third a (lin p r j k) u w := by
  simp only [threeSheet,Sheet.eval,↓reduceIte,third,
    row3_eval s h g.hu g.hu g.hu,row3_eval s h g.hu g.hu g.hv,
    row3_eval s h g.hu g.hv g.hv,row3_eval s h g.hv g.hv g.hv]

end BealWork.Cone
end
