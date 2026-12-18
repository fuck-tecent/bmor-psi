import Conjectures.Erdos.P364.Lattices
import Mathlib.Tactic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Forms.lean -/
section
namespace BealWork.Cone

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

def Quad.eval (q : Quad) (j k : ℤ) : ℤ := q.a*j^2 + 2*q.b*j*k + q.c*k^2
def Quad.mid (q : Quad) := q.a + 2*q.b + q.c
def Quad.left (q : Quad) : Quad := ⟨q.a,q.a+q.b,q.mid⟩
def Quad.right (q : Quad) : Quad := ⟨q.mid,q.b+q.c,q.c⟩
def Quad.flipSign (q : Quad) : Quad := ⟨-q.a,-q.b,-q.c⟩

structure Quad.Positive (q : Quad) : Prop where
  first : 0 < q.a
  middle : 0 ≤ q.b
  last : 0 < q.c

lemma Quad.eval_left (q : Quad) (j k : ℤ) : q.left.eval (j-k) k = q.eval j k := by
  simp only [eval,left,mid]; ring
lemma Quad.eval_right (q : Quad) (j k : ℤ) : q.right.eval j (k-j) = q.eval j k := by
  simp only [eval,right,mid]; ring
lemma Quad.eval_mid (q : Quad) : q.eval 1 1 = q.mid := by
  simp [eval,mid]
lemma Quad.Positive.left {q : Quad} (h : q.Positive) : q.left.Positive := by
  obtain ⟨ha,hb,hc⟩ := h
  constructor <;> simp only [Quad.left,mid] <;> omega
lemma Quad.Positive.right {q : Quad} (h : q.Positive) : q.right.Positive := by
  obtain ⟨ha,hb,hc⟩ := h
  constructor <;> simp only [Quad.right,mid] <;> omega

lemma Quad.le_eval {q : Quad} {j k : ℤ} (ha : 0 ≤ q.a) (hb : 0 ≤ q.b) (hc : 0 ≤ q.c)
    (hj : 0 < j) (hk : 0 < k) : q.mid ≤ q.eval j k := by
  rw [← eval_mid]
  have hj' : 1 ≤ j := by omega
  have hk' : 1 ≤ k := by omega
  unfold eval
  gcongr

lemma Quad.le_first {q : Quad} {j k : ℤ} (h : q.Positive)
    (hj : 0 < j) (hk : 0 ≤ k) : q.a * j^2 ≤ q.eval j k := by
  have hb := h.middle
  have hc := h.last
  unfold eval
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma Quad.mono_k {q : Quad} {j k k' : ℤ} (h : q.Positive)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hkk : k ≤ k') : q.eval j k ≤ q.eval j k' := by
  have hb := h.middle
  have hc := h.last
  unfold eval
  gcongr

inductive Form where
  | two : Quad → Form
  | three : ℤ → ℤ → ℤ → ℤ → Form
  deriving Repr, DecidableEq

def Form.eval : Form → ℤ → ℤ → ℤ
  | .two q, j,k => q.eval j k
  | .three a b c d, j,k => a*j^3 + 3*b*j^2*k + 3*c*j*k^2 + d*k^3

def Form.mid : Form → ℤ
  | .two q => q.mid
  | .three a b c d => a+3*b+3*c+d

def Form.first : Form → ℤ
  | .two q => q.a
  | .three a _ _ _ => a

def Form.left : Form → Form
  | .two q => .two q.left
  | .three a b c d => .three a (a+b) (a+2*b+c) (a+3*b+3*c+d)

def Form.right : Form → Form
  | .two q => .two q.right
  | .three a b c d => .three (a+3*b+3*c+d) (b+2*c+d) (c+d) d

def Form.flipSign : Form → Form
  | .two q => .two q.flipSign
  | .three a b c d => .three (-a) (-b) (-c) (-d)

def Form.nonnegative : Form → Bool
  | .two q => decide (0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c)
  | .three a b c d => decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d)

lemma Form.eval_left (f : Form) (j k : ℤ) : f.left.eval (j-k) k = f.eval j k := by
  cases f with
  | two q => exact q.eval_left _ _
  | three a b c d => simp only [left,eval]; ring

lemma Form.eval_right (f : Form) (j k : ℤ) : f.right.eval j (k-j) = f.eval j k := by
  cases f with
  | two q => exact q.eval_right _ _
  | three a b c d => simp only [right,eval]; ring

lemma Form.eval_mid (f : Form) : f.eval 1 1 = f.mid := by
  cases f <;> simp [eval,mid,Quad.eval_mid]

lemma Form.eval_first (f : Form) : f.eval 1 0 = f.first := by
  cases f <;> simp [eval,first,Quad.eval]

lemma Form.neg_eval (f : Form) (j k : ℤ) : f.flipSign.eval j k = - f.eval j k := by
  cases f <;> simp only [flipSign,eval,Quad.flipSign,Quad.eval] <;> ring

lemma Form.mono {f : Form} {j k : ℤ} (h : f.nonnegative = true)
    (hj : 0 < j) (hk : 0 < k) : f.mid ≤ f.eval j k := by
  cases f with
  | two q =>
    simp only [nonnegative,decide_eq_true_eq] at h
    exact Quad.le_eval h.1 h.2.1 h.2.2 hj hk
  | three a b c d =>
    simp only [nonnegative,decide_eq_true_eq] at h
    obtain ⟨ha,hb,hc,hd⟩ := h
    have hj' : 1 ≤ j := by omega
    have hk' : 1 ≤ k := by omega
    rw [← eval_mid]
    simp only [eval]
    gcongr

def unitValue (n : ℤ) : Prop := n = 1 ∨ n = -1
instance (n : ℤ) : Decidable (unitValue n) := by unfold unitValue; infer_instance


 
def Form.skip (f : Form) : Bool :=
  (f.nonnegative && decide (1 < f.mid)) ||
  (f.flipSign.nonnegative && decide (1 < f.flipSign.mid))

lemma Form.not_skip {f : Form} {j k : ℤ} (hj : 0 < j) (hk : 0 < k)
    (hu : unitValue (f.eval j k)) : f.skip = false := by
  by_contra! hn
  simp only [Bool.not_eq_false,skip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hn
  unfold unitValue at hu
  rcases hn with ⟨h,hm⟩|⟨h,hm⟩
  · have := Form.mono h hj hk
    omega
  · have := Form.mono h hj hk
    rw [neg_eval] at this
    omega

end BealWork.Cone
end

/- Visit.lean -/
section
namespace BealWork.Cone

def PrimitiveCoord (j k : ℤ) : Prop := ∀ m : ℤ, m ∣ j → m ∣ k → m ∣ 1

lemma PrimitiveCoord.left {j k : ℤ} (hc : PrimitiveCoord j k) : PrimitiveCoord (j-k) k := by
  intro d h h'
  exact hc d (by simpa using dvd_add h h') h'

lemma PrimitiveCoord.right {j k : ℤ} (hc : PrimitiveCoord j k) : PrimitiveCoord j (k-j) := by
  intro d h h'
  exact hc d h (by simpa using dvd_add h' h)

lemma PrimitiveCoord.diag {j : ℤ} (hj : 0 < j) (hc : PrimitiveCoord j j) : j = 1 := by
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (hc j (dvd_refl j) (dvd_refl j))
  omega

lemma PrimitiveCoord.axis {j : ℤ} (hj : 0 < j) (hc : PrimitiveCoord j 0) : j = 1 := by
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (hc j (dvd_refl j) (dvd_zero j))
  omega

 
def Downward (fits : ℤ → Bool) : Prop := ∀ m n : ℤ, 0 < m → m ≤ n →
  fits n = true → fits m = true

def hit (accept : ℤ → Bool) (f m : ℤ) : Bool :=
  if unitValue f then accept m else true

def visit (fits accept : ℤ → Bool) : ℕ → Quad → Form → Bool
  | 0, _, _ => false
  | fuel+1,q,f =>
    if f.skip || !(fits q.mid) then true
    else hit accept f.mid q.mid &&
      (visit fits accept fuel q.left f.left && visit fits accept fuel q.right f.right)

def ray (fits accept : ℤ → Bool) (fuel : ℕ) (q : Quad) (f : Form) : Bool :=
  if fits q.a then hit accept f.first q.a && visit fits accept fuel q f else true

lemma visit_sound {fits accept : ℤ → Bool} (hfit : Downward fits) {fuel : ℕ}
    {q : Quad} {f : Form} (hp : q.Positive) (pass : visit fits accept fuel q f = true)
    {j k : ℤ} (hj : 0 < j) (hk : 0 < k) (prim : PrimitiveCoord j k)
    (hs : fits (q.eval j k) = true) (hf : unitValue (f.eval j k)) :
    accept (q.eval j k) = true := by
  induction fuel generalizing q f j k with
  | zero => simp [visit] at pass
  | succ fuel ih =>
    have hmid : fits q.mid = true := by
      apply hfit _ _ _ (Quad.le_eval hp.first.le hp.middle hp.last.le hj hk) hs
      unfold Quad.mid
      have := hp.first
      have := hp.middle
      have := hp.last
      omega
    have hkeep := Form.not_skip hj hk hf
    simp only [visit,hkeep,hmid,Bool.not_true,Bool.or_false,Bool.false_eq_true,
      ite_false,Bool.and_eq_true] at pass
    rcases lt_trichotomy k j with h|h|h
    · have h1 : 0 < j-k := by omega
      have h2 := ih hp.left pass.2.1 h1 hk prim.left
        (by rwa [Quad.eval_left]) (by rwa [Form.eval_left])
      rwa [Quad.eval_left] at h2
    · subst k
      have he := prim.diag hj
      subst j
      rw [Form.eval_mid] at hf
      rw [Quad.eval_mid]
      exact (ite_eq_left hf : hit accept f.mid q.mid = accept q.mid).symm.trans pass.1
    · have h1 : 0 < k-j := by omega
      have h2 := ih hp.right pass.2.2 hj h1 prim.right
        (by rwa [Quad.eval_right]) (by rwa [Form.eval_right])
      rwa [Quad.eval_right] at h2

theorem ray_sound {fits accept : ℤ → Bool} (hfit : Downward fits) {fuel : ℕ}
    {q : Quad} {f : Form} (hp : q.Positive) (pass : ray fits accept fuel q f = true)
    {j k : ℤ} (hj : 0 < j) (hk : 0 ≤ k) (prim : PrimitiveCoord j k)
    (hs : fits (q.eval j k) = true) (hf : unitValue (f.eval j k)) :
    accept (q.eval j k) = true := by
  have hmin : q.a ≤ q.eval j k := by
    have ht : 1 ≤ j^2 := by nlinarith
    exact le_trans (le_mul_of_one_le_right hp.first.le ht) (Quad.le_first hp hj hk)
  have he := hfit _ _ hp.first hmin hs
  simp only [ray,he,ite_true,Bool.and_eq_true] at pass
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    have := prim.axis hj
    subst j
    rw [Form.eval_first] at hf
    simpa [hit,hf,Quad.eval] using pass.1
  exact visit_sound hfit hp pass.2 hj h prim hs hf


 
def shortRow (q : Quad) (L j : ℤ) (go : ℤ → ℤ → Bool) : ℕ → ℤ → Bool
  | 0, _ => false
  | r+1,k =>
    if (q.eval j k)^5 > L then true
    else (if Int.gcd j k = 1 then go j k else true) && shortRow q L j go r (k+1)

def shortRows (q : Quad) (L : ℤ) (go : ℤ → ℤ → Bool) (rowFuel : ℕ) :
    ℕ → ℤ → Bool
  | 0, _ => false
  | r+1,j =>
    if (q.a*j^2)^5 > L then true
    else shortRow q L j go rowFuel 0 && shortRows q L go rowFuel r (j+1)

lemma PrimitiveCoord.gcd {j k : ℤ} (hc : PrimitiveCoord j k) :
    Int.gcd j k = 1 := by
  have h := hc (Int.gcd j k) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  exact Nat.dvd_one.mp (by exact_mod_cast h)

lemma shortRow_sound {q : Quad} (hp : q.Positive) {L j : ℤ} {go : ℤ → ℤ → Bool}
    {fuel : ℕ} {lo k : ℤ} (pass : shortRow q L j go fuel lo = true)
    (hj : 0 < j) (hlo : 0 ≤ lo) (hk : lo ≤ k) (hprim : PrimitiveCoord j k)
    (hs : (q.eval j k)^5 ≤ L) : go j k = true := by
  induction fuel generalizing lo with
  | zero => simp [shortRow] at pass
  | succ r ih =>
    have hm : (q.eval j lo)^5 ≤ L := by
      apply le_trans _ hs
      have hq : 0 ≤ q.eval j lo :=
        le_trans (mul_nonneg hp.first.le (sq_nonneg _)) (Quad.le_first hp hj hlo)
      exact pow_le_pow_left₀ hq (Quad.mono_k hp hj.le hlo hk) _
    rw [shortRow,ite_eq_right (not_lt_of_ge hm),Bool.and_eq_true] at pass
    rcases eq_or_lt_of_le hk with h|h
    · subst lo
      simpa [hprim.gcd] using pass.1
    exact ih pass.2 (by omega) (by omega)

lemma shortRows_sound {q : Quad} (hp : q.Positive) {L : ℤ} {go : ℤ → ℤ → Bool}
    {fuel rowFuel : ℕ} {lo j k : ℤ} (pass : shortRows q L go rowFuel fuel lo = true)
    (hlo : 0 < lo) (hj : lo ≤ j) (hk : 0 ≤ k) (hprim : PrimitiveCoord j k)
    (hs : (q.eval j k)^5 ≤ L) : go j k = true := by
  induction fuel generalizing lo with
  | zero => simp [shortRows] at pass
  | succ r ih =>
    have hm : (q.a*lo^2)^5 ≤ L := by
      have ha := hp.first
      apply le_trans _ hs
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (Quad.le_first hp (by omega) hk)) _
      gcongr
    rw [shortRows,ite_eq_right (not_lt_of_ge hm),Bool.and_eq_true] at pass
    rcases eq_or_lt_of_le hj with h|h
    · subst lo
      exact shortRow_sound hp pass.1 hlo (le_refl _) hk hprim hs
    exact ih pass.2 (by omega) (by omega)

end BealWork.Cone
end

/- Fan.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice
variable {b a x c : ℤ} {e : ℕ} {p u v : O b}

def lin (u v : O b) (j k : ℤ) : O b := j*u + k*v

def Signed (z y : O b) := z=y ∨ z= -y

structure Adjacent (a x : ℤ) (e : ℕ) (u v : O b) : Prop where
  hu : u ∈ J b a x ^ e
  hv : v ∈ J b a x ^ e
  first : 0 < u.norm
  cross : 0 ≤ dot u v
  last : 0 < v.norm

structure Fan (a x : ℤ) (e : ℕ) (u v : O b) : Prop where
  hu : u ∈ J b a x ^ e
  hv : v ∈ J b a x ^ e
  area : det u v = a^e ∨ det u v = -(a^e)
  pos : 0 < u.norm
  ord : u.norm ≤ v.norm
  obtuse : dot u v ≤ 0
  reduced : -2*dot u v ≤ u.norm

theorem dot_dvd_pow (s : Shape b a x c) (hu : u ∈ J b a x ^ e)
    (hv : v ∈ J b a x ^ e) : a^e ∣ dot u v := by
  have h := pairing s hu hv
  rw [← Int.cast_pow, Zsqrtd.intCast_dvd] at h
  have hd : (u * star v).re = dot u v := by
    simp only [Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,dot]
    ring
  rw [← hd]; exact h.1

theorem det_dvd_pow (s : Shape b a x c) (hu : u ∈ J b a x ^ e)
    (hv : v ∈ J b a x ^ e) : a^e ∣ det u v := by
  have h := pairing s hu hv
  rw [← Int.cast_pow, Zsqrtd.intCast_dvd] at h
  have hd : (u * star v).im = det u v := by
    simp only [Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,det]
    ring
  rw [← hd]; exact h.2

lemma lin_mem {I : Ideal (O b)} (hu : u ∈ I) (hv : v ∈ I) (j k : ℤ) :
    lin u v j k ∈ I :=
  I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hv)

lemma lin_re (u v : O b) (j k : ℤ) : (lin u v j k).re = j*u.re + k*v.re := by
  simp [lin]

lemma lin_im (u v : O b) (j k : ℤ) : (lin u v j k).im = j*u.im + k*v.im := by
  simp [lin]

lemma lin_norm (u v : O b) (j k : ℤ) :
    (lin u v j k).norm = u.norm*j^2 + 2*dot u v*j*k + v.norm*k^2 := by
  simp only [Zsqrtd.norm_def,lin_re,lin_im,dot]
  ring

theorem Fan.spans (s : Shape b a x c) (f : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) : ∃ j k : ℤ, p = lin u v j k := by
  have ha : 0 < a := s.pos
  have h1 := det_dvd_pow s hp f.hv
  have h2 := det_dvd_pow s f.hu hp
  have hv : det u v ≠ 0 ∧ det u v ∣ det p v ∧ det u v ∣ det u p := by
    rcases f.area with h|h <;> rw [h] <;> try simp only [neg_ne_zero,neg_dvd]
    all_goals
      exact ⟨by positivity,h1,h2⟩
  obtain ⟨hw,⟨j,hj⟩,k,hk⟩ := hv
  unfold det at hj hk
  refine ⟨j,k,Zsqrtd.ext ?_ ?_⟩
  · rw [lin_re]
    apply mul_left_cancel₀ hw
    unfold det
    linear_combination u.re*hj + v.re*hk
  · rw [lin_im]
    apply mul_left_cancel₀ hw
    unfold det
    linear_combination u.im*hj + v.im*hk

lemma dot_rev (u v : O b) : dot u v = dot v u := by unfold dot; ring

lemma Fan.neighbors (f : Fan a x e u v) :
    Adjacent a x e u (u+v) ∧ Adjacent a x e (u+v) v ∧ Adjacent a x e v (-u) := by
  have hl := f.pos
  have ho := f.ord
  have hr := f.reduced
  have he := f.obtuse
  have hh : 0 < (u+v).norm := by rw [norm_add,dot_rev v u]; omega
  have hmem := (J b a x ^ e).add_mem f.hu f.hv
  have h1 : dot u (u+v) = u.norm + dot u v := by
    simp only [dot,Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add]; ring
  have h2 : dot (u+v) v = dot u v + v.norm := by
    simp only [dot,Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add]; ring
  have h3 : dot v (-u) = -dot u v := by
    simp only [dot,Zsqrtd.re_neg,Zsqrtd.im_neg]; ring
  exact ⟨⟨f.hu,hmem,hl,by omega,hh⟩,⟨hmem,f.hv,hh,by omega,by omega⟩,
    ⟨f.hv,(J b a x ^ e).neg_mem f.hu,by omega,by omega,by rwa [Zsqrtd.norm_neg]⟩⟩

lemma lin_eq_mul {m j k : ℤ} (hj : m ∣ j) (hk : m ∣ k)
    (u v : O b) : ∃ r s : ℤ, lin u v j k = m * lin u v r s := by
  obtain ⟨r,rfl⟩ := hj
  obtain ⟨s,rfl⟩ := hk
  refine ⟨r,s,?_⟩
  simp only [lin,Int.cast_mul]
  ring

theorem primitive_coords {I : Ideal (O b)}
    (hp : Primitive I p) (hu : u ∈ I) (hv : v ∈ I)
    {j k : ℤ} (hs : Signed p (lin u v j k)) : PrimitiveCoord j k := by
  intro m h1 h2
  obtain ⟨r,s,h⟩ := lin_eq_mul h1 h2 u v
  rcases hs with he|he
  · exact hp m _ (lin_mem hu hv r s) (he.trans h)
  · exact hp m _ (I.neg_mem (lin_mem hu hv r s)) (by rw [he,h,mul_neg])

def Represents (p u v : O b) : Prop :=
  ∃ j k : ℤ, 0 < j ∧ 0 ≤ k ∧ PrimitiveCoord j k ∧ Signed p (lin u v j k)

theorem Fan.cover (s : Shape b a x c) (f : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) (pr : Primitive (J b a x ^ e) p)
    (hn : p ≠ 0) :
    Represents p u (u+v) ∨ Represents p (u+v) v ∨ Represents p v (-u) := by
  obtain ⟨j,k,h⟩ := f.spans s hp
  have hhalf : ∃ j k : ℤ, (0 < k ∨ k=0 ∧ 0 < j) ∧ Signed p (lin u v j k) := by
    by_cases hc : 0 < k ∨ k=0 ∧ 0 < j
    · exact ⟨j,k,hc,Or.inl h⟩
    have hzero : j ≠ 0 ∨ k ≠ 0 := by
      by_contra! hz
      exact hn (by rw [h,hz.1,hz.2]; simp [lin])
    refine ⟨-j,-k,by omega,Or.inr ?_⟩
    rw [h]; simp [lin,add_comm]
  obtain ⟨j,k,hpos,he⟩ := hhalf
  obtain ⟨A,B,C⟩ := f.neighbors
  by_cases hkj : k < j
  · have h1 : lin u v j k = lin u (u+v) (j-k) k := by
      simp only [lin,Int.cast_sub]; ring
    rw [h1] at he
    exact Or.inl ⟨j-k,k,by omega,by omega,primitive_coords pr A.hu A.hv he,he⟩
  by_cases hj : 0 < j
  · have h1 : lin u v j k = lin (u+v) v j (k-j) := by
      simp only [lin,Int.cast_sub]; ring
    rw [h1] at he
    exact Or.inr (Or.inl ⟨j,k-j,hj,by omega,primitive_coords pr B.hu B.hv he,he⟩)
  have h1 : lin u v j k = lin v (-u) k (-j) := by simp [lin,add_comm]
  rw [h1] at he
  exact Or.inr (Or.inr ⟨k,-j,by omega,by omega,primitive_coords pr C.hu C.hv he,he⟩)

end BealWork.Cone
end

/- Polynomials.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice

variable {b a x c : ℤ} {e : ℕ} {p t v u w : O b}

def normForm (a : ℤ) (e : ℕ) (u w : O b) : Quad :=
  ⟨u.norm / a^e, dot u w / a^e, w.norm / a^e⟩

lemma dot_scale (s : Shape b a x c) (hu : u ∈ J b a x ^ e) (hw : w ∈ J b a x ^ e) :
    a^e * (dot u w / a^e) = dot u w := by
  rw [mul_comm, Int.ediv_mul_cancel (dot_dvd_pow s hu hw)]

lemma norm_scale (s : Shape b a x c) (hu : u ∈ J b a x ^ e) :
    a^e * (u.norm / a^e) = u.norm := by
  simpa only [norm_self] using dot_scale s hu hu

lemma Adjacent.positive (s : Shape b a x c) (h : Adjacent a x e u w) :
    (normForm a e u w).Positive := by
  have ha : 0 < a := s.pos
  have hp : 0 < a^e := by positivity
  constructor
  · apply (mul_lt_mul_iff_right₀ hp).mp
    change a^e * 0 < a^e * (u.norm / a^e)
    rw [mul_zero,norm_scale s h.hu]
    exact h.first
  · exact Int.ediv_nonneg h.cross hp.le
  · apply (mul_lt_mul_iff_right₀ hp).mp
    change a^e * 0 < a^e * (w.norm / a^e)
    rw [mul_zero,norm_scale s h.hv]
    exact h.last

lemma norm_eval (s : Shape b a x c) (h : Adjacent a x e u w) (j k : ℤ) :
    a^e * (normForm a e u w).eval j k = (lin u w j k).norm := by
  rw [lin_norm]
  simp only [Quad.eval,normForm]
  linear_combination j^2 * norm_scale s h.hu +
    2*j*k * dot_scale s h.hu h.hv + k^2 * norm_scale s h.hv

lemma norm_eval_rep (s : Shape b a x c) (h : Adjacent a x e u w)
    {j k m : ℤ} (hs : Signed p (lin u w j k)) (hn : p.norm = a^e*m) :
    (normForm a e u w).eval j k = m := by
  have ha : 0 < a := s.pos
  apply mul_left_cancel₀ (show a^e ≠ 0 by positivity)
  rw [norm_eval s h,← hn]
  rcases hs with rfl|rfl <;> simp

def coeff (a : ℤ) (p q r s t : O b) : ℤ :=
  ((p*q)*star (r*s*t)).re / a^6

lemma coeff_scale (s : Shape b a x c) {t₁ t₂ v₁ v₂ v₃ : O b}
    (h₁ : t₁ ∈ J b a x ^ 3) (h₂ : t₂ ∈ J b a x ^ 3)
    (e₁ : v₁ ∈ J b a x ^ 2) (e₂ : v₂ ∈ J b a x ^ 2) (e₃ : v₃ ∈ J b a x ^ 2) :
    a^6 * coeff a t₁ t₂ v₁ v₂ v₃ = ((t₁*t₂)*star (v₁*v₂*v₃)).re := by
  have hd := six_integral s h₁ h₂ e₁ e₂ e₃
  rw [← Int.cast_pow,Zsqrtd.intCast_dvd] at hd
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd.1)

def second (a : ℤ) (v u w : O b) : Form :=
  .two ⟨coeff a u u v v v, coeff a u w v v v, coeff a w w v v v⟩

def third (a : ℤ) (t u w : O b) : Form :=
  .three (coeff a t t u u u) (coeff a t t u u w)
    (coeff a t t u w w) (coeff a t t w w w)

lemma mul_re (n : ℤ) (p : O b) : ((n : O b)*p).re = n*p.re := by simp

lemma second_eval (s : Shape b a x c) (hv : v ∈ J b a x ^ 2)
    (h : Adjacent a x 3 u w) (j k : ℤ) :
    a^6 * (second a v u w).eval j k = ((lin u w j k)^2*(star v)^3).re := by
  have hex : (lin u w j k)^2*(star v)^3 =
      ((j^2 : ℤ) : O b)*((u*u)*star (v*v*v)) +
      ((2*j*k : ℤ) : O b)*((u*w)*star (v*v*v)) +
      ((k^2 : ℤ) : O b)*((w*w)*star (v*v*v)) := by
    simp only [lin,star_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [hex]
  simp only [Zsqrtd.re_add,mul_re,Form.eval,second,Quad.eval]
  linear_combination j^2 * coeff_scale s h.hu h.hu hv hv hv +
    2*j*k * coeff_scale s h.hu h.hv hv hv hv + k^2 * coeff_scale s h.hv h.hv hv hv hv

lemma third_eval (s : Shape b a x c) (ht : t ∈ J b a x ^ 3)
    (h : Adjacent a x 2 u w) (j k : ℤ) :
    a^6 * (third a t u w).eval j k = (t^2*(star (lin u w j k))^3).re := by
  have hex : t^2*(star (lin u w j k))^3 =
      ((j^3 : ℤ) : O b)*((t*t)*star (u*u*u)) +
      ((3*j^2*k : ℤ) : O b)*((t*t)*star (u*u*w)) +
      ((3*j*k^2 : ℤ) : O b)*((t*t)*star (u*w*w)) +
      ((k^3 : ℤ) : O b)*((t*t)*star (w*w*w)) := by
    simp only [lin,star_add,star_mul,star_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [hex]
  simp only [Zsqrtd.re_add,mul_re,Form.eval,third]
  linear_combination j^3 * coeff_scale s ht ht h.hu h.hu h.hu +
    3*j^2*k * coeff_scale s ht ht h.hu h.hu h.hv +
    3*j*k^2 * coeff_scale s ht ht h.hu h.hv h.hv + k^3 * coeff_scale s ht ht h.hv h.hv h.hv

lemma signed_unit (ha : 0 < a) {t' v' : O b} {n : ℤ}
    (ht : Signed t t') (hv : Signed v v') (he : (t^2*(star v)^3).re = a^6)
    (hl : a^6 * n = ((t')^2*(star v')^3).re) : unitValue n := by
  have hc : a^6 ≠ 0 := by positivity
  have hsq : t^2 = (t')^2 := by rcases ht with h|h <;> simp [h]
  rw [hsq] at he
  rcases hv with h|h
  · left
    apply mul_left_cancel₀ hc
    rwa [hl,mul_one,← h]
  · right
    apply mul_left_cancel₀ hc
    rw [hl,mul_neg_one]
    rw [h,star_neg,show (-star v')^3 = -((star v')^3) by ring,mul_neg,Zsqrtd.re_neg] at he
    rw [← he,neg_neg]

end BealWork.Cone
end
