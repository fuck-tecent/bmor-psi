import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.IntervalArithmetic
section
/- Directed integer arithmetic and explicit remainders for logarithms. -/

section
namespace Scout072.Cert

def scale : ℕ := 1000000000000000
lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]

noncomputable def tick (n : ℤ) : ℝ := (n:ℝ)/(scale:ℝ)

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

def Box.Holds (w : Box) (x : ℝ) := tick w.lo ≤ x ∧ x ≤ tick w.hi

lemma tick_mono {a b : ℤ} (h : a ≤ b) : tick a ≤ tick b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

lemma tick_add (a b : ℤ) : tick (a+b) = tick a+tick b := by
  rw [tick,tick,tick,Int.cast_add,add_div]

lemma tick_sub (a b : ℤ) : tick (a-b) = tick a-tick b := by
  rw [tick,tick,tick,Int.cast_sub,sub_div]

lemma tick_neg (a : ℤ) : tick (-a) = -tick a := by
  rw [tick,tick,Int.cast_neg,neg_div]

lemma tick_mul_nat (a : ℕ) (b : ℤ) : tick ((a:ℤ)*b) = (a:ℝ)*tick b := by
  rw [tick,tick,Int.cast_mul,Int.cast_natCast,mul_div_assoc]

lemma tick_zero : tick 0 = 0 := by simp [tick]
lemma tick_scale : tick scale = 1 := by
  rw [tick,Int.cast_natCast,div_self scale_pos.ne']

def exactBox (n : ℤ) : Box := ⟨n,n⟩

lemma exactBox_spec (n : ℤ) : (exactBox n).Holds (tick n) := ⟨le_rfl,le_rfl⟩

def ratWord (u v : ℕ) : ℕ := u*scale/v

lemma ratWord_spec {v : ℕ} (u : ℕ) (hv : 0 < v) :
    tick (ratWord u v) ≤ (u:ℝ)/(v:ℝ) ∧ (u:ℝ)/(v:ℝ) ≤ tick ((ratWord u v:ℤ)+1) := by
  have hvr : 0 < (v:ℝ) := by positivity
  have hs := scale_pos
  rw [tick,tick,Int.cast_add,Int.cast_one,Int.cast_natCast,div_le_div_iff₀ hs hvr,
    div_le_div_iff₀ hvr hs,ratWord]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (u*scale) v
  · exact_mod_cast ((Nat.div_lt_iff_lt_mul hv).mp
      (show u*scale/v < u*scale/v+1 from Nat.lt_succ_self _)).le

def intFloor (a b : ℤ) := a / b
def intCeil (a b : ℤ) := -((-a)/b)

lemma intFloor_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (intFloor a b : ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_intCeil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ (intCeil a b : ℝ) := by
  have hh := neg_le_neg (intFloor_le (-a) hb)
  rw [Int.cast_neg,neg_div,neg_neg] at hh
  rw [intCeil,Int.cast_neg]
  exact hh

end Scout072.Cert
end

section
namespace Scout072.Cert

def oddDen : ℕ := 191898783962510625

def wordPoly (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => v^2*wordPoly u v n + (oddDen/(2*n+1))*u^(2*n+1)*v

noncomputable def oddSeries (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma oddDen_spec (i : ℕ) (hi : i < 16) :
    ((oddDen/(2*i+1):ℕ):ℝ) = (oddDen:ℝ)/(2*(i:ℝ)+1) := by
  have h : 2*i+1 ∣ oddDen := by interval_cases i <;> decide
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel h

lemma wordPoly_spec (u v : ℕ) (hv : 0 < v) {n : ℕ} (hn : n ≤ 16) :
    (wordPoly u v n:ℝ) =
      (oddDen:ℝ)*(v:ℝ)^(2*n)*oddSeries n ((u:ℝ)/v) := by
  induction n with
  | zero => simp [oddSeries,wordPoly]
  | succ k ih =>
    have hk : k < 16 := hn
    have hp : 0 < (v:ℝ) := by positivity
    rw [wordPoly,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      oddDen_spec k hk,ih hk.le]
    unfold oddSeries
    rw [Finset.sum_range_succ,div_pow,show 2*(k+1)=2*k+1+1 by omega,
      pow_succ (v:ℝ) (2*k+1)]
    field_simp
    ring

def baseLogWord (m n : ℕ) : ℕ :=
  ratWord (2*wordPoly (m-n) (m+n) 16) (oddDen*(m+n)^32)

lemma baseLogWord_near {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    tick (baseLogWord m n) ≤ 2*oddSeries 16 (((m:ℝ)-n)/(m+n)) ∧
    2*oddSeries 16 (((m:ℝ)-n)/(m+n)) ≤ tick ((baseLogWord m n:ℤ)+1) := by
  have hv : 0 < m+n := by omega
  have hd : 0 < oddDen := by decide
  have he : 0 < oddDen*(m+n)^32 := by positivity
  have h := ratWord_spec (2*wordPoly (m-n) (m+n) 16) he
  have hq : ((2*wordPoly (m-n) (m+n) 16:ℕ):ℝ)/((oddDen*(m+n)^32:ℕ):ℝ) =
      2*oddSeries 16 (((m:ℝ)-n)/(m+n)) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,wordPoly_spec _ _ hv (le_refl 16),
      Nat.cast_sub hm,Nat.cast_add,Nat.cast_ofNat,show (2:ℕ)*16=32 by decide]
    field_simp
  rw [hq] at h
  exact h

end Scout072.Cert
end

section
namespace Scout072.Cert

lemma oddSeries_log {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/3) :
    2*oddSeries 16 x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ 2*oddSeries 16 x + 1/(scale:ℝ) := by
  have ht : x < 1 := by linarith
  have h₁ := Real.sum_range_le_log_div hx ht 16
  have h₂ := Real.log_div_le_sum_range_add hx ht 16
  have h₃ : 2*x^(2*16+1)/(1-x^2) ≤ 1/(scale:ℝ) := by
    have hp := pow_le_pow_left₀ hx hb 2
    have hz : 0 < 1-(1/3:ℝ)^2 := by norm_num
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hb (2*16+1)) zero_le_two)
      (hz.le.trans (sub_le_sub_left hp 1))).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) hz (sub_le_sub_left hp 1)).trans ?_
    norm_num [scale]
  rw [mul_div_assoc] at h₃
  unfold oddSeries
  exact ⟨by linarith only [h₁],by linarith only [h₂,h₃]⟩

lemma baseLogWord_spec {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (hM : m ≤ 2*n) :
    tick (baseLogWord m n) ≤ Real.log ((m:ℝ)/n) ∧
    Real.log ((m:ℝ)/n) ≤ tick ((baseLogWord m n:ℤ)+2) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (m:ℝ)≤2*n := by exact_mod_cast hM
  have hp : 0 < (m:ℝ)+n := by positivity
  let x := ((m:ℝ)-n)/(m+n)
  have h₁ : 0 ≤ x := div_nonneg (sub_nonneg.mpr hm') hp.le
  have h₂ : x ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  have h₃ := oddSeries_log h₁ h₂
  have hx : (1+x)/(1-x)=(m:ℝ)/n := by
    have hz : 0 < 1-x := by linarith
    rw [div_eq_div_iff hz.ne' hn'.ne']
    unfold x
    field_simp
    ring
  rw [hx] at h₃
  obtain ⟨ha,hb⟩ := baseLogWord_near hn hm
  refine ⟨ha.trans h₃.1,h₃.2.trans ?_⟩
  apply le_trans (add_le_add_left hb (1/(scale:ℝ)))
  rw [show (baseLogWord m n:ℤ)+2=((baseLogWord m n:ℤ)+1)+1 by omega,tick_add _ 1]
  simp [tick,add_div]

def logWord (m n e : ℕ) : ℕ := e*baseLogWord 2 1 + baseLogWord m (n*2^e)

def logBin (m n e : ℕ) : Box :=
  ⟨logWord m n e, (logWord m n e:ℤ) + 2*((e:ℤ)+1)⟩

lemma logBin_spec {m n e : ℕ} (hn : 0 < n) (hm : n*2^e ≤ m) (hM : m ≤ 2*(n*2^e)) :
    (logBin m n e).Holds (Real.log ((m:ℝ)/n)) := by
  have hn' : 0 < n*2^e := by positivity
  have hm' := hn'.trans_le hm
  obtain ⟨h₁,h₂⟩ := baseLogWord_spec hn' hm hM
  have h₃ := baseLogWord_spec (m:=2) (n:=1) (by decide) (by decide) (by decide)
  rw [Nat.cast_one,Nat.cast_ofNat,div_one] at h₃
  have he : Real.log ((m:ℝ)/n) =
      (e:ℝ)*Real.log 2+Real.log ((m:ℝ)/((n*2^e:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    ring
  rw [he]
  have hp : 0 ≤ (e:ℝ) := by positivity
  constructor
  · change tick (logWord m n e) ≤ _
    rw [logWord,Nat.cast_add,Nat.cast_mul,tick_add,tick_mul_nat]
    exact add_le_add (mul_le_mul_of_nonneg_left h₃.1 hp) h₁
  · refine (add_le_add (mul_le_mul_of_nonneg_left h₃.2 hp) h₂).trans_eq ?_
    change _ = tick ((logWord m n e:ℤ)+2*((e:ℤ)+1))
    unfold logWord tick
    push_cast
    ring

lemma logBin_width (m n e : ℕ) :
    tick (logBin m n e).hi - tick (logBin m n e).lo = 2*((e:ℝ)+1)/scale := by
  rw [← tick_sub]
  simp only [logBin,add_sub_cancel_left,tick,Int.cast_mul,Int.cast_add,Int.cast_one,
    Int.cast_ofNat,Int.cast_natCast]

lemma logBin_width_small (m n : ℕ) {e : ℕ} (he : e ≤ 499) :
    tick (logBin m n e).hi - tick (logBin m n e).lo ≤ 1/10^12 := by
  rw [logBin_width,div_le_iff₀ scale_pos]
  have hr : (e:ℝ) ≤ 499 := by exact_mod_cast he
  norm_num [scale]
  linarith

end Scout072.Cert
end

section
namespace Scout072.Cert

lemma tick_max (a b : ℤ) : tick (max a b) = max (tick a) (tick b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (tick_mono h)]
  · rw [max_eq_left h,max_eq_left (tick_mono h)]

lemma tick_min (a b : ℤ) : tick (min a b) = min (tick a) (tick b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (tick_mono h)]
  · rw [min_eq_right h,min_eq_right (tick_mono h)]

lemma floor_round (a : ℤ) {b : ℤ} (hb : 0 < b) :
    tick (intFloor a b) ≤ tick a / (b:ℝ) := by
  rw [tick,tick,div_right_comm (a:ℝ)]
  exact div_le_div_of_nonneg_right (intFloor_le a hb) scale_pos.le

lemma ceil_round (a : ℤ) {b : ℤ} (hb : 0 < b) :
    tick a / (b:ℝ) ≤ tick (intCeil a b) := by
  rw [tick,tick,div_right_comm (a:ℝ)]
  exact div_le_div_of_nonneg_right (le_intCeil a hb) scale_pos.le

lemma tick_product (a b : ℤ) : tick (a*b) = (a:ℝ)*tick b := by
  rw [tick,tick,Int.cast_mul,mul_div_assoc]

lemma tick_prod_scale (a b : ℤ) : tick (a*b)/(scale:ℝ) = tick a*tick b := by
  rw [tick_product,mul_div_right_comm]
  rfl

namespace Box
def add (u v : Box) : Box := ⟨u.lo+v.lo,u.hi+v.hi⟩
def sub (u v : Box) : Box := ⟨u.lo-v.hi,u.hi-v.lo⟩
def neg (u : Box) : Box := ⟨-u.hi,-u.lo⟩
def vmax (u v : Box) : Box := ⟨max u.lo v.lo,max u.hi v.hi⟩
def vmin (u v : Box) : Box := ⟨min u.lo v.lo,min u.hi v.hi⟩
def vabs (u : Box) : Box := ⟨max 0 (max (-u.hi) u.lo),max (-u.lo) u.hi⟩
def byRat (u : Box) (a b : ℤ) : Box :=
  ⟨intFloor (min (a*u.lo) (a*u.hi)) b,intCeil (max (a*u.lo) (a*u.hi)) b⟩

variable {u v : Box} {x y : ℝ}
lemma Holds.add (hu : u.Holds x) (hv : v.Holds y) : (u.add v).Holds (x+y) := by
  simp only [Holds,Box.add,tick_add]
  exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩

lemma Holds.sub (hu : u.Holds x) (hv : v.Holds y) : (u.sub v).Holds (x-y) := by
  simp only [Holds,Box.sub,tick_sub]
  exact ⟨sub_le_sub hu.1 hv.2,sub_le_sub hu.2 hv.1⟩

lemma Holds.neg (hu : u.Holds x) : u.neg.Holds (-x) := by
  simp only [Holds,Box.neg,tick_neg]
  exact ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩

lemma Holds.vmax (hu : u.Holds x) (hv : v.Holds y) : (u.vmax v).Holds (max x y) := by
  simp only [Holds,Box.vmax,tick_max]
  exact ⟨max_le_max hu.1 hv.1,max_le_max hu.2 hv.2⟩

lemma Holds.vmin (hu : u.Holds x) (hv : v.Holds y) : (u.vmin v).Holds (min x y) := by
  simp only [Holds,Box.vmin,tick_min]
  exact ⟨min_le_min hu.1 hv.1,min_le_min hu.2 hv.2⟩

lemma Holds.vabs (hu : u.Holds x) : u.vabs.Holds |x| := by
  simp only [Holds,Box.vabs,tick_max,tick_neg,tick_zero]
  refine ⟨max_le (abs_nonneg _) (max_le ((neg_le_neg hu.2).trans (neg_le_abs _))
    (hu.1.trans (le_abs_self _))),?_⟩
  rw [abs_eq_max_neg,max_comm x]
  exact max_le_max (neg_le_neg hu.1) hu.2

lemma Holds.byRat (hu : u.Holds x) (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (u.byRat a b).Holds ((a:ℝ)/b*x) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [div_mul_eq_mul_div]
  refine ⟨(floor_round _ hb).trans (div_le_div_of_nonneg_right ?_ hp.le),
    (div_le_div_of_nonneg_right ?_ hp.le).trans (ceil_round _ hb)⟩
  · rw [tick_min,tick_product,tick_product]
    rcases le_total 0 (a:ℝ) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hu.1 h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hu.2 h)
  · rw [tick_max,tick_product,tick_product]
    rcases le_total 0 (a:ℝ) with h|h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hu.2 h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hu.1 h)
end Box

end Scout072.Cert
end

section
namespace Scout072.Cert

def unitBox := exactBox scale
def nilBox := exactBox 0
def logPos (m n : ℕ) := logBin m n (m/n).log2

def logAuto (m n : ℕ) : Box :=
  if m = 0 ∨ n = 0 then nilBox else
  if m < n then (logPos n m).neg else logPos m n

lemma unitBox_spec : unitBox.Holds 1 := tick_scale ▸ exactBox_spec scale
lemma nilBox_spec : nilBox.Holds 0 := tick_zero ▸ exactBox_spec 0

lemma logPos_spec {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    (logPos m n).Holds (Real.log ((m:ℝ)/n)) := by
  have hp : 0 < m/n := Nat.div_pos hm hn
  have hd := Nat.log2_self_le hp.ne'
  have hu : m/n < 2^((m/n).log2+1) := Nat.lt_log2_self
  refine logBin_spec hn ?_ ?_
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hn).mp hd
  · have hb := (Nat.div_lt_iff_lt_mul hn).mp hu
    rw [pow_succ] at hb
    exact hb.le.trans_eq (by ring)

lemma logAuto_spec (m n : ℕ) :
    (logAuto m n).Holds (Real.log ((m:ℝ)/n)) := by
  unfold logAuto
  split_ifs with h h'
  · rcases h with h|h <;> subst_vars <;> simpa using nilBox_spec
  · have hp : 0 < m := Nat.pos_of_ne_zero (not_or.mp h).1
    have hi := (logPos_spec hp h'.le).neg
    rw [← Real.log_inv,inv_div] at hi
    exact hi
  · exact logPos_spec (Nat.pos_of_ne_zero (not_or.mp h).2) (le_of_not_gt h')

def gap (u v : ℕ) : ℕ := u-v+(v-u)
lemma gap_spec (u v : ℕ) : (gap u v:ℝ) = |(u:ℝ)-v| := by
  rcases le_total u v with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

noncomputable def xval (u : ℕ) := tick u

lemma xval_eq (u : ℕ) : xval u = (u:ℝ)/scale := by rw [xval,tick,Int.cast_natCast]
lemma xval_scale : xval scale = 1 := tick_scale
lemma xval_mono {u v : ℕ} (h : u ≤ v) : xval u ≤ xval v :=
  tick_mono (by exact_mod_cast h)
lemma xval_pos {u : ℕ} (h : 0 < u) : 0 < xval u := by
  rw [xval_eq]
  exact div_pos (by positivity) scale_pos

def sliceLog (t s : ℕ) := logAuto (s+t) (gap s t)
lemma sliceLog_spec (t s : ℕ) :
    (sliceLog t s).Holds (Real.log ((xval s+xval t)/|xval s-xval t|)) := by
  have h := logAuto_spec (s+t) (gap s t)
  rw [Nat.cast_add,gap_spec] at h
  rw [xval_eq,xval_eq,← add_div,← sub_div,abs_div,abs_of_pos scale_pos,
    div_div_div_cancel_right₀ scale_pos.ne']
  exact h

end Scout072.Cert
end

section
namespace Scout072.Cert

namespace Box

def mul (u v : Box) : Box :=
  let a := u.lo*v.lo
  let b := u.lo*v.hi
  let c := u.hi*v.lo
  let d := u.hi*v.hi
  ⟨intFloor (min (min a b) (min c d)) scale,
    intCeil (max (max a b) (max c d)) scale⟩

def invPos (u : Box) : Box :=
  ⟨intFloor ((scale:ℤ)*scale) u.hi,intCeil ((scale:ℤ)*scale) u.lo⟩
def divPos (u v : Box) : Box := u.mul v.invPos

lemma prod_lower {x y a b c d z : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h₁ : z ≤ a*c) (h₂ : z ≤ a*d) (h₃ : z ≤ b*c) (h₄ : z ≤ b*d) :
    z ≤ x*y := by
  have hf (v : ℝ) (h : z ≤ v*c) (h' : z ≤ v*d) : z ≤ v*y := by
    rcases le_total 0 v with hv|hv
    · exact h.trans (mul_le_mul_of_nonneg_left hy.1 hv)
    · exact h'.trans (mul_le_mul_of_nonpos_left hy.2 hv)
  rcases le_total 0 y with h|h
  · exact (hf a h₁ h₂).trans (mul_le_mul_of_nonneg_right hx.1 h)
  · exact (hf b h₃ h₄).trans (mul_le_mul_of_nonpos_right hx.2 h)

lemma prod_upper {x y a b c d z : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h₁ : a*c ≤ z) (h₂ : a*d ≤ z) (h₃ : b*c ≤ z) (h₄ : b*d ≤ z) :
    x*y ≤ z := by
  have hf (v : ℝ) (h : v*c ≤ z) (h' : v*d ≤ z) : v*y ≤ z := by
    rcases le_total 0 v with hv|hv
    · exact (mul_le_mul_of_nonneg_left hy.2 hv).trans h'
    · exact (mul_le_mul_of_nonpos_left hy.1 hv).trans h
  rcases le_total 0 y with h|h
  · exact (mul_le_mul_of_nonneg_right hx.2 h).trans (hf b h₃ h₄)
  · exact (mul_le_mul_of_nonpos_right hx.1 h).trans (hf a h₁ h₂)

lemma Holds.mul {u v : Box} {x y : ℝ} (hu : u.Holds x) (hv : v.Holds y) :
    (u.mul v).Holds (x*y) := by
  let a := u.lo*v.lo
  let b := u.lo*v.hi
  let c := u.hi*v.lo
  let d := u.hi*v.hi
  let l := min (min a b) (min c d)
  let r := max (max a b) (max c d)
  have hs : (0:ℤ) < scale := by decide
  have h₁ (i j : ℤ) (h : l ≤ i*j) :
      tick (intFloor l scale) ≤ tick i*tick j := by
    rw [← tick_prod_scale]
    have he := floor_round l hs
    rw [Int.cast_natCast] at he
    exact he.trans (div_le_div_of_nonneg_right (tick_mono h) scale_pos.le)
  have h₂ (i j : ℤ) (h : i*j ≤ r) :
      tick i*tick j ≤ tick (intCeil r scale) := by
    rw [← tick_prod_scale]
    have he := ceil_round r hs
    rw [Int.cast_natCast] at he
    exact (div_le_div_of_nonneg_right (tick_mono h) scale_pos.le).trans he
  refine ⟨prod_lower hu hv (h₁ _ _ ?_) (h₁ _ _ ?_) (h₁ _ _ ?_) (h₁ _ _ ?_),
    prod_upper hu hv (h₂ _ _ ?_) (h₂ _ _ ?_) (h₂ _ _ ?_) (h₂ _ _ ?_)⟩
  all_goals simp [l,r,a,b,c,d]

lemma Holds.invPos {u : Box} {x : ℝ} (hu : u.Holds x) (hp : 0 < u.lo) :
    u.invPos.Holds (x⁻¹) := by
  have hlo : 0 < tick u.lo := div_pos (by exact_mod_cast hp) scale_pos
  have hhi : 0 < u.hi := by
    by_contra! h
    have ht := tick_mono h
    rw [tick_zero] at ht
    exact not_le_of_gt ((hlo.trans_le hu.1).trans_le hu.2) ht
  have he (i : ℤ) : tick ((scale:ℤ)*scale)/(i:ℝ) = (tick i)⁻¹ := by
    rw [tick_product,tick_scale,mul_one,Int.cast_natCast,tick,inv_div]
  have ha := floor_round ((scale:ℤ)*scale) hhi
  have hb := ceil_round ((scale:ℤ)*scale) hp
  rw [he] at ha hb
  exact ⟨ha.trans (inv_anti₀ (hlo.trans_le hu.1) hu.2),(inv_anti₀ hlo hu.1).trans hb⟩

lemma Holds.divPos {u v : Box} {x y : ℝ} (hu : u.Holds x) (hv : v.Holds y) (hp : 0 < v.lo) :
    (u.divPos v).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact hu.mul (hv.invPos hp)

end Box

end Scout072.Cert
end
end

end TF075Prior
