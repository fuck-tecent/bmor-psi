import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Geometry
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.LongFactors
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Reciprocity
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Movement

section

section

/-! Splitting a divisor convolution into two supported factors in the
physical rectangle. The split is made before the product cutoff is removed. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus FIGold

def slice (L R W : ℕ) (a : ℕ → ℝ) :=
  (Icc W (2*W)).filter fun w : ℕ => w < 2*R ∧ Odd w ∧ L.Coprime w ∧ a w ≠ 0

theorem slice_dvd {L R W m w : ℕ} {a : ℕ → ℝ} (ha : InBox W a)
    (hm : m < 2*R) (ho : Odd m) (hc : L.Coprime m) (hw : w ∣ m) (hne : a w ≠ 0) :
    w ∈ slice L R W a := by
  have hpos : 0 < m := ho.pos
  have how : Odd w := by
    obtain ⟨k,rfl⟩ := hw
    exact (Nat.odd_mul.mp ho).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(ha _ hne).1,(ha _ hne).2.le⟩,
    (Nat.le_of_dvd hpos hw).trans_lt hm,how,hc.coprime_dvd_right hw,hne⟩

theorem conv_slice {L R W T m : ℕ} {a b : ℕ → ℝ}
    (ha : InBox W a) (hb : InBox T b)
    (hm : m < 2*R) (ho : Odd m) (hc : divisorConvolution a b m ≠ 0 → L.Coprime m) :
    divisorConvolution a b m =
      ∑ p ∈ (slice L R W a ×ˢ slice L R T b).filter (fun p => p.1*p.2=m), a p.1 * b p.2 := by
  have hpos : 0 < m := ho.pos
  by_cases hcop : L.Coprime m
  swap
  · rw [show divisorConvolution a b m = 0 from Classical.byContradiction (mt hc hcop)]
    symm
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact (hcop (he ▸ ((mem_filter.mp h₁).2.2.2.1.mul_right (mem_filter.mp h₂).2.2.2.1))).elim
  let S := (slice L R W a ×ˢ slice L R T b).filter (fun p => p.1*p.2=m)
  have hd (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hpos.ne'⟩
  have hq (p : ℕ × ℕ) (hp : p ∈ S) : m / p.1 = p.2 := by
    have hv := Nat.pos_of_mem_divisors (hd p hp)
    rw [← (mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hv]
  have hi : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro p hp q hq' he
    exact Prod.ext he ((hq p hp).symm.trans ((congrArg (fun v => m/v) he).trans (hq q hq')))
  calc
    divisorConvolution a b m = ∑ w ∈ S.image Prod.fst, a w * b (m/w) := by
      symm
      refine sum_subset (fun w hw => ?_) fun w hw hbad => ?_
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
        exact hd p hp
      by_contra hne
      have he := (Nat.mem_divisors.mp hw).1
      have hv := Nat.mul_div_cancel' he
      have h' : m/w ∣ m := ⟨w,by rw [mul_comm,hv]⟩
      apply hbad
      refine mem_image.mpr ⟨(w,m/w),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hv⟩,rfl⟩
      · exact slice_dvd ha hm ho hcop he (left_ne_zero_of_mul hne)
      · exact slice_dvd hb hm ho hcop h' (right_ne_zero_of_mul hne)
    _ = _ := by
      rw [sum_image hi]
      exact sum_congr rfl fun p hp => by rw [hq p hp]

theorem rough_product {H w t : ℕ} (hw : PrimeSupport H w) (ht : PrimeSupport H t) :
    roughMask (r3Primes H : Set ℕ) (w*t) = 1 := by
  have h₁ := hw.2
  have h₂ := ht.2
  simp only [roughMask_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h₁ h₂ ⊢
  exact ⟨(Nat.mul_pos hw.1 ht.1).ne', fun p hp h =>
    (hp.dvd_mul.mp h).elim (h₁.2 p hp) (h₂.2 p hp)⟩

structure Block where
  H : ℕ
  L : ℕ
  M : ℕ
  N : ℕ
  Q : ℕ
  D : ℕ
  R : ℕ
  W : ℕ
  T : ℕ
  d : ℕ
  e : ℕ
  A : ℕ → ℝ
  ell : ℕ → ℕ → ℂ
  a : ℕ → ℝ
  b : ℕ → ℝ
  he : 0 < e
  hd : d = 1
  boxA : InBox W a
  boxB : InBox T b
  suppA : ∀ w, a w ≠ 0 → PrimeSupport H w
  suppB : ∀ t, b t ≠ 0 → PrimeSupport H t
  units : RightUnits L ell
  coefficient : ∀ r ∈ r4Rs H R, ell d r = (divisorConvolution a b r : ℂ)

namespace Block

def ws (x : Block) := slice x.L x.R x.W x.a
def ts (x : Block) := slice x.L x.R x.T x.b
def js (x : Block) := qBand x.L x.Q

variable {x : Block} {r w t : ℕ}

theorem split (hr : r ∈ r4Rs x.H x.R) :
    x.ell x.d r = ∑ p ∈ (x.ws ×ˢ x.ts).filter (fun p => p.1*p.2=r),
      (x.a p.1:ℂ)*x.b p.2 := by
  have hu : divisorConvolution x.a x.b r ≠ 0 → x.L.Coprime r := by
    intro h
    exact x.units x.d r (by rw [x.coefficient _ hr]; exact_mod_cast h)
  have h := mem_filter.mp (mem_filter.mp hr).1
  rw [x.coefficient _ hr, conv_slice x.boxA x.boxB (mem_Ico.mp h.1).2 h.2.1 hu,
    Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

theorem wt_band (hr : r ∈ r4Rs x.H x.R) (hw : w ∈ x.ws) (ht : t ∈ x.ts) :
    w*t ∈ r4Rs x.H x.R ↔ x.R ≤ w*t ∧ w*t < 2*x.R := by
  have he := r5_band_eq (show (r4Band x.R).Nonempty from ⟨r,(mem_filter.mp hr).1⟩)
  have h := rough_product (x.suppA _ (mem_filter.mp hw).2.2.2.2) (x.suppB _ (mem_filter.mp ht).2.2.2.2)
  have ho := Nat.odd_mul.mpr ⟨(mem_filter.mp hw).2.2.1,(mem_filter.mp ht).2.2.1⟩
  simp only [r4Rs, he, mem_filter, mem_Ico, h, ho, and_true]

end Block
end WangS1.Phase

end
end

section

/-! Exact reindexing of the two physical rows. The sets follow the
admissibility conditions of Part 015 in Dyadic2kLitHighModulusGhClosure.
Only the second modulus is split, into independent variables w and t. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold

abbrev Point := R5Pair × (ℕ × ℕ)
abbrev Listed := R5JPoint × (ℕ × ℕ)

def left (x : Block) : Finset R5Pair :=
  ((x.js ×ˢ Ioc x.N (2*x.N) ×ˢ Ioc x.N (2*x.N) ×ˢ x.ws).image
    (fun z => R5Pair.mk z.1 z.2.1 z.2.2.1 z.2.2.2)).filter fun u =>
    (u.q*x.d).Coprime x.e ∧ u.n.Coprime x.e ∧ u.b.Coprime x.e ∧ u.w.Coprime x.e ∧
    u.n.Coprime (u.q*x.d) ∧ u.b.Coprime (u.q*x.d) ∧
    u.n % x.e = u.b % x.e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w

def right (x : Block) : Finset (ℕ × ℕ) :=
  (r4Rs x.H x.R ×ˢ x.ts).filter fun r =>
    r.1.Coprime x.e ∧ r.2.Coprime x.e ∧ r.1.Coprime r.2 ∧ x.ell x.d r.1 ≠ 0

def dom (x : Block) : Finset Point :=
  (x.left ×ˢ x.right).filter fun z => (z.1.n*z.1.w).Coprime z.2.1 ∧ z.1.b.Coprime z.2.2

def raw (x : Block) := r5JPoints x.H x.N x.R x.d x.e x.js

def listed (x : Block) : Finset Listed :=
  (x.raw ×ˢ (x.ws ×ˢ x.ts)).filter fun z =>
    x.ell x.d z.1.2.1.2 ≠ 0 ∧ z.2.1*z.2.2=z.1.2.2.2

def cut (x : Block) := x.dom.filter fun z =>
  x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R

def encode (z : Point) : Listed := (r5Forget z,z.1.w,z.2.2)
def decode (z : Listed) : Point := (⟨z.1.1,z.1.2.1.1,z.1.2.2.1,z.2.1⟩,z.1.2.1.2,z.2.2)

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ}

theorem left_iff :
    u ∈ x.left ↔
    (u.q ∈ x.js ∧ u.n ∈ Ioc x.N (2*x.N) ∧ u.b ∈ Ioc x.N (2*x.N) ∧ u.w ∈ x.ws) ∧
    (u.q*x.d).Coprime x.e ∧ u.n.Coprime x.e ∧ u.b.Coprime x.e ∧ u.w.Coprime x.e ∧
    u.n.Coprime (u.q*x.d) ∧ u.b.Coprime (u.q*x.d) ∧
    u.n % x.e = u.b % x.e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w := by
  cases u
  simp [left]

theorem right_iff :
    r ∈ x.right ↔ (r.1 ∈ r4Rs x.H x.R ∧ r.2 ∈ x.ts) ∧
    r.1.Coprime x.e ∧ r.2.Coprime x.e ∧ r.1.Coprime r.2 ∧ x.ell x.d r.1 ≠ 0 := by
  simp only [right,mem_filter,mem_product]

theorem dom_iff :
    (u,r) ∈ x.dom ↔ u ∈ x.left ∧ r ∈ r5Mask (u.outer x.d x.e) x.right := by
  rw [dom,mem_filter,mem_product,r5Mask,mem_filter]
  exact and_assoc

theorem enc_cut (z : Point) : encode z ∈ x.listed ↔ z ∈ x.cut := by
  rcases z with ⟨⟨q,n,b,w⟩,r,t⟩
  by_cases hr : r ∈ r4Rs x.H x.R
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,right_iff,hr]
  by_cases hw : w ∈ x.ws
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,left_iff,hw]
  by_cases ht : t ∈ x.ts
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,right_iff,ht]
  have hband := wt_band hr hw ht
  simp only [listed,encode,r5Forget,raw,r5JPoints,cut,dom,left_iff,right_iff,
    r4ZeroCoords,r5IsGood,mem_product,mem_filter,hband,Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right,Nat.coprime_comm (m := r) (n := w)]
  tauto

theorem decode_encode (z : Point) : decode (encode z) = z := by
  rcases z with ⟨⟨q,n,b,w⟩,r,t⟩
  rfl

theorem encode_decode {z : Listed} (hz : z ∈ x.listed) : encode (decode z) = z := by
  rcases z with ⟨⟨q,⟨n,r⟩,⟨b,v⟩⟩,w,t⟩
  have h : w*t = v := (mem_filter.mp hz).2.2
  subst v
  rfl

def base (x : Block) (z : R5JPoint) : ℂ :=
  r4ZeroTerm x.ell (fun n => (x.A n:ℂ)) x.d z.2.1 *
    star ((x.A z.2.2.1:ℂ) / (z.2.2.2:ℂ)) * r5JJ x.L x.M (z.1*x.d) z.2.1 z.2.2

def value (x : Block) (z : Listed) :=
  x.base z.1 * star (x.a z.2.1:ℂ) * star (x.b z.2.2:ℂ)

def item (x : Block) (z : Point) := x.value (encode z)

theorem base_expand {z : R5JPoint} (hz : z ∈ x.raw) :
    r5JTerm x.L x.M x.d x.A x.ell z =
      ∑ wt ∈ x.ws ×ˢ x.ts,
        if x.ell x.d z.2.1.2 ≠ 0 ∧ wt.1*wt.2=z.2.2.2 then x.value (z,wt) else 0 := by
  have hr := (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  have hs := (mem_product.mp hr).2
  by_cases h : x.ell x.d z.2.1.2 = 0
  · simp [r5JTerm,r4ZeroTerm,h]
  have hc : r5JTerm x.L x.M x.d x.A x.ell z = x.base z * star (x.ell x.d z.2.2.2) := by
    simp only [r5JTerm,base,r4ZeroTerm,star_div₀,star_mul]
    ring
  rw [hc,split hs,star_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun wt _ => ?_
  simp only [h,ne_eq,not_false_eq_true,true_and,value,star_mul]
  ring_nf

theorem reindex (x : Block) :
    (∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))) =
    ∑ z ∈ x.dom, x.item z *
      (if x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R then 1 else 0) := by
  rw [move_pairs_JJ]
  calc
    _ = ∑ z ∈ x.listed, x.value z := by
      rw [listed, sum_filter, sum_product]
      exact sum_congr rfl fun _ hz => base_expand hz
    _ = ∑ z ∈ x.cut, x.item z := by
      apply sum_bij' (fun z _ => decode z) (fun z _ => encode z)
      · exact fun z hz => (enc_cut _).mp (by rwa [encode_decode hz])
      · exact fun z hz => (enc_cut _).mpr hz
      · exact fun z hz => encode_decode hz
      · exact fun z _ => decode_encode z
      · intro z hz
        rw [item,encode_decode hz]
    _ = _ := by simp [cut,sum_filter,mul_ite]

end WangS1.Phase.Block

end
end

section

/-! The Fourier factors of the product cutoff are carried through the
positive and negative frequency branches. Adapted from FIGold.MoveBranch
and Dyadic2kLitHighModulusGhClosure Parts 014 and 015, Apache-2.0. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold

def outer (x : Block) (g : ℕ → ℂ) (u : R5Pair) : ℂ :=
  (x.A u.n:ℂ) * star (x.A u.b:ℂ) * star (x.a u.w:ℂ) * g u.w

def inner (x : Block) (b : ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  x.ell x.d r.1 * star (x.b r.2:ℂ) * b r.2

def branch (x : Block) (t : ℤ) := r5Branch x.d x.e x.left t

def residual (x : Block) (g b : ℕ → ℂ) (t : ℤ) :=
  r5JResidual x.L x.M x.d x.e x.he (x.branch t) x.right (x.outer g) (x.inner b)

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ}

theorem item_eq (hu : u ∈ x.left) (hr : r ∈ x.right) (g b : ℕ → ℂ) :
    x.item (u,r) * g u.w * b r.2 =
    x.outer g u * x.inner b r *
      (r5Sharp x.L x.d x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M (u.outer x.d x.e) r -
        if u.n ≡ u.b [MOD u.q*x.d] then
          r5Zero x.d r5DispersionSchwartzTest x.M (u.outer x.d x.e) r else 0) := by
  have hw := (left_iff.mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (mem_filter.mp hw).2.2.1.pos (mem_filter.mp hr₂).2.2.1.pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [item,value,encode,base,r5Forget,r4ZeroTerm,r5_JJ_unfold x.he _ _ h₁ h₂,
    star_div₀,star_natCast,outer,inner]
  field_simp

theorem sum_dom (x : Block) (f : Point → ℂ) :
    (∑ z ∈ x.dom, f z) =
      ∑ u ∈ x.left, ∑ r ∈ r5Mask (u.outer x.d x.e) x.right, f (u,r) := by
  rw [dom,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [r5Mask,sum_filter]
  rfl

theorem signed (x : Block) (g b : ℕ → ℂ) :
    (∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2) =
    x.residual g b 1 + x.residual g b (-1) := by
  rw [sum_dom,residual,residual,branch,branch,← r5_residual_split, r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : u.n ≡ u.b [MOD u.q*x.d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [item_eq hu (mem_filter.mp hr).1, ite_eq_left hm, mul_assoc (x.outer g u)]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr := (mem_filter.mp hr).1
    have hq := (mem_filter.mp (left_iff.mp hu).1.1).2
    have hd : x.L.Coprime (u.q*x.d) := by rw [x.hd,mul_one]; exact hq
    have h₁ := x.units _ _ (right_iff.mp hr).2.2.2.2
    have h₂ := (mem_filter.mp (right_iff.mp hr).1.2).2.2.2.1
    have hz : r5Sharp x.L x.d x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M
        (u.outer x.d x.e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard x.he _ _ _ u r hd h₁ h₂ h).1
    simp only [item_eq hu hr,ite_eq_right hm,hz,sub_zero,mul_zero]

end WangS1.Phase.Block

end
end

section

/-! The mixed outer interval and inner support after the product cutoff.
Based on the physical conditions of Dyadic2kLitHighModulusGhClosure Part 015
and FIGold.MoveBranch, with separate dyadic coordinates W and T. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ} {p : R3Outer} {t : ℤ}
  {J F B : ℕ} {g b : ℕ → ℂ}

theorem original (hp : p ∈ x.branch t) : p.original ∈ x.left := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp (mem_filter.mp hu).1).1

theorem admissible (hn : 1 ≤ x.N) (hd : x.d ∈ r4Ds x.H x.D) (he : x.e ∈ r4Aux x.H x.N)
    (hf : 2*x.N ≤ x.Q*x.D*r4ZeroE x.H x.N*F) (t : ℤ) :
    ∀ p ∈ x.branch t, R3Admissible x.d x.e t (Icc 1 F) (r4Band x.Q)
        (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) p := by
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  refine r5_branch_admissible (N := 2*x.N) hd' x.he ?_ ?_ t
  · intro u hu
    obtain ⟨⟨hq,hn',hb,hw⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := left_iff.mp hu
    exact ⟨(mem_filter.mp hq).1,hn',(mem_filter.mp hw).1,
      (mem_filter.mp (mem_filter.mp hq).1).2.1.pos,hn.trans_lt (mem_Ioc.mp hn').1,
      (mem_filter.mp hw).2.2.1.pos,(mem_Ioc.mp hn').2,(mem_Ioc.mp hb).2,hc,hcw.symm,haux,hmod⟩
  · intro u hu
    have hq := (mem_filter.mp (left_iff.mp hu).1.1).1
    have hl := (mem_Ico.mp (mem_filter.mp hq).1).1
    have hl' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    exact hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hl hl')
      (r4_zero_aux_mem he).1))

theorem bounds (hp : p ∈ x.branch t) :
    p.n*p.w ∈ Ico (x.N*x.W) (4*(x.N*x.W)+1) ∧ p.b ∈ Ioc x.N (2*x.N) ∧
      x.Q*x.W ≤ p.q*p.w ∧ p.q ≤ 2*x.Q ∧ p.w ≤ 2*x.W ∧ x.N < p.n := by
  obtain ⟨hq,hn,hb,hw⟩ := (left_iff.mp (original hp)).1
  have hq' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hn' := mem_Ioc.mp hn
  have hw' := mem_Icc.mp (mem_filter.mp hw).1
  have hl : p.n*p.w ≤ 4*(x.N*x.W) := (Nat.mul_le_mul hn'.2 hw'.2).trans_eq (by ring)
  exact ⟨mem_Ico.mpr ⟨Nat.mul_le_mul hn'.1.le hw'.1,Nat.lt_succ_of_le hl⟩,
    hb,Nat.mul_le_mul hq'.1 hw'.1,hq'.2.le,hw'.2,hn'.1⟩

theorem right_sub (x : Block) :
    x.right ⊆ Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T) := by
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  exact mem_product.mpr ⟨mem_Icc.mpr (r4_zero_r_range hr₁).2,(mem_filter.mp hr₂).1⟩

theorem right_bounds (hr : r ∈ x.right) :
    x.R*x.T ≤ r.1*r.2 ∧ r.1 ≤ 2*x.R ∧ r.2 ≤ 2*x.T ∧ r.1.Coprime r.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (x.right_sub hr)
  exact ⟨Nat.mul_le_mul (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
    (mem_Icc.mp ha).2,(mem_Icc.mp hb).2,(right_iff.mp hr).2.2.2.1⟩

theorem cap (hd : 0 < x.D) (hw : x.W*x.T ≤ 2*x.R) (hp : p ∈ x.branch t) (hr : r ∈ x.right) :
    r5Length x.d x.M p r ≤ r5LengthCap x.M x.Q x.D x.R := by
  obtain ⟨_,_,_,hq,hw',_⟩ := bounds hp
  obtain ⟨_,h₁,h₂,_⟩ := right_bounds hr
  have h : p.q*x.d*r.1*(p.w*r.2) ≤ 32*x.Q*x.D*x.R*x.R := by
    have hdx : x.d ≤ x.D := x.hd.trans_le hd
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq hdx) h₁)
      (Nat.mul_le_mul hw' h₂)).trans ?_
    calc
      _ = 16*x.Q*x.D*x.R*(x.W*x.T) := by ring
      _ ≤ 16*x.Q*x.D*x.R*(2*x.R) := Nat.mul_le_mul_left _ hw
      _ = _ := by ring
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg x.M)

structure Valid (x : Block) (J F B : ℕ) (δ U Y : ℝ) : Prop where
  large : 64 ≤ x.H
  Lpos : 0 < x.L
  Lle : x.L ≤ x.H
  Mpos : 0 < x.M
  Npos : 0 < x.N
  Nle : x.N ≤ x.H
  Qpos : 0 < x.Q
  Dpos : 0 < x.D
  Rpos : 0 < x.R
  Rle : 2*x.R ≤ x.H
  Wpos : 0 < x.W
  Tpos : 0 < x.T
  Fmax : F ≤ x.H
  Bmax : B ≤ x.H
  aux : x.e ∈ r4Aux x.H x.N
  auxmax : x.e ≤ x.H
  dband : x.d ∈ r4Ds x.H x.D
  wmax : x.W*x.T ≤ 2*x.R
  wmin : x.R ≤ 4*x.W*x.T
  cut : 2*x.N ≤ x.Q*x.D*r4ZeroE x.H x.N*F
  dpos : 0 < δ
  length : δ * r5LengthCap x.M x.Q x.D x.R ≤ B
  unit : 1 ≤ U
  y : 0 ≤ Y
  parts : ∀ w t, x.a w ≠ 0 → x.b t ≠ 0 →
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ w*t ∧ ((w*t : ℕ):ℝ) ≤ Y*u
  coefA : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N
  coefC : ∀ r ∈ r4Rs x.H x.R, ‖x.ell x.d r‖ ≤ r5DispV J x.D x.R
  coefW : ∀ w ∈ x.ws, |x.a w| ≤ r5DispV J x.D x.R
  coefT : ∀ t ∈ x.ts, |x.b t| ≤ r5DispV J x.D x.R

namespace Valid
variable {δ U Y : ℝ} (v : Valid x J F B δ U Y)
include v

theorem outer_bound (hg : ∀ w, ‖g w‖ ≤ 1) (hp : p ∈ x.branch t) :
    ‖x.outer g p.original‖ ≤ r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R := by
  obtain ⟨_,hn,hb,hw⟩ := (left_iff.mp (original hp)).1
  have hu : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  rw [outer,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans ?_
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((mul_le_mul (v.coefA _ hn) (v.coefA _ hb) (abs_nonneg _) hu.le).trans_eq
    (sq _).symm) (v.coefW _ hw) (abs_nonneg _) (sq_nonneg _)

theorem inner_bound (hb : ∀ t, ‖b t‖ ≤ 1) (hr : r ∈ x.right) :
    ‖x.inner b r‖ ≤ r5DispV J x.D x.R ^ 2 := by
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  have hv : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  rw [inner,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans ?_
  rw [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,sq]
  exact mul_le_mul (v.coefC _ hr₁) (v.coefT _ hr₂) (abs_nonneg _) hv.le

theorem tagged (hr : r ∈ x.right) :
    x.R ≤ r.1 ∧ r.1 ≤ 2*x.R ∧ x.T ≤ r.2 ∧ r.2 ≤ 2*x.T ∧
      (x.L*x.e).Coprime r.1 ∧ r.1.Coprime r.2 ∧
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ r.1 ∧ (r.1:ℝ) ≤ Y*u := by
  obtain ⟨⟨hr₁,hr₂⟩,he,_,hc,hne⟩ := right_iff.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp (x.right_sub hr)
  refine ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,
    (x.units _ _ hne).mul_left he.symm,hc,?_⟩
  rw [split hr₁] at hne
  obtain ⟨wt,hwt,_⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hwt,hw⟩ := mem_filter.mp hwt
  obtain ⟨hs,ht⟩ := mem_product.mp hwt
  rw [← hw]
  exact v.parts _ _ (mem_filter.mp hs).2.2.2.2 (mem_filter.mp ht).2.2.2.2

theorem second (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ x.right, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((x.L:ℤ)*x.e) (Icc 1 F)
      (Ico (x.N*x.W) (4*(x.N*x.W)+1) ×ˢ Ioc x.N (2*x.N)) x.right ξ (fun _ => 1) ≤
      squareCost x.H x.L x.N x.R x.T x.e F B U (Real.sqrt (2*x.R*Y)) :=
  Scene.square_cost v.large v.Lpos v.Lle x.he v.auxmax v.Npos v.Nle v.Rpos
    ((Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans v.Rle) v.Tpos v.Wpos
    v.Fmax v.Bmax v.unit v.y v.wmin v.wmax (fun _ => v.tagged) ξ hξ
end Valid
end WangS1.Phase.Block

end
end

section

/-! Physical cost for one dyadic rectangle and one auxiliary modulus.
The untruncated estimate uses the rectangular version of paired_CS. -/

noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

def Z (x : Block) (F B : ℕ) (U Y : ℝ) :=
  squareCost x.H x.L x.N x.R x.T x.e F B U (Real.sqrt (2*x.R*Y))

def uncut (x : Block) (J F B k : ℕ) (δ U Y : ℝ) :=
  (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 * (
    r5CSCost (4*x.N*x.W) x.d x.M ((x.R:ℝ)*x.T) ((x.Q:ℝ)*x.W) ((x.H:ℝ)/((x.M:ℝ)*x.N))
      (x.Z F B U Y) (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap x.M x.Q x.D x.R) δ
      (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W))
      (Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T)))

namespace Valid

variable {x : Block} {J F B : ℕ} {δ U Y : ℝ} {g b : ℕ → ℂ}
  (v : Valid x J F B δ U Y)
include v

theorem estimate (k : ℕ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ‖x.residual g b t‖ ≤ x.uncut J F B k δ U Y := by
  have hQ : 0 < (x.Q:ℝ)*x.W := by exact_mod_cast Nat.mul_pos v.Qpos v.Wpos
  have hR : 0 < (x.R:ℝ)*x.T := by exact_mod_cast Nat.mul_pos v.Rpos v.Tpos
  have hp (p : R3Outer) (h₁ : p ∈ x.branch t) : (x.Q:ℝ)*x.W / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (bounds h₁).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ x.right) : (x.R:ℝ)*x.T ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (right_bounds h₁).1
  have hvt (p : R3Outer) (h₁ : p ∈ x.branch t) :
      p.n*p.w ∈ Ico (x.N*x.W) (4*(x.N*x.W)+1) ∧ p.b ∈ Ioc x.N (2*x.N) :=
    ⟨(bounds h₁).1,(bounds h₁).2.1⟩
  have hx (p : R3Outer) (h₁ : p ∈ x.branch t) : p.n*p.w ≤ 4*x.N*x.W := by
    rw [mul_assoc]
    exact Nat.le_of_lt_succ (mem_Ico.mp (bounds h₁).1).2
  have hu : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have hv : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have hα : 0 < (r5DispU x.H x.N)^2 * r5DispV J x.D x.R := by positivity
  have hβ : 0 < (r5DispV J x.D x.R)^2 := by positivity
  have h₀ : 0 ≤ r5LengthCap x.M x.Q x.D x.R := by unfold r5LengthCap; positivity
  have hd : 0 < x.d := by rw [x.hd]; exact one_pos
  have hM := v.Mpos
  have hN := v.Npos
  refine (paired_CS (Y := (x.H:ℝ)/((x.M:ℝ)*x.N)) (a := x.outer g) (c := x.inner b)
    hd x.he ht (admissible v.Npos v.dband v.aux v.cut t) x.L B
    r5_test_closed r5_test_norm (by exact_mod_cast hM) hR hQ (by positivity) hp
    (fun p h₁ => by
      have hl := (bounds h₁).2.2.2.2.2
      have hh : (x.L:ℝ) ≤ x.H := Nat.cast_le.mpr v.Lle
      rw [abs_of_nonneg (by positivity)]
      gcongr) hp' (fun _ h₁ => (right_bounds h₁).2.2.2)
    hα hβ (fun _ h₁ => v.outer_bound hg h₁) (fun _ h₁ => v.inner_bound hb h₁)
    _ _ hvt hx (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) v.second (r5MS x.M) (r5_sample_support hM) k v.dpos h₀ v.length
    (fun _ hp _ hr => cap v.Dpos v.wmax hp hr)).trans ?_
  unfold uncut Z
  rw [show (r5DispU x.H x.N)^2 * r5DispV J x.D x.R * (r5DispV J x.D x.R)^2 =
      (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hcard := card_le_card x.right_sub
  have ht' : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1
      (r5LengthCap x.M x.Q x.D x.R) δ := by
    have hδ := v.dpos
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  unfold r5TruncCost
  gcongr

theorem good (k : ℕ) (hlog : 1 ≤ Real.log x.H) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))‖ ≤
    2*physCost x.H x.M x.N x.Q x.D x.R x.W x.T x.d F k (r5DispU x.H x.N)
      (r5DispV J x.D x.R) δ (x.Z F B U Y) := by
  have hmaster (g b : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) :
      ‖∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2‖ ≤ 2 * x.uncut J F B k δ U Y := by
    rw [signed,two_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (v.estimate k hg hb (Or.inl rfl)) (v.estimate k hg hb (Or.inr rfl)))
  have hC := (norm_nonneg _).trans (hmaster 1 1 (by simp) (by simp))
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := v.large; omega)
  have hs (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.w ∧ z.1.w ≤ x.H ∧ 0 < z.2.2 ∧ z.2.2 ≤ x.H := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans v.Rle,ht.2.1.pos,ht.1.le.trans v.Rle⟩
  rw [reindex]
  refine (remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) x.item v.Rpos v.Rle
    hH hlog le_rfl hs hC hmaster).trans_eq ?_
  unfold uncut physCost
  ring

end Valid
end WangS1.Phase.Block

end
end

section

/-! The mixed physical estimate for arbitrary moving residues.
The rearrangement of the signed costs uses the definitions of FIGold.MoveBranch. -/
noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

theorem cost_nn {H M N Q D R W T d F k : ℕ} {U V δ : ℝ}
    (hv : 0 ≤ V) (hδ : 0 < δ) (Z : ℝ) :
    0 ≤ physCost H M N Q D R W T d F k U V δ Z := by
  have ht : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1 (r5LengthCap M Q D R) δ := by
    have hl : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  have := Real.log_natCast_nonneg H
  unfold physCost r5CSCost r5TruncCost
  positivity

theorem slice_bound {J D R L W : ℕ} {a : ℕ → ℝ}
    (hd : 0 < D) (ha : ∀ n, |a n| ≤ (n.divisors.card : ℝ)^J) :
    ∀ w ∈ slice L R W a, |a w| ≤ r5DispV J D R := by
  intro w hw
  have hs := (mem_filter.mp hw).2
  have ht := r3Tau_bound hs.2.1.pos hs.1.le
  have hd' : 1 ≤ (r3Tau (2*D):ℝ) :=
    (r3_tau_one hd).trans (Nat.cast_le.mpr (r3Tau_bound hd (by omega)))
  unfold r5DispV
  refine (ha _).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) _).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd'))

theorem zero_pairs {H L M N R d e q : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hz : ∀ r ∈ r4Rs H R, ell d r = 0) :
    r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d)) = 0 := by
  unfold r5Pairs
  refine sum_eq_zero fun x hx => ?_
  have h := hz x.2 (mem_product.mp (mem_filter.mp hx).1).2
  simp only [r4ZeroTerm,h,mul_zero,zero_div,zero_mul,ite_self,sum_const_zero]

theorem sum_reduction {H L M N Q D R : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (E : ℕ → ℕ → ℝ)
    (h : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ‖∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))‖ ≤ E d e) :
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N, E d e := by
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans (h d hd e he)

theorem part_bound {H n : ℕ} {u v : ℝ} (hp : HasPart H u v n) :
    ∃ j : ℕ, 0 < j ∧ (j:ℝ) ≤ (H:ℝ)^u ∧ j ∣ n ∧ (n:ℝ) ≤ (H:ℝ)^v * j := by
  obtain ⟨j,hj,hu,hv⟩ := hp
  have hd := (Nat.mem_divisors.mp hj).1
  refine ⟨j,Nat.pos_of_mem_divisors hj,hu,hd,?_⟩
  exact le_trans (le_of_eq (by exact_mod_cast (Nat.div_mul_cancel hd).symm))
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg j))

theorem mixed_good {H L M N Q D R W T J P : ℕ} {ν : ℝ} {A₀ A a b : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (k : ℕ) (p : Plan ν)
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H)
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hv : R4Lambda J D R H ell) (hc : RightUnits L ell)
    (hg : R6DispRanges H M N Q D R δ) (hδ : 0 < δ)
    (hw : 0 < W) (ht : 0 < T) (hw' : W*T ≤ 2*R) (ht' : R ≤ 4*W*T)
    (hab : ∀ n, |a n| ≤ (n.divisors.card : ℝ)^J ∧ |b n| ≤ (n.divisors.card : ℝ)^J)
    (ha : ∀ n, a n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w)
    (hb : ∀ n, b n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t)
    (hu : ∀ w t, a w ≠ 0 → b t ≠ 0 → HasPart H p.u (span ν - p.u) (w*t))
    (hwa : InBox W a) (htb : InBox T b)
    (hℓ : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R,
      ell d r = if d = 1 then (divisorConvolution a b r : ℂ) else 0) :
    let F := r6DispF N Q D (r4ZeroE H N)
    let B := r6DispB M Q D R δ
    let U := (H:ℝ)^p.u
    let M₀ := Real.sqrt (2*(R:ℝ)*(H:ℝ)^(span ν-p.u))
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
        2*physCost H M N Q D R W T d F k (r5DispU H N) (r5DispV J D R) δ
          (squareCost H L N R T e F B U M₀) := by
  intro F B U M₀
  let Z (e : ℕ) := squareCost H L N R T e F B U M₀
  let E (d e : ℕ) := 2*physCost H M N Q D R W T d F k (r5DispU H N)
      (r5DispV J D R) δ (Z e)
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have he₀ := r4_zero_e_pos (show 0 < H by omega) N
  obtain ⟨hf,hb'⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he₀ hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb' hg.height
  have hlog : 1 ≤ Real.log H := by
    have h4 : (2:ℝ)^2 ≤ H := by norm_num; exact_mod_cast (show 4 ≤ H by omega)
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    norm_num at h
    linarith
  refine sum_reduction E fun d hd e he => ?_
  have hd' := (mem_filter.mp hd).1
  by_cases h1 : d = 1
  swap
  · have hz (r : ℕ) (hr : r ∈ r4Rs H R) : ell d r = 0 := by rw [hℓ _ hd' _ hr, ite_eq_right h1]
    rw [sum_eq_zero (fun _ _ => zero_pairs hz),norm_zero]
    exact mul_nonneg (by norm_num) (cost_nn (by unfold r5DispV; positivity) hδ _)
  have he' : e ≤ H := by
    have hdz : r4ZeroE H N ≤ N :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs.qpos hs.dpos)).trans hg.qde
    have h2 : 2 ≤ M := (show 2 ≤ 4 by decide).trans (hp.short.trans hp.order)
    exact (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h2 hdz).trans hp.upper)
  let x : Block := ⟨H,L,M,N,Q,D,R,W,T,d,e,A,ell,a,b,r4_aux_pos he,h1,hwa,htb,
    fun n hn => (ha n hn).1,fun n hn => (hb n hn).1,hc,
    fun r hr => by rw [hℓ _ hd' _ hr,ite_eq_left h1]⟩
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ H by omega)) p.u₀
  have valid : x.Valid J F B δ U ((H:ℝ)^(span ν-p.u)) :=
    ⟨hH,hL,hLH,hm,hn,hN,hs.qpos,hs.dpos,hs.rpos,hg.rmax,hw,ht,hF,hB,he,he',hd',
      hw',ht',hg.f_lower,hδ,hg.first,hU,by positivity,
      fun w t hw ht => part_bound (hu w t hw ht),r5_coefA hp,r5_coefC hv hd',
      slice_bound hs.dpos (fun n => (hab n).1),slice_bound hs.dpos (fun n => (hab n).2)⟩
  exact valid.good k hlog

end WangS1.Phase

end
end

section

/-! Exponent for a variable factorization of the right-hand modulus.
We keep the size of each dyadic factor in the inequalities, since the
upper bounds for their product may be far from saturated. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

def z (x : R6Axis) (w : ℝ) := 2*x.n+4*x.r-x.d-x.a-w

structure Box (x : R6Axis) (w t : ℝ) : Prop where
  w0 : 0 ≤ w
  t0 : 0 ≤ t
  lo : x.r ≤ r6ι+w+t
  hi : w+t ≤ r6ι+x.r

variable {x : R6Axis} {w t : ℝ}

def Long (x : R6Axis) := 4399/10000 ≤ x.n ∧ x.q+5*x.r ≤ 19998/10000-5*x.n/2

theorem long_last (hx : x.r ≤ span x.n) (hs : 492/1000 ≤ x.n) : Long x := by
  have hq := x.q1
  have h : 4399/10000 ≤ x.n := by linarith
  unfold span level at hx
  rw [hbSplit, ite_eq_right (not_lt.mpr h)] at hq hx
  exact ⟨h,by linarith⟩

theorem long_exponents (hx : Long x) :
    x.f + x.b + 2*x.r + 2*x.n - x.a ≤ x.z-1900*r6ι ∧
    x.f + 2*x.b + 5*x.r + x.n + x.n/2 ≤ x.z-1900*r6ι := by
  obtain ⟨h,hs⟩ := hx
  have hd := x.d1
  have hn := x.nr.2
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_left (fun h' => (not_lt.mpr h) h'.1)
  unfold R6Axis.f R6Axis.b R6Axis.z
  unfold r6ι r6η at *
  constructor <;> linarith

theorem upper_u (x : R6Axis) : x.u ≤ 11*r6η := by
  rcases x.cut with ⟨_,_,_,_,h⟩ | ⟨_,_,_,_,h⟩
  · exact h.le
  · rw [h]; unfold r6η; norm_num

theorem b_cost (hx : x.r ≤ span x.n) :
    x.b ≤ freq x.n + 14*r6η := by
  have hq := x.q1
  have hd := x.d1
  have hu := upper_u x
  unfold R6Axis.b freq
  unfold span at *
  unfold r6η r6ι at *
  linarith

theorem freq_min (ν : ℝ) : 9/100 ≤ freq ν := by
  unfold freq span level hbSplit
  split <;> linarith

theorem ratio_exp (x : R6Axis) :
    1+(x.a+2*r6ι)+x.f+x.b-(x.n+x.n+(x.r+x.r)) ≤ 14*r6η := by
  have hu := upper_u x
  unfold R6Axis.f R6Axis.b
  unfold r6ι r6η at *
  linarith

theorem diag_exp (p : Plan x.n) (h : p.u + p.w ≤ 1-2*x.n-slack)
    (hw : w ≤ p.w) :
    x.f+2*x.n+2*x.r+x.b+p.u ≤ z x w-2000*r6ι := by
  have hu := upper_u x
  have hd := x.d1
  unfold R6Axis.f R6Axis.b z
  unfold slack r6ι r6η at *
  linarith

theorem rest_exp (p : Plan x.n)
    (h : 2*freq x.n+span x.n-x.n/2+(x.n-hbSplit x.n)+slack ≤ p.u/2+p.w)
    (hb : Box x w t) (ht : t ≤ p.t) (hr : x.r ≤ span x.n) :
    (14*r6η+r6ι) + (r6ι+x.r+(span x.n-p.u)) / 2 + x.n/2+x.n+x.f+
      2*(x.r+t)+x.b+(freq x.n+14*r6η+r6ι) ≤ z x w-2000*r6ι := by
  have hu := upper_u x
  have hd := x.d1
  have hs := p.split
  have he := hb.hi
  unfold R6Axis.f R6Axis.b z
  unfold freq at *
  unfold span at *
  unfold slack r6ι r6η at *
  linarith

variable {H M N Q D R F B k J e L W T : ℕ} {s : Bool} [hh : R6Large H]

theorem make_box (h : R6Fit H M N Q D R s x) (hw : 0 < W) (ht : 0 < T)
    (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R) : Box x (r6Log H W) (r6Log H T) := by
  have h₀ : (0:ℝ) < Real.log H := Real.log_pos hh.large
  refine ⟨div_nonneg (Real.log_natCast_nonneg W) h₀.le,
    div_nonneg (Real.log_natCast_nonneg T) h₀.le,?_,?_⟩
  · apply r6_exp_le (H := H)
    refine h.r.le.trans ((Nat.cast_le.mpr hlo).trans ?_)
    push_cast
    exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times
      (r6_up hw)).times (r6_up ht)).le
  · apply r6_exp_le (H := H)
    rw [Real.rpow_add r6_pos,r6_log_eq hw,r6_log_eq ht,← Nat.cast_mul]
    refine (Nat.cast_le.mpr hhi).trans ?_
    push_cast
    exact ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_from_eq h.r)).le

theorem span_fit (h : R6Fit H M N Q D R s x)
    (hr : (R:ℝ) ≤ (H:ℝ)^(level-r4X H N)) : x.r ≤ span x.n := by
  unfold span
  rw [Price.n_eq_log h]
  exact r6_exp_le (h.r.le.trans hr)

end WangS1.Pay

end
end

section

/-! The long range uses the moving residue moment of FIGold.
Adapted from FIGold.MomentPayAxis and FIGold.MomentPay at 1ae6af01
(Apache-2.0), using a combined exponent for Q and R. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L W T : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem long_cost_bound (hx : Long x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (he : e ∈ r4Aux H N)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) :
    (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3 *
      ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  obtain ⟨hd,ho⟩ := long_exponents hx
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have h₁₀ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have hτ := hl.tau (H^10) ⟨by positivity,by norm_num⟩
  have hL := (r6_unit H).plus hl.log r6_ιpos.le le_rfl
  have h₀ := ((h₁₀.power 8).times (hτ.power 8)).times (hL.power 3)
  have h₁ := (((hf.times hb).times (hR.power 2)).times (hN.power 2)).over (r6_fit_e h he).1
  have h₂ := (((hf.times (hb.power 2)).times (hR.power 5)).times hN).times hN.root
  have h' := h₀.times (h₁.plus h₂ (c := x.z-1900*r6ι)
    (by norm_num; linarith only [hd]) (by norm_num; linarith only [ho]))
  exact (h'.raise (by norm_num; linarith only [r6_ιpos])).le

theorem long_square {H L M N Q D R F B k J e : ℕ} {x : R6Axis} [R6Large H]
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (hF : F ≤ H) (hB : B ≤ H) (hx : Long x)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hl : R6Slow H k J)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ n ∈ r3SignedFrequencies B, ∀ r ∈ momentP (r5DispShort H N) H L R e,
      ‖ξ n r‖ ≤ 1) :
    momentSquare (r5DispShort H N) H L N R e F B ξ ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  have hS' : r5DispShort H N = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have h' : x.n < 4399/10000 := by
      rw [Price.n_eq_log h]
      exact of_decide_eq_true heq
    linarith [hx.1]
  rw [hS'] at hξ ⊢
  refine (long_moment (by omega) hL hLH hN hNH hR hRH (r4_aux_pos he)
    (Price.aux_le h he) hF hB (momentP false H L R e) ?_ ξ hξ).trans
    (long_cost_bound hx h hl he hf hb)
  intro r hr
  obtain ⟨hr',hc⟩ := mem_filter.mp hr
  obtain ⟨hr'',hd⟩ := mem_filter.mp hr'
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr''
  have h₂' : r.2 ∈ r4Rs H R := by simpa [r5W] using h₂
  exact ⟨mem_Icc.mpr (r4_zero_r_range h₁).2,mem_Icc.mpr (r4_zero_r_range h₂').2,
    hd.2.2,hc.2.symm,hd.2.1⟩


theorem ratio {s : Bool} (h : R6Fit H M N Q D R s x) (hL : L ≤ H)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N) :
    R6Up H (1 + (L:ℝ)*e*F*B/(N^2*R^2)) (14*r6η+r6ι) := by
  have hl : R6Up H L 1 := ⟨by positivity, by rw [Real.rpow_one]; exact_mod_cast hL⟩
  have hn : (H:ℝ)^(x.n+x.n) ≤ (N:ℝ)^2 := by rw [sq]; exact r6_lower_mul h.n.le h.n.le
  have hr : (H:ℝ)^(x.r+x.r) ≤ (R:ℝ)^2 := by rw [sq]; exact r6_lower_mul h.r.le h.r.le
  exact (r6_unit H).plus ((((hl.times (r6_fit_e h he).2).times hf).times hb).over
    (r6_lower_mul hn hr)) (by unfold r6η; norm_num) (ratio_exp x)

set_option maxHeartbeats 1000000 in
theorem mixed_square (p : Plan x.n) (hx : x.r ≤ span x.n) (hs : x.n < 492/1000)
    (h : R6Fit H M N Q D R s x) (hl : R6Slow H k J) (hL : L ≤ H)
    (hτ : R6Up H (r3Tau (H^128)) (13*r6ι))
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N)
    (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hw' : (W:ℝ) ≤ (H:ℝ)^p.w) (ht' : (T:ℝ) ≤ (H:ℝ)^p.t) :
    R6Up H (Phase.squareCost H L N R T e F B ((H:ℝ)^p.u)
      (Real.sqrt (2*(R:ℝ)*(H:ℝ)^(span x.n-p.u)))) (z x (r6Log H W)-1591*r6ι) := by
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have hT := r6_up (H := H) ht
  have h₁₀ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hmain := (((h₁₀.power 8).times (hτ.power 8)).times ((Price.log_slow hl).power 4))
  have hu := r6_exact H p.u
  have hm := ((h₂.times hR).times (r6_exact H (span x.n-p.u))).root
  have hd := (((hf.times (hN.power 2)).times (hR.power 2)).times hb).times hu
  have hbu := hb.plus hu (b_cost hx) (p.cap.trans ((freq_min x.n).trans
    (le_add_of_nonneg_right (by unfold r6η; norm_num))))
  have ha := ratio h hL hf hb he
  have ho := (((((((ha.times hm).times hN.root).times hN).times hf).times
    ((hR.times hT).power 2)).times hb).times hbu)
  obtain ⟨hd',ho'⟩ := p.costs.resolve_right (fun e => (not_le.mpr hs) e.1)
  have hdx := diag_exp p hd' (r6_exp_le ((r6_log_eq hw).le.trans hw'))
  have hox := rest_exp p ho' (make_box h hw ht hlo hhi) (r6_exp_le ((r6_log_eq ht).le.trans ht')) hx
  have hsum := hd.plus ho (c := z x (r6Log H W)-2000*r6ι)
    (by norm_num; linarith only [hdx]) (by norm_num; linarith only [hox])
  exact (hmain.times hsum).raise (by norm_num; linarith only [r6_ιpos])

end WangS1.Pay

end
end

section

/-! Conversion of a mixed square bound to physical costs. Adapted from
logtrusoul's Dyadic2kLitHighModulusGhClosure Part019 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90) allowing arbitrary W and T. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L W T j d : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]
  {Z : ℝ}

theorem count_poly (hH : 64 ≤ H) (hq : Q ≤ H) (hR : R ≤ H) (hN : N ≤ H)
    (hF : F ≤ H) (hW : W ≤ H) (hT : T ≤ H) :
    (Icc 1 F).card * (r4Band Q).card * (Ioc N (2*N)).card * (Icc W (2*W)).card *
      (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^12 := by
  have hb : 2*H+1 ≤ H^2 := by nlinarith
  have hp : (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^2*H^2 := by
    rw [card_product]
    apply Nat.mul_le_mul <;> rw [Nat.card_Icc] <;> omega
  have hw : (Icc W (2*W)).card ≤ H^2 := by rw [Nat.card_Icc]; omega
  have hj := (r6_band_card Q).trans hq
  have hi : (Icc 1 F).card ≤ H := by rw [Nat.card_Icc]; omega
  have hn : (Ioc N (2*N)).card ≤ H := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ H*H*H*H^2*(H^2*H^2) := by gcongr
    _ = H^9 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

theorem tail (h : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2)) (hH : 64 ≤ H) (hm : 0 < M)
    (hq : Q ≤ H) (hd : D ≤ H) (hR : R ≤ H) (hN : N ≤ H) (hF : F ≤ H)
    (hW : W ≤ H) (hT : T ≤ H) :
    r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2 := by
  have hw := count_poly hH hq hR hN hF hW hT
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  unfold r5TruncCost
  rw [← mul_assoc]
  exact h _ _ _ (by positivity) (by exact_mod_cast hw)
    zero_le_one (one_le_pow₀ hu) (by unfold r5LengthCap; positivity)
    (r6_first_length hH hm hq hd hR)

set_option maxHeartbeats 1000000 in
theorem cs (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι)) :
    R6Up H (r5CSCost (4*N*W) d M ((R:ℝ)*T) ((Q:ℝ)*W)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W)))
      (x.v-x.d-x.a-785*r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_up (H := H) hw
  have hb := make_box h hw ht hlo hhi
  have hτ := hl.tau (4*N*W)
    (by push_cast;exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by have hg := hb.hi; unfold r6ι at hg ⊢; linarith [x.nr.2,hb.t0,x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2*N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega))
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hW).of_le (Nat.cast_nonneg (Icc W (2*W)).card)
    (by exact_mod_cast (show (Icc W (2*W)).card ≤ 2*W by rw [Nat.card_Icc];omega))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le (r6_log_eq ht).le))
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le (r6_log_eq hw).le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6Axis.v R6Axis.f z
    linarith only [hb.lo,r6_ιpos])

set_option maxHeartbeats 1200000 in
theorem physical (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι))
    (htr : r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2) :
    2*Phase.physCost H M N Q D R W T d F j (r5DispU H N) (r5DispV J D R)
      (r6BoxU H) Z ≤ (H:ℝ)^(x.v-x.d-x.a-750*r6ι) := by
  have h₁ := cs hw ht hlo hhi hl h hf hd hz
  have h₂ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι;linarith [x.v0])
  have hd' := hl.tauJ (2*D) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1;unfold r6η at this;unfold r6ι;linarith))
  have hr' := hl.tauJ (2*R) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι;linarith [x.r2]))
  have hv := (r6_unit H).plus (hd'.times hr') (by linarith [r6_ιpos]) le_rfl
  have huv := (r6_disp_uv hl h).times hv
  change R6Up H ((r5DispU H N)^2*(r5DispV J D R)^2*r5DispV J D R) _ at huv
  rw [mul_assoc,← pow_succ] at huv
  have h₂' := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₀ := h₂'.times (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 60) (by norm_num))
  rw [show (2:ℝ)*60 = 120 by norm_num] at h₀
  have h₄ := h₂'.times ((h₀.times hl.log).times (huv.times h₃))
  refine le_trans ?_ ((h₄.raise (b := x.v-x.d-x.a-750*r6ι) (by linarith only [r6_ιpos])).le)
  unfold Phase.physCost
  have hlog := Real.log_natCast_nonneg H
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  gcongr

end WangS1.Pay

end
end

section

/-! Aggregation over the two auxiliary divisors. Based on the corresponding
sum in FIGold.MomentPayAxis (1ae6af01, Apache-2.0). -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem mixed_sum {P a j W T : ℕ} {A A₀ : ℕ → ℝ}
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hH : 64 ≤ H) (hg : R6DispRanges H M N Q D R (r6BoxU H))
    (h : R6Fit H M N Q D R (r5DispShort H N) x) (hl : R6Slow H k J)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι)
    (hw : 0 < W) (ht' : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (S : Finset ℕ) (hS : S ⊆ r4Ds H D)
    (Z : ℕ → ℝ) (hz : ∀ e ∈ r4Aux H N, R6Up H (Z e) (z x (r6Log H W)-1591*r6ι)) :
    let F := r6DispF N Q D (r4ZeroE H N)
    (∑ d ∈ S, ∑ e ∈ r4Aux H N, 2 *
      Phase.physCost H M N Q D R W T d F j
        (r5DispU H N) (r5DispV J D R) (r6BoxU H) (Z e)) ≤ r4V0 H M N Q D a := by
  intro F
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he' := r4_zero_e_pos (by omega : 0 < H) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans hg.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hs.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hs.qpos).trans hqd
  have hf := r6_fit_F h hg
  have hF : F ≤ H := Nat.cast_le.mp (by simpa only [Real.rpow_one] using (hf.raise x.f2).le)
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) S.card)
    (Nat.cast_le.mpr ((card_le_card hS).trans ((card_filter_le _ _).trans (r6_band_card D))))
  have hE := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hW := ((Nat.le_mul_of_pos_right W ht').trans hhi).trans hg.rmax
  have hT := ((Nat.le_mul_of_pos_left T hw).trans hhi).trans hg.rmax
  have htr := tail ht hH hm hq hd hR hN hF hW hT
  have hv : 0 ≤ r5DispV J D R := by unfold r5DispV; positivity
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hsum := r6_sum_up hD fun d hd' => r6_sum_up hE fun e he =>
    (show R6Up H _ (x.v-x.d-x.a-750*r6ι) from
      ⟨mul_nonneg (by norm_num) (Phase.cost_nn hv hδ _),
        physical hl h hw ht' hlo hhi hf (hS hd') (hz e he) htr⟩)
  exact (hsum.raise (b := x.v-740*r6ι)
    (by linarith only [r6_ιpos])).le.trans (r6_cost_pay h ha)

end WangS1.Pay

end
end

end

section

/-! The two estimates meet at the exponent of the shorter variable.
The long case follows FIGold.MomentPay (Apache-2.0, 1ae6af01)
with a separate condition on the product of the two modulus factors. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

theorem long_of_bound {H M N Q D R : ℕ} {x : R6Axis} {s : Bool} [R6Large H]
    (h : R6Fit H M N Q D R s x) (hn : 4399/10000 ≤ x.n)
    (hl : (Q:ℝ)*(R:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*x.n/2)) : Long x := by
  refine ⟨hn,r6_exp_le (H := H) ?_⟩
  rw [Real.rpow_add r6_pos,h.q,show 5*x.r = x.r*((5:ℕ):ℝ) by norm_num; ring,
    Real.rpow_mul_natCast (by positivity),h.r]
  exact hl

theorem null_cost {H L M N Q D R a : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (h : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = 0) :
    goodCost H L M N Q D R A ell ≤ r4V0 H M N Q D a := by
  have he : goodCost H L M N Q D R A ell = 0 := by
    unfold goodCost moveSum
    refine sum_eq_zero fun q _ => ?_
    refine sum_eq_zero fun d hd => ?_
    refine sum_eq_zero fun e _ => ?_
    dsimp only
    rw [Phase.zero_pairs (h d (mem_filter.mp hd).1),Complex.zero_re]
  have hl := Real.log_natCast_nonneg H
  rw [he,r4V0]
  positivity

set_option maxHeartbeats 1500000 in
theorem good : AdaptedBound goodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  obtain ⟨j,hj⟩ := r6_rapid 2 (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    ht.eventually Price.tau_slow,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    ht.eventually_ge_atTop 64,ht.eventually hj]
    with k hh hr hl hτ hP ha hH htail H L _ hL' hLH M N A₀ A hp _ Q D R hs hlim ell hv hc hbox
  have : R6Large H := hh
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    hδ (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb hg.height
  have hL : 0 < L := by
    have h₁ : 64 ≤ H := hH
    omega
  have hxspan := span_fit hx hlim
  change RightOptions H J Q D R (r6Log H N) ell at hbox
  rw [← Price.n_eq_log hx] at hbox
  by_cases hxlong : Long x
  · let Z : ℕ → ℝ := fun _ => (H:ℝ)^(x.z-1591*r6ι)
    refine (good_cost_of_square j Z hp hs hv hc hLH hg.f_lower hδ hg.first ?_).trans
      (Price.phys_sum_bound hp hs hH hg hx hl htail
        (by simpa only [Function.comp_apply,one_mul] using ha)
        (dBand H L D) (filter_subset _ _) Z (fun _ _ => r6_exact _ _))
    exact fun _ he' => long_square hH hL hLH hn hN hs.rpos hR hF hB
      hxlong hx hl (r6_fit_F hx hg) (r6_fit_B hx) he'
  have hs' : x.n < 492/1000 := lt_of_not_ge fun hs => hxlong (long_last hxspan hs)
  have hr' := hbox.resolve_right (fun h => hxlong (long_of_bound hx h.1 h.2))
  obtain ⟨β,⟨W,T,hw,ht',hhi,hlo,hsh⟩,hell⟩ := hr'
  by_cases hz : ∀ r, β r = 0
  · apply null_cost
    intro d hd r hr
    simp [hell d hd r hr,hz]
  push Not at hz
  obtain ⟨r,hβ⟩ := hz
  obtain ⟨p,w,t,hab,hwa,htb,hu,iw,it,rfl⟩ := hsh
  obtain ⟨u,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hβ
  have hu₁ := left_ne_zero_of_mul hne
  have hu₂ := right_ne_zero_of_mul hne
  have hw' : (W:ℝ) ≤ (H:ℝ)^p.w :=
    (Nat.cast_le.mpr (iw u hu₁).1).trans (hwa u hu₁).2
  have ht'' : (T:ℝ) ≤ (H:ℝ)^p.t :=
    (Nat.cast_le.mpr (it _ hu₂).1).trans (htb _ hu₂).2
  refine (Phase.mixed_good j p hH hL hLH hp hs hv hc hg hδ hw ht' hhi hlo
    hab hwa htb hu iw it hell).trans ?_
  exact mixed_sum hp hs hH hg hx hl htail
    (by simpa only [Function.comp_apply,one_mul] using ha) hw ht' hlo hhi
    (dBand H L D) (filter_subset _ _) _
    (fun e he' => mixed_square p hxspan hs' hx hl hLH hτ (r6_fit_F hx hg) (r6_fit_B hx)
      he' hw ht' hlo hhi hw' ht'')

theorem high : WindowHigh := distribution_of_good good

end WangS1.Pay

end
end
