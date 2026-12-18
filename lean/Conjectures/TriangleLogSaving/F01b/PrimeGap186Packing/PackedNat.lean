import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! Natural-number packing for nonnegative fixed-point polynomial arithmetic. -/

namespace Physical186.PackedNat

open Finset
open scoped BigOperators

/-- Little-endian digits in base `B`. -/
def pack (B n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i*B^i

/-- Read a field using one right shift and a low-bit mask. -/
def get (w x i : ℕ) : ℕ := (x >>> (w*i)) &&& (((1:ℕ) <<< w)-1)

/-- Concatenate two packed prefixes with `n` digits in the low field. -/
def append (w n lo hi : ℕ) : ℕ := lo + (hi <<< (w*n))

theorem get_eq_div_mod (w x i : ℕ) : get w x i = x/(2^w)^i % 2^w := by
  rw [get, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]

theorem pack_append (B m n : ℕ) (a : ℕ → ℕ) :
    pack B (m+n) a = pack B m a + B^m * pack B n (fun i => a (m+i)) := by
  unfold pack
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem append_pack (w m n : ℕ) (a : ℕ → ℕ) :
    append w m (pack (2^w) m a) (pack (2^w) n (fun i => a (m+i))) = pack (2^w) (m+n) a := by
  rw [pack_append,append,Nat.shiftLeft_eq,pow_mul,mul_comm (((2:ℕ)^w)^m)]

/-- Balanced packing keeps intermediate integer shifts local to each subtree. -/
def packTree (w : ℕ) (a : ℕ → ℕ) (start len : ℕ) : ℕ :=
  if len = 0 then 0
  else if len = 1 then a start
  else
    let left := len/2
    append w left (packTree w a start left) (packTree w a (start+left) (len-left))
termination_by len

theorem packTree_eq (w : ℕ) (a : ℕ → ℕ) (start len : ℕ) :
    packTree w a start len = pack (2^w) len (fun i => a (start+i)) := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind len ih =>
    rw [packTree]
    by_cases h0 : len = 0
    · simp [h0,pack]
    by_cases h1 : len = 1
    · simp [h1,pack]
    simp only [ite_eq_right h0,ite_eq_right h1]
    rw [ih (len/2) (by omega), ih (len-len/2) (by omega)]
    have hshift : (fun j => a (start+len/2+j)) = (fun j => a (start+(len/2+j))) := by
      funext j
      congr 1
      omega
    rw [hshift,append_pack,show len/2+(len-len/2)=len by omega]


theorem pack_lt {B n : ℕ} (a : ℕ → ℕ) (ha : ∀ i < n, a i < B) :
    pack B n a < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ]
    have h₁ := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have h₀ := ha n (Nat.lt_succ_self n)
    calc
      _ < B^n + a n*B^n := Nat.add_lt_add_right h₁ _
      _ = (a n+1)*B^n := by ring
      _ ≤ _ := by
        rw [Nat.mul_comm (B^n)]
        exact Nat.mul_le_mul_right _ h₀

theorem digit_pack {B n i : ℕ} (hB : 0 < B) (hi : i < n) (a : ℕ → ℕ)
    (ha : ∀ j < n, a j < B) : (pack B n a)/B^i % B = a i := by
  obtain ⟨m,hm⟩ : ∃ m, n = i+1+m := ⟨n-(i+1), by omega⟩
  have hlow := pack_lt (n := i) a fun j hj => ha j (hj.trans hi)
  have hp : 0 < B^i := pow_pos hB _
  rw [hm,pack_append]
  rw [pack, sum_range_succ, ← pack, pow_succ]
  rw [show pack B i a + a i*B^i + B^i*B*pack B m (fun j => a (i+1+j)) =
      pack B i a + (a i+B*pack B m (fun j => a (i+1+j)))*B^i by ring]
  rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i hi)]

theorem get_pack {w n i : ℕ} (hi : i < n) (a : ℕ → ℕ) (ha : ∀ j < n, a j < 2^w) :
    get w (pack (2^w) n a) i = a i := by
  rw [get_eq_div_mod, digit_pack (Nat.two_pow_pos w) hi a ha]

/-- Coefficients of the product of two finite nonnegative arrays. -/
def convolution (m n : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if i+j = k then a i*b j else 0

theorem pack_convolution (B m n : ℕ) (a b : ℕ → ℕ) :
    pack B (m+n) (convolution m n a b) = pack B m a * pack B n b := by
  unfold pack convolution
  simp only [sum_mul, mul_sum]
  trans ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
      (if i+j=k then a i*b j else 0)*B^k
  · exact sum_comm
  rw [sum_comm (s := range n) (t := range m)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h : i+j ∈ range (m+n) := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact mem_range.mpr (by omega)
  simp only [ite_mul,zero_mul,sum_ite_eq,h,ite_true,pow_add]
  ring

theorem convolution_le_mass (m n : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    convolution m n a b k ≤ (∑ i ∈ range m, a i)*(∑ j ∈ range n, b j) := by
  unfold convolution
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- One kernel integer multiplication recovers any coefficient as long as all
    earlier lanes fit. The bound on total input masses ensures that globally. -/
theorem get_mul {w m n k : ℕ} (a b : ℕ → ℕ) (hk : k < m+n)
    (hMass : (∑ i ∈ range m, a i)*(∑ j ∈ range n, b j) < 2^w) :
    get w (pack (2^w) m a * pack (2^w) n b) k = convolution m n a b k := by
  rw [← pack_convolution]
  exact get_pack hk _ fun j _ => (convolution_le_mass m n a b j).trans_lt hMass

/-- Reading back every digit recovers exactly the retained low field. -/
theorem pack_get (w n x : ℕ) : pack (2^w) n (get w x) = x % (2^w)^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul, get_eq_div_mod]
    rw [Nat.mul_comm (x/(2^w)^n % 2^w)]

theorem sum_convolution (m n : ℕ) (a b : ℕ → ℕ) :
    ∑ k ∈ range (m+n), convolution m n a b k =
      (∑ i ∈ range m, a i)*(∑ j ∈ range n, b j) := by
  unfold convolution
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hs : i+j ∈ range (m+n) := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact mem_range.mpr (by omega)
  simp [hs]

/-- The input masses give a noncircular upper bound on the rounded output mass,
    including when the output initial segment is shorter than either input. -/
theorem rounded_mass_le {m n k S : ℕ} (hS : 0 < S) (hk : k ≤ m+n) (a b : ℕ → ℕ) :
    (∑ i ∈ range k, convolution m n a b i / S) ≤
      ((∑ i ∈ range m, a i)*(∑ j ∈ range n, b j))/S := by
  apply (Nat.le_div_iff_mul_le hS).mpr
  rw [sum_mul, ← sum_convolution]
  calc
    _ ≤ ∑ i ∈ range k, convolution m n a b i :=
      sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)


/-- Recover the total mass with a remainder by a one-lane divisor. -/
def digitSum (w x : ℕ) : ℕ := x % (2^w-1)

theorem pack_mod_sub_one {B : ℕ} (hB : 0 < B) (n : ℕ) (a : ℕ → ℕ) :
    pack B n a % (B-1) = (∑ i ∈ range n, a i) % (B-1) := by
  have hb : B % (B-1) = 1 % (B-1) := by
    have h : B = 1+(B-1) := by omega
    calc
      _ = (1+(B-1)) % (B-1) := congrArg (fun z : ℕ => z % (B-1)) h
      _ = _ := Nat.add_mod_right _ _
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,sum_range_succ]
    have hp : (a n*B^n) % (B-1) = a n % (B-1) := by
      rw [Nat.mul_mod, Nat.pow_mod, hb, ← Nat.pow_mod, Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]
    calc
      _ = (pack B n a % (B-1) + (a n*B^n) % (B-1)) % (B-1) := Nat.add_mod ..
      _ = ((∑ i ∈ range n, a i) % (B-1) + a n % (B-1)) % (B-1) := by rw [ih,hp]
      _ = _ := (Nat.add_mod ..).symm

theorem digitSum_pack {w n : ℕ} (a : ℕ → ℕ) (h : (∑ i ∈ range n, a i) < 2^w-1) :
    digitSum w (pack (2^w) n a) = ∑ i ∈ range n, a i := by
  rw [digitSum, pack_mod_sub_one (Nat.two_pow_pos w), Nat.mod_eq_of_lt h]

theorem get_land (w x y i : ℕ) : get w (x &&& y) i = (get w x i &&& get w y i) := by
  simp only [get_eq_div_mod, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem testBit_get (w x i j : ℕ) :
    (get w x i).testBit j = (decide (j < w) && x.testBit (w*i+j)) := by
  simp [get,Nat.shiftLeft_eq]

/-- A single bit mask clears the fraction in each retained lane. -/
def highMask (w p n : ℕ) : ℕ :=
  ((((1:ℕ) <<< (w*n))-1) / (((1:ℕ) <<< w)-1)) * (((1:ℕ) <<< w)-((1:ℕ) <<< p))

theorem highMask_eq_pack {w p n : ℕ} (hw : 0 < w) :
    highMask w p n = pack (2^w) n (fun _ => 2^w-2^p) := by
  let B : ℕ := 2^w
  have hb : 1 < B := one_lt_pow₀ (by decide) hw.ne'
  have hsub : B-1+1 = B := by omega
  have hgeom := geom_sum_mul_add (B-1) n
  rw [hsub] at hgeom
  have h : B^n-1 = (∑ i ∈ range n, B^i)*(B-1) := by omega
  unfold highMask pack
  simp only [Nat.shiftLeft_eq,Nat.one_mul,pow_mul]
  change ((B^n-1)/(B-1))*(B-2^p) = ∑ i ∈ range n, (B-2^p)*B^i
  rw [h,Nat.mul_div_cancel _ (by omega : 0 < B-1)]
  rw [mul_comm _ (B-2^p), mul_sum]

private theorem testBit_highDigit {w p j : ℕ} (hwp : p ≤ w) (hj : j < w) :
    (2^w-2^p : ℕ).testBit j = decide (p ≤ j) := by
  have hp := Nat.two_pow_pos p
  have hw : w = p+(w-p) := by omega
  have h : 2^w-2^p = ((2^(w-p)-1:ℕ) <<< p) := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,Nat.one_mul,mul_comm (2^(w-p):ℕ),← pow_add]
    rw [← hw]
  rw [h,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases h : p ≤ j
  · simp [h,show j-p < w-p by omega]
  · simp [h]

private theorem highMask_bit {w p n i j : ℕ} (hw : 0 < w) (hwp : p ≤ w)
    (hi : i < n) (hj : j < w) :
    (highMask w p n).testBit (w*i+j) = decide (p ≤ j) := by
  have hGet : get w (highMask w p n) i = 2^w-2^p := by
    rw [highMask_eq_pack hw, get_pack hi]
    exact fun _ _ => Nat.sub_lt (Nat.two_pow_pos w) (Nat.two_pow_pos p)
  have h := congrArg (fun x : ℕ => x.testBit j) hGet
  simpa only [testBit_get,decide_eq_true_eq.mpr hj,Bool.true_and,testBit_highDigit hwp hj] using h

private theorem highMask_bit_end {w p n j : ℕ} (hw : 0 < w) :
    (highMask w p n).testBit (w*n+j) = false := by
  rw [highMask_eq_pack hw]
  apply Nat.testBit_lt_two_pow
  have h := pack_lt (B := 2^w) (n := n) (fun _ => 2^w-2^p)
      (fun _ _ => Nat.sub_lt (Nat.two_pow_pos w) (Nat.two_pow_pos p))
  rw [← pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

/-- Clear fractional bits in every lane, then perform all downward roundings
    with a single shift. `mask` lists the high bits of each retained lane. -/
def floorPacked (p x mask : ℕ) : ℕ := (x &&& mask) >>> p

theorem get_floorPacked {w p x mask i : ℕ}
    (hMask : ∀ j < w, mask.testBit (w*i+j) = decide (p ≤ j))
    (hNext : ∀ j < p, mask.testBit (w*(i+1)+j) = false) :
    get w (floorPacked p x mask) i = get w x i >>> p := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_get, floorPacked, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases h : p+j < w
  · have hj : j < w := by omega
    have heq : p+(w*i+j) = w*i+(p+j) := by omega
    rw [heq, hMask (p+j) h]
    simp [h,hj]
  · by_cases hj : j < w
    · have hRest : p+j-w < p := by omega
      have heq : p+(w*i+j) = w*(i+1)+(p+j-w) := by
        rw [Nat.mul_succ]
        omega
      rw [heq, hNext _ hRest]
      simp [h]
    · simp [h,hj]

theorem get_rounded {w p n x i : ℕ} (hw : 0 < w) (hwp : p ≤ w) (hi : i < n) :
    get w (floorPacked p x (highMask w p n)) i = get w x i / 2^p := by
  rw [← Nat.shiftRight_eq_div_pow]
  refine get_floorPacked (fun j hj => highMask_bit hw hwp hi hj) ?_
  intro j hj
  by_cases h : i+1 < n
  · rw [highMask_bit hw hwp h (hj.trans_le hwp)]
    simp [show ¬p ≤ j by omega]
  · have hi' : i+1 = n := by omega
    rw [hi']
    exact highMask_bit_end hw

/-- Reversing the second vector makes the middle coefficient the dot product. -/
theorem convolution_reverse (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ) :
    convolution n n a (fun j => b (n-1-j)) (n-1) = ∑ i ∈ range n, a i*b i := by
  unfold convolution
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hj : n-1-i ∈ range n := mem_range.mpr (by omega)
  have hterm (j : ℕ) : i+j = n-1 ↔ j = n-1-i := by omega
  simp only [hterm, sum_ite_eq', hj, ite_true]
  rw [show n-1-(n-1-i)=i by omega]

theorem get_dot {w n : ℕ} (hn : 0 < n) (a b : ℕ → ℕ)
    (hMass : (∑ i ∈ range n, a i)*(∑ j ∈ range n, b (n-1-j)) < 2^w) :
    get w (pack (2^w) n a * pack (2^w) n (fun j => b (n-1-j))) (n-1) =
      ∑ i ∈ range n, a i*b i := by
  rw [get_mul a _ (by omega) hMass,convolution_reverse n hn]

end Physical186.PackedNat

section
namespace Physical186.FiberCache

/-! A small list of signed differences is expanded into a vector by
one exact division. Each generated vector is checked against the full
rounded formula before it can enter the numerical proof. -/

def joinBlock (n x y : ℕ) := PackedNat.append 832 n x y
def filled (n : ℕ) := ((1 <<< (832*n))-1)/((1 <<< 832)-1)
def expand (b n x : ℕ) :=
  (x * (((1 <<< ((832-b)*n))-1)/((1 <<< (832-b))-1))) &&&
  (filled n * ((1 <<< b)-1))

end Physical186.FiberCache
end

section
namespace Physical186.FaceMatrix
open FiberCache

/-! Mixed finite differences keep the quantization amplitude small.
The original coefficients are recovered by a single exact division. -/

def annihilator : ℕ :=
  ((1 <<< 832)-1) *
  ((1 <<< 1664)-1) *
  ((1 <<< 2496)-1) *
  ((1 <<< 3328)-1) *
  ((1 <<< 4160)-1) *
  ((1 <<< 5824)-1) *
  ((1 <<< 7488)-1) *
  ((1 <<< 9152)-1)

def stretch (k b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, x => expand b n x
  | d+1, n, x =>
    if n ≤ k then expand b n x else
    let l := n/2
    let t := b*l
    joinBlock l (stretch k b d l (x &&& ((1 <<< t)-1)))
      (stretch k b d (n-l) (x >>> t))

def chunk (b n x : ℕ) := stretch (832/b-1) b 13 n x

end Physical186.FaceMatrix
end

section
namespace Physical186.Raw192

def append (n x y : ℕ) := PackedNat.append 192 n x y
def rep (n : ℕ) := ((1 <<< (192*n))-1) / ((1 <<< 192)-1)
def basis : ℕ := ((1 <<< 192)-1) * ((1 <<< 384)-1) * ((1 <<< 576)-1) * ((1 <<< 768)-1) * ((1 <<< 960)-1) * ((1 <<< 1344)-1) * ((1 <<< 1728)-1) * ((1 <<< 2112)-1)
def expand (b n x : ℕ) :=
  (x * (((1 <<< ((192-b)*n))-1)/((1 <<< (192-b))-1))) &&&
  (rep n * ((1 <<< b)-1))
def tree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, _, n, x => expand b n x
  | d+1, b, k, n, x =>
    if n ≤ k then expand b n x else
    let l := n/2
    let t := b*l
    append l (tree d b k l (x &&& ((1 <<< t)-1)))
      (tree d b k (n-l) (x >>> t))
def chunk (b n x : ℕ) := tree 13 b (192/b-1) n x

end Physical186.Raw192
end

section
namespace Physical186.FaceCache

/-! Expand strips of small coefficients into consecutive fields.
The caller checks every reconstructed table against its original formula. -/

def append (n x y : ℕ) := PackedNat.append 448 n x y
def rep (n : ℕ) := ((1 <<< (448*n))-1)/((1 <<< 448)-1)

def expand (b n x : ℕ) :=
  (x * (((1 <<< ((448-b)*n))-1)/((1 <<< (448-b))-1))) &&&
  (rep n * ((1 <<< b)-1))

def tree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, _, n, x => expand b n x
  | d+1, b, k, n, x =>
    if n ≤ k then expand b n x else
    let l := n/2
    let t := b*l
    append l (tree d b k l (x &&& ((1 <<< t)-1)))
      (tree d b k (n-l) (x >>> t))

def chunk (b k n x : ℕ) := tree 10 b k n x

end Physical186.FaceCache
end

section
/-! Broadcast 192 small integers to runs of 512 consecutive fields. -/

namespace Physical186.FaceMatrix

def repWide (w : ℕ) := ((1 <<< (192*w))-1)/((1 <<< w)-1)

def radiusFill (x : ℕ) :=
  let d := 512*832
  let a := (x * repWide (d-48)) &&& (repWide d * ((1 <<< 48)-1))
  ((a <<< d)-a)/((1 <<< 832)-1)

end Physical186.FaceMatrix
end
