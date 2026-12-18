import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.Basic

/-!
Several integer inequalities can be checked at once. The fields p
and m hold the positive and negative contributions in a fixed base.
Theorems about digits, bounds on carries and products justify the
individual inequalities extracted from these integers.
-/

namespace MaxTerm513.Packed
open Finset

def base (b : ℕ) := 2 ^ b
def digit (b i x : ℕ) := x / (base b)^i % base b
def pack (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * (base b)^i

theorem base_pos (b : ℕ) : 0 < base b := by unfold base; positivity

theorem digit_lt (b i x : ℕ) : digit b i x < base b := Nat.mod_lt _ (base_pos b)

theorem pack_cons (b n : ℕ) (f : ℕ → ℕ) :
    pack b (n+1) f = f 0 + base b * pack b n (fun i => f (i+1)) := by
  rw [pack, sum_range_succ', pack, mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem digit_zero (b x : ℕ) : digit b 0 x = x % base b := by simp [digit]

theorem digit_succ (b i x : ℕ) : digit b (i+1) x = digit b i (x / base b) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem digit_pack {b n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base b) (k : ℕ) :
    digit b k (pack b n f) = if k < n then f k else 0 := by
  induction n generalizing f k with
  | zero => simp [digit,pack]
  | succ n ih =>
    rw [pack_cons]
    cases k with
    | zero => simp only [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega)),
        Nat.succ_pos, ↓reduceIte]
    | succ k =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (base_pos b),
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      simpa using ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega)) k

theorem pack_lt {b n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base b) :
    pack b n f < (base b)^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hn := ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega))
    rw [pack_cons,pow_succ']
    have hle := Nat.mul_le_mul_left (base b) hn
    rw [Nat.mul_succ] at hle
    have h0 := h 0 (by omega)
    omega

theorem test_digit {b j : ℕ} (x i : ℕ) (h : j < b) :
    (digit b i x).testBit j = x.testBit (j+b*i) := by
  simp only [digit,base,← pow_mul,Nat.testBit_mod_two_pow, h, decide_true,
    Bool.true_and,Nat.testBit_div_two_pow]

theorem digits_ext {b x y : ℕ} (hb : 0 < b) (h : ∀ i, digit b i x = digit b i y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun n : ℕ => n.testBit (i % b)) (h (i / b))
  simpa only [test_digit _ _ (Nat.mod_lt i hb),Nat.mod_add_div] using hh

theorem digit_and (b i x y : ℕ) :
    digit b i (x &&& y) = digit b i x &&& digit b i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,base,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_div_two_pow]
  cases decide (j < b) <;> simp

theorem digit_full (b i x : ℕ) :
    digit b i x &&& (base b - 1) = digit b i x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,base, Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  cases decide (j < b) <;> simp

theorem digit_at {ι : Type} {b : ℕ} {s : Finset ι} {e g : ι → ℕ}
    (he : Set.InjOn e (↑s : Set ι)) (hg : ∀ i ∈ s, g i < base b) (j : ℕ) :
    digit b j (∑ i ∈ s, g i * (base b)^(e i)) = ∑ i ∈ s with e i = j, g i := by
  classical
  let f (n : ℕ) := ∑ i ∈ s with e i = n, g i
  have hf (n : ℕ) : f n < base b := by
    by_cases ht : ∃ i ∈ s, e i = n
    · obtain ⟨i,hi,rfl⟩ := ht
      unfold f
      rw [sum_eq_single_of_mem (s := s.filter (fun k => e k = e i)) (f := g) i
        (mem_filter.mpr ⟨hi,rfl⟩)]
      · exact hg i hi
      intro l hl hne
      obtain ⟨hl,heq⟩ := mem_filter.mp hl
      exact (hne (he hl hi heq)).elim
    · have hempty : (s.filter (fun i => e i = n)) = ∅ := by
        ext i
        simpa using show ¬(i ∈ s ∧ e i = n) from fun h => ht ⟨i,h⟩
      simp [f, hempty, base_pos]
  obtain ⟨N,hN⟩ := (insert j (s.image e)).exists_nat_subset_range
  have hn : ∀ i ∈ s, e i ∈ range N := fun i hi =>
    hN (mem_insert_of_mem (mem_image_of_mem _ hi))
  have heq : ∑ i ∈ s, g i * (base b)^(e i) = pack b N f := by
    rw [← sum_fiberwise_of_maps_to hn, pack]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [sum_mul]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [heq, digit_pack (fun i _ => hf i),ite_eq_left (mem_range.mp (hN (mem_insert_self _ _)))]

theorem digit_sparse {ι : Type} {b : ℕ} {s : Finset ι} {e g : ι → ℕ}
    (he : Set.InjOn e (↑s : Set ι)) (hg : ∀ i ∈ s, g i < base b) {j : ι} (hj : j ∈ s) :
    digit b (e j) (∑ i ∈ s, g i * (base b)^(e i)) = g j := by
  rw [digit_at he hg]
  refine sum_eq_single_of_mem j (mem_filter.mpr ⟨hj,rfl⟩) ?_
  intro l hl hne
  obtain ⟨hl,heq⟩ := mem_filter.mp hl
  exact (hne (he hl hj heq)).elim

theorem digit_other {ι : Type} {b : ℕ} {s : Finset ι} {e g : ι → ℕ}
    (he : Set.InjOn e (↑s : Set ι)) (hg : ∀ i ∈ s, g i < base b) {j : ℕ}
    (hj : ∀ i ∈ s, e i ≠ j) :
    digit b j (∑ i ∈ s, g i * (base b)^(e i)) = 0 := by
  rw [digit_at he hg]
  exact sum_eq_zero fun i hi => ((hj i (mem_filter.mp hi).1) (mem_filter.mp hi).2).elim

theorem mask (b n : ℕ) (hb : 0 < b) {s : ℕ} (hs : 0 < s) {x : ℕ} {f : ℕ → ℕ}
    (h : ∀ i < n, digit b (s*i) x = f i) :
    x &&& ((base b - 1) * ∑ i ∈ range n, (base b)^(s*i)) =
        ∑ i ∈ range n, f i * (base b)^(s*i) := by
  rw [mul_sum]
  have hi : Set.InjOn (fun i => s*i) (↑(range n) : Set ℕ) :=
    (mul_right_injective₀ hs.ne').injOn
  have hm (i : ℕ) (_ : i ∈ range n) : base b - 1 < base b := Nat.sub_lt (base_pos _) (by decide)
  have hf (i : ℕ) (h' : i ∈ range n) : f i < base b := by
    rw [← h i (mem_range.mp h')]
    exact digit_lt _ _ _
  refine digits_ext hb fun j => ?_
  rw [digit_and]
  by_cases hu : ∃ i ∈ range n, s*i = j
  · obtain ⟨i,hi',rfl⟩ := hu
    rw [digit_sparse hi hm hi',digit_sparse hi hf hi',digit_full,h _ (mem_range.mp hi')]
  · push Not at hu
    rw [digit_other hi hm hu,digit_other hi hf hu,Nat.and_zero]

def spaced (b s n : ℕ) := (2^(b*s*n) - 1)/(2^(b*s) - 1)

theorem spaced_eq {b s : ℕ} (hb : 0 < b) (hs : 0 < s) (n : ℕ) :
    spaced b s n = ∑ i ∈ range n, (base b) ^ (s*i) := by
  simp only [spaced,base,pow_mul]
  have h : 2 ≤ (2^b)^s := by
    rw [← pow_mul]
    exact Nat.le_self_pow (by positivity) _
  rw [Nat.geomSum_eq h]

end MaxTerm513.Packed

namespace MaxTerm513.Packed
open Finset

def scatter (b n s : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f i * (base b)^(s*i)

def wide (b n s x y : ℕ) := (x*y) &&& ((base b - 1) * spaced b (s+1) n)

def join (b n x : ℕ) :=
  (x * spaced b (n+1) n) >>> (b*((n+1)*(n-1))) &&& ((base b - 1) * spaced b 1 n)

def zip (b n x y : ℕ) :=
  join b n (wide b n (n+1) (wide b n n (spaced b n n) x) y)

theorem scatter_one {b n s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    spaced b s n = scatter b n s (fun _ => 1) := by
  rw [spaced_eq hb hs]
  simp [scatter]

theorem scatter_pack (b n : ℕ) (f : ℕ → ℕ) : scatter b n 1 f = pack b n f := by
  simp [scatter,pack]

theorem scatter_mul {b n s t : ℕ} (f g : ℕ → ℕ) :
    scatter b n s f * scatter b n t g =
      ∑ p ∈ range n ×ˢ range n, (f p.1 * g p.2) * (base b)^(s*p.1+t*p.2) := by
  rw [scatter,scatter,sum_mul,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring

theorem split_idx {n i j l r s : ℕ} (hj : j < n) (hr : r < n) (h : n ≤ s)
    (e : s*i+j = s*l+r) : i=l ∧ j=r := by
  have hs : 0 < s := by omega
  have hi : i = l := by
    have h1 := congrArg (fun z => z / s) e
    rw [add_comm,add_comm (s*l),Nat.add_mul_div_left _ _ hs,Nat.add_mul_div_left _ _ hs,
      Nat.div_eq_of_lt (hj.trans_le h),Nat.div_eq_of_lt (hr.trans_le h)] at h1
    omega
  subst l
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem wide_eq {b n s : ℕ} (hb : 0 < b) (hs : n ≤ s) {f g : ℕ → ℕ}
    (h : ∀ i < n, ∀ j < n, f i*g j < base b) :
    wide b n s (scatter b n s f) (pack b n g) = scatter b n (s+1) (fun i => f i*g i) := by
  rw [wide,← scatter_pack b n g,scatter_mul,spaced_eq hb (Nat.succ_pos s)]
  apply mask b n hb (Nat.succ_pos s)
  intro i hi
  let I := range n ×ˢ range n
  have he : Set.InjOn (fun p : ℕ × ℕ => s*p.1+1*p.2) (↑I : Set (ℕ × ℕ)) := by
    rintro ⟨a,c⟩ ha ⟨d,e⟩ hd h1
    have hc : c < n := mem_range.mp (mem_product.mp ha).2
    have he : e < n := mem_range.mp (mem_product.mp hd).2
    simp only [one_mul] at h1
    exact Prod.ext (split_idx hc he hs h1).1 (split_idx hc he hs h1).2
  have hg (p : ℕ × ℕ) (hp : p ∈ I) : f p.1*g p.2 < base b :=
    h _ (mem_range.mp (mem_product.mp hp).1) _ (mem_range.mp (mem_product.mp hp).2)
  have hii : (i,i) ∈ I := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hi⟩
  simpa only [Nat.succ_mul,one_mul] using digit_sparse he hg hii

theorem digit_move (b i j x : ℕ) :
    digit b j (x >>> (b*i)) = digit b (i+j) x := by
  rw [Nat.shiftRight_eq_div_pow,digit,digit,base,Nat.div_div_eq_div_mul,pow_add,pow_mul 2 b i]

theorem join_eq {b n : ℕ} (hb : 0 < b) {f : ℕ → ℕ} (h : ∀ i < n, f i < base b) :
    join b n (scatter b n (n+2) f) = pack b n f := by
  rw [join,scatter_one hb (Nat.succ_pos n),scatter_mul,spaced_eq hb (by decide : 0 < 1),
    ← scatter_pack b n f]
  apply mask b n hb (by decide : 0 < 1)
  intro i hi
  rw [digit_move]
  let I := range n ×ˢ range n
  have he : Set.InjOn (fun p : ℕ × ℕ => (n+2)*p.1+(n+1)*p.2) (↑I : Set (ℕ × ℕ)) := by
    rintro ⟨a,c⟩ ha ⟨d,e⟩ hd h1
    have ha : a < n := mem_range.mp (mem_product.mp ha).1
    have hd : d < n := mem_range.mp (mem_product.mp hd).1
    dsimp at h1
    have h2 : (n+1)*(a+c)+a = (n+1)*(d+e)+d := by
      rw [show (n+1)*(a+c)+a = (n+2)*a+(n+1)*c by ring,h1]
      ring
    obtain ⟨h3,h4⟩ := split_idx ha hd (Nat.le_succ _) h2
    exact Prod.ext h4 (show c=e by omega)
  have hg (p : ℕ × ℕ) (hp : p ∈ I) : f p.1 * 1 < base b := by
    rw [mul_one]
    exact h _ (mem_range.mp (mem_product.mp hp).1)
  have hii : (i,n-1-i) ∈ I := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by omega)⟩
  have e : (n+1)*(n-1)+1*i = (n+2)*i+(n+1)*(n-1-i) := by
    rw [show n-1 = i+(n-1-i) by omega]
    rw [show i+(n-1-i)-i = n-1-i by omega]
    ring
  rw [e]
  simpa only [mul_one] using digit_sparse he hg hii

theorem zip_eq {b n : ℕ} (hb : 0 < b) (hn : 0 < n) {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < base b) (h : ∀ i < n, ∀ j < n, f i * g j < base b) :
    zip b n (pack b n f) (pack b n g) = pack b n (fun i => f i * g i) := by
  rw [zip,scatter_one hb hn,wide_eq hb (le_refl n) (by intro i hi j hj; simpa using hf j hj)]
  simp only [one_mul]
  rw [wide_eq hb (Nat.le_succ _) h,join_eq hb (fun i hi => h i hi i hi)]

end MaxTerm513.Packed

namespace MaxTerm513.Packed
open Finset

structure Lane where
  p : ℕ
  m : ℕ
  top : ℕ
  ok : Bool

def Rep (b n : ℕ) (x : Lane) (f : ℕ → ℝ) : Prop :=
  x.ok = true → ∃ p m : ℕ → ℕ, x.p = pack b n p ∧ x.m = pack b n m ∧
    ∀ i < n, p i + m i ≤ x.top ∧ (p i : ℝ) - m i = f i

def Lane.add (x y : Lane) : Lane :=
  ⟨x.p + y.p,x.m + y.m,x.top + y.top,x.ok && y.ok⟩

def Lane.sub (x y : Lane) : Lane :=
  ⟨x.p + y.m,x.m + y.p,x.top + y.top,x.ok && y.ok⟩

def Lane.scale (x : Lane) (a : ℕ) : Lane :=
  ⟨a*x.p,a*x.m,a*x.top,x.ok⟩

def Lane.konst (b n a : ℕ) : Lane :=
  ⟨a*spaced b 1 n,0,a,true⟩

def Lane.mul (x : Lane) (b n : ℕ) (y : Lane) : Lane :=
  ⟨zip b n x.p y.p + zip b n x.m y.m,zip b n x.p y.m + zip b n x.m y.p,
    x.top*y.top, x.ok && y.ok && decide (x.top < base b) && decide (x.top*y.top < base b)⟩

def Lane.sq (x : Lane) (b n : ℕ) : Lane :=
  ⟨zip b n x.p x.p + zip b n x.m x.m,2 * zip b n x.p x.m,
    x.top*x.top, x.ok && decide (x.top < base b) && decide (x.top*x.top < base b)⟩

theorem pack_add (b n : ℕ) (p q : ℕ → ℕ) :
    pack b n p + pack b n q = pack b n (fun i => p i + q i) := by
  simp only [pack,add_mul,sum_add_distrib]

theorem pack_scale (b n a : ℕ) (p : ℕ → ℕ) :
    a * pack b n p = pack b n (fun i => a*p i) := by
  simp only [pack,mul_sum,mul_assoc]

theorem pack_zero (b n : ℕ) : pack b n (fun _ => 0) = 0 := by simp [pack]

theorem pack_const {b : ℕ} (hb : 0 < b) (n a : ℕ) :
    a * spaced b 1 n = pack b n (fun _ => a) := by
  rw [spaced_eq hb (by decide : 0 < 1),pack,mul_sum]
  simp

namespace Rep
variable {b n : ℕ} {x y : Lane} {f g : ℕ → ℝ}

theorem congr (hf : Rep b n x f) (h : ∀ i < n, f i = g i) : Rep b n x g := by
  intro h'
  obtain ⟨p,m,hp,hm,he⟩ := hf h'
  exact ⟨p,m,hp,hm,fun i hi => ⟨(he i hi).1, (he i hi).2.trans (h i hi)⟩⟩

theorem add (hf : Rep b n x f) (hg : Rep b n y g) :
    Rep b n (x.add y) (fun i => f i + g i) := by
  intro hok
  obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hok
  obtain ⟨p,m,hp,hm,he⟩ := hf h1
  obtain ⟨q,l,hq,hl,hu⟩ := hg h2
  refine ⟨fun i => p i + q i, fun i => m i + l i, ?_, ?_, fun i hi => ?_⟩
  · rw [Lane.add,hp,hq,← pack_add]
  · rw [Lane.add,hm,hl,← pack_add]
  obtain ⟨hA,ha⟩ := he i hi
  obtain ⟨hB,hb'⟩ := hu i hi
  constructor
  · dsimp [Lane.add]; omega
  · dsimp only; rw [← ha,← hb',Nat.cast_add,Nat.cast_add]; ring

theorem sub (hf : Rep b n x f) (hg : Rep b n y g) :
    Rep b n (x.sub y) (fun i => f i - g i) := by
  intro hok
  obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hok
  obtain ⟨p,m,hp,hm,he⟩ := hf h1
  obtain ⟨q,l,hq,hl,hu⟩ := hg h2
  refine ⟨fun i => p i + l i, fun i => m i + q i, ?_, ?_, fun i hi => ?_⟩
  · rw [Lane.sub,hp,hl,← pack_add]
  · rw [Lane.sub,hm,hq,← pack_add]
  obtain ⟨hA,ha⟩ := he i hi
  obtain ⟨hB,hb'⟩ := hu i hi
  constructor
  · dsimp [Lane.sub]; omega
  · dsimp only; rw [← ha,← hb',Nat.cast_add,Nat.cast_add]; ring

theorem scale (hf : Rep b n x f) (a : ℕ) :
    Rep b n (x.scale a) (fun i => (a:ℝ)*f i) := by
  intro hok
  obtain ⟨p,m,hp,hm,he⟩ := hf hok
  refine ⟨fun i => a*p i,fun i => a*m i,?_,?_,fun i hi => ?_⟩
  · rw [Lane.scale,hp,← pack_scale]
  · rw [Lane.scale,hm,← pack_scale]
  constructor
  · rw [← mul_add]
    exact Nat.mul_le_mul_left a (he i hi).1
  · dsimp only; rw [← (he i hi).2,Nat.cast_mul,Nat.cast_mul,mul_sub]

theorem konst (hb : 0 < b) (n a : ℕ) :
    Rep b n (Lane.konst b n a) (fun _ => a) := by
  intro _
  refine ⟨fun _ => a,fun _ => 0,pack_const hb n a,(pack_zero _ _).symm, ?_⟩
  intro i _
  simp [Lane.konst]

theorem mul (hf : Rep b n x f) (hg : Rep b n y g) (hb : 0 < b) (hn : 0 < n) :
    Rep b n (x.mul b n y) (fun i => f i*g i) := by
  intro hok
  simp only [Lane.mul,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hok
  obtain ⟨p,m,hp,hm,he⟩ := hf h1
  obtain ⟨q,l,hq,hl,hu⟩ := hg h2
  have hp' (i : ℕ) (hi : i < n) : p i ≤ x.top :=
    (Nat.le_add_right _ _).trans (he i hi).1
  have hm' (i : ℕ) (hi : i < n) : m i ≤ x.top :=
    (Nat.le_add_left _ _).trans (he i hi).1
  have hq' (i : ℕ) (hi : i < n) : q i ≤ y.top :=
    (Nat.le_add_right _ _).trans (hu i hi).1
  have hl' (i : ℕ) (hi : i < n) : l i ≤ y.top :=
    (Nat.le_add_left _ _).trans (hu i hi).1
  have lemma_zip (a d : ℕ → ℕ) (ha : ∀ i < n, a i ≤ x.top)
      (hd : ∀ i < n, d i ≤ y.top) :
      zip b n (pack b n a) (pack b n d) = pack b n (fun i => a i*d i) :=
    zip_eq hb hn (fun i hi => (ha i hi).trans_lt h3)
      (fun i hi j hj => (Nat.mul_le_mul (ha i hi) (hd j hj)).trans_lt h4)
  refine ⟨fun i => p i*q i + m i*l i,fun i => p i*l i + m i*q i,?_,?_,fun i hi => ?_⟩
  · rw [Lane.mul,hp,hq,hm,hl,lemma_zip _ _ hp' hq', lemma_zip _ _ hm' hl',pack_add]
  · rw [Lane.mul,hp,hq,hm,hl,lemma_zip _ _ hp' hl', lemma_zip _ _ hm' hq',pack_add]
  constructor
  · apply le_trans _ (Nat.mul_le_mul (he i hi).1 (hu i hi).1)
    exact le_of_eq (by ring)
  · dsimp only; rw [← (he i hi).2, ← (hu i hi).2]
    push_cast
    ring

theorem sq (hf : Rep b n x f) (hb : 0 < b) (hn : 0 < n) :
    Rep b n (x.sq b n) (fun i => f i ^ 2) := by
  intro hok
  simp only [Lane.sq,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨h1,h2⟩,h3⟩ := hok
  obtain ⟨p,m,hp,hm,he⟩ := hf h1
  have hp' (i : ℕ) (hi : i < n) : p i ≤ x.top :=
    (Nat.le_add_right _ _).trans (he i hi).1
  have hm' (i : ℕ) (hi : i < n) : m i ≤ x.top :=
    (Nat.le_add_left _ _).trans (he i hi).1
  have lemma_zip (a d : ℕ → ℕ) (ha : ∀ i < n, a i ≤ x.top)
      (hd : ∀ i < n, d i ≤ x.top) :
      zip b n (pack b n a) (pack b n d) = pack b n (fun i => a i*d i) :=
    zip_eq hb hn (fun i hi => (ha i hi).trans_lt h2)
      (fun i hi j hj => (Nat.mul_le_mul (ha i hi) (hd j hj)).trans_lt h3)
  refine ⟨fun i => p i*p i + m i*m i,fun i => 2*(p i*m i),?_,?_,fun i hi => ?_⟩
  · rw [Lane.sq,hp,hm,lemma_zip _ _ hp' hp',lemma_zip _ _ hm' hm',pack_add]
  · rw [Lane.sq,hp,hm,lemma_zip _ _ hp' hm',pack_scale]
  constructor
  · apply le_trans _ (Nat.mul_le_mul (he i hi).1 (he i hi).1)
    exact le_of_eq (by ring)
  · dsimp only; rw [← (he i hi).2]
    push_cast
    ring

end Rep
end MaxTerm513.Packed

namespace MaxTerm513.Packed
open Finset

def Lane.passes (x : Lane) (b n : ℕ) :=
  let h := 2^(b-1)
  let marks := h * spaced b 1 n
  x.ok && decide (x.top < h) && (((marks + x.p - x.m) &&& marks) == marks)

theorem Rep.nonneg {b n : ℕ} (hb : 0 < b) {x : Lane} {f : ℕ → ℝ} (hf : Rep b n x f)
    (h : x.passes b n = true) (i : ℕ) (hi : i < n) : 0 ≤ f i := by
  simp only [Lane.passes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hx,ht⟩,h⟩ := h
  obtain ⟨p,m,hp,hm,he⟩ := hf hx
  let a := 2^(b-1)
  let g (k : ℕ) := a+p k-m k
  have heq : base b = a+a := by
    rw [base,show b = (b-1)+1 from (Nat.sub_add_cancel hb).symm,pow_succ]
    dsimp [a]
    omega
  have ha : a < base b := by omega
  have hg (k : ℕ) (hk : k < n) : g k < base b := by
    have hn := (he k hk).1
    dsimp [g]; omega
  have hsum : pack b n (fun _ => a) + x.p - x.m = pack b n g := by
    rw [hp,hm,pack_add]
    have ee : pack b n (fun i => a+p i) = pack b n g + pack b n m := by
      rw [pack_add]
      exact sum_congr rfl fun k hk => by
        have hn := (he k (mem_range.mp hk)).1
        dsimp [g]
        rw [Nat.sub_add_cancel (by omega)]
    rw [ee,Nat.add_sub_cancel]
  rw [pack_const hb,hsum] at h
  have hh := congrArg (digit b i) h
  rw [digit_and,digit_pack hg,digit_pack (f := fun _ => a) (fun _ _ => ha),
    ite_eq_left hi,ite_eq_left hi] at hh
  have hi' : a ≤ g i := by
    by_contra! hl
    have hbi := congrArg (fun z : ℕ => z.testBit (b-1)) hh
    simp [Nat.testBit_and, Nat.testBit_eq_false_of_lt hl,a] at hbi
  rw [← (he i hi).2,sub_nonneg]
  exact_mod_cast (show m i ≤ p i by dsimp [g] at hi'; omega)

def readWord (s x i : ℕ) := (x >>> (s*i)) % 2^s

def expand (b s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => expand b s x n + (readWord s x n <<< (b*n))

theorem readWord_lt (s x i : ℕ) : readWord s x i < 2^s :=
  Nat.mod_lt _ (by positivity)

theorem expand_eq (b s x n : ℕ) :
    expand b s x n = pack b n (readWord s x) := by
  induction n with
  | zero => simp [expand,pack]
  | succ n ih =>
    rw [expand,ih,pack,pack,sum_range_succ,Nat.shiftLeft_eq,base,← pow_mul]

def Lane.read (b n s x : ℕ) : Lane := ⟨expand b s x n,0,2^s,true⟩

theorem Rep.read (b n s x : ℕ) :
    Rep b n (Lane.read b n s x) (fun i => readWord s x i) := by
  intro _
  refine ⟨_,fun _ => 0,expand_eq b s x n,(pack_zero _ _).symm,fun i _ => ?_⟩
  simp [Lane.read,(readWord_lt s x i).le]

def Lane.part (b n s x l : ℕ) := Lane.read b n s (x >>> (s*l))

theorem Rep.part (b n s x l : ℕ) :
    Rep b n (Lane.part b n s x l) (fun i => readWord s x (l+i)) := by
  refine (read b n s (x >>> (s*l))).congr ?_
  intro i _
  simp [readWord,Nat.shiftRight_add,Nat.mul_add]

end MaxTerm513.Packed

namespace MaxTerm513.Packed
open Finset
open scoped ComplexConjugate

structure CPair (α : Type) where
  re : α
  im : α

abbrev CLane := CPair Lane

structure CRep (b n : ℕ) (x : CLane) (f : ℕ → ℂ) : Prop where
  re : Rep b n x.re (fun i => (f i).re)
  im : Rep b n x.im (fun i => (f i).im)

def CPair.add (x y : CLane) : CLane := ⟨x.re.add y.re,x.im.add y.im⟩

def CPair.scale (x : CLane) (a : ℕ) : CLane := ⟨x.re.scale a,x.im.scale a⟩

def CPair.sub (x y : CLane) : CLane := ⟨x.re.sub y.re,x.im.sub y.im⟩

def CPair.inner (x : CLane) (b n : ℕ) (y : CLane) : Lane :=
  (x.re.mul b n y.re).add (x.im.mul b n y.im)

def CPair.starMul (x : CLane) (b n : ℕ) (y : CLane) : CLane :=
  ⟨x.inner b n y,(x.re.mul b n y.im).sub (x.im.mul b n y.re)⟩

def CPair.q (x : CLane) (b n : ℕ) := (x.re.sq b n).add (x.im.sq b n)

def CPair.zero (b n : ℕ) : CLane := ⟨Lane.konst b n 0,Lane.konst b n 0⟩

namespace CRep
variable {b n : ℕ} {x y : CLane} {f g : ℕ → ℂ}

theorem congr (hf : CRep b n x f) (h : ∀ i < n, f i = g i) : CRep b n x g :=
  ⟨hf.re.congr (fun i hi => congrArg Complex.re (h i hi)),
   hf.im.congr (fun i hi => congrArg Complex.im (h i hi))⟩

theorem re_star (a d : ℂ) : (conj a*d).re = a.re*d.re + a.im*d.im := by
  simp [Complex.mul_re]

theorem im_star (a d : ℂ) : (conj a*d).im = a.re*d.im - a.im*d.re := by
  simp [Complex.mul_im, sub_eq_add_neg]

theorem add (hf : CRep b n x f) (hg : CRep b n y g) :
    CRep b n (x.add y) (fun i => f i + g i) := ⟨hf.re.add hg.re,hf.im.add hg.im⟩

theorem sub (hf : CRep b n x f) (hg : CRep b n y g) :
    CRep b n (x.sub y) (fun i => f i - g i) := ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩

theorem scale (hf : CRep b n x f) (a : ℕ) :
    CRep b n (x.scale a) (fun i => (a:ℂ)*f i) := by
  exact ⟨(hf.re.scale a).congr (by intros; simp), (hf.im.scale a).congr (by intros; simp)⟩

theorem inner (hf : CRep b n x f) (hg : CRep b n y g) (hb : 0 < b) (hn : 0 < n) :
    Rep b n (x.inner b n y) (fun i => (conj (f i)*g i).re) :=
  ((hf.re.mul hg.re hb hn).add (hf.im.mul hg.im hb hn)).congr
    (fun _ _ => (re_star _ _).symm)

theorem starMul (hf : CRep b n x f) (hg : CRep b n y g) (hb : 0 < b) (hn : 0 < n) :
    CRep b n (x.starMul b n y) (fun i => conj (f i)*g i) :=
  ⟨hf.inner hg hb hn,((hf.re.mul hg.im hb hn).sub (hf.im.mul hg.re hb hn)).congr
    (fun _ _ => (im_star _ _).symm)⟩

theorem q (hf : CRep b n x f) (hb : 0 < b) (hn : 0 < n) :
    Rep b n (x.q b n) (fun i => ‖f i‖^2) := by
  refine ((hf.re.sq hb hn).add (hf.im.sq hb hn)).congr ?_
  intro i _
  simpa only [Complex.normSq_apply,sq] using Complex.normSq_eq_norm_sq (f i)

theorem zero (hb : 0 < b) (n : ℕ) : CRep b n (CPair.zero b n) (fun _ => 0) :=
  ⟨(Rep.konst hb n 0).congr (by intros; simp), (Rep.konst hb n 0).congr (by intros; simp)⟩

end CRep
end MaxTerm513.Packed
