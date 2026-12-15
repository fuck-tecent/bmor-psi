import Mathlib
import Conjectures.Goldbach.PcDigitDiffProjection.Chain

namespace DigitCover.Ribbon
open Finset

theorem base_pos : 0 < base := by decide

theorem spool_same {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    spool n f = spool n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [spool,h 0 (Nat.zero_lt_succ _)]
    rw [ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h _ (Nat.succ_lt_succ hi))]

theorem spool_sum (n : ℕ) (f : ℕ → ℕ) :
    spool n f = ∑ i ∈ range n, base^i*f i := by
  induction n generalizing f with
  | zero => simp [spool]
  | succ n ih =>
    simp only [spool,ih,sum_range_succ',mul_sum,pow_succ',pow_zero,one_mul,mul_assoc]
    exact Nat.add_comm ..

theorem tiles_eq (n : ℕ) : tiles n = spool n (fun _ => 1) := by
  have hh : 1 < base := by decide
  have he : base^n=1+(base-1)*spool n (fun _ => 1) := by
    induction n with
    | zero => simp [spool]
    | succ n ih =>
      simp only [spool,pow_succ',ih]
      rw [Nat.mul_add, Nat.mul_add (base-1), ← Nat.add_assoc, Nat.mul_one, Nat.mul_one,
        Nat.add_sub_cancel' hh.le]
      ring
  rw [tiles,he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem tiles_mul (n k : ℕ) : tiles n * k = spool n (fun _ => k) := by
  rw [tiles_eq,spool_sum,spool_sum,sum_mul]
  simp only [mul_one]

theorem weave (a b c d : ℕ) (ha : a < base) (hc : c < base) :
    (a+base*b) &&& (c+base*d) = (a &&& c) + base*(b &&& d) := by
  unfold base at ha hc
  let x := (a + base*b) &&& (c+base*d)
  have hr : x % base = a &&& c := by
    unfold x base
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
  have hq : x / base = b &&& d := by
    unfold x base
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc,zero_add,zero_add]
  exact (Nat.mod_add_div x base).symm.trans (by rw [hr,hq])

theorem shift_land (a : ℕ) (ha : a < drum*2^64) :
    a &&& (drum * (2^64 - 1)) = drum * (a / drum) := by
  have h : a / drum < 2^64 := by unfold drum at *; omega
  have hq : (a &&& (drum * (2^64 - 1))) / drum = a/drum := by
    unfold drum at *
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide),
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]
  have hr : (a &&& (drum * (2^64 - 1))) % drum = 0 := by
    unfold drum
    rw [Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero]
  exact (Nat.mod_add_div (a &&& (drum * (2^64 - 1))) drum).symm.trans (by rw [hr,hq,zero_add])

theorem land_spool {n m : ℕ} {f : ℕ → ℕ}
    (hm : m < base) (h : ∀ a < drum*2^64, a &&& m = drum * (a / drum))
    (hf : ∀ i < n, f i < drum*2^64) :
    spool n f &&& spool n (fun _ => m) =
      drum * spool n (fun j => f j/drum) := by
  induction n generalizing f with
  | zero => simp [spool]
  | succ n ih =>
    have hu := hf 0 (Nat.zero_lt_succ _)
    simp only [spool]
    rw [weave _ _ _ _ (hu.trans (by decide)) hm,h _ hu,
      ih (f:=fun i => f (i+1)) (fun i hi => hf _ (Nat.succ_lt_succ hi))]
    ring

theorem land_tiles {n m : ℕ} {f : ℕ → ℕ}
    (hm : m < base) (h : ∀ a < drum*2^64, a &&& m = drum * (a / drum))
    (hf : ∀ i < n, f i < drum*2^64) :
    (spool n f &&& (tiles n * m)) >>> 80 = spool n (fun j => f j / drum) := by
  rw [tiles_mul,land_spool hm h hf,Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (show 0 < drum by decide)

theorem wash_spool {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < drum*2^64) :
    wash n (spool n f) = spool n (fun j => f j / drum) :=
  land_tiles (m:=drum * (2^64-1)) (by decide) shift_land hf

end DigitCover.Ribbon

namespace DigitCover.Ribbon
open Finset

def fit (c r p : ℕ) := r*(p*p+c*c) ≤ drum*rim+2*r*c*p

theorem fit_iff (c r p : ℕ) : fit c r p ↔
    (r:ℤ)*((p:ℤ)-c)^2 ≤ (drum:ℤ)*rim := by
  unfold fit
  rw [← Int.ofNat_le]
  push_cast
  constructor <;> intro h <;> linarith only [h]

def subCell (c r i j p q a : ℕ) :=
  drum*(a+rim+100) + r*c*(p+q) -
    (r*(p*q+c*c) + (if j=i then 100*drum else 0))

theorem cell_spec {r c p q : ℕ} (hp : fit c r p) (hq : fit c r q)
    (i j a : ℕ) :
    ((subCell c r i j p q a:ℕ):ℤ) =
    (drum:ℤ)*((a:ℤ)+rim+100) - r*((p:ℤ)-c)*((q:ℤ)-c) -
      (if j=i then (100:ℤ)*drum else 0) ∧
    subCell c r i j p q a ≤ drum*(a+2*rim+100) := by
  rw [fit_iff] at hp hq
  have hh (x y : ℤ) : 0 ≤ (r:ℤ)*(x-y)^2 := by positivity
  have h₁ : (r:ℤ)*((p:ℤ)-c)*((q:ℤ)-c) ≤ (drum:ℤ)*rim := by
    linarith only [hp,hq,hh (p-c : ℤ) (q-c : ℤ)]
  have h₂ : -(↑drum:ℤ)*rim ≤ (r:ℤ)*((p:ℤ)-c)*((q:ℤ)-c) := by
    linarith only [hp,hq,hh (p-c : ℤ) (c-q : ℤ)]
  have h₃ : r*(p*q+c*c) + (if j=i then 100*drum else 0) ≤
      drum*(a+rim+100) + r*c*(p+q) := by
    rw [← Int.ofNat_le]
    have ha : 0 ≤ (drum:ℤ)*a := by positivity
    split <;> push_cast <;> linarith only [ha,h₁,Int.natCast_nonneg drum]
  unfold subCell
  constructor
  · rw [Int.ofNat_sub h₃]
    split <;> push_cast <;> ring
  · rw [← Int.ofNat_le,Int.ofNat_sub h₃]
    split <;> push_cast <;> linarith only [h₂,Int.natCast_nonneg drum]

end DigitCover.Ribbon

namespace DigitCover.Ribbon
open Finset

abbrev Table := ℕ → ℕ → ℕ
def book (n : ℕ) (A : Table) := lines n (fun i => spool n (A i))
def step (c r : ℕ) (A : Table) (i j : ℕ) :=
  subCell c r i j (A (i+1) 0) (A 0 (j+1)) (A (i+1) (j+1)) / drum

variable {n c r : ℕ} {A : Table}
theorem spool_head (n : ℕ) (f : ℕ → ℕ) (h : f 0 < base) :
    spool (n+1) f % base = f 0 ∧ spool (n+1) f / base = spool n (fun i => f (i+1)) := by
  rw [spool,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ base_pos,
    Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

theorem inspect_ok {f : ℕ → ℕ} (hf : ∀ j < n, f j < base)
    (ha : inspect c r n (spool n f) = true) : ∀ j < n, fit c r (f j) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨hm,hd⟩ := spool_head n f (hf 0 n.zero_lt_succ)
    simp only [inspect,hm,hd,Bool.and_eq_true,decide_eq_true_eq] at ha
    rintro (_|j) hj
    · exact ha.1
    · exact ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega)) ha.2 j (by omega)

structure Limits (n : ℕ) (A : Table) : Prop where
  bound : ∀ i < n, ∀ j < n, A i j + n*(2*rim+100) < 2^64
  sym : ∀ i < n, ∀ j < n, A i j = A j i

def Safe (n c r : ℕ) (A : Table) := ∀ i < n, fit c r (A 0 (i+1))

theorem Limits.small (h : Limits n A) {i j : ℕ} (hi : i < n) (hj : j < n) :
    A i j < base :=
  lt_trans (lt_of_le_of_lt (Nat.le_add_right ..) (h.bound i hi j hj)) (by decide)

theorem Safe.low (hs : Safe n c r A) (hl : Limits (n+1) A) {i : ℕ} (hi : i < n) :
    fit c r (A (i+1) 0) := by
  rw [hl.sym _ (by omega) 0 (by omega)]
  exact hs i hi

theorem Safe.down (hs : Safe n c r A) (hl : Limits (n+1) A) :
    Limits n (step c r A) := by
  constructor
  · intro i hi j hj
    have hu := (cell_spec (hs.low hl hi) (hs j hj) i j (A (i+1) (j+1))).2
    have hw := hl.bound (i+1) (by omega) (j+1) (by omega)
    unfold step
    unfold drum at *
    unfold rim at hw ⊢
    norm_num only [Nat.reducePow] at hu hw ⊢
    unfold rim at hu
    omega
  · intro i hi j hj
    rw [step,step,hl.sym (i+1) (by omega) 0 (by omega),hl.sym (j+1) (by omega) 0 (by omega),
      hl.sym (i+1) (by omega) (j+1) (by omega)]
    unfold subCell
    rw [add_comm (A 0 (i+1)),mul_comm (A 0 (i+1))]; simp only [eq_comm (a:=j) (b:=i)]

theorem join_and {a b c d k : ℕ} (ha : a < 2^k) (hc : c < 2^k) :
    (a+2^k*b) &&& (c+2^k*d) = (a &&& c) + 2^k*(b &&& d) := by
  let x := (a+2^k*b) &&& (c+2^k*d)
  have hr : x % 2^k = a &&& c := by
    unfold x
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
  have hq : x / 2^k = b &&& d := by
    unfold x
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,zero_add,zero_add]
  exact (Nat.mod_add_div x (2^k)).symm.trans (by rw [hr,hq])

theorem tight {f : ℕ → ℕ} (hf : ∀ j < n, f j < base) : spool n f < base^n := by
  induction n generalizing f with
  | zero => simp [spool]
  | succ n ih =>
    rw [spool,pow_succ']
    have h := ih (f:=fun i => f (i+1)) (fun _ ht => hf _ (by omega))
    have hv := hf 0 (by omega)
    calc
      _ < base*(spool n (fun t => f (t+1))+1) := by rw [mul_add,mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem flag_span {f : ℕ → ℕ} {v : ℕ} (hf : ∀ j < n, f j < 2^64) (hv : v ≤ 2*2^70)
    (h : (spool n f + v * tiles n) &&& (2^70*tiles n) = 2^70*tiles n)
    (j : ℕ) (hj : j < n) : 2^70 ≤ f j + v ∧ f j + v < 2*2^70 := by
  have h₀ : spool n f + v * tiles n = spool n (fun i => f i + v) := by
    simp only [tiles_eq,spool_sum,mul_one,sum_mul,mul_add,sum_add_distrib,mul_comm v]
  rw [h₀,mul_comm (2^70),tiles_mul] at h
  clear h₀
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have hp := hf 0 n.zero_lt_succ
    have ht : f 0 + v < base := by unfold base;omega
    simp only [spool] at h
    rw [weave _ _ _ _ ht (by decide)] at h
    cases j with
    | zero =>
      have he := congrArg (· % base) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
        (lt_of_le_of_lt Nat.and_le_left ht),Nat.mod_eq_of_lt (by decide : 2^70<base)] at he
      have h₁ : 2^70 ≤ f 0 + v := he ▸ Nat.and_le_left
      have hh := congrArg (· % 2^(70+1)) he
      rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt (show 2^70<2^(70+1) by decide)] at hh
      have h₂ : 2^70 ≤ (f 0 + v) % 2^(70+1) := hh ▸ Nat.and_le_left
      omega
    | succ j =>
      have he := congrArg (· / base) h
      rw [Nat.add_mul_div_left _ _ base_pos,Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ht),
        Nat.div_eq_of_lt (by decide : 2^70<base)] at he
      exact ih (f:=fun i => f (i+1)) (fun _ hi => hf _ (by omega))
        (Nat.add_left_cancel he) j (by omega)


theorem span_ok {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2^64)
    (ha : testSpan c r n (spool n f) = true) :
    ∀ j < n, fit c r (f j) := by
  let h := if r*2^64 ≤ drum*rim then 2^32 else if r*2^60 ≤ drum*rim then 2^30
    else if r*2^56 ≤ drum*rim then 2^28 else 0
  have hh : h ≤ 2^32 ∧ r*h^2 ≤ drum*rim := by
    unfold h
    split
    · exact ⟨le_rfl,by assumption⟩
    split
    · exact ⟨by decide,by assumption⟩
    split
    · exact ⟨by decide,by assumption⟩
    simp
  unfold testSpan at ha
  dsimp only at ha
  unfold h at hh
  generalize (if r*2^64 ≤ drum*rim then 2^32 else if r*2^60 ≤ drum*rim then 2^30 else if r*2^56 ≤ drum*rim then 2^28 else 0) = u at ha hh
  split at ha
  · rename_i hc
    simp only [Bool.and_eq_true,beq_iff_eq] at ha
    intro j hj
    have h1 := flag_span hf (by omega : 2^70+u-c ≤ 2*2^70) ha.1 j hj
    have h2 := flag_span hf (by omega : 2*2^70-1-c-u ≤ 2*2^70) ha.2 j hj
    have hm : |(f j:ℤ)-c| ≤ u := abs_le.mpr (by omega)
    rw [fit_iff]
    have hh' : (r:ℤ)*(u:ℤ)^2 ≤ (drum:ℤ)*rim := by exact_mod_cast hh.2
    exact le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hm.trans (le_abs_self _)))
      (by positivity)) hh'
  exact inspect_ok (fun _ hj => (hf _ hj).trans (by decide)) ha

variable {b : ℕ}
def carry (b n : ℕ) (f : ℕ → ℕ) := packAt b (lines n f)

theorem carry_step (b n : ℕ) (f : ℕ → ℕ) :
    carry b (n+1) f = f 0 + base^b*carry b n (fun i => f (i+1)) := rfl

theorem carry_sum (b n : ℕ) (f : ℕ → ℕ) :
    carry b n f = ∑ i ∈ range n, (base^b)^i * f i := by
  induction n generalizing f with
  | zero => simp [carry,packAt,lines]
  | succ n ih =>
    rw [carry_step,ih,sum_range_succ']
    simp only [mul_sum,pow_succ',pow_zero,one_mul,mul_assoc]
    exact Nat.add_comm ..

theorem stride_eq (hb : 0 < b) (n : ℕ) :
    stride b n = ∑ i ∈ range n, (base^b)^i := by
  have hh : 1 < base^b := one_lt_pow₀ (by decide) hb.ne'
  rw [stride,pow_mul,←geom_sum_mul_of_one_le hh.le]
  exact Nat.mul_div_cancel _ (by omega)

theorem carry_mask {f : ℕ → ℕ} {v : ℕ} (hb : 0 < b) (hv : v < base^b)
    (hf : ∀ i < n, f i < base^b) :
    carry b n f &&& (stride b n * v) = carry b n (fun i => f i &&& v) := by
  have he : stride b n * v = carry b n (fun _ => v) := by rw [stride_eq hb,carry_sum,sum_mul]
  rw [he]
  clear he
  induction n generalizing f with
  | zero => simp [carry,lines,packAt]
  | succ n ih =>
    rw [carry_step,carry_step,carry_step,←ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega))]
    unfold base at *
    simp only [←pow_mul] at *
    exact join_and (hf 0 n.zero_lt_succ) hv

theorem carry_congr {f g : ℕ → ℕ} (he : ∀ i < n, f i = g i) :
    carry b n f = carry b n g := by
  rw [carry_sum,carry_sum]
  exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]

theorem grid_col (hb : n+1 ≤ b) (hl : Limits (n+1) A) :
    let rows := carry b n (fun i => spool (n+1) (A (i+1)))
    rows &&& (stride b n * (base-1)) = carry b n (fun i => A (i+1) 0) := by
  have h₀ : 0 < b := by omega
  have hh : base ≤ base^b := Nat.le_self_pow h₀.ne' _
  dsimp only
  rw [carry_mask (n:=n) (f:=fun i => spool (n+1) (A (i+1))) h₀ (by have := base_pos;omega : base-1 < base^b)
    (fun _ hi => lt_of_lt_of_le (tight fun j hj => hl.small (by omega) hj)
      (Nat.pow_le_pow_right base_pos hb))]
  apply carry_congr
  intro i hi
  have hm := (spool_head n (A (i+1)) (hl.small (by omega) (by omega))).1
  rw [base,Nat.and_two_pow_sub_one_eq_mod]
  exact hm

theorem grid_rest (b n : ℕ) (A : Table) :
    (carry b n (fun i => spool (n+1) (A (i+1))) -
      carry b n (fun i => A (i+1) 0)) >>> 192 =
      carry b n (fun i => spool n (fun j => A (i+1) (j+1))) := by
  rw [carry_sum,carry_sum,carry_sum]
  simp only [spool,mul_add,sum_add_distrib,Nat.add_sub_cancel_left,
    mul_left_comm ((base^b)^_) base,←mul_sum,Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ base_pos

theorem grid_heads (hb : n+1 ≤ b) (hl : Limits (n+1) A) :
    let a := packAt b (book (n+1) A)
    a % base = A 0 0 ∧ (a >>> 192) % base^n = spool n (fun j => A 0 (j+1)) ∧
      a >>> (192*b) = carry b n (fun i => spool (n+1) (A (i+1))) := by
  have h₀ : base^b = base^(n+1) * base^(b-(n+1)) := by
    rw [← pow_add,Nat.add_sub_of_le hb]
  have hf : spool (n+1) (A 0) < base^b :=
    (tight fun _ hj => hl.small (by omega) hj).trans_le (Nat.pow_le_pow_right base_pos hb)
  let u := carry b n (fun i => spool (n+1) (A (i+1)))
  change (spool (n+1) (A 0)+base^b*u) % base = A 0 0 ∧
    ((spool (n+1) (A 0)+base^b*u) >>> 192) % base^n = _ ∧
      (spool (n+1) (A 0)+base^b*u) >>> (192*b) = u
  have he : spool (n+1) (A 0)+base^b*u =
      A 0 0 + base*(spool n (fun j => A 0 (j+1))+base^n*(base^(b-(n+1))*u)) := by
    rw [h₀,spool,pow_succ']
    ring
  have ha := hl.small (i:=0) (j:=0) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · rw [he,Nat.shiftRight_eq_div_pow,← base,Nat.add_mul_div_left _ _ base_pos,
      Nat.div_eq_of_lt ha,zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (tight (fun _ hj => hl.small (by omega) (by omega)))]
  rw [Nat.shiftRight_eq_div_pow,pow_mul,← base,Nat.add_mul_div_left _ _ (pow_pos base_pos _),
    Nat.div_eq_of_lt hf,zero_add]

end DigitCover.Ribbon

namespace DigitCover.Ribbon
open Finset

variable {n b c r : ℕ} {A : Table}

def squareGrid (b n : ℕ) (A : Table) :=
  carry b n (fun i => spool n (A i))
def subAt (c r : ℕ) (A : Table) (i j : ℕ) :=
  subCell c r i j (A (i+1) 0) (A 0 (j+1)) (A (i+1) (j+1))

theorem adjust_eq {U r C c V v W : ℕ}
    (he : (W:ℤ) = U - (r:ℤ)*((C:ℤ)-c)*((V:ℤ)-v)) : adjust U r C c V v = W := by
  unfold adjust
  split <;> rename_i h
  · split <;> rename_i h'
    · apply Nat.sub_eq_of_eq_add
      rw [←Int.ofNat_inj]
      push_cast [Int.ofNat_sub h.le,Int.ofNat_sub h'.le]
      linarith
    rw [←Int.ofNat_inj]
    push_cast [Int.ofNat_sub h.le,Int.ofNat_sub (le_of_not_gt h')]
    linarith
  split <;> rename_i h'
  · rw [←Int.ofNat_inj]
    push_cast [Int.ofNat_sub h'.le,Int.ofNat_sub (le_of_not_gt h)]
    linarith
  apply Nat.sub_eq_of_eq_add
  rw [←Int.ofNat_inj]
  push_cast [Int.ofNat_sub (le_of_not_gt h),Int.ofNat_sub (le_of_not_gt h')]
  linarith

theorem grid_wash (hb : n+1 ≤ b)
    (ha : ∀ i < n, ∀ j < n, A i j < drum*2^64) :
    ((squareGrid b n A >>> 80) &&& (tiles n*stride b n*(2^64-1))) =
      squareGrid b n (fun i j => A i j/drum) := by
  let m := drum * (2^64-1)
  have hm : m < base := by decide
  have ht : tiles n*m < base^b := by
    rw [tiles_mul]
    exact (tight (fun _ _ => hm)).trans_le (Nat.pow_le_pow_right base_pos (by omega))
  have hf (i) (hi : i < n) : spool n (A i) < base^b :=
    (tight fun j hj => (ha i hi j hj).trans (by decide)).trans_le (Nat.pow_le_pow_right base_pos (by omega))
  have he : (squareGrid b n A &&& (stride b n * (tiles n*m))) =
      drum*squareGrid b n (fun i j => A i j/drum) := by
    rw [squareGrid,carry_mask (b:=b) (n:=n) (f:=fun i => spool n (A i)) (Nat.lt_of_lt_of_le n.zero_lt_succ hb) ht hf,tiles_mul,squareGrid,carry_sum,carry_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [land_spool hm shift_land (ha i (mem_range.mp hi)),mul_left_comm]
  have hh : stride b n * (tiles n*m) = drum*(tiles n*stride b n*(2^64-1)) := by
    unfold m
    ring
  rw [hh] at he
  have hx := congrArg (· >>> 80) he
  rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,←drum,Nat.mul_div_cancel_left _ (by decide : 0 < drum),
    Nat.mul_div_cancel_left _ (by decide : 0 < drum)] at hx
  rw [Nat.shiftRight_eq_div_pow]
  exact hx

theorem grid_diag (hb : 0 < b) (n : ℕ) :
    stride (b+1) n = ∑ i ∈ range n, ∑ j ∈ range n,
      (base^b)^i*base^j*(if j=i then 1 else 0) := by
  rw [stride_eq (by omega)]
  apply sum_congr rfl
  intro i hi
  simp [mul_ite,hi,pow_succ,mul_pow]

theorem grid_diag_le (hb : 0 < b) (n : ℕ) :
    100*stride (b+1) n ≤ (rim+100)*(tiles n*stride b n) := by
  rw [grid_diag hb,mul_comm (tiles n),stride_eq hb,tiles_eq,spool_sum]
  simp only [mul_one,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  split
  · subst j;rw [mul_one];exact Nat.mul_le_mul_right _ (by omega)
  simp

theorem grid_expand (hb : 0 < b) (hs : Safe n c r A) (hl : Limits (n+1) A) :
    (squareGrid b n (subAt c r A) : ℤ) =
      (drum:ℤ) * ((squareGrid b n (fun i j => A (i+1) (j+1)):ℤ) +
        (rim+100 : ℤ)*(tiles n*stride b n) - 100*stride (b+1) n) -
      r*((carry b n (fun i => A (i+1) 0):ℤ)-c*stride b n)*
        ((spool n (fun j => A 0 (j+1)):ℤ)-c*tiles n) := by
  rw [grid_diag hb,stride_eq hb,tiles_eq]
  simp only [squareGrid,carry_sum,spool_sum,mul_one]
  push_cast
  rw [mul_assoc (r:ℤ),mul_comm (_ - _ : ℤ) (_ - _ : ℤ)]
  simp only [mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [subAt,(cell_spec (hs.low hl (mem_range.mp hi)) (hs j (mem_range.mp hj)) ..).1]
  split <;> ring

theorem grid_step (hb : n+1 ≤ b) (hs : Safe n c r A) (hl : Limits (n+1) A) :
    shrink b n c r (spool n (fun j => A 0 (j+1))) (packAt b (book (n+1) A)) =
      packAt b (book n (step c r A)) := by
  have hb₀ : 0 < b := by omega
  have he := grid_expand hb₀ hs hl
  have hw (i) (hi : i < n) (j) (hj : j < n) : subAt c r A i j < drum*2^64 := by
    apply lt_of_le_of_lt (cell_spec (hs.low hl hi) (hs j hj) ..).2
    apply Nat.mul_lt_mul_of_pos_left _ (by decide : 0 < drum)
    have := hl.bound (i+1) (by omega) (j+1) (by omega)
    unfold rim at *
    omega
  unfold shrink
  dsimp only
  rw [(grid_heads hb hl).2.2,grid_col hb hl,grid_rest]
  refine Eq.trans ?_ (grid_wash hb hw)
  congr 2
  apply adjust_eq
  rw [Nat.cast_mul,Int.ofNat_sub ((grid_diag_le hb₀ n).trans (Nat.le_add_left ..))]
  push_cast
  exact he

end DigitCover.Ribbon

namespace DigitCover.Ribbon
open Finset

abbrev Form := ℕ → ℕ → ℝ
def Good (n : ℕ) (A : Form) :=
  ∀ f : ℕ → ℝ, 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, A i j * f i * f j

variable {n : ℕ} {A B : Form}

theorem Good.bound (h : Good n A) (hn : n ≤ 100) {e : ℝ} (he : 0 ≤ e)
    (hm : ∀ i < n, ∀ j < n,
      |B i j - A i j - (if i=j then 100*e else 0)| ≤ e) : Good n B := by
  intro f
  have hh (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) :
      A i j * f i * f j +
        ((if i=j then 100*e*(f i)^2 else 0) - (e*(f i)^2/2+e*(f j)^2/2))
      ≤ B i j * f i * f j := by
    let d := B i j - A i j - (if i=j then 100*e else 0)
    have hd : |d| ≤ e := hm i (mem_range.mp hi) j (mem_range.mp hj)
    have hx : -(d * (f i * f j)) ≤ e * ((f i)^2+(f j)^2)/2 := by
      apply (neg_le_abs _).trans
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul hd (abs_le.mpr (by
        constructor <;> nlinarith only [sq_nonneg (f i + f j),sq_nonneg (f i-f j)])) (abs_nonneg _) he
    unfold d at hx
    by_cases hij : i = j
    · subst j
      simp only [ite_true] at hx ⊢
      linarith only [hx]
    simp only [ite_eq_right hij] at hx ⊢
    linarith only [hx]
  have H := sum_le_sum (s:=range n) (fun i hi =>
    sum_le_sum (s:=range n) (fun j hj => hh i hi j hj))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const, nsmul_eq_mul, card_range,
    sum_ite_eq, ← sum_div, ← mul_sum] at H
  have hs : (∑ i ∈ range n, if i ∈ range n then 100 * e * f i ^ 2 else 0) =
      100 * e * ∑ i ∈ range n, f i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => ite_eq_left hi)
  rw [hs] at H
  have hnn : (n:ℝ) ≤ 100 := by exact_mod_cast hn
  have h0 : 0 ≤ e * ∑ i ∈ range n, f i ^ 2 := by positivity
  linarith only [H,h f,mul_le_mul_of_nonneg_right hnn h0]

theorem cap (d k x y : ℝ) (hd : 0 < d) (hk : 1 ≤ d*k) :
    0 ≤ d*x*x + x*y + y*x + k*y*y := by
  apply nonneg_of_mul_nonneg_left _ hd
  nlinarith only [sq_nonneg (d*x+y),mul_le_mul_of_nonneg_right hk (sq_nonneg y)]

theorem extend (sym : ∀ i < n, A (i+1) 0 = A 0 (i+1))
    (hd : 0 < A 0 0) {k : ℝ} (hk : 1 ≤ A 0 0 * k)
    (ht : Good n (fun i j => A (i+1) (j+1) - k*A 0 (i+1)*A 0 (j+1))) :
    Good (n+1) A := by
  intro f
  let y := ∑ j ∈ range n, A 0 (j+1) * f (j+1)
  have hc := cap (A 0 0) k (f 0) y hd hk
  have hh := ht (fun i => f (i+1))
  have hs : (∑ i ∈ range n, A (i+1) 0 * f (i+1) * f 0) = y * f 0 := by
    unfold y
    rw [sum_mul]
    exact sum_congr rfl (fun i hi => by rw [sym i (mem_range.mp hi)])
  have he : (∑ i ∈ range n, ∑ j ∈ range n,
      k * A 0 (i+1)*A 0 (j+1)*f (i+1)*f (j+1)) = k*y*y := by
    unfold y
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  have hy : (∑ j ∈ range n, A 0 (j+1)*f 0*f (j+1)) = f 0 * y := by
    unfold y
    simp only [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [sub_mul,sum_sub_distrib,he] at hh
  rw [sum_range_succ',sum_range_succ']
  simp only [sum_range_succ' (n:=n),sum_add_distrib,hs,hy]
  linarith only [hh,hc]

end DigitCover.Ribbon

namespace DigitCover.Ribbon
open Finset

variable {n c r : ℕ} {A : Table}
noncomputable def lift (c : ℕ) (A : Table) : Form := fun i j => (A i j:ℝ)-c

theorem drum_pos : (0:ℝ) < drum := by unfold drum; positivity
theorem div_upper (x y : ℕ) (hy : 0 < y) : x < (x/y+1)*y := by
  rw [add_mul,one_mul,Nat.mul_comm _ y]
  have := Nat.mod_add_div x y
  have := Nat.mod_lt x hy
  omega

theorem close (x : ℕ) : |(x:ℝ) / drum - (↑(x/drum):ℝ)| ≤ 1 := by
  have h₁ := Nat.div_mul_le_self x drum
  have h₂ : x < (x/drum+1)*drum := div_upper _ _ (by decide)
  have h₃ : (↑(x/drum):ℝ)*drum ≤ x := by exact_mod_cast h₁
  have h₄ : (x:ℝ) < ((↑(x/drum):ℝ)+1)*drum := by exact_mod_cast h₂
  have h₅ := (le_div_iff₀ drum_pos).mpr h₃
  have h₆ := (div_lt_iff₀ drum_pos).mpr h₄
  rw [abs_le]
  constructor <;> linarith

theorem price_step (hs : Safe n c r A) (hl : Limits (n+1) A)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    |lift c A (i+1) (j+1) - r/(drum:ℝ)*lift c A 0 (i+1)*lift c A 0 (j+1) -
      lift (bias c) (step c r A) i j - (if i=j then 100*1 else 0)| ≤ 1 := by
  let x := subCell c r i j (A (i+1) 0) (A 0 (j+1)) (A (i+1) (j+1))
  have hh := (cell_spec (hs.low hl hi) (hs j hj) i j (A (i+1) (j+1))).1
  have hh' : (x:ℝ) =
      (drum:ℝ)*((A (i+1) (j+1):ℝ)+rim+100) -
      r*((A (i+1) 0:ℝ)-c)*((A 0 (j+1):ℝ)-c) -
      (if j=i then (100:ℝ)*drum else 0) := by
    unfold x
    by_cases hij : j=i <;> simp only [hij,ite_true,ite_false] at hh ⊢ <;> exact_mod_cast hh
  refine le_trans (le_of_eq ?_) (close x)
  congr 1
  change ((A (i+1) (j+1):ℝ)-c) - r/(drum:ℝ)*((A 0 (i+1):ℝ)-c)*((A 0 (j+1):ℝ)-c) -
    ((↑(x/drum):ℝ)-bias c) - _ = _
  rw [hl.sym 0 (by omega) (i+1) (by omega),hh',bias]
  push_cast
  have hd := drum_pos.ne'
  simp only [eq_comm (a:=j) (b:=i)]
  split <;> field_simp <;> ring

theorem inverse_price {x : ℕ} (hc : c < x) :
    1 ≤ ((x:ℝ)-c) * (↑(drum/(x-c)+1)/(drum:ℝ)) := by
  rw [← mul_div_assoc,le_div_iff₀ drum_pos,one_mul,← Nat.cast_sub hc.le]
  exact_mod_cast (show drum ≤ (x-c) * (drum/(x-c)+1) by
    rw [Nat.mul_comm]
    exact (div_upper _ _ (show 0 < x-c by omega)).le)


theorem sweep_ok {b : ℕ} (hb : n ≤ b) (hn : n ≤ 100) (hl : Limits n A)
    (ha : sweep b n c (packAt b (book n A)) = true) : Good n (lift c A) := by
  induction n generalizing c A with
  | zero => intro f; simp
  | succ n ih =>
    obtain ⟨hm,hd,_⟩ := grid_heads hb hl
    simp only [sweep,hm,hd,Bool.and_eq_true,decide_eq_true_eq] at ha
    let r := drum / (A 0 0-c) + 1
    have hs : Safe n c r A :=
      span_ok (f:=fun j => A 0 (j+1)) (fun i hi =>
        lt_of_le_of_lt (Nat.le_add_right ..) (hl.bound 0 (by omega) (i+1) (by omega))) ha.1.2
    have hh := ha.2
    rw [grid_step hb hs hl] at hh
    have ht := ih (by omega) (by omega) (hs.down hl) hh
    apply extend (fun i hi => by unfold lift; rw [hl.sym (i+1) (by omega) 0 (by omega)])
      (sub_pos.mpr (Nat.cast_lt.mpr ha.1.1)) (inverse_price ha.1.1)
    exact ht.bound (by omega) zero_le_one (fun i hi j hj => price_step hs hl i j hi hj)

theorem audit_ok (hn : n ≤ 100) (hl : Limits n A)
    (ha : audit n c (book n A) = true) : Good n (lift c A) := sweep_ok le_rfl hn hl ha

end DigitCover.Ribbon
namespace DigitCover.Ribbon.Beam
open Finset

def span (q i : ℕ) := 2^(q*3^i)
theorem span_pos (q i : ℕ) : 0 < span q i := by unfold span; positivity
theorem span_succ (q i : ℕ) : span q (i+1) = span q i ^ 3 := by
  rw [span,span,pow_succ,← pow_mul, mul_assoc]

def stepUp (i : ℕ) (f : ℕ → ℕ) := fun t => f (2^i+t)

def pile (q : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | i+1, f => pile q i f + span q i * pile q i (stepUp i f)

variable {n q : ℕ} {f g : ℕ → ℕ}

theorem early {t : ℕ} (ht : t < 2^n) : t < 2^(n+1) := by rw [pow_succ]; omega
theorem late {t : ℕ} (ht : t < 2^n) : 2^n+t < 2^(n+1) := by rw [pow_succ]; omega

theorem pile_same (h : ∀ t < 2^n, f t = g t) : pile q n f = pile q n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [pile,pile,ih (g:=g) (fun _ ht => h _ (early ht)),
      ih (f:=stepUp n f) (g:=stepUp n g) (fun _ ht => h _ (late ht))]

theorem pile_add (q n : ℕ) (f g : ℕ → ℕ) :
    pile q n f + pile q n g = pile q n (fun t => f t + g t) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pile,pile,pile,add_add_add_comm,← mul_add,ih,ih]; rfl

theorem pile_mul (q n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    pile q n f * c = pile q n (fun t => f t*c) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pile,pile,add_mul,mul_assoc,ih,ih]; rfl

theorem pile_sub (h : ∀ t < 2^n, g t ≤ f t) :
    pile q n f - pile q n g = pile q n (fun t => f t - g t) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [pile_add]
  exact pile_same (fun _ ht => (Nat.sub_add_cancel (h _ ht)).symm)

theorem pile_const (q n c : ℕ) : pattern q n*c = pile q n (fun _ => c) := by
  induction n with
  | zero => simp [pattern,pile]
  | succ n ih =>
    rw [pattern,pile,show stepUp n (fun _ => c) = (fun _ => c) from rfl,← ih,span]
    ring

theorem pile_lt (h : ∀ t < 2^n, f t < 2^q) : pile q n f < span q n := by
  induction n generalizing f with
  | zero => simpa [span,pile] using h 0 (by decide)
  | succ n ih =>
    rw [pile,span_succ]
    have ha := ih (f:=f) (fun _ ht => h _ (early ht))
    have hb := ih (f:=stepUp n f) (fun _ ht => h _ (late ht))
    calc
      _ < span q n * (pile q n (stepUp n f) + 1) := by rw [mul_add,mul_one]; omega
      _ ≤ span q n ^ 2 := by rw [sq]; gcongr; exact hb
      _ ≤ _ := Nat.pow_le_pow_right (span_pos q n) (by decide)

theorem and_blocks {a b c d k : ℕ} (ha : a < 2^k) (hc : c < 2^k) :
    (a+2^k*b) &&& (c+2^k*d) = (a &&& c) + 2^k*(b &&& d) := by
  let x := (a+2^k*b) &&& (c+2^k*d)
  have hr : x % 2^k = a &&& c := by
    unfold x
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
  have hq : x / 2^k = b &&& d := by
    unfold x
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,zero_add,zero_add]
  exact (Nat.mod_add_div x (2^k)).symm.trans (by rw [hr,hq])

theorem pile_and (hf : ∀ t < 2^n, f t < 2^q) (hg : ∀ t < 2^n, g t < 2^q) :
    pile q n f &&& pile q n g = pile q n (fun t => f t &&& g t) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have ha (t) (ht : t < 2^n) := hf t (early ht)
    have hc (t) (ht : t < 2^n) := hg t (early ht)
    rw [pile,pile,pile,span,and_blocks (pile_lt ha) (pile_lt hc),ih ha hc,
      ih (f:=stepUp n f) (g:=stepUp n g) (fun _ ht => hf _ (late ht)) (fun _ ht => hg _ (late ht))]
    rfl

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {n q i k w x : ℕ} {f g : ℕ → ℕ}

theorem pile_pair (q n : ℕ) (f : ℕ → ℕ) :
    pile q (n+1) f = pile (q*3) n (fun t => f (2*t)+2^q*f (2*t+1)) := by
  induction n generalizing f with
  | zero => simp [pile,stepUp,span]
  | succ n ih =>
    rw [pile,pile.eq_2 (q*3),ih,ih]
    have he : span q (n+1) = span (q*3) n := by rw [span,span,pow_succ',mul_assoc]
    rw [he]
    congr 2
    apply pile_same
    intro t ht
    simp only [stepUp,pow_succ',mul_add,add_assoc]

theorem pile_mask {a : ℕ} (h : a ≤ q) (hf : ∀ t < 2^n, f t < 2^q) :
    pile q n f &&& ((2^a-1)*pattern q n) = pile q n (fun t => f t % 2^a) := by
  have he : 2^a - 1 < 2^q := Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
    (Nat.pow_le_pow_right (by decide) h)
  rw [mul_comm,pile_const,pile_and hf (fun _ _ => he)]
  simp only [Nat.and_two_pow_sub_one_eq_mod]

theorem cut_pile {a : ℕ} (ha : a ≤ q)
    (hf : ∀ t < 2^n, f t < 2^a) (hg : ∀ t < 2^n, f t + 2^a*g t < 2^q) :
    (pile q n f + pile q n g * 2^a) &&& ((2^a-1)*pattern q n) = pile q n f := by
  rw [mul_comm (pile q n g),mul_comm (2^a) (pile q n g),pile_mul,pile_add,
    pile_same (g:=fun t => f t + 2^a*g t) (fun t _ => by rw [mul_comm]),pile_mask ha hg]
  exact pile_same (fun t ht => by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf t ht)])

theorem small_pair {a d p u : ℕ} (had : a ≤ d)
    (hp : p < 2^a) (hu : u < 2^a) : p + 2^a*u < 2^(d*3) := by
  calc
    _ < 2^a*(u+1) := by rw [mul_add,mul_one]; omega
    _ ≤ 2^a * 2^a := Nat.mul_le_mul_left _ hu
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem widen {a d : ℕ} (had : a ≤ d) (hf : ∀ t < 2^(n+1), f t < 2^a) :
    let z := pile (d*3) n (fun t => f (2*t)+2^a*f (2*t+1))
    let c := z &&& ((2^a-1)*pattern (d*3) n)
    c + ((z-c) <<< (d-a)) = pile d (n+1) f := by
  let u := fun t => f (2*t)
  let v := fun t => f (2*t+1)
  have hu (t : ℕ) (ht : t < 2^n) : u t < 2^a := hf _ (by rw [pow_succ]; omega)
  have hv (t : ℕ) (ht : t < 2^n) : v t < 2^a := hf _ (by rw [pow_succ]; omega)
  have hz (s : ℕ) :
      pile (d*3) n (fun t => f (2*t)+2^s*f (2*t+1)) =
      pile (d*3) n u + pile (d*3) n v * 2^s := by
    rw [pile_mul,pile_add]
    exact pile_same (fun t _ => by simp only [u,v,mul_comm (f (2*t+1))])
  dsimp only
  rw [hz,cut_pile (by omega) hu (fun t ht => small_pair had (hu t ht) (hv t ht)),
    Nat.add_sub_cancel_left,Nat.shiftLeft_eq,mul_assoc,← pow_add,Nat.add_sub_of_le had,pile_pair,hz]

theorem part_lt (w i x : ℕ) : part w i x < 2^w := Nat.mod_lt _ (by positivity)
theorem part_eq (w i x : ℕ) : part w i x = (x/2^(w*i)) % 2^w := by
  rw [part,Nat.shiftRight_eq_div_pow]

theorem part_pair (a t x : ℕ) :
    part (a*2) t x = part a (2*t) x + 2^a * part a (2*t+1) x := by
  simp only [part_eq]
  rw [mul_assoc a 2 t,mul_add a,mul_one,pow_add,←Nat.div_div_eq_div_mul,
    pow_mul 2 a 2, sq, Nat.mod_mul] 

theorem up_mid {w q : ℕ} (hw : w ≤ q) (x : ℕ) (i k : ℕ) (hik : i + k = 5)
    (hx : x < 2^(w*32)) :
    up w q x i = pile (q*3^k) i (fun t => part (w*2^k) t x) := by
  induction i generalizing k with
  | zero =>
    have hk : k = 5 := by omega
    subst k
    simp only [up,pile,part_eq,mul_zero,pow_zero,Nat.div_one]
    exact (Nat.mod_eq_of_lt hx).symm
  | succ i ih =>
    have hh : 4-i = k := by omega
    have hp : w*2^k ≤ q*3^k := Nat.mul_le_mul hw (Nat.pow_le_pow_left (by decide) _)
    simp only [up,hh,ih (k+1) (by omega),pow_succ,←mul_assoc,part_pair]
    exact widen (f:=fun t => part (w*2^k) t x) hp (fun _ _ => part_lt ..)

theorem up_eq (hw : w ≤ q) (hx : x < 2^(w*32)) :
    up w q x 5 = pile q 5 (fun t => part w t x) := by
  simpa using up_mid hw x 5 0 rfl hx

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {n q i k w x : ℕ} {f g : ℕ → ℕ}

theorem small_wide {a d p u : ℕ} (had : a ≤ d)
    (hp : p < 2^a) (hu : u < 2^a) : p + 2^d*u < 2^(d*3) := by
  have hb : 2^a ≤ 2^d := Nat.pow_le_pow_right (by decide) had
  exact small_pair le_rfl (hp.trans_le hb) (hu.trans_le hb)

def fuse (r : Bool) (a x y : ℕ) := if r then y + 2^a*x else x + 2^a*y

theorem narrow {a d : ℕ} (r : Bool) (had : a ≤ d) (hf : ∀ t < 2^(n+1), f t < 2^a) :
    let z := pile d (n+1) f
    let c := z &&& ((2^a-1)*pattern (d*3) n)
    (if r then (c <<< a) + ((z-c) >>> d) else c + ((z-c) >>> (d-a))) =
    pile (d*3) n (fun t => fuse r a (f (2*t)) (f (2*t+1))) := by
  let u := fun t => f (2*t)
  let v := fun t => f (2*t+1)
  have hu (t : ℕ) (ht : t < 2^n) : u t < 2^a := hf _ (by rw [pow_succ]; omega)
  have hv (t : ℕ) (ht : t < 2^n) : v t < 2^a := hf _ (by rw [pow_succ]; omega)
  have hz : pile d (n+1) f = pile (d*3) n u + pile (d*3) n v * 2^d := by
    rw [pile_pair,pile_mul,pile_add]
    exact pile_same (fun t _ => by simp only [u,v,mul_comm (f (2*t+1))])
  dsimp only
  have hc : pile d (n+1) f &&& ((2^a-1)*pattern (d*3) n) = pile (d*3) n u := by
    rw [pile_pair,pile_mask (by omega) (fun t ht => small_wide had (hu t ht) (hv t ht))]
    apply pile_same
    intro t ht
    have hh : 2^d = 2^a * 2^(d-a) := by rw [←pow_add,Nat.add_sub_of_le had]
    rw [hh,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu t ht)]
  rw [hc,hz,Nat.add_sub_cancel_left]
  cases r
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.shiftRight_eq_div_pow]
    have hh : 2^d = 2^a * 2^(d-a) := by rw [←pow_add,Nat.add_sub_of_le had]
    rw [hh,←mul_assoc,Nat.mul_div_cancel _ (by positivity),pile_mul,pile_add]
    exact pile_same (fun t _ => by simp [u,v,fuse,mul_comm])
  · simp only [↓reduceIte,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    rw [Nat.mul_div_cancel _ (by positivity),add_comm,pile_mul,pile_add]
    exact pile_same (fun t _ => by simp [u,v,fuse,mul_comm])

theorem spool_plus (n k : ℕ) (f : ℕ → ℕ) :
    spool (n+k) f = spool n f + base^n * spool k (fun t => f (n+t)) := by
  simp only [spool_sum,sum_range_add,pow_add,mul_sum,mul_assoc]

theorem spool_lt (hf : ∀ t < n, f t < base) : spool n f < base^n := by
  induction n generalizing f with
  | zero => simp [spool]
  | succ n ih =>
    rw [spool,pow_succ']
    have h := ih (f:=fun t => f (t+1)) (fun _ ht => hf _ (by omega))
    have hv := hf 0 (by omega)
    calc
      _ < base*(spool n (fun t => f (t+1))+1) := by rw [mul_add,mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h

def segment (r : Bool) (f : ℕ → ℕ) (i t : ℕ) :=
  spool (2^i) (fun v => f (2^i*t + if r then 2^i-1-v else v))

theorem segment_fuse (r : Bool) (f : ℕ → ℕ) (i t : ℕ) :
    fuse r (192*2^i) (segment r f i (2*t)) (segment r f i (2*t+1)) =
    segment r f (i+1) t := by
  have he : 2^(192*2^i) = base^(2^i) := by rw [base,pow_mul]
  rw [fuse,he,segment,segment,segment,show 2^(i+1) = 2^i+2^i by ring,spool_plus]
  have hp : 0 < 2^i := by positivity
  cases r <;> simp only [↓reduceIte,Bool.false_eq_true,mul_add,add_mul,mul_one,
    ←mul_assoc,Nat.mul_two,add_mul]
  all_goals
    refine congrArg₂ (· + ·) (spool_same ?_) (congrArg _ (spool_same ?_)) <;>
      intro v hv <;> congr 1 <;> omega

theorem down_mid (r : Bool) (i k : ℕ) (hik : i + k = 5)
    (hf : ∀ t < 32, f t < base) (hq : 192 ≤ q) :
    down q r (pile q 5 f) i = pile (q*3^i) k (segment r f i) := by
  induction i generalizing k with
  | zero =>
    have hk : k = 5 := by omega
    subst k
    simp [down]
    apply pile_same
    intro t ht
    simp [segment,spool]
  | succ i ih =>
    have hh : 4-i = k := by omega
    have hp : 192*2^i ≤ q*3^i := Nat.mul_le_mul hq (Nat.pow_le_pow_left (by decide) _)
    have hh' (t : ℕ) (ht : t < 2^(k+1)) : segment r f i t < 2^(192*2^i) := by
      rw [segment,pow_mul]
      apply spool_lt
      intro v hv
      have ha : 2^i * (t+1) ≤ 32 := calc
        _ ≤ 2^i*2^(k+1) := Nat.mul_le_mul_left _ ht
        _ = 32 := by rw [←pow_add,show i+(k+1) = 5 by omega]; decide
      rw [mul_add,mul_one] at ha
      apply hf
      split <;> omega
    simp only [down,hh,ih (k+1) (by omega),pow_succ,←mul_assoc]
    exact (narrow r hp hh').trans (pile_same (fun t _ => segment_fuse r f i t))

theorem down_eq (r : Bool) (hf : ∀ t < 32, f t < base) :
    down 384 r (pile 384 5 f) 5 = spool 32 (fun v => f (if r then 31-v else v)) := by
  rw [down_mid r 5 0 rfl hf (by decide),pile,segment,mul_zero]
  simp only [zero_add]
  rfl

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {n q d a : ℕ} {f g : ℕ → ℕ}

theorem slide (x y d : ℕ) : (x >>> d) &&& y = (x &&& (y*2^d)) / 2^d := by
  rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (m:=y*2^d),
    Nat.mul_div_cancel _ (by positivity)]

theorem slice (x a d : ℕ) :
    (x &&& ((2^a-1)*2^d)) = 2^d * ((x / 2^d) % 2^a) := by
  have h := (Nat.mod_add_div (x &&& ((2^a-1)*2^d)) (2^d)).symm
  rw [Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.and_zero,zero_add,←slide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h
  exact h

theorem shift_pile (hf : ∀ t < 2^n, f t < 2^q) (ha : d+a ≤ q) :
    ((pile q n f) >>> d) &&& (pattern q n*(2^a-1)) =
    pile q n (fun t => (f t / 2^d) % 2^a) := by
  have hb : (2^a-1)*2^d < 2^q := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 2^a-1 < 2^a from
      Nat.sub_lt (by positivity) (by decide)) (show 0 < 2^d by positivity))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [slide,mul_assoc,pile_const,pile_and hf (fun _ _ => hb)]
  simp only [slice]
  refine Eq.trans ?_ (Nat.mul_div_cancel _ (show 0 < 2^d by positivity))
  congr 1
  rw [pile_mul]
  exact pile_same fun _ _ => mul_comm ..

def depth (i : ℕ) := 2^(96*3^i-4)
theorem depth_square (n : ℕ) : depth n ^ 2 * 256 = span 192 n := by
  rw [depth,←pow_mul,show 256 = 2^8 by decide,←pow_add,span]
  have : 0 < 3^n := by positivity
  congr 1; omega

theorem depth_next (n : ℕ) : depth (n+1) = span 192 n * depth n := by
  rw [depth,depth,span,←pow_add,pow_succ]
  have : 0 < 3^n := by positivity
  congr 1; omega

theorem pile_depth (hf : ∀ t < 2^n, f t < 2^92) :
    pile 192 n f < depth n := by
  induction n generalizing f with
  | zero => exact hf 0 (by decide)
  | succ n ih =>
    rw [pile,depth_next]
    have hb := ih (f:=stepUp n f) (fun t ht => hf _ (late ht))
    have ha := pile_lt (q:=192) (f:=f) (n:=n)
      (fun t ht => (hf t (early ht)).trans (by decide))
    calc
      _ < span 192 n * (pile 192 n (stepUp n f)+1) := by rw [mul_add,mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem span_double (n : ℕ) : span 384 n = span 192 n * span 192 n := by
  rw [span,span,←pow_add]; congr 1; omega

theorem cross_and {x y u m z b : ℕ} (hx : x < b) (hy : y < b) (hm : m < b)
    (hb : ∃ k, b = 2^k) :
    (x + b*(y+b*u)) &&& (m+b*b*z) = (x &&& m)+b*b*(u &&& z) := by
  obtain ⟨k,rfl⟩ := hb
  rw [mul_assoc (2^k) (2^k),and_blocks hx hm]
  have he : (y+2^k*u) &&& (2^k*z) = 2^k*(u &&& z) := by
    simpa using and_blocks (b:=u) (c:=0) (d:=z) hy (by positivity)
  rw [he,mul_assoc]

theorem target_mask (n : ℕ) : pattern 384 n * ((2^26-1)*2^78) < span 192 n := by
  induction n with
  | zero => simp only [pattern,one_mul]; decide
  | succ n ih =>
    let u := pattern 384 n * ((2^26-1)*2^78)
    have he : pattern 384 (n+1) * ((2^26-1)*2^78) =
        u + span 192 n * span 192 n * u := by
      rw [← span_double,pattern,span]; unfold u; ring
    rw [he,span_succ]
    have hu : u < span 192 n := ih
    have ha : u < span 192 n * span 192 n :=
      hu.trans_le (Nat.le_mul_of_pos_left _ (span_pos ..))
    calc
      _ < span 192 n * span 192 n * (u+1) := by rw [mul_add,mul_one]; rw [add_comm u]; exact Nat.add_lt_add_left ha _
      _ ≤ _ := by rw [pow_succ,sq]; exact Nat.mul_le_mul_left _ hu

theorem mask_step {x y u v : ℕ} (hx : x < depth n) (hy : y < depth n)
    (hu : u < depth n) (hv : v < depth n) :
    let m := pattern 384 n * ((2^26-1)*2^78)
    (x+span 192 n*u)*(y+span 192 n*v) &&& (m+span 384 n*m) =
    (x*y &&& m) + span 384 n*(u*v &&& m) := by
  dsimp only
  have hh := depth_square n
  rw [sq] at hh
  have hlo := Nat.mul_le_mul hx.le hy.le
  have hxv := Nat.mul_le_mul hx.le hv.le
  have huy := Nat.mul_le_mul hu.le hy.le
  have hp := span_pos 192 n
  rw [show (x+span 192 n*u)*(y+span 192 n*v) =
      x*y+span 192 n*(x*v+u*y+span 192 n*(u*v)) by ring,span_double]
  exact cross_and (by omega) (by omega) (target_mask n) ⟨_,rfl⟩

theorem cut_product (hf : ∀ t < 2^n, f t < 2^92) (hg : ∀ t < 2^n, g t < 2^92) :
    (pile 192 n f * pile 192 n g) &&& (pattern 384 n*((2^26-1)*2^78)) =
    pile 384 n (fun t => (f t*g t) &&& ((2^26-1)*2^78)) := by
  induction n generalizing f g with
  | zero => simp [pile,pattern]
  | succ n ih =>
    have ha t (ht : t < 2^n) := hf t (early ht)
    have hc t (ht : t < 2^n) := hg t (early ht)
    have hb t (ht : t < 2^n) : stepUp n f t < 2^92 := hf _ (late ht)
    have hd t (ht : t < 2^n) : stepUp n g t < 2^92 := hg _ (late ht)
    have he : pattern 384 (n+1) * ((2^26-1)*2^78) =
        pattern 384 n*((2^26-1)*2^78)+ span 384 n*(pattern 384 n*((2^26-1)*2^78)) := by
      rw [pattern,span]; ring
    rw [he,pile,pile,pile,mask_step (pile_depth ha) (pile_depth hc) (pile_depth hb) (pile_depth hd),
      ih ha hc,ih hb hd]; rfl

theorem dot_product (hf : ∀ t < 2^n, f t < 2^92) (hg : ∀ t < 2^n, g t < 2^92) :
    ((pile 192 n f * pile 192 n g) >>> 78) &&& (pattern 384 n*(2^26-1)) =
    pile 384 n (fun t => (f t*g t / 2^78) % 2^26) := by
  rw [slide,mul_assoc,cut_product hf hg]
  simp only [slice]
  refine Eq.trans ?_ (Nat.mul_div_cancel _ (show 0 < 2^78 by positivity))
  congr 1
  rw [pile_mul]
  exact pile_same fun _ _ => mul_comm ..

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {f g : ℕ → ℕ}

def digits (four : Bool) (x d : ℕ) :=
  if d = 3 ∧ four = false then 1024 else part 11 d x

def dye (s d x : ℕ) := if part 1 d s = 0 then x else 2048-x
def colors (four : Bool) (x s d : ℕ) := dye s d (digits four x d)

theorem digits_lt (four : Bool) (x d : ℕ) : digits four x d < 2048 := by
  unfold digits
  split
  · decide
  exact part_lt ..

theorem colors_le (four : Bool) (x s d : ℕ) : colors four x s d ≤ 2048 := by
  unfold colors dye
  split
  · exact (digits_lt ..).le
  omega

theorem lane_ok (hf : ∀ t < 32, f t < 2^192) {d : ℕ} (hd : d ≤ 3) :
    lane (pile 192 5 f) (11*d) = pile 192 5 (fun t => part 11 d (f t)) := by
  unfold lane same
  rw [show 2047=2^11-1 by decide,shift_pile (n:=5) (d:=11*d) (a:=11) hf (by omega)]
  simp only [part_eq]

theorem flag_ok (hg : ∀ t < 32, g t < 2^192) {d : ℕ} (hd : d ≤ 3) :
    (pile 192 5 g >>> d) &&& pattern 192 5 = pile 192 5 (fun t => part 1 d (g t)) := by
  have hp := shift_pile (n:=5) (d:=d) (a:=1) hg (by omega)
  simpa only [pow_one,show 2-1=1 by decide,mul_one,part_eq,one_mul] using hp

theorem tinted (d x s : ℕ) :
    2*(part 11 d x &&& (part 1 d s * 2047)) + dye s d (part 11 d x)
      = part 11 d x + part 1 d s*2048 := by
  have hx := part_lt 11 d x
  have hs := part_lt 1 d s
  unfold dye
  rcases show part 1 d s = 0 ∨ part 1 d s = 1 by omega with h|h
  · simp [h]
  rw [h,one_mul,show 2047 = 2^11-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
  simp only [one_ne_zero,↓reduceIte,one_mul]
  omega

theorem signed_ok (hf : ∀ t < 32, f t < 2^192) (hg : ∀ t < 32, g t < 2^192)
    {d : ℕ} (hd : d ≤ 3) :
    signedLane (pile 192 5 f) (pile 192 5 g) d =
      pile 192 5 (fun t => dye (g t) d (part 11 d (f t))) := by
  have hs (t : ℕ) (_ : t < 2^5) : part 1 d (g t) * 2047 < 2^192 := by
    have h := part_lt 1 d (g t)
    omega
  have hx (t : ℕ) (_ : t < 2^5) : part 11 d (f t) < 2^192 :=
    (part_lt ..).trans (by decide)
  simp only [signedLane,lane_ok hf hd,flag_ok hg hd,pile_mul,pile_and hx hs]
  rw [mul_comm 2,pile_mul,pile_add]
  apply Nat.sub_eq_of_eq_add
  rw [add_comm _ (pile 192 5 (fun t => _ * 2)),pile_add]
  apply pile_same
  intro t ht
  rw [mul_comm _ 2]
  exact (tinted ..).symm

def pack4 (a b c d : ℕ) := a + b*2^26 + c*2^52 + d*2^78

def paintAt (four : Bool) (x : ℕ) := pack4 (digits four x 0)
  (digits four x 1) (digits four x 2) (digits four x 3)

def toneAt (four : Bool) (x s : ℕ) := pack4 (colors four x s 3)
  (colors four x s 2) (colors four x s 1) (colors four x s 0)

theorem paint_ok (hf : ∀ t < 32, f t < 2^192) (four : Bool) :
    paint (pile 192 5 f) four = pile 192 5 (fun t => paintAt four (f t)) := by
  have h0 := lane_ok hf (d:=0) (by decide)
  have h1 := lane_ok hf (d:=1) (by decide)
  have h2 := lane_ok hf (d:=2) (by decide)
  have h3 := lane_ok hf (d:=3) (by decide)
  norm_num only [Nat.reduceMul] at h0 h1 h2 h3
  cases four <;> simp only [paint, h0,h1,h2,h3, Bool.false_eq_true,↓reduceIte,same,pile_const,
    pile_mul,pile_add,paintAt,pack4,digits] <;> rfl

theorem tone_ok (hf : ∀ t < 32, f t < 2^192) (hg : ∀ t < 32, g t < 2^192) (four : Bool) :
    tone (pile 192 5 f) (pile 192 5 g) four =
    pile 192 5 (fun t => toneAt four (f t) (g t)) := by
  have h (t) : dye (g t) 3 1024 = 1024 := by unfold dye; split <;> rfl
  cases four <;> simp only [tone,signed_ok hf hg (d:=0) (by decide),
    signed_ok hf hg (d:=1) (by decide),signed_ok hf hg (d:=2) (by decide),
    signed_ok hf hg (d:=3) (by decide), Bool.false_eq_true,↓reduceIte,same,pile_const,
    pile_mul,pile_add,toneAt,pack4,colors,digits,h] <;> norm_num <;> simp only [h]

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {a b c d u v w z : ℕ}

def slot (x : ℕ) := (x / 2^78) % 2^26

theorem get_slot (l m h : ℕ) (hl : l < 2^78) (hm : m < 2^26) :
    slot (l + 2^78 * (m + 2^26 * h)) = m := by
  rw [slot,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

theorem prod_le {x y : ℕ} (hx : x ≤ 4096) (hy : y ≤ 2048) : x*y ≤ 8388608 :=
  Nat.mul_le_mul hx hy

theorem mul_pack (ha : a ≤ 4096) (hb : b ≤ 4096) (hc : c ≤ 4096) (hd : d ≤ 4096)
    (hu : u ≤ 2048) (hv : v ≤ 2048) (hw : w ≤ 2048) (hz : z ≤ 2048) :
    slot (pack4 a b c d * pack4 z w v u) = a*u + b*v + c*w + d*z := by
  let l := a*z + 2^26*(a*w+b*z)+2^52*(a*v+b*w+c*z)
  let m := a*u+b*v+c*w+d*z
  let h := (b*u+c*v+d*w)+2^26*(c*u+d*v)+2^52*(d*u)
  have he : pack4 a b c d * pack4 z w v u = l + 2^78*(m+2^26*h) := by
    unfold pack4 l m h
    ring
  rw [he]
  apply get_slot
  · unfold l
    have := prod_le ha hz
    have := prod_le ha hw
    have := prod_le hb hz
    have := prod_le ha hv
    have := prod_le hb hw
    have := prod_le hc hz
    omega
  · unfold m
    have := prod_le ha hu
    have := prod_le hb hv
    have := prod_le hc hw
    have := prod_le hd hz
    omega

theorem pack_sum (a b c d u v w z : ℕ) :
    pack4 a b c d + pack4 u v w z = pack4 (a+u) (b+v) (c+w) (d+z) := by
  unfold pack4
  ring

theorem pack_lt (ha : a ≤ 2048) (hb : b ≤ 2048) (hc : c ≤ 2048) (hd : d ≤ 2048) :
    pack4 a b c d < 2^91 := by
  unfold pack4
  omega

def one4 := 1+2^26+2^52+2^78

def central (x y : ℕ) := slot (x*y) + 2^25 - slot ((x+y)*one4)*1024

theorem central_spec (ha : a ≤ 2048) (hb : b ≤ 2048) (hc : c ≤ 2048) (hd : d ≤ 2048)
    (hu : u ≤ 2048) (hv : v ≤ 2048) (hw : w ≤ 2048) (hz : z ≤ 2048) :
    slot ((pack4 a b c d + pack4 z w v u)*one4) = a+b+c+d+u+v+w+z ∧
    (central (pack4 a b c d) (pack4 z w v u) : ℤ) =
    7*2^22 + (a-1024:ℤ)*(u-1024)+(b-1024:ℤ)*(v-1024)+
      (c-1024:ℤ)*(w-1024)+(d-1024:ℤ)*(z-1024) := by
  have hm : slot ((pack4 a b c d + pack4 z w v u)*one4) = a+b+c+d+u+v+w+z := by
    rw [pack_sum,show one4 = pack4 1 1 1 1 by decide,mul_pack (by omega) (by omega)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]
    omega
  refine ⟨hm,?_⟩
  rw [central,hm,mul_pack (by omega) (by omega) (by omega) (by omega) hu hv hw hz,
    Int.ofNat_sub (by omega)]
  push_cast
  ring

theorem paint_lt (four : Bool) (x : ℕ) : paintAt four x < 2^91 :=
  pack_lt (digits_lt ..).le (digits_lt ..).le (digits_lt ..).le (digits_lt ..).le

theorem tone_lt (four : Bool) (x s : ℕ) : toneAt four x s < 2^91 :=
  pack_lt (colors_le ..) (colors_le ..) (colors_le ..) (colors_le ..)

def meet (four : Bool) (x y s : ℕ) := central (paintAt four x) (toneAt four y s)

theorem meet_spec (four : Bool) (x y s : ℕ) :
    (meet four x y s : ℤ) = 7*2^22 +
    ∑ i ∈ range 4, (digits four x i-1024:ℤ)*(colors four y s i-1024) := by
  rw [meet,paintAt,toneAt,(central_spec (digits_lt ..).le (digits_lt ..).le
    (digits_lt ..).le (digits_lt ..).le (colors_le ..) (colors_le ..) (colors_le ..) (colors_le ..)).2]
  simp only [sum_range_succ,sum_range_zero,zero_add,add_assoc]

theorem tee (four : Bool) (x y s : ℕ) :
    slot ((paintAt four x + toneAt four y s)*one4) * 1024 ≤
      slot (paintAt four x * toneAt four y s) + 2^25 := by
  have h (i) := digits_lt four x i
  have k (i) := colors_le four y s i
  rw [paintAt,toneAt,(central_spec (h 0).le (h 1).le (h 2).le (h 3).le (k 0) (k 1) (k 2) (k 3)).1]
  have := h 0; have := h 1; have := h 2; have := h 3
  have := k 0; have := k 1; have := k 2; have := k 3
  omega

theorem meet_lt (four : Bool) (x y s : ℕ) : meet four x y s < 2^27 := by
  unfold meet central
  have h : slot (paintAt four x * toneAt four y s) < 2^26 := Nat.mod_lt _ (by decide)
  omega

variable {f g j : ℕ → ℕ}

theorem mixed_eq (hf : ∀ t < 32, f t < 2^192) (hg : ∀ t < 32, g t < 2^192)
    (hj : ∀ t < 32, j t < 2^192) (four : Bool) :
    mixed (paint (pile 192 5 f) four) (tone (pile 192 5 g) (pile 192 5 j) four) =
    pile 384 5 (fun t => meet four (f t) (g t) (j t)) := by
  let x := fun t => paintAt four (f t)
  let y := fun t => toneAt four (g t) (j t)
  have ha t (_ : t < 2^5) : x t < 2^92 := (paint_lt ..).trans (by decide)
  have hb t (_ : t < 2^5) : y t < 2^92 := (tone_lt ..).trans (by decide)
  have hc t (_ : t < 2^5) : x t + y t < 2^92 := by
    unfold x y
    have := paint_lt four (f t)
    have := tone_lt four (g t) (j t)
    omega
  have hm t (_ : t < 2^5) : one4 < 2^92 := by decide
  rw [paint_ok hf,tone_ok hg hj]
  unfold mixed
  dsimp only
  dsimp only [x,y] at ha hb hc
  rw [dot_product ha hb,pile_add,same,← show one4=1+2^26+2^52+2^78 from rfl,
    pile_const 192 5 one4,dot_product hc hm,pile_const,mul_comm 1024,pile_mul,pile_add]
  simp only [meet,central,slot]
  apply pile_sub
  intro t ht
  exact tee four (f t) (g t) (j t)

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {n q d a v m b k : ℕ} {f g : ℕ → ℕ}

theorem spool_add (n : ℕ) (f g : ℕ → ℕ) :
    spool n f + spool n g = spool n (fun t => f t+g t) := by
  simp only [spool_sum,mul_add,sum_add_distrib]

theorem spool_mul (n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    c * spool n f = spool n (fun t => c * f t) := by
  simp only [spool_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem spool_sub (h : ∀ t < n, g t ≤ f t) :
    spool n f - spool n g = spool n (fun t => f t - g t) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [spool_add]
  exact spool_same fun _ ht => (Nat.sub_add_cancel (h _ ht)).symm

theorem spool_cut (hk : k ≤ n) (hf : ∀ t < n, f t < base) :
    spool n f % base^k = spool k f ∧
    spool n f / base^k = spool (n-k) (fun t => f (k+t)) := by
  have hh := spool_lt (n:=k) (f:=f) (fun i hi => hf _ (hi.trans_le hk))
  have hz : spool n f = spool k f + base^k * spool (n-k) (fun t => f (k+t)) :=
    (congrArg (fun x => spool x f) (Nat.add_sub_of_le hk).symm).trans (spool_plus ..)
  rw [hz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh,
    Nat.add_mul_div_left _ _ (pow_pos base_pos _),Nat.div_eq_of_lt hh,zero_add]
  exact ⟨rfl,rfl⟩

theorem crop_eq (n k v : ℕ) : crop n k v = v / base^k % base^n := by
  rw [crop,Nat.shiftRight_eq_div_pow,pow_mul,pow_mul 2 192 n,base]

theorem crop_spool (h : k+n ≤ m) (hf : ∀ t < m, f t < base) :
    crop n k (spool m f) = spool n (fun t => f (k+t)) := by
  rw [crop_eq,(spool_cut (k:=k) (by omega) hf).2]
  exact (spool_cut (k:=n) (n:=m-k) (f:=fun t => f (k+t))
    (by omega) (fun _ ht => hf _ (by omega))).1

theorem crop_part (n k v : ℕ) :
    crop n k v = spool n (fun t => part 192 (k+t) v) := by
  induction n generalizing k with
  | zero => simp [crop_eq,spool,Nat.mod_one]
  | succ n ih =>
    have hh := ih (k+1)
    rw [crop_eq] at hh
    rw [crop_eq,pow_succ',Nat.mod_mul, Nat.div_div_eq_div_mul, ←pow_succ,hh,spool]
    simp only [part_eq,pow_mul,base,add_zero,add_assoc,add_comm 1]

theorem spool_part {x : ℕ} (hx : x < base^n) :
    x = spool n (fun t => part 192 t x) := by
  simpa only [crop_eq,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hx,zero_add] using crop_part n 0 x

theorem part_cap (x : ℕ) {a n : ℕ} (h : a < n) :
    part 192 a (x % base^n) = part 192 a x := by
  have he : base^n = base^a * base^(n-a) := by rw [←pow_add,Nat.add_sub_of_le h.le]
  simp only [part_eq,pow_mul 2 192,← show base=2^192 from rfl,he,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

theorem part_slice {q n : ℕ} (v k : ℕ) {t : ℕ} (ht : t < n) :
    part q t (part (q*n) k v) = part q (n*k+t) v := by
  have he : 2^(q*n) = 2^(q*t) * 2^(q*(n-t)) := by
    rw [←pow_add,←mul_add,Nat.add_sub_of_le ht.le]
  rw [part_eq,part_eq,part_eq,he,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _
    (pow_dvd_pow 2 (show q ≤ q*(n-t) from Nat.le_mul_of_pos_right _ (by omega))),
    Nat.div_div_eq_div_mul,←pow_add,mul_add,mul_assoc]

theorem spool_repeat (b : ℕ) (f : ℕ → ℕ) :
    spool b f + base^b*spool b f = spool (b+b) (fun t => f (t % b)) := by
  rw [spool_plus]
  have he : spool b (fun t => f (t % b)) = spool b f :=
    spool_same fun t ht => by rw [Nat.mod_eq_of_lt ht]
  simp only [Nat.add_mod_left,he]

theorem pick_spool (hk : k ≤ b) (hn : n ≤ b) (hf : ∀ t < b, f t < base) :
    pick b n k (spool b f) = spool n (fun t => f ((k+t) % b)) := by
  rw [pick,spool_repeat,crop_spool (by omega)
    (fun _ ht => hf _ (Nat.mod_lt _ (by omega)))]

theorem singleton (hn : a < n) (c : ℕ) :
    c*base^a = spool n (fun t => if a=t then c else 0) := by
  simp only [spool_sum,mul_ite,mul_zero,sum_ite_eq,mem_range,if_pos hn,mul_comm c]

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {f g : ℕ → ℕ} {b n : ℕ}


theorem close_eq (r : Bool) (hf : ∀ t < 96, f t < base) :
    close r (pile 384 5 f) (pile 384 5 (fun t => f (32+t))) (pile 384 5 (fun t => f (64+t))) =
    spool 96 (fun t => f (if r then 95-t else t)) := by
  rw [close,down_eq r (fun t ht => hf t (by omega)),
    down_eq r (f:=fun t => f (32+t)) (fun _ ht => hf _ (by omega)),
    down_eq r (f:=fun t => f (64+t)) (fun _ ht => hf _ (by omega)),
    show 96=32+(32+32) by decide,spool_plus,spool_plus 32 32]
  cases r <;> simp only [↓reduceIte,Bool.false_eq_true] <;>
    refine congrArg₂ (· + ·) (spool_same ?_) (congrArg (base^32 * ·)
      (congrArg₂ (· + ·) (spool_same ?_) (congrArg (base^32 * ·) (spool_same ?_)))) <;>
    intro t ht <;> congr 1 <;> omega

theorem glue_eq (hn : n ≤ 96) (hb : b+1=2*n)
    (hf : ∀ t < 96, f t < base) (hg : ∀ t < 96, g t < base) :
    glue n (pile 384 5 f) (pile 384 5 (fun t => f (32+t))) (pile 384 5 (fun t => f (64+t)))
      (pile 384 5 g) (pile 384 5 (fun t => g (32+t))) (pile 384 5 (fun t => g (64+t))) =
    spool b (fun t => if t<n then f t else g (b-t)) := by
  rw [glue,front,back,close_eq false hf,close_eq true hg]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [crop_spool (by omega) hf,crop_spool (by omega) (f:=fun t => g (95-t))
    (fun t ht => hg _ (by omega))]
  conv_rhs => arg 1; rw [show b = n+(n-1) by omega]
  rw [spool_plus]
  refine congrArg₂ (· + ·) (spool_same ?_) (congrArg _ (spool_same ?_))
  · intro t ht
    simp [ht]
  · intro t ht
    rw [if_neg (show ¬ n+t<n by omega)]
    congr 1; omega

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Rig
open Beam Finset
variable {r : Rig}

def bar (p : Mesh) (x : ℕ) := (p.m-1+p.b-x) % p.b

def entry (r : Rig) (x t : ℕ) := part r.width t (part (r.width*r.p.n) x r.p.data)

def duet (r : Rig) (x y t : ℕ) :=
  meet r.four (r.entry x t) (r.entry (bar r.p y) t) (part 4 t r.p.signs)

def debt (r : Rig) (x y t : ℕ) := if t<r.p.n then r.duet x y t else r.duet y x (r.p.b-t)

theorem width_le (r : Rig) : r.width ≤ 44 := by unfold width; split <;> decide

theorem entry_lt (r : Rig) (x t : ℕ) : r.entry x t < 2^192 :=
  (part_lt ..).trans_le (Nat.pow_le_pow_right (by decide) ((width_le r).trans (by decide)))

theorem duet_lt (r : Rig) (x y t : ℕ) : r.duet x y t < 2^27 := meet_lt ..
theorem debt_lt (r : Rig) (x y t : ℕ) : r.debt x y t < 2^27 := by
  unfold debt; split <;> exact duet_lt ..

theorem word_eq (r : Rig) (x i : ℕ) :
    r.word x i = pile 192 5 (fun t => r.entry x (32*i+t)) := by
  rw [word,up_eq ((width_le r).trans (by decide)) (part_lt ..)]
  apply pile_same
  intro t ht
  exact part_slice _ i (n:=32) ht

theorem signs_eq (r : Rig) (i : ℕ) :
    up 4 192 (part 128 i r.p.signs) 5 = pile 192 5 (fun t => part 4 (32*i+t) r.p.signs) := by
  rw [up_eq (by decide) (part_lt ..)]
  apply pile_same
  intro t ht
  exact part_slice (q:=4) (n:=32) _ _ ht

theorem cross_eq (r : Rig) (x y i : ℕ) :
    r.cross x y i = pile 384 5 (fun t => r.duet x y (32*i+t)) := by
  rw [cross,word_eq,word_eq,signs_eq]
  rw [mixed_eq (fun _ _ => entry_lt ..) (fun _ _ => entry_lt ..)
    (fun _ _ => (part_lt 4 _ _).trans (by decide))]
  rfl

theorem glue_cross (hn : r.p.n ≤ 96) (hb : r.p.b+1=2*r.p.n) (x y : ℕ) :
    glue r.p.n (r.cross x y 0) (r.cross x y 1) (r.cross x y 2) (r.cross y x 0) (r.cross y x 1) (r.cross y x 2) =
    spool r.p.b (r.debt x y) := by
  simp only [cross_eq,mul_zero,zero_add,mul_one]
  exact glue_eq hn hb (f:=r.duet x y) (g:=r.duet y x)
    (fun _ _ => (duet_lt ..).trans (by decide)) (fun _ _ => (duet_lt ..).trans (by decide))

end DigitCover.Ribbon.Rig
namespace DigitCover.Ribbon.Beam

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Beam
open Finset

variable {n k b : ℕ} {f : ℕ → ℕ}

theorem rotate (hk : k ≤ b) (hf : ∀ t < b, f t < base) :
    spool b f / base^k + base^(b-k) * (spool b f % base^k) =
    spool b (fun t => f ((t+k) % b)) := by
  obtain ⟨hl,hr⟩ := spool_cut hk hf
  rw [hl,hr]
  conv_rhs => arg 1; rw [show b=b-k+k by omega]
  rw [spool_plus]
  refine congrArg₂ (· + ·) (spool_same ?_) (congrArg _ (spool_same ?_))
  · intro t ht
    rw [Nat.mod_eq_of_lt (by omega : t+k < b),add_comm]
  · intro t ht
    rw [show b-k+t+k=b+t by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem extend_spool (hn : n ≤ b) (f : ℕ → ℕ) :
    spool n f = spool b (fun i => if i<n then f i else 0) := by
  conv_rhs => arg 1; rw [show b=n+(b-n) by omega]
  rw [spool_plus,spool_same (n:=n) (f:=fun i => if i<n then f i else 0) (g:=f)
    (fun t ht => if_pos ht)]
  have hh : spool (b-n) (fun i => if n+i<n then f (n+i) else 0) = 0 := by
    simp [spool_sum]
  rw [hh,mul_zero,add_zero]

theorem stripe_rec (n : ℕ) :
    base^(2*n) = 1+(base^2-1)*spool (2*n-1) (fun t => ray 1 t) := by
  induction n with
  | zero => simp [spool]
  | succ n ih =>
    have hh : spool (2*(n+1)-1) (fun t => ray 1 t) =
        1+base^2*spool (2*n-1) (fun t => ray 1 t) := by
      cases n with
      | zero => simp [spool,ray]
      | succ n =>
        rw [show 2*(n+1+1)-1=(2*(n+1)-1)+1+1 by omega,spool,spool,sq]
        simp [ray,mul_assoc,add_assoc]
    rw [hh,show 2*(n+1) = 2+2*n by omega,pow_add,ih]
    have hb : base^2-1+1=base^2 := by decide
    generalize base^2-1=e at *
    calc
      _ = e+1+base^2*(e*spool (2*n-1) (fun t => ray 1 t)) := by rw [hb];ring
      _ = _ := by ring

theorem stripes_eq (n c : ℕ) : stripes n*c = spool (2*n-1) (fun t => ray c t) := by
  have hh : 0 < base^2 - 1 := by decide
  rw [stripes,stripe_rec,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hh,
    mul_comm,spool_mul]
  exact spool_same fun _ _ => by simp [ray]

end DigitCover.Ribbon.Beam
namespace DigitCover.Ribbon.Rig
open Beam Finset
variable {r : Rig} {x y i j t k : ℕ} {p : Mesh}

def L (p : Mesh) (x y : ℕ) := min (x/2) ((p.m-1-y)/2)
def U (p : Mesh) (x y : ℕ) := min ((p.m-1-x)/2) (y/2)
def count (p : Mesh) (x y : ℕ) := 2*(L p x y + U p x y + 1)-1

structure Edges (r : Rig) : Prop where
  left : ∀ k < 2*r.p.m-1, part 192 k r.left = ray (part 32 k r.p.dn) k
  right : ∀ k < 2*r.p.m-1, part 192 k r.right = ray (part 32 (2*r.p.m-2-k) r.p.dn) k

def stock (p : Mesh) (x y k : ℕ) :=
  let a := x/2
  let d := y/2
  let e := (p.m-1-x)/2
  let f := (p.m-1-y)/2
  let h := L p x y
  ray (part 32 (2*(a+d)) p.up + part 32 (2*(e+f)) p.up +
       part 32 (2*(a+f-h)+k) p.dn + part 32 (2*(e+d+h)-k) p.dn) k

def slab (p : Mesh) (x y k : ℕ) := if k < count p x y then stock p x y k else 0

theorem slab_lt (p : Mesh) (x y k : ℕ) : slab p x y k < base := by
  have hh (a b c d : ℕ) : part 32 a p.up + part 32 b p.up + part 32 c p.dn +
      part 32 d p.dn < base := by
    unfold base
    have := part_lt 32 a p.up;have := part_lt 32 b p.up
    have := part_lt 32 c p.dn;have := part_lt 32 d p.dn
    omega
  simp only [slab,stock,ray]
  split_ifs <;> first | exact hh .. | exact base_pos

theorem board_eq (h : Edges r) (hx : x < r.p.m) (hy : y < r.p.m) :
    let p := r.p
    let a := x/2
    let d := y/2
    let e := (p.m-1-x)/2
    let f := (p.m-1-y)/2
    let l := L p x y
    let w := L p x y + U p x y+1
    stripes w * (part 32 (2*(a+d)) p.up + part 32 (2*(e+f)) p.up) +
      crop (2*w-1) (2*(a+f-l)) r.left +
      crop (2*w-1) (2*(p.m-1-(e+d)-l)) r.right =
    spool (count p x y) (stock p x y) := by
  dsimp only
  rw [stripes_eq,crop_part,crop_part,spool_add,spool_add]
  apply spool_same
  intro t ht
  unfold L U at *
  let a := x/2
  let d := y/2
  let e := (r.p.m-1-x)/2
  let f := (r.p.m-1-y)/2
  let l := min a f
  let u := min e d
  have hc : t < 2*(l+u+1)-1 := ht
  have ht' : 2*(a+f-l)+t < 2*r.p.m-1 := by omega
  have hv : 2*(r.p.m-1-(e+d)-l)+t < 2*r.p.m-1 := by omega
  have ha : 2*r.p.m-2-(2*(r.p.m-1-(e+d)-l)+t) = 2*(e+d+l)-t := by
    omega
  rw [h.left _ ht',h.right _ hv,ha]
  simp only [stock,ray,L,Nat.mul_add_mod_self_left]
  split <;> simp [a,d,e,f,l]

end DigitCover.Ribbon.Rig
namespace DigitCover.Ribbon.Beam

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} {x y i j k t b : ℕ} {p : Mesh}

def ahead (p : Mesh) (x t : ℕ) := (x+t) % p.b
def prev (p : Mesh) (y t : ℕ) := (y+p.b-t) % p.b

theorem mod_pair {x : ℕ} (h : x < 2*b) : x % b = x ∨ x % b + b = x := by
  rcases lt_or_ge x b with hh|hh
  · left; exact Nat.mod_eq_of_lt hh
  right
  rw [Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt (by omega)]
  omega

theorem valid_joint (hm : p.m ≤ p.b) (hx : x < p.m) (hy : y < p.m)
    (ht : t < p.b) (hi : i = ahead p x t) (hj : j = prev p y t)
    (hk : k = (t+2*L p x y) % p.b) :
    (i < p.m ∧ j < p.m ∧ x+y = i+j ∧ x % 2 = i % 2) ↔
      k < count p x y ∧ k % 2 = 0 := by
  have hia : i < p.b := by rw [hi,ahead]; exact Nat.mod_lt _ (by omega)
  have hka : k < p.b := by rw [hk]; exact Nat.mod_lt _ (by omega)
  have ha : i = x+t ∨ i+p.b=x+t := by rw [hi]; exact mod_pair (by omega)
  have hja : j < p.b := by rw [hj,prev]; exact Nat.mod_lt _ (by omega)
  have hb : j = y+p.b-t ∨ j+p.b=y+p.b-t := by rw [hj]; exact mod_pair (by omega)
  have hl : L p x y ≤ x/2 := min_le_left .. 
  have hc : k = t+2*L p x y ∨ k+p.b=t+2*L p x y := by rw [hk]; exact mod_pair (by omega)
  unfold count L U at *
  omega

theorem joint_lag (hm : p.m ≤ p.b) (hx : x < p.m) (hy : y < p.m)
    (ht : t < p.b) (hi : i = ahead p x t)
    (hk : k = (t+2*L p x y) % p.b) (hc : k < count p x y) :
    i+2*L p x y = x+k ∧ (x=i ↔ t=0) := by
  have hia : i < p.b := by rw [hi,ahead]; exact Nat.mod_lt _ (by omega)
  have hka : k < p.b := by rw [hk]; exact Nat.mod_lt _ (by omega)
  have ha : i = x+t ∨ i+p.b=x+t := by rw [hi]; exact mod_pair (by omega)
  have hl : L p x y ≤ x/2 := min_le_left ..
  have hh : k = t+2*L p x y ∨ k+p.b=t+2*L p x y := by rw [hk]; exact mod_pair (by omega)
  unfold count L U at *
  omega

theorem stock_panel (hx : x < p.m) (hy : y < p.m) (hi : i < p.m) (hj : j < p.m)
    (hs : x+y = i+j) (he : k % 2 = 0) (ht : i + 2*L p x y = x+k) :
    stock p x y k = p.panel x y i j := by
  unfold stock Mesh.panel
  dsimp only
  rw [ray,if_pos he]
  unfold L at *
  congr 2
  all_goals congr 1
  all_goals first | omega | congr 1 <;> omega

theorem slab_bill (hm : p.m ≤ p.b) (hx : x < p.m) (hy : y < p.m) (ht : t < p.b) :
    slab p x y ((t+2*L p x y) % p.b) + (if 0=t then p.flat x y else 0) =
      p.bill x y (ahead p x t) (prev p y t) := by
  generalize hi : ahead p x t = i
  generalize hj : prev p y t = j
  generalize hk : (t+2*L p x y) % p.b = k
  have hh := valid_joint hm hx hy ht hi.symm hj.symm hk.symm
  rw [Mesh.bill]
  simp only [hx,hy,true_and,hh]
  by_cases hc : k < count p x y
  · have hl := joint_lag hm hx hy ht hi.symm hk.symm hc
    simp only [slab,hc,↓reduceIte,true_and,hl.2,eq_comm (a:=0)]
    by_cases he : k % 2 = 0
    · obtain ⟨ha,hb,hs,_⟩ := hh.mpr ⟨hc,he⟩
      rw [if_pos he,stock_panel hx hy ha hb hs he hl.1]
    · have h₀ : t ≠ 0 := by
        intro h
        subst t
        unfold L at *
        rw [zero_add,Nat.mod_eq_of_lt (by omega)] at hk
        omega
      simp [stock,ray,he,h₀]
  · have h₀ : t ≠ 0 := by
      intro h
      subst t
      unfold count L U at *
      rw [zero_add,Nat.mod_eq_of_lt (by omega)] at hk
      omega
    simp [slab,hc,h₀.symm]

theorem band_eq (h : Edges r) (hm : r.p.m ≤ r.p.b) (hb : 0 < r.p.b) (x y : ℕ) :
    r.band x y = spool r.p.b (fun t => r.p.bill x y (ahead r.p x t) (prev r.p y t)) := by
  by_cases hh : x<r.p.m ∧ y<r.p.m
  · obtain ⟨hx,hy⟩ := hh
    have hw : count r.p x y ≤ r.p.b := by unfold count L U; omega
    have hl : 2*L r.p x y ≤ r.p.b := by unfold L; omega
    have he := board_eq h hx hy
    dsimp only [L,U] at he
    simp only [band,hx,hy,and_self,↓reduceIte,he]
    have ha : spool (count r.p x y) (stock r.p x y) = spool r.p.b (slab r.p x y) :=
      extend_spool hw _
    unfold L at hl
    rw [ha,rotate hl (fun _ _ => slab_lt ..)]
    have hz : r.p.flat x y = spool r.p.b (fun t => if 0=t then r.p.flat x y else 0) := by
      simpa only [pow_zero,mul_one] using singleton hb (r.p.flat x y)
    rw [hz,spool_add]
    exact spool_same fun _ ht => slab_bill hm hx hy ht
  simp [band,hh,Mesh.bill,←and_assoc,spool_sum]

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Beam
open Finset

variable {d n l t : ℕ} {f g : ℕ → ℕ}

def roll (d n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, 2^(d*i)*f i

theorem roll_head (d n : ℕ) (f : ℕ → ℕ) :
    roll d (n+1) f = f 0 + 2^d*roll d n (fun i => f (i+1)) := by
  simp only [roll,sum_range_succ',mul_zero,pow_zero,one_mul,mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mul_add,mul_one,add_comm (d*i),pow_add,mul_assoc]

theorem roll_part (d n t x : ℕ) :
    x / 2^(d*t) % 2^(d*n) = roll d n (fun i => part d (t+i) x) := by
  induction n generalizing t with
  | zero => simp [roll,Nat.mod_one]
  | succ n ih =>
    rw [roll_head,mul_add d n,mul_one,add_comm (d*n),pow_add,Nat.mod_mul,
      Nat.div_div_eq_div_mul,←pow_add,← show d*(t+1)=d*t+d by ring,ih]
    simp only [part_eq,add_zero,add_assoc,add_comm 1]

theorem part_roll (hf : ∀ i < n, f i < 2^d) (ht : t < n) :
    part d t (roll d n f) = f t := by
  induction n generalizing t f with
  | zero => omega
  | succ n ih =>
    have hh := hf 0 (by omega)
    rw [roll_head,part_eq]
    cases t with
    | zero => rw [mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
    | succ t =>
      rw [mul_add,mul_one,add_comm (d*t),pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hh,zero_add]
      exact (part_eq ..).symm.trans (ih (f:=fun i => f (i+1))
        (fun i hi => hf _ (by omega)) (by omega))

def diag (l : ℕ) (f g : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ range l, ∑ j ∈ range l, if t = i+j then f i*g j else 0

theorem diag_mul (d l : ℕ) (f g : ℕ → ℕ) :
    roll d l f * roll d l g = roll d (l+l) (diag l f g) := by
  simp only [roll,diag,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  rw [sum_comm (s:=range (l+l)) (t:=range l)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=range (l+l)) (t:=range l)]
  apply sum_congr rfl
  intro j hj
  have h : i+j < l+l := Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj)
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_range,h,↓reduceIte,mul_add d,pow_add]
  ring

theorem diag_lt (hl : l ≤ 100) (hf : ∀ i < l, f i ≤ unit)
    (hg : ∀ i < l, g i ≤ unit) (t : ℕ) : diag l f g t < 2^80 := by
  have hh : diag l f g t ≤ ∑ _ ∈ range l, ∑ _ ∈ range l, unit*unit := by
    unfold diag
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    split
    · exact Nat.mul_le_mul (hf _ (mem_range.mp hi)) (hg _ (mem_range.mp hj))
    exact Nat.zero_le _
  simp only [sum_const,card_range,smul_eq_mul] at hh
  exact hh.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul hl (Nat.mul_le_mul_right _ hl)) (by decide))

theorem diag_pay (hl : 0 < l) (hs : l ≤ 100) (hf : ∀ i < l, f i ≤ unit)
    (hg : ∀ i < l, g i ≤ unit) :
    part 80 (l-1) (roll 80 l f * roll 80 l g) =
      ∑ i ∈ range l, f i * g (l-1-i) := by
  rw [diag_mul,part_roll (fun _ _ => diag_lt hs hf hg _) (by omega),diag]
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  rw [sum_eq_single_of_mem (l-1-i) (mem_range.mpr (by omega))
    (fun j hj hn => by rw [if_neg (by omega)])]
  rw [if_pos (by omega)]

end DigitCover.Ribbon.Beam
namespace DigitCover.Ribbon.Tier
open Beam Finset
variable {l m : ℕ} {w : Tier}

def bit (w : Tier) (x i : ℕ) := part 80 (x/2+i) (w.chord x)
def Max (w : Tier) (m l : ℕ) := ∀ x < m, ∀ i < l, w.bit x i ≤ unit

theorem span_eq (w : Tier) (l x : ℕ) : w.span l x = roll 80 l (w.bit x) := by
  rw [span,Nat.shiftRight_eq_div_pow,roll_part]
  rfl

def charge (w : Tier) (l m x y : ℕ) :=
  ∑ i ∈ range l, w.bit x i * w.bit (m-1-y) (l-1-i)

theorem overlap_eq (hl : 0 < l) (hs : l ≤ 100) (hw : w.Max m l)
    {x y : ℕ} (hx : x < m) (hy : y < m) :
    w.overlap l m x y = w.charge l m x y * w.cost / (unit*m*w.d) := by
  rw [overlap,span_eq,span_eq,diag_pay hl hs (hw _ hx) (hw _ (by omega))]
  rfl

theorem overlap_le (hl : 0 < l) (hs : l ≤ 100) (hm : l ≤ m)
    (hw : w.Max m l) (hc : w.cost ≤ 21*w.d) (hd : 0 < w.d)
    {x y : ℕ} (hx : x < m) (hy : y < m) :
    w.overlap l m x y ≤ 21*unit := by
  have hh : w.charge l m x y ≤ m*(unit*unit) := by
    calc
      _ ≤ ∑ _ ∈ range l, unit*unit := by
        apply sum_le_sum
        intro i hi
        exact Nat.mul_le_mul (hw _ hx _ (mem_range.mp hi)) (hw _ (by omega) _ (by omega))
      _ = l*(unit*unit) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  rw [overlap_eq hl hs hw hx hy]
  have ha : 0 < unit := by decide
  apply Nat.div_le_of_le_mul
  exact (Nat.mul_le_mul hh hc).trans_eq (by ring)

end DigitCover.Ribbon.Tier
namespace DigitCover.Ribbon.Beam

end DigitCover.Ribbon.Beam

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} {p : Mesh} {x y i j k t : ℕ}

def fee (p : Mesh) (t : ℕ) := part 32 (min t (p.b-t)) p.gains

structure Data (r : Rig) : Prop extends Edges r where
  bpos : 101 ≤ r.p.b
  bcap : r.p.b ≤ 163
  mpos : 99 ≤ r.p.m
  mcap : r.p.m ≤ r.p.b
  odd : r.p.b+1=2*r.p.n
  fees : r.fees = spool r.p.b (fee r.p)
  lo : r.p.lo.Max r.p.m ((r.p.m+1)/2)
  hi : r.p.hi.Max r.p.m (r.p.m/2)
  loc : r.p.lo.cost ≤ 21*r.p.lo.d
  hic : r.p.hi.cost ≤ 21*r.p.hi.d
  lod : 0 < r.p.lo.d
  hid : 0 < r.p.hi.d

theorem Data.nbound (h : Data r) : r.p.n ≤ r.p.b ∧ r.p.n ≤ 100 := by
  have := h.bpos; have := h.bcap; have := h.odd; omega

theorem Data.flat_le (h : Data r) (hx : x < r.p.m) (hy : y < r.p.m) :
    r.p.flat x y ≤ 42*unit := by
  have := h.mpos; have := h.mcap; have := h.bcap
  apply (Nat.add_le_add (Tier.overlap_le (by omega) (by omega) (by omega) h.lo h.loc h.lod hx hy)
    (Tier.overlap_le (by omega) (by omega) (by omega) h.hi h.hic h.hid hx hy)).trans
  omega

theorem Data.bill_le (h : Data r) (x y i j : ℕ) : r.p.bill x y i j ≤ 46*unit := by
  unfold Mesh.bill
  split
  · rename_i hi
    have ht := h.flat_le hi.1 hi.2.1
    have hh (a b c d : ℕ) : part 32 a r.p.up + part 32 b r.p.up + part 32 c r.p.dn +
        part 32 d r.p.dn ≤ 4*unit := by
      unfold unit
      have := part_lt 32 a r.p.up;have := part_lt 32 b r.p.up
      have := part_lt 32 c r.p.dn;have := part_lt 32 d r.p.dn
      omega
    have hw : r.p.panel x y i j ≤ 4*unit := hh ..
    split <;> omega
  exact Nat.zero_le _

def amount (r : Rig) (x y t : ℕ) :=
  r.p.bill x y (ahead r.p x t) (prev r.p y t) + 4096 * r.debt x y t

def cell (r : Rig) (x y t : ℕ) :=
  pad + 28*unit + fee r.p t - r.amount x y t

theorem Data.cost (h : Data r) (x y t : ℕ) : r.amount x y t ≤ 1024*unit := by
  have hd := r.debt_lt x y t
  unfold amount
  have ht := h.bill_le x y (ahead r.p x t) (prev r.p y t)
  unfold unit at ht ⊢
  omega

theorem Data.bounds (h : Data r) (x y t : ℕ) :
    pad/2 ≤ r.cell x y t ∧ r.cell x y t ≤ 2*pad := by
  have hf : fee r.p t < 2^32 := part_lt ..
  have hc := h.cost x y t
  unfold cell unit pad
  unfold unit at hc
  omega


theorem Data.raw_eq (h : Data r) (x y : ℕ) :
    r.raw x y (r.cross x y 0) (r.cross x y 1) (r.cross x y 2) (r.cross y x 0) (r.cross y x 1) (r.cross y x 2) =
    spool r.p.b (r.cell x y) := by
  have ha := h.bpos
  rw [raw,h.fees,tiles_mul,band_eq h.toEdges h.mcap (by omega),
    glue_cross (by have := h.bcap;have :=h.odd;omega) h.odd,spool_mul,spool_add,spool_add]
  apply spool_sub
  intro t ht
  have hc := h.cost x y t
  unfold amount unit at hc
  unfold unit pad
  omega

def index1 (p : Mesh) (u v : ℕ) := ((p.b-u) % p.b + v) % p.b
def index2 (p : Mesh) (u v : ℕ) := (u+v) % p.b

def page (r : Rig) (s u v : ℕ) :=
  let x := r.p.tap s u
  let y := r.p.opp s x
  r.cell x y (index1 r.p u v) + r.cell y x (index2 r.p u v) - (if u=v then 1600 else 0)

theorem Data.row_eq (h : Data r) (s u : ℕ) (hu : u < r.p.n) :
    r.row s u = spool r.p.n (r.page s u) := by
  have hn := h.nbound.1
  have ht (x y t : ℕ) (_ : t < r.p.b) : r.cell x y t < base :=
    lt_of_le_of_lt (h.bounds x y t).2 (by decide)
  simp only [row,rowBase,h.raw_eq]
  rw [pick_spool (Nat.mod_lt _ (show 0 < r.p.b by omega)).le hn (ht _ _),
    pick_spool (hu.le.trans hn) hn (ht _ _),singleton hu 1600,spool_add]
  apply spool_sub
  intro t _
  have hh (x y i : ℕ) : 1600 ≤ r.cell x y i :=
    (show 1600 ≤ pad/2 by decide).trans (h.bounds x y i).1
  split
  · exact (hh ..).trans (Nat.le_add_right ..)
  exact Nat.zero_le _

theorem Data.page_bound (h : Data r) (s u v : ℕ) :
    r.page s u v + r.p.n*(2*rim+100) < 2^64 := by
  let p := r.p
  let x := r.p.tap s u
  let y := r.p.opp s x
  have hh := (h.bounds x y (index1 p u v)).2
  have hi := (h.bounds y x (index2 p u v)).2
  have hn := h.nbound.2
  simp only [page,rim]
  unfold pad at hh hi
  dsimp only [x,y,p] at hh hi
  omega

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} {p : Mesh} {x y i j l : ℕ}

theorem bar_eq (hm : p.m ≤ p.b) (hx : x < p.m) :
    bar p x = p.m-1-x := by
  unfold bar
  rw [show p.m-1+p.b-x = p.b+(p.m-1-x) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem bar_lt (hm : p.m ≤ p.b) (hx : x < p.b) : bar p x < p.m ↔ x < p.m := by
  by_cases hz : p.m = 0
  · simp [hz]
  by_cases h : x < p.m
  · rw [bar_eq hm h];omega
  unfold bar
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def Mirror (w : Tier) (m l : ℕ) :=
  ∀ x < m, ∀ i < l, w.bit (m-1-x) (l-1-i) = w.bit x i

theorem sum_other {α : Type} [AddCommMonoid α] (l : ℕ) (f : ℕ → α) :
    ∑ i ∈ range l, f (l-1-i) = ∑ i ∈ range l, f i := by
  rw [← sum_range_reflect f l]

variable {w : Tier} {m : ℕ}
theorem charge_sym (h : Mirror w m l) (hx : x < m) (hy : y < m) :
    w.charge l m x y = w.charge l m y x := by
  apply sum_congr rfl
  intro i hi
  rw [h x hx i (mem_range.mp hi),h y hy i (mem_range.mp hi),mul_comm]

theorem charge_bar (h : Mirror w m l) (hx : x < m) (hy : y < m) :
    w.charge l m (m-1-x) (m-1-y) = w.charge l m x y := by
  unfold Tier.charge
  rw [← sum_other l (fun i => w.bit (m-1-x) i*w.bit (m-1-(m-1-y)) (l-1-i))]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [h x hx i hi',h y hy i hi',show m-1-(m-1-y)=y by omega,show l-1-(l-1-i)=i by omega]

structure Glass (r : Rig) : Prop extends Data r where
  mlo : Mirror r.p.lo r.p.m ((r.p.m+1)/2)
  mhi : Mirror r.p.hi r.p.m (r.p.m/2)

theorem Glass.flat_sym (h : Glass r) (hx : x < r.p.m) (hy : y < r.p.m) :
    r.p.flat x y = r.p.flat y x := by
  have := h.bcap;have := h.mpos; have := h.mcap
  unfold Mesh.flat
  rw [Tier.overlap_eq (by omega) (by omega) h.lo hx hy,Tier.overlap_eq (by omega) (by omega) h.hi hx hy,
    Tier.overlap_eq (by omega) (by omega) h.lo hy hx,Tier.overlap_eq (by omega) (by omega) h.hi hy hx,
    charge_sym h.mlo hx hy,charge_sym h.mhi hx hy]

theorem Glass.flat_bar (h : Glass r) (hx : x < r.p.m) (hy : y < r.p.m) :
    r.p.flat (r.p.m-1-x) (r.p.m-1-y) = r.p.flat x y := by
  have := h.bcap;have := h.mpos; have := h.mcap
  have hx' : r.p.m-1-x < r.p.m := by omega
  have hy' : r.p.m-1-y < r.p.m := by omega
  unfold Mesh.flat
  rw [Tier.overlap_eq (by omega) (by omega) h.lo hx' hy',Tier.overlap_eq (by omega) (by omega) h.hi hx' hy',
    Tier.overlap_eq (by omega) (by omega) h.lo hx hy,Tier.overlap_eq (by omega) (by omega) h.hi hx hy,
    charge_bar h.mlo hx hy,charge_bar h.mhi hx hy]

theorem bill_flip (p : Mesh) (x y i j : ℕ) :
    p.bill x y i j = p.bill i j x y := by
  unfold Mesh.bill
  split_ifs <;> try omega
  all_goals
    have he : p.panel x y i j = p.panel i j x y := by
      simp only [Mesh.panel,add_comm (x/2) (i/2),add_comm (y/2) (j/2),
        Nat.add_comm ((p.m-1-x)/2) ((p.m-1-i)/2),add_comm ((p.m-1-y)/2) ((p.m-1-j)/2)]
    first | exact congrArg (·+0) he | (have : y=j := (by omega); subst j; subst i; rfl)

theorem Glass.bill_sym (h : Glass r) (x y i j : ℕ) :
    r.p.bill x y i j = r.p.bill y x j i := by
  have he : r.p.panel x y i j = r.p.panel y x j i := by
    simp only [Mesh.panel,add_comm (y/2+j/2),add_comm ((r.p.m-1-y)/2+(r.p.m-1-j)/2)]
    ring
  unfold Mesh.bill
  split_ifs <;> try omega
  all_goals rw [h.flat_sym (by omega) (by omega),he]

theorem Glass.bill_bar (h : Glass r) (hx : x < r.p.b) (hy : y < r.p.b)
    (hi : i < r.p.b) (hj : j < r.p.b) :
    r.p.bill (bar r.p x) (bar r.p y) (bar r.p i) (bar r.p j) = r.p.bill x y i j := by
  have hm := h.mcap
  by_cases h₀ : x < r.p.m ∧ y < r.p.m ∧ i < r.p.m ∧ j < r.p.m
  · obtain ⟨ha,hb,hc,hd⟩ := h₀
    rw [bar_eq hm ha,bar_eq hm hb,bar_eq hm hc,bar_eq hm hd]
    have he : r.p.panel (r.p.m-1-x) (r.p.m-1-y) (r.p.m-1-i) (r.p.m-1-j) = r.p.panel x y i j := by
      simp only [Mesh.panel,show r.p.m-1-(r.p.m-1-x)=x by omega,show r.p.m-1-(r.p.m-1-y)=y by omega,
        show r.p.m-1-(r.p.m-1-i)=i by omega,show r.p.m-1-(r.p.m-1-j)=j by omega]
      ring
    unfold Mesh.bill
    rw [he,h.flat_bar ha hb]
    split_ifs <;> omega
  unfold Mesh.bill
  simp only [bar_lt hm hx,bar_lt hm hy,bar_lt hm hi,bar_lt hm hj]
  split_ifs <;> omega

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} {p : Mesh}

def sign (s i : ℕ) : ℤ := if part 1 i s = 0 then 1 else -1

theorem sign_sq (s i : ℕ) : sign s i * sign s i = 1 := by
  unfold sign; split <;> norm_num

theorem colors_eq (four : Bool) (x s i : ℕ) :
    (colors four x s i - 1024:ℤ) = sign s i * (digits four x i - 1024:ℤ) := by
  have hh := digits_lt four x i
  unfold colors dye sign
  split <;> simp <;> omega

def reflect (p : Mesh) (t x : ℕ) := (p.m-1+p.b+p.b-x-t) % p.b

def Reverses (r : Rig) :=
  ∀ t < r.p.n, ∀ x < r.p.b, ∀ i < 4,
    digits r.four (r.entry (reflect r.p t x) t) i =
      colors r.four (r.entry x t) (part 4 t r.p.signs) i

def center (p : Mesh) : ZMod p.b := ((p.m-1:ℕ) : ZMod p.b)

def axis (p : Mesh) (x : ZMod p.b) := center p - x

def rawZ (r : Rig) (t x : ZMod r.p.b) (i : ℕ) : ℤ :=
  digits r.four (r.entry x.val t.val) i - (1024:ℤ)

def z (r : Rig) (t x : ZMod r.p.b) (i : ℕ) : ℤ :=
  if t.val < r.p.n then r.rawZ t x i else r.rawZ (-t) (x+t) i

def polarity (r : Rig) (t : ZMod r.p.b) (i : ℕ) :=
  sign (part 4 t.val r.p.signs) i

def width0 (p : Mesh) (t : ZMod p.b) : ZMod p.b :=
  if t.val < p.n then t else -t

variable [NeZero r.p.b]

theorem center_reflect (p : Mesh) [NeZero p.b] (t x : ZMod p.b) :
    (axis p x - t).val = reflect p t.val x.val := by
  have := x.val_lt; have := t.val_lt
  rw [reflect,←ZMod.val_natCast,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  simp only [Nat.cast_add,ZMod.natCast_self,ZMod.natCast_zmod_val,add_zero,axis,center]

theorem center_axis (p : Mesh) [NeZero p.b] (x : ZMod p.b) :
    (axis p x).val = bar p x.val := by
  have := x.val_lt
  rw [bar,← ZMod.val_natCast,Nat.cast_sub (by omega)]
  simp [axis,center]

theorem axis_axis (p : Mesh) (x : ZMod p.b) : axis p (axis p x) = x := sub_sub_cancel .. 

theorem raw_reflect (h : Reverses r) {t : ZMod r.p.b} (ht : t.val < r.p.n)
    (x : ZMod r.p.b) {i : ℕ} (hi : i < 4) :
    r.rawZ t (axis r.p x - t) i = r.polarity t i * r.rawZ t x i := by
  rw [rawZ,center_reflect,h t.val ht _ x.val_lt _ hi,colors_eq];rfl

theorem lower (h : Data r) {t : ZMod r.p.b} (ht : ¬ t.val < r.p.n) :
    (-t).val < r.p.n := by
  have hh := h.odd
  have : NeZero t := ⟨by intro h₀; subst t; simp at ht; omega⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem upper (h : Data r) {t : ZMod r.p.b} (ht : t.val < r.p.n) (ht' : t ≠ 0) :
    ¬ (-t).val < r.p.n := by
  have hh := h.odd
  have : NeZero t := ⟨ht'⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem z_rev (h : Data r) (t x : ZMod r.p.b) (i : ℕ) :
    r.z (-t) (x+t) i = r.z t x i := by
  by_cases ht : t.val < r.p.n
  · by_cases he : t=0
    · subst t; simp
    simp only [z,ht,upper h ht he,↓reduceIte,neg_neg,add_neg_cancel_right]
  simp only [z,ht,lower h ht,↓reduceIte]

theorem z_axis (h : Data r) (hr : Reverses r) (t x : ZMod r.p.b)
    {i : ℕ} (hi : i < 4) :
    r.z (-t) (axis r.p x) i =
      r.polarity (width0 r.p t) i * r.z t x i := by
  by_cases ht : t.val < r.p.n
  · have he := z_rev h t (axis r.p x - t) i
    rw [sub_add_cancel] at he
    rw [he,width0,if_pos ht,z,z,if_pos ht,if_pos ht,raw_reflect hr ht _ hi]
  simp only [width0,z,ht,lower h ht,↓reduceIte]
  have he := raw_reflect hr (lower h ht) (x+t) hi
  rw [show axis r.p (x+t) - -t = axis r.p x by unfold axis; abel] at he
  exact he

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} [NeZero r.p.b]

structure Checked (r : Rig) : Prop extends Glass r where
  rev : Reverses r
  ok : RangeTest r r.p.n

def bond (r : Rig) (t x y : ZMod r.p.b) :=
  ∑ i ∈ range 4, r.z t x i * r.z (-t) y i

theorem bond_rev (h : Data r) (t x y : ZMod r.p.b) :
    r.bond (-t) (x+t) (y-t) = r.bond t x y := by
  unfold bond
  apply sum_congr rfl
  intro i _
  rw [z_rev h,sub_eq_add_neg,z_rev h]

theorem bond_sym (r : Rig) (t x y : ZMod r.p.b) :
    r.bond (-t) y x = r.bond t x y := by
  simp [bond,mul_comm]

theorem width_neg (h : Data r) (t : ZMod r.p.b) : width0 r.p (-t) = width0 r.p t := by
  by_cases ht : t.val < r.p.n
  · by_cases hz : t=0
    · simp [hz]
    simp only [width0,ht,upper h ht hz,↓reduceIte,neg_neg]
  simp only [width0,ht,lower h ht,↓reduceIte]

theorem bond_axis (h : Checked r) (t x y : ZMod r.p.b) :
    r.bond (-t) (axis r.p x) (axis r.p y) = r.bond t x y := by
  unfold bond
  apply sum_congr rfl
  intro i hi
  rw [z_axis h.toData h.rev _ _ (mem_range.mp hi),z_axis h.toData h.rev (-t) _ (mem_range.mp hi),
    width_neg h.toData,mul_mul_mul_comm,polarity,sign_sq,one_mul]

theorem small_duet (h : Checked r) {t : ZMod r.p.b} (ht : t.val < r.p.n) (x y : ZMod r.p.b) :
    (r.duet x.val y.val t.val : ℤ) = 7*2^22 + r.bond t x y := by
  rw [duet,meet_spec,bond]
  congr 1
  apply sum_congr rfl
  intro i hi
  have he := z_axis h.toData h.rev t (axis r.p y) (mem_range.mp hi)
  rw [axis_axis,width0,if_pos ht] at he
  rw [colors_eq,he,z,if_pos ht,z,if_pos ht,rawZ,rawZ,center_axis]
  rfl

theorem debt_spec (h : Checked r) (t x y : ZMod r.p.b) :
    (r.debt x.val y.val t.val : ℤ) = 7*2^22 + r.bond t x y := by
  by_cases ht : t.val < r.p.n
  · rw [debt,if_pos ht,small_duet h ht]
  have hh := h.odd
  have : NeZero t := ⟨by intro hz; subst t; simp at ht;omega⟩
  rw [debt,if_neg ht,← ZMod.val_neg_of_ne_zero,small_duet h (lower h.toData ht),bond_sym]

theorem ahead_cast (p : Mesh) [NeZero p.b] (x t : ZMod p.b) :
    ahead p x.val t.val = (x+t).val := (ZMod.val_add x t).symm

theorem prev_cast (p : Mesh) [NeZero p.b] (x t : ZMod p.b) :
    prev p x.val t.val = (x-t).val := by
  have := t.val_lt
  rw [prev,← ZMod.val_natCast,Nat.cast_sub (by omega)]
  simp

def stamp (r : Rig) (t x y : ZMod r.p.b) : ℤ :=
  (fee r.p t.val:ℤ) - r.p.bill x.val y.val (x+t).val (y-t).val - 4096*r.bond t x y

theorem fee_rev (p : Mesh) [NeZero p.b] (t : ZMod p.b) : fee p (-t).val = fee p t.val := by
  by_cases ht : t=0
  · simp [ht]
  have := t.val_lt
  have : NeZero t := ⟨ht⟩
  rw [fee,fee,ZMod.val_neg_of_ne_zero,Nat.sub_sub_self t.val_lt.le,min_comm]

theorem stamp_rev (h : Data r) (t x y : ZMod r.p.b) :
    r.stamp (-t) (x+t) (y-t) = r.stamp t x y := by
  rw [stamp,stamp,bond_rev h,fee_rev,add_neg_cancel_right,sub_neg_eq_add,sub_add_cancel,bill_flip]

theorem stamp_sym (h : Glass r) (t x y : ZMod r.p.b) :
    r.stamp (-t) y x = r.stamp t x y := by
  rw [stamp,stamp,bond_sym,fee_rev,h.bill_sym,sub_neg_eq_add,sub_eq_add_neg y t]

theorem stamp_axis (h : Checked r) (t x y : ZMod r.p.b) :
    r.stamp (-t) (axis r.p x) (axis r.p y) = r.stamp t x y := by
  have he : axis r.p x + -t = axis r.p (x+t) := by unfold axis; abel
  have hf : axis r.p y - -t = axis r.p (y-t) := by unfold axis; abel
  rw [stamp,stamp,bond_axis h,fee_rev,he,hf]
  simp only [center_axis,h.toGlass.bill_bar x.val_lt y.val_lt (x+t).val_lt (y-t).val_lt]

theorem stamp_eq (h : Checked r) (t x y : ZMod r.p.b) :
    (r.cell x.val y.val t.val : ℤ) = pad + r.stamp t x y := by
  have hh := h.toData.cost x.val y.val t.val
  have he : r.amount x.val y.val t.val ≤ pad + 28*unit + fee r.p t.val := by
    unfold unit at hh
    unfold unit pad
    omega
  rw [cell,Int.ofNat_sub he,amount,ahead_cast,prev_cast,stamp]
  push_cast
  rw [debt_spec h,unit]
  push_cast
  ring

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} [NeZero r.p.b]

def centerPt (p : Mesh) (s : ZMod p.b) := s*p.n

theorem two_n (h : Data r) : (r.p.n : ZMod r.p.b) + r.p.n = 1 := by
  rw [←Nat.cast_add,←two_mul,←h.odd,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

theorem twice (h : Data r) (s : ZMod r.p.b) :
    centerPt r.p s + centerPt r.p s = s := by rw [centerPt,←mul_add,two_n h,mul_one]

theorem tap_eq (p : Mesh) [NeZero p.b] (s u : ℕ) :
    p.tap s u = (centerPt p s + u).val := by
  rw [Mesh.tap,← ZMod.val_natCast,Nat.cast_add,Nat.cast_mul,centerPt]

theorem opp_eq (h : Data r) (s u : ℕ) (hs : s < r.p.b) :
    r.p.opp s (r.p.tap s u) = (centerPt r.p s - u).val := by
  have hv := prev_cast r.p s (centerPt r.p s + u)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hs,←tap_eq] at hv
  rw [Mesh.opp,←prev,hv]
  congr 1
  have hh := twice h s
  linear_combination -hh

theorem i_one (h : Data r) (u v : ℕ) (hu : u < r.p.n) :
    index1 r.p u v = ((v:ZMod r.p.b)-u).val := by
  have hb := h.nbound.1
  rw [index1,← ZMod.val_natCast,Nat.cast_add,←ZMod.val_natCast,ZMod.natCast_zmod_val,
    Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,add_comm,sub_eq_add_neg]

theorem i_two (p : Mesh) (u v : ℕ) :
    index2 p u v = ((v:ZMod p.b) - -u).val := by
  rw [index2,←ZMod.val_natCast,Nat.cast_add,add_comm,sub_neg_eq_add]

def tile (r : Rig) (s u v : ZMod r.p.b) :=
  r.stamp (v-u) (centerPt r.p s+u) (centerPt r.p s-u)

theorem tile_swap (h : Data r) (s u v : ZMod r.p.b) : r.tile s u v = r.tile s v u := by
  rw [tile,tile,←stamp_rev h,neg_sub,show centerPt r.p s+u+(v-u)=centerPt r.p s+v by abel,
    show centerPt r.p s-u-(v-u)=centerPt r.p s-v by abel]

theorem tile_neg (h : Glass r) (s u v : ZMod r.p.b) : r.tile s (-u) (-v) = r.tile s u v := by
  rw [tile,tile,show -v - -u = -(v-u) by abel,sub_neg_eq_add,←sub_eq_add_neg,stamp_sym h]

theorem page_eq (h : Checked r) {s u : ℕ} (hs : s < r.p.b) (hu : u < r.p.n) (v : ℕ) :
    (r.page s u v : ℤ) =
      2*pad + (r.tile s u v + r.tile s (-u) v) - if u=v then 1600 else 0 := by
  have hh : (if u = v then 1600 else 0) ≤
      r.cell (r.p.tap s u) (r.p.opp s (r.p.tap s u)) (index1 r.p u v) +
      r.cell (r.p.opp s (r.p.tap s u)) (r.p.tap s u) (index2 r.p u v) := by
    split
    · exact (show 1600 ≤ pad/2 by decide).trans ((h.toData.bounds ..).1.trans (Nat.le_add_right ..))
    exact Nat.zero_le _
  simp only [page]
  rw [Int.ofNat_sub hh,Nat.cast_add,opp_eq h.toData s u hs,tap_eq,i_one h.toData u v hu,i_two,
    stamp_eq h,stamp_eq h,tile,tile,sub_neg_eq_add,← sub_eq_add_neg]
  split <;> push_cast <;> ring

theorem page_limits (h : Checked r) {s : ℕ} (hs : s < r.p.b) : Limits r.p.n (r.page s) := by
  refine ⟨fun _ _ _ _ => h.toData.page_bound ..,?_⟩
  intro u hu v hv
  rw [← Int.ofNat_inj,page_eq h hs hu,page_eq h hs hv,tile_swap h.toData _ (u:ZMod r.p.b),
    tile_swap h.toData _ (-(u:ZMod r.p.b)),←tile_neg h.toGlass _ (v:ZMod r.p.b) (-u),
    neg_neg]
  simp only [eq_comm (a:=u)]

theorem lines_eq {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i = g i) : lines n f = lines n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [lines,lines,hf 0 n.zero_lt_succ,ih (g:=fun i => g (i+1))
      (fun _ hi => hf _ (Nat.succ_lt_succ hi))]

theorem good_page (h : Checked r) {s : ℕ} (hs : s < r.p.b) (hp : r.pass s = true) :
    Good r.p.n (lift (2*pad) (r.page s)) := by
  apply audit_ok h.toData.nbound.2 (page_limits h hs)
  rw [book,← lines_eq (f:=r.row s) (g:=fun u => spool r.p.n (r.page s u))
    (fun _ hu => h.toData.row_eq s _ hu)]
  rw [pass,Bool.and_eq_true] at hp
  exact hp.1

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} [NeZero r.p.b]

def leaf (r : Rig) (s u v : ℕ) :=
  let x := r.p.tap s u
  let y := r.p.opp s x
  (r.cell x y (index1 r.p u v) + 2*pad + (if u=0 then if v=0 then unit else 0 else 0)) -
    (r.cell y x (index2 r.p u v) + (if u=v then 1600 else 0))

theorem Data.leaf_safe (h : Data r) (x y i j u v : ℕ) :
    r.cell y x j + (if u=v then 1600 else 0) ≤
      r.cell x y i + 2*pad + (if u=0 then if v=0 then unit else 0 else 0) := by
  have hh := (h.bounds x y i).1
  have ht := (h.bounds y x j).2
  unfold pad at *
  split_ifs <;> omega

theorem Data.leaf_bound (h : Data r) (s u v : ℕ) :
    r.leaf s u v + r.p.n*(2*rim+100) < 2^64 := by
  let x := r.p.tap s u
  let y := r.p.opp s x
  have hh := (h.bounds x y (index1 r.p u v)).2
  have hn := h.nbound.2
  simp only [leaf,rim,pad,unit]
  unfold pad at hh
  dsimp only [x,y] at hh
  split_ifs <;> omega


theorem Data.minus_eq (h : Data r) (s u : ℕ) (hu : u < r.p.n) :
    r.minus s u = spool r.p.n (r.leaf s u) := by
  have hn := h.nbound.1
  have ht (x y t : ℕ) (_ : t < r.p.b) : r.cell x y t < base :=
    lt_of_le_of_lt (h.bounds x y t).2 (by decide)
  have hc : (if u=0 then unit else 0) =
      spool r.p.n (fun t => if u=0 then if t=0 then unit else 0 else 0) := by
    by_cases he : u=0
    · simpa [he,eq_comm] using singleton (show 0 < r.p.n by omega) unit
    simp [he,spool_sum]
  simp only [minus,rowBase,h.raw_eq]
  rw [pick_spool (Nat.mod_lt _ (show 0 < r.p.b by omega)).le hn (ht _ _),
    pick_spool (hu.le.trans hn) hn (ht _ _),singleton hu 1600,hc,mul_comm (2*pad),tiles_mul,
    spool_add,spool_add,spool_add]
  exact spool_sub (fun _ _ => h.leaf_safe ..)


theorem leaf_eq (h : Checked r) {s u : ℕ} (hs : s < r.p.b) (hu : u < r.p.n) (v : ℕ) :
    (r.leaf s u v : ℤ) =
      2*pad + (r.tile s u v - r.tile s (-u) v) +
        (if u=0 then if v=0 then (unit:ℤ) else 0 else 0) - if u=v then 1600 else 0 := by
  simp only [leaf]
  rw [Int.ofNat_sub (h.toData.leaf_safe ..),Nat.cast_add,Nat.cast_add,Nat.cast_add,
    opp_eq h.toData s u hs,tap_eq,i_one h.toData u v hu,i_two,
    stamp_eq h,stamp_eq h,tile,tile,sub_neg_eq_add,← sub_eq_add_neg]
  push_cast
  ring

theorem leaf_limits (h : Checked r) {s : ℕ} (hs : s < r.p.b) : Limits r.p.n (r.leaf s) := by
  refine ⟨fun _ _ _ _ => h.toData.leaf_bound ..,?_⟩
  intro u hu v hv
  rw [← Int.ofNat_inj,leaf_eq h hs hu,leaf_eq h hs hv,tile_swap h.toData _ (u:ZMod r.p.b),
    tile_swap h.toData _ (-(u:ZMod r.p.b)),←tile_neg h.toGlass _ (v:ZMod r.p.b) (-u),neg_neg]
  simp only [eq_comm (a:=u) (b:=v)]
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [hu,hv]

theorem good_leaf (h : Checked r) {s : ℕ} (hs : s < r.p.b) (hp : r.pass s = true) :
    Good r.p.n (lift (2*pad) (r.leaf s)) := by
  apply audit_ok h.toData.nbound.2 (leaf_limits h hs)
  rw [book,← lines_eq (f:=r.minus s) (g:=fun u => spool r.p.n (r.leaf s u))
    (fun _ hu => h.toData.minus_eq s _ hu)]
  rw [pass,Bool.and_eq_true] at hp
  exact hp.2

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {b n : ℕ}

theorem cyclic_sum {α : Type} [AddCommMonoid α] [NeZero b] (f : ZMod b → α) :
    (∑ x : ZMod b, f x) = ∑ i ∈ range b, f (i:ZMod b) := by
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod b))
  · simp
  · intro i hi j hj he
    have ht := congrArg ZMod.val he
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] at ht
  · exact fun x _ => ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
  · simp

def multi (i : ℕ) : ℝ := if i=0 then 1 else 2

theorem half_sum [NeZero b] (hb : b+1=2*n) (f : ZMod b → ℝ)
    (he : ∀ x, f (-x) = f x) :
    (∑ x, f x) = ∑ i ∈ range n, multi i * f i := by
  cases n with
  | zero => omega
  | succ n =>
    have h₀ : b = n+1+n := by omega
    rw [cyclic_sum]
    conv_lhs => arg 1; rw [h₀]
    rw [sum_range_add,sum_range_succ',sum_range_succ' (n:=n) (f:=fun i => multi i * f i)]
    have h1 : (∑ x ∈ range n, f ((↑(n+1+x:ℕ)):ZMod b)) =
        ∑ i ∈ range n, f ((↑(i+1:ℕ)):ZMod b) := by
      rw [←sum_other n (fun i => f ((↑(n+1+i:ℕ)):ZMod b))]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      have hv : (↑(n+1+(n-1-i):ℕ):ZMod b) = -(↑(i+1:ℕ):ZMod b) := by
        rw [eq_neg_iff_add_eq_zero,←Nat.cast_add,show n+1+(n-1-i)+(i+1)=b by omega,ZMod.natCast_self]
      rw [hv,he]
    simp only [h1,multi,Nat.succ_ne_zero,↓reduceIte,one_mul,←mul_sum]
    ring

theorem folded [NeZero b] (hb : b+1=2*n) (A : ZMod b → ZMod b → ℝ)
    (he : ∀ u v, A (-u) (-v) = A u v)
    (h : Good n (fun i j => A i j + A (-(i:ZMod b)) j)) (f : ZMod b → ℝ)
    (hf : ∀ i, f (-i) = f i) :
    0 ≤ ∑ u, ∑ v, A u v * f u * f v := by
  let B := fun u v => A u v + A (-u) v
  have hu (u v : ZMod b) : B (-u) v = B u v := by simp only [B,neg_neg,add_comm]
  have hv (u v : ZMod b) : B u (-v) = B u v := by
    have hh := he (-u) v
    rw [neg_neg] at hh
    dsimp only [B]
    rw [hh,he,add_comm]
  have h1 : 0 ≤ ∑ u, ∑ v, B u v * f u * f v := by
    rw [half_sum hb _ (fun u => by simp only [hu,hf])]
    refine (h (fun i => multi i * f i)).trans_eq ?_
    apply sum_congr rfl
    intro i hi
    rw [half_sum hb _ (fun v => by simp only [hv,hf]),mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold B
    ring
  simp only [B,add_mul,sum_add_distrib] at h1
  have h2 :
      (∑ u, ∑ v, A (-u) v * f u * f v) = ∑ u, ∑ v, A u v * f u * f v := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod b)) (fun u => ∑ v, A u v * f u * f v)]
    simp only [Equiv.neg_apply,hf]
  rw [h2] at h1
  exact nonneg_of_mul_nonneg_right (by rwa [two_mul]) (by norm_num : (0:ℝ)<2)

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

variable {r : Rig} [NeZero r.p.b]

def opposite (p : Mesh) (s : ZMod p.b) := center p + center p - s

theorem mid_axis (h : Data r) (s : ZMod r.p.b) :
    centerPt r.p (opposite r.p s) = axis r.p (centerPt r.p s) := by
  rw [axis,opposite,centerPt,centerPt,sub_mul,add_mul]
  rw [show center r.p * r.p.n + center r.p * r.p.n = center r.p from twice h _]

theorem tile_axis (h : Checked r) (s u v : ZMod r.p.b) :
    r.tile (opposite r.p s) u v = r.tile s u v := by
  rw [← tile_neg h.toGlass s u v, tile,tile,mid_axis h.toData]
  have h1 : axis r.p (centerPt r.p s) + u = axis r.p (centerPt r.p s + -u) := by unfold axis;abel
  have h2 : axis r.p (centerPt r.p s) - u = axis r.p (centerPt r.p s - -u) := by unfold axis;abel
  rw [h1,h2,show v-u = -(-v - -u) by abel,stamp_axis h]

theorem range_pass (h : Checked r) (s : ZMod r.p.b) (hs : (s - center r.p).val < r.p.n) :
    r.pass s.val = true := by
  have hh := h.ok _ hs
  rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,← center,add_sub_cancel] at hh
  exact hh

theorem leaf_axis (h : Checked r) (s : ZMod r.p.b) {u : ℕ} (hu : u < r.p.n) (v : ℕ) :
    r.leaf (opposite r.p s).val u v = r.leaf s.val u v := by
  rw [← Int.ofNat_inj,leaf_eq h (opposite r.p s).val_lt hu,leaf_eq h s.val_lt hu,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,tile_axis h,tile_axis h]

theorem leaf_any (h : Checked r) (s : ZMod r.p.b) :
    Good r.p.n (lift (2*pad) (r.leaf s.val)) := by
  by_cases hs : (s-center r.p).val < r.p.n
  · exact good_leaf h s.val_lt (range_pass h s hs)
  have ho : (opposite r.p s-center r.p).val < r.p.n := by
    rw [show opposite r.p s - center r.p = -(s-center r.p) by unfold opposite;abel]
    exact lower h.toData hs
  intro f
  refine (good_leaf h (opposite r.p s).val_lt (range_pass h _ ho) f).trans_eq ?_
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v _
  rw [lift,lift,leaf_axis h s (mem_range.mp hu)]


theorem page_axis (h : Checked r) (s : ZMod r.p.b) {u : ℕ} (hu : u < r.p.n) (v : ℕ) :
    r.page (opposite r.p s).val u v = r.page s.val u v := by
  rw [← Int.ofNat_inj,page_eq h (opposite r.p s).val_lt hu,page_eq h s.val_lt hu,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,tile_axis h,tile_axis h]

theorem good_any (h : Checked r) (s : ZMod r.p.b) :
    Good r.p.n (lift (2*pad) (r.page s.val)) := by
  by_cases hs : (s-center r.p).val < r.p.n
  · exact good_page h s.val_lt (range_pass h s hs)
  have ho : (opposite r.p s-center r.p).val < r.p.n := by
    rw [show opposite r.p s - center r.p = -(s-center r.p) by unfold opposite;abel]
    exact lower h.toData hs
  intro f
  refine (good_page h (opposite r.p s).val_lt (range_pass h _ ho) f).trans_eq ?_
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v _
  rw [lift,lift,page_axis h s (mem_range.mp hu)]

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

noncomputable section

variable {r : Rig} [NeZero r.p.b]

def twin (A : ZMod r.p.b → ZMod r.p.b → ℝ) (u v : ZMod r.p.b) :=
  (A u v + A (-u) (-v)) / 2

variable {s : ZMod r.p.b} {A : ZMod r.p.b → ZMod r.p.b → ℝ}
theorem twin_cost (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8)
    (u v : ZMod r.p.b) : |twin (r:=r) A u v - (r.tile s u v:ℝ)| ≤ 8 := by
  have h1 := abs_le.mp (ha u v)
  have h2 := abs_le.mp (ha (-u) (-v))
  rw [tile_neg h.toGlass] at h2
  unfold twin
  rw [abs_le]; constructor <;> linarith

theorem twin_good (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8) :
    Good r.p.n (fun u v => twin (r:=r) A u v + twin (r:=r) A (-u) v) := by
  apply (good_any h s).bound h.toData.nbound.2 (show (0:ℝ) ≤ 16 by norm_num)
  intro u hu v hv
  have he : (r.page s.val u v:ℝ) =
      2*pad + ((r.tile s u v:ℝ) + (r.tile s (-u) v:ℝ)) - if u=v then 1600 else 0 := by
    have hh := congrArg (Int.cast : ℤ → ℝ) (page_eq h s.val_lt hu v)
    rw [ZMod.natCast_zmod_val] at hh
    by_cases hij : u=v <;> simp only [hij,↓reduceIte] at hh ⊢ <;> push_cast at hh <;> exact hh
  rw [lift,he]
  push_cast
  have h1 := abs_le.mp (twin_cost h ha u v)
  have h2 := abs_le.mp (twin_cost h ha (-u) v)
  split <;> rw [abs_le] <;> constructor <;> linarith only [h1,h2]

theorem twin_odd (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8) :
    Good r.p.n (fun u v => twin (r:=r) A u v - twin (r:=r) A (-u) v +
      (if u=0 then if v=0 then (unit:ℝ) else 0 else 0)) := by
  apply (leaf_any h s).bound h.toData.nbound.2 (show (0:ℝ) ≤ 16 by norm_num)
  intro u hu v hv
  have he : (r.leaf s.val u v:ℝ) =
      2*pad + ((r.tile s u v:ℝ) - (r.tile s (-u) v:ℝ)) +
        (if u=0 then if v=0 then (unit:ℝ) else 0 else 0) - if u=v then 1600 else 0 := by
    have hh := congrArg (Int.cast : ℤ → ℝ) (leaf_eq h s.val_lt hu v)
    rw [ZMod.natCast_zmod_val] at hh
    push_cast at hh
    exact hh
  rw [lift,he]
  push_cast
  have h1 := abs_le.mp (twin_cost h ha u v)
  have h2 := abs_le.mp (twin_cost h ha (-u) v)
  by_cases heq : u=v <;> simp only [heq,↓reduceIte] at * <;>
    rw [abs_le] <;> constructor <;> linarith only [h1,h2]

theorem folded_odd {b n : ℕ} [NeZero b] (hb : b+1=2*n) (A : ZMod b → ZMod b → ℝ)
    (he : ∀ u v, A (-u) (-v) = A u v)
    (h : Good n (fun i j => A i j - A (-(i:ZMod b)) j +
      (if i=0 then if j=0 then (unit:ℝ) else 0 else 0))) (f : ZMod b → ℝ)
    (hf : ∀ i, f (-i) = -f i) :
    0 ≤ ∑ u, ∑ v, A u v * f u * f v := by
  let B := fun u v => A u v - A (-u) v
  have hu (u v : ZMod b) : B (-u) v = -B u v := by simp [B]
  have hv (u v : ZMod b) : B u (-v) = -B u v := by
    have hh := he (-u) v
    rw [neg_neg] at hh
    dsimp only [B]
    rw [hh,he,neg_sub]
  have hz : f 0=0 := by have hh := hf 0;rw [neg_zero] at hh;linarith
  have h1 : 0 ≤ ∑ u, ∑ v, B u v * f u * f v := by
    rw [half_sum hb _ (fun u => by simp [hu,hf])]
    refine (h (fun i => multi i * f i)).trans_eq ?_
    apply sum_congr rfl
    intro i hi
    rw [half_sum hb _ (fun v => by simp [hv,hf]),mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hi : i=0
    · simp [hi,hz]
    simp only [ite_eq_right hi,add_zero]
    unfold B
    ring
  simp only [B,sub_mul,sum_sub_distrib] at h1
  have h2 :
      (∑ u, ∑ v, A (-u) v * f u * f v) = -(∑ u, ∑ v, A u v * f u * f v) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod b)) (fun u => ∑ v, A u v * f u * f v)]
    simp only [Equiv.neg_apply,hf,mul_neg,neg_mul,sum_neg_distrib,neg_neg]
  rw [h2] at h1
  linarith only [h1]

theorem twin_high (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8)
    (f : ZMod r.p.b → ℝ) :
    0 ≤ ∑ u, ∑ v, twin (r:=r) A u v * f u * f v := by
  have he (u v) : twin (r:=r) A (-u) (-v) = twin (r:=r) A u v := by simp [twin,add_comm]
  have hp := folded h.odd _ he (twin_good h ha) (fun u => f u + f (-u))
    (fun i => by simp [add_comm])
  have hn := folded_odd h.odd _ he (twin_odd h ha) (fun u => f u - f (-u))
    (fun i => by simp)
  let B := twin (r:=r) A
  have hh : (∑ u, ∑ v, B u v * f (-u) * f (-v)) = ∑ u, ∑ v, B u v * f u * f v := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro u
    apply Fintype.sum_equiv (Equiv.neg _)
    intro v
    simp only [B,Equiv.neg_apply,he]
  have ht : 0 ≤ (∑ u, ∑ v, B u v * f u * f v) + ∑ u, ∑ v, B u v * f (-u) * f (-v) := by
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
    refine (add_nonneg hp hn).trans_eq ?_
    simp only [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only [B]
    ring
  rw [hh] at ht
  linarith only [ht]

open scoped ComplexConjugate
theorem twin_complex (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8)
    (f : ZMod r.p.b → ℂ) :
    0 ≤ ∑ u, ∑ v, twin (r:=r) A u v * (f u * conj (f v)).re := by
  have hr := twin_high h ha (fun u => (f u).re)
  have hi := twin_high h ha (fun u => (f u).im)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,
    mul_add,←mul_assoc,sum_add_distrib]
  exact add_nonneg hr hi

theorem pair_complex (h : Checked r) (ha : ∀ u v, |A u v - (r.tile s u v:ℝ)| ≤ 8)
    (f : ZMod r.p.b → ℂ) :
    0 ≤ (∑ u, ∑ v, A u v * (f u * conj (f v)).re) +
      ∑ u, ∑ v, A u v * (f (-u) * conj (f (-v))).re := by
  have hh := twin_complex h ha f
  have he : (∑ u, ∑ v, A (-u) (-v) * (f u * conj (f v)).re) =
      ∑ u, ∑ v, A u v * (f (-u) * conj (f (-v))).re := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro u
    apply Fintype.sum_equiv (Equiv.neg _)
    intro v
    simp only [Equiv.neg_apply,neg_neg]
  simp only [twin,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,he] at hh
  linarith only [hh]
end
end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

noncomputable section
open scoped ComplexConjugate

variable {r : Rig} [NeZero r.p.b]

def positions (h : Data r) : (ZMod r.p.b × ZMod r.p.b × ZMod r.p.b) ≃
    ZMod r.p.b × ZMod r.p.b × ZMod r.p.b where
  toFun := fun ⟨s,u,v⟩ => (v-u,centerPt r.p s+u,centerPt r.p s-v)
  invFun := fun ⟨t,x,y⟩ => (x+y+t,x-centerPt r.p (x+y+t),centerPt r.p (x+y+t)-y)
  left_inv := by
    rintro ⟨s,u,v⟩
    have he : centerPt r.p s+u+(centerPt r.p s-v)+(v-u) = s := by
      calc
        _ = centerPt r.p s+centerPt r.p s := by abel
        _ = s := twice h _
    simp only [he,add_sub_cancel_left,sub_sub_cancel]
  right_inv := by
    rintro ⟨t,x,y⟩
    have he : centerPt r.p (x+y+t) - y - (x-centerPt r.p (x+y+t)) = t := by
      calc
        _ = centerPt r.p (x+y+t)+centerPt r.p (x+y+t)-(x+y) := by abel
        _ = t := by rw [twice h]; abel
    simp only [he,add_sub_cancel,sub_sub_cancel]

theorem sum_three {α : Type} [AddCommMonoid α] (h : Data r)
    (f : ZMod r.p.b → ZMod r.p.b → ZMod r.p.b → α) :
    (∑ t, ∑ x, ∑ y, f t x y) =
     ∑ s, ∑ u, ∑ v, f (v-u) (centerPt r.p s+u) (centerPt r.p s-v) := by
  have hh := Equiv.sum_comp (positions h) (fun a => f a.1 a.2.1 a.2.2)
  simp only [Fintype.sum_prod_type,positions,Equiv.coe_fn_mk] at hh
  exact hh.symm

variable {b : ℕ}

variable {ι : Type}

def blade (S : Finset ι) (F : ι → ZMod b → ℂ) (x y : ZMod b) :=
  ∑ i ∈ S, F i x * conj (F i y)
def line (U : ZMod b → ZMod b → ℂ) (t x : ZMod b) : ℂ := U x (x+t)
def couple (U : ZMod b → ZMod b → ℂ) (t x y : ZMod b) : ℝ :=
  (line U t x * conj (line U t y)).re

def volume [NeZero b] (P : ZMod b → ZMod b → ZMod b → ℝ) (U : ZMod b → ZMod b → ℂ) :=
  ∑ t, ∑ x, ∑ y, P t x y * couple U t x y

def matchUp (p : Mesh) (F : ι → ZMod p.b → ℂ) (s : ZMod p.b) (a : ι × ι) (u : ZMod p.b) :=
  F a.1 (centerPt p s + u) * F a.2 (centerPt p s - u)

theorem couple_match (p : Mesh) (S : Finset ι) (F : ι → ZMod p.b → ℂ) (s u v : ZMod p.b) :
    couple (blade S F) (v-u) (centerPt p s+u) (centerPt p s-v) =
    ∑ a ∈ S ×ˢ S, (matchUp p F s a u * conj (matchUp p F s a v)).re := by
  unfold couple line blade matchUp
  rw [show centerPt p s + u + (v-u)=centerPt p s + v by abel,
    show centerPt p s - v + (v-u)=centerPt p s - u by abel]
  rw [map_sum,sum_mul,Complex.re_sum,sum_product]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul,starRingEnd_self_apply]
  congr 1; ring

theorem pair_family {κ : Type} (S : Finset ι) (T : Finset κ) (U : Finset κ)
    (A : κ → κ → ℝ) (g : ι × ι → κ → κ → ℝ)
    (hp : ∀ a, 0 ≤ (∑ u ∈ T, ∑ v ∈ U, A u v * g a u v) +
      ∑ u ∈ T, ∑ v ∈ U, A u v * g a.swap u v) :
    0 ≤ ∑ u ∈ T, ∑ v ∈ U, A u v * ∑ a ∈ S ×ˢ S, g a u v := by
  let H := fun a => ∑ u ∈ T, ∑ v ∈ U, A u v*g a u v
  have hh : 0 ≤ (∑ a ∈ S ×ˢ S, H a) + ∑ a ∈ S ×ˢ S, H a.swap := by
    rw [←sum_add_distrib]
    exact sum_nonneg fun a _ => hp a
  have he : (∑ a ∈ S ×ˢ S, H a.swap) = ∑ a ∈ S ×ˢ S, H a := by
    rw [sum_product,sum_product,sum_comm]
    rfl
  rw [he] at hh
  have hx : 0 ≤ ∑ a ∈ S ×ˢ S, H a := by linarith only [hh]
  refine hx.trans_eq ?_
  unfold H
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

theorem volume_nonneg (h : Checked r) {P : ZMod r.p.b → ZMod r.p.b → ZMod r.p.b → ℝ}
    (hp : ∀ t x y, |P t x y - (r.stamp t x (y+t):ℝ)| ≤ 8)
    (S : Finset ι) (F : ι → ZMod r.p.b → ℂ) :
    0 ≤ volume P (blade S F) := by
  rw [volume,sum_three h.toData (fun t x y => P t x y*couple (blade S F) t x y)]
  apply sum_nonneg
  intro s _
  simp only [couple_match]
  let A := fun u v => P (v-u) (centerPt r.p s+u) (centerPt r.p s-v)
  have he (u v) : |A u v - (r.tile s u v:ℝ)| ≤ 8 := by
    have hh := hp (v-u) (centerPt r.p s+u) (centerPt r.p s-v)
    rw [show centerPt r.p s - v + (v-u) = centerPt r.p s - u by abel] at hh
    exact hh
  refine pair_family S univ univ A
    (fun a u v => (matchUp r.p F s a u * conj (matchUp r.p F s a v)).re) ?_
  intro a
  have ha (u) : matchUp r.p F s a (-u) = matchUp r.p F s a.swap u := by
    simp only [matchUp,sub_neg_eq_add,←sub_eq_add_neg,Prod.fst_swap,Prod.snd_swap,mul_comm]
  simpa only [ha] using pair_complex h he (matchUp r.p F s a)

end
end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon.Rig
open Beam Finset

noncomputable section
open scoped ComplexConjugate

variable {r : Rig} [NeZero r.p.b] {b : ℕ} [NeZero b]

theorem sq_wt {α : Type} [Fintype α] (f : α → ℂ) (u : α → ℝ) :
    ‖∑ x, (u x:ℂ) * f x‖^2 =
    ∑ x, ∑ y, u x*u y*(f x * conj (f y)).re := by
  let a := ∑ x, (u x:ℂ) * f x
  have hh : ‖a‖^2 = (a*conj a).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [hh]
  unfold a
  rw [map_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro y hy
  simp only [map_mul,Complex.conj_ofReal]
  rw [show u x * f x * (u y * conj (f y)) =
      (↑(u x * u y):ℂ)*(f x * conj (f y)) by push_cast;ring,
    Complex.re_ofReal_mul]

def bonus (r : Rig) (t x y : ZMod r.p.b) := (r.bond t x (y+t):ℝ)

theorem bonus_nonneg (h : Data r) (F : ZMod r.p.b → ZMod r.p.b → ℂ) :
    0 ≤ volume r.bonus F := by
  unfold volume
  apply sum_nonneg
  intro t _
  have hh (x y : ZMod r.p.b) : r.bonus t x y =
      ∑ i ∈ range 4, (r.z t x i : ℝ)*(r.z t y i:ℝ) := by
    simp only [bonus,bond,z_rev h,Int.cast_sum,Int.cast_mul]
  simp only [hh,sum_mul]
  rw [show (∑ x, ∑ y, ∑ i ∈ range 4, (r.z t x i : ℝ)*(r.z t y i:ℝ)*couple F t x y) =
        ∑ i ∈ range 4, ‖∑ x, (r.z t x i : ℂ)*line F t x‖^2 from ?_]
  · exact sum_nonneg (fun _ _ => sq_nonneg _)
  have he (i : ℕ) := sq_wt (line F t) (fun y => (r.z t y i : ℝ))
  simp only [Complex.ofReal_intCast] at he
  simp only [he,couple]
  rw [sum_comm (s:=range 4)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem volume_sub (P Q : ZMod b → ZMod b → ZMod b → ℝ) (F : ZMod b → ZMod b → ℂ) :
    volume (fun t x y => P t x y - Q t x y) F = volume P F - volume Q F := by
  simp only [volume,sub_mul,sum_sub_distrib]

theorem volume_scale (a : ℝ) (P : ZMod b → ZMod b → ZMod b → ℝ) (F : ZMod b → ZMod b → ℂ) :
    volume (fun t x y => a * P t x y) F = a * volume P F := by
  simp only [volume,mul_sum,mul_assoc]

theorem principal (A : ZMod b → ℝ) (F : ZMod b → ZMod b → ℂ) :
    volume (fun t _ _ => A t) F = ∑ t, A t * ‖∑ x, line F t x‖^2 := by
  apply sum_congr rfl
  intro t _
  have hh := sq_wt (line F t) (fun _ => 1)
  simp only [Complex.ofReal_one,one_mul] at hh
  rw [hh]
  simp only [mul_sum,couple]

def ledger (p : Mesh) (t x y : ZMod p.b) :=
  p.bill x.val (y+t).val (x+t).val y.val

theorem volume_bound (h : Checked r) {P : ZMod r.p.b → ZMod r.p.b → ZMod r.p.b → ℝ}
    {A : ZMod r.p.b → ℝ} (ha : ∀ t, |unit*A t - fee r.p t.val| ≤ 1)
    (hp : ∀ t x y, |unit*P t x y - ledger r.p t x y| ≤ 7) {ι : Type} (S : Finset ι) (F : ι → ZMod r.p.b → ℂ) :
    volume P (blade S F) ≤ ∑ t, A t * ‖∑ x, line (blade S F) t x‖^2 := by
  let T := fun (t x y : ZMod r.p.b) => (unit:ℝ) * (A t - P t x y) - 4096*r.bonus t x y
  have ht : 0 ≤ volume T (blade S F) := by
    apply volume_nonneg h
    intro t x y
    have ha' := abs_le.mp (ha t)
    have hp' := abs_le.mp (hp t x y)
    unfold ledger at hp'
    unfold T bonus stamp
    rw [add_sub_cancel_right]
    push_cast
    rw [abs_le]
    constructor <;> linarith only [ha',hp']
  unfold T at ht
  rw [volume_sub,volume_scale,volume_scale,volume_sub,principal] at ht
  have hb := bonus_nonneg h.toData (blade S F)
  have hu : (0:ℝ) < unit := by unfold unit; positivity
  apply le_of_sub_nonneg
  exact nonneg_of_mul_nonneg_right (by linarith only [ht,hb]) hu

end

end DigitCover.Ribbon.Rig
