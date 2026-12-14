import Mathlib

namespace AquilaSpline
namespace Packed

open Finset

def pack (B : ℤ) (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i*B^i

def slice (B z : ℤ) (offset n : ℕ) := (z/B^offset) % B^n

def units (B : ℤ) (n : ℕ) := (B^n-1)/(B-1)

def centeredDigit (B z : ℤ) (j : ℕ) := slice B (z+B/2*units B (j+1)) j 1-B/2

theorem pack_zero (B : ℤ) (f : ℕ → ℤ) : pack B 0 f = 0 := by simp [pack]

theorem pack_one (B : ℤ) (f : ℕ → ℤ) : pack B 1 f = f 0 := by simp [pack]

theorem pack_succ (B : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    pack B (n+1) f = pack B n f + f n * B^n := sum_range_succ _ n

theorem pack_congr {B : ℤ} {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    pack B n f = pack B n g := Finset.sum_congr rfl (fun i hi ↦ by rw [h i (mem_range.mp hi)])

theorem pack_add (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    pack B n (fun i ↦ f i + g i) = pack B n f + pack B n g := by simp [pack,add_mul,sum_add_distrib]

theorem pack_mul (B a : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    pack B n (fun i ↦ a*f i) = a*pack B n f := by simp [pack,mul_sum,mul_assoc]

theorem pack_sub (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    pack B n (fun i ↦ f i - g i) = pack B n f-pack B n g := by simp [pack,sub_mul,sum_sub_distrib]

theorem pack_append (B : ℤ) (a b : ℕ) (f : ℕ → ℤ) :
    pack B (a+b) f = pack B a f + B^a * pack B b (fun i ↦ f (a+i)) := by
  rw [pack,Finset.sum_range_add,pack,pack,Finset.mul_sum]
  apply congrArg (_+·)
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem pack_split (B : ℤ) (N k : ℕ) (f : ℕ → ℤ) (hk : k ≤ N) :
    pack B N f = pack B k f + B^k * pack B (N-k) (fun i ↦ f (k+i)) := by
  simpa only [Nat.add_sub_of_le hk] using pack_append B k (N-k) f

theorem pack_bounds {B : ℤ} (hB : 0 < B) {n : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, 0 ≤ f i ∧ f i < B) :
    0 ≤ pack B n f ∧ pack B n f < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun i hi ↦ hf i (by omega))
    have d := hf n (Nat.lt_succ_self _)
    have hw : 0 ≤ B^n := pow_nonneg hB.le _
    have hd := mul_le_mul_of_nonneg_right (show f n ≤ B-1 by omega) hw
    rw [pack_succ,pow_succ]
    constructor
    · exact add_nonneg h.1 (mul_nonneg d.1 hw)
    · nlinarith only [h.2,hd]

theorem slice_pack {B : ℤ} {N offset n : ℕ} {f : ℕ → ℤ} (hB : 0 < B) (hoff : offset+n ≤ N)
    (hf : ∀ i < N, 0 ≤ f i ∧ f i < B) :
    slice B (pack B N f) offset n = pack B n (fun i ↦ f (offset+i)) := by
  let g := fun i : ℕ ↦ f (offset+i)
  have h₀ := pack_bounds hB (n := offset) (f := f) (fun i hi ↦ hf i (by omega))
  have h₁ := pack_bounds hB (n := n) (f := g) (fun i hi ↦ hf (offset+i) (by omega))
  have hr := pack_split B N offset f (by omega)
  have ht := pack_split B (N-offset) n g (by omega)
  change (pack B N f / B^offset) % B^n = pack B n g
  rw [hr,Int.add_mul_ediv_left _ _ (pow_ne_zero _ hB.ne'),Int.ediv_eq_zero_of_lt h₀.1 h₀.2,zero_add]
  change pack B (N-offset) g % B^n = _
  rw [ht,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h₁.1 h₁.2]

theorem pack_const (B : ℤ) (hB : 1 < B) (n : ℕ) (v : ℤ) :
    pack B n (fun _ ↦ v) = v*units B n := by
  have h : (∑ i ∈ range n, B^i)*(B-1) = B^n-1 := geom_sum_mul B n
  have hz : B-1 ≠ 0 := by omega
  rw [units,← h,Int.mul_ediv_cancel _ hz]
  simp [pack,mul_sum]

theorem slice_biased {B m : ℤ} {N offset n : ℕ} {f : ℕ → ℤ} (hB : 1 < B) (hoff : offset+n ≤ N)
    (hf : ∀ i < N, 0 ≤ f i + m ∧ f i + m < B) :
    slice B (pack B N (fun i ↦ f i+m)) offset n-m*units B n = pack B n (fun i ↦ f (offset+i)) := by
  rw [slice_pack (by omega : 0 < B) hoff hf]
  rw [pack_add _ _ (fun i ↦ f (offset+i)) (fun _ ↦ m),pack_const B hB,add_sub_cancel_right]

theorem one_slice_shift {B : ℤ} (hB : 0 < B) (z k : ℤ) (j : ℕ) :
    slice B (z+B^(j+1)*k) j 1 = slice B z j 1 := by
  unfold slice
  rw [pow_one,pow_succ,mul_assoc,Int.add_mul_ediv_left _ _ (pow_ne_zero _ hB.ne'),Int.add_mul_emod_self_left]

theorem centeredDigit_pack {B : ℤ} {n j : ℕ} {f : ℕ → ℤ} (hB : 1 < B) (hj : j < n)
    (hb : ∀ i < n, 2*|f i| ≤ B-2) : centeredDigit B (pack B n f) j = f j := by
  let m := B/2
  have hu (i : ℕ) (hi : i < n) : 0 ≤ f i+m ∧ f i+m < B := by
    have h := hb i hi
    have hp := le_abs_self (f i)
    have hm := neg_le_abs (f i)
    dsimp only [m]
    omega
  let t := pack B (n-(j+1)) (fun i ↦ f ((j+1)+i))
  have he : pack B n f + B/2*units B (j+1) =
      pack B (j+1) (fun i ↦ f i + m)+B^(j+1)*t := by
    rw [pack_split B n (j+1) f (by omega),pack_add _ _ f (fun _ ↦ m),pack_const _ hB]
    dsimp only [m,t]
    ring
  rw [centeredDigit,he,one_slice_shift (by omega)]
  rw [slice_pack (by omega : 0 < B) (by omega : j+1 ≤ j+1) (fun i hi ↦ hu i (by omega)),pack_one,Nat.add_zero]
  change f j + m - m = f j
  abel

end Packed
end AquilaSpline
