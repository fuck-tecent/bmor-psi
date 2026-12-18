import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Short

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.Oct
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + 256 * pack k (fun i => f (i+1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def read (v i : ℕ) := (v >>> (8*i)) % 256
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def stripe (k : ℕ) := pack k (fun _ => 1)

variable {x y k i a d q : ℕ} {f g : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def fits (k a : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < k, f i < a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma fits.tail (h : fits (k+1) a f) : fits k a (fun j => f (j+1)) :=
  fun j hj => h _ (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma fits.up (h : fits k a f) (e : a≤d) : fits k d f :=
  fun j hj => (h j hj).trans_le e

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_eq (h : ∀ i < k, f i=g i) : pack k f=pack k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,h 0 (by omega)]
    rw [ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i hi => h _ (by omega))]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
@[simp] lemma pack_zero (k : ℕ) : pack k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,ih]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_lt (h : fits k 256 f) : pack k f < 256^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have := ih h.tail
    have := h 0 (by omega)
    rw [pack,pow_succ];omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma read_n (v i : ℕ) : read v i = v/256^i % 256 := by
  rw [read,Nat.shiftRight_eq_div_pow,pow_mul];rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma read_pack (h : fits k 256 f) (l : i<k) : read (pack k f) i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    rw [read_n,pack]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ (by omega))]
    | succ i =>
      have a := ih h.tail (show i<k by omega)
      rw [read_n] at a
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<256),
        Nat.div_eq_of_lt (h _ (by omega)),zero_add]
      exact a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_inj (h : fits k 256 f) (u : fits k 256 g) (e : pack k f=pack k g)
    (l : i<k) : f i = g i := by rw [←read_pack h l,e,read_pack u l]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_add (k : ℕ) (f g : ℕ → ℕ) :
    pack k f + pack k g = pack k (fun i => f i + g i) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,pack,←ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_mul (k a : ℕ) (f : ℕ → ℕ) :
    a * pack k f = pack k (fun i => a * f i) := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,pack,←ih (fun i => f (i+1))]
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma stripe_mul (k a : ℕ) : a*stripe k=pack k (fun _ => a) := by
  simp only [stripe,pack_mul,mul_one]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma cut_and (x y : ℕ) : (x &&& y) / 256 = (x/256 &&& y/256) := by
  change (x &&& y)/2^8 = (x/2^8 &&& y/2^8)
  simp only [←Nat.shiftRight_eq_div_pow]
  exact Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_shiftRight,Nat.testBit_and]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma cut_xor (x y : ℕ) : (x ^^^ y) / 256 = (x/256 ^^^ y/256) := by
  change (x ^^^ y)/2^8 = (x/2^8 ^^^ y/2^8)
  simp only [←Nat.shiftRight_eq_div_pow]
  exact Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma hd_pack (h : fits (k+1) 256 f) : pack (k+1) f % 256=f 0 := by
  rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ (by omega))]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma tl_pack (h : fits (k+1) 256 f) : pack (k+1) f/256=pack k (fun i => f (i+1)) := by
  rw [pack,Nat.add_mul_div_left _ _ (by decide : 0<256),Nat.div_eq_of_lt (h _ (by omega)),zero_add]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_and (h : fits k 256 f) (u : fits k 256 g) :
    (pack k f &&& pack k g) = pack k (fun i => f i &&& g i) := by
  induction k generalizing f g with
  | zero => simp [pack]
  | succ k ih =>
    have m : (pack (k+1) f &&& pack (k+1) g) % 256=(pack (k+1) f % 256 &&& pack (k+1) g % 256) :=
      Nat.and_mod_two_pow (n:=8)
    rw [← Nat.mod_add_div (pack (k+1) f &&& pack (k+1) g) 256,m,cut_and,hd_pack h,hd_pack u,
      tl_pack h,tl_pack u,ih h.tail u.tail]
    rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_xor (h : fits k 256 f) (u : fits k 256 g) :
    (pack k f ^^^ pack k g) = pack k (fun i => f i ^^^ g i) := by
  induction k generalizing f g with
  | zero => simp [pack]
  | succ k ih =>
    have m : (pack (k+1) f ^^^ pack (k+1) g) % 256=(pack (k+1) f % 256 ^^^ pack (k+1) g % 256) :=
      Nat.xor_mod_two_pow (n:=8)
    rw [← Nat.mod_add_div (pack (k+1) f ^^^ pack (k+1) g) 256,m,cut_xor,hd_pack h,hd_pack u,
      tl_pack h,tl_pack u,ih h.tail u.tail]
    rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma pack_sum (k : ℕ) (f : ℕ → ℕ) : pack k f ≡ ∑ i ∈ range k, f i [MOD 255] := by
  induction k generalizing f with
  | zero => simp [pack,Nat.ModEq]
  | succ k ih =>
    rw [pack,sum_range_succ',add_comm]
    have m := (show 256 ≡ 1 [MOD 255] by decide).mul (ih (fun i => f (i+1)))
    rw [one_mul] at m
    exact m.add_right _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma sum_read (h : fits k a f) (l : k*(a-1)<255) :
    pack k f % 255 = ∑ i ∈ range k, f i := by
  have b : ∑ i ∈ range k, f i ≤ k*(a-1) := by
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s:=range k) (f:=f) (g:=fun _ => a-1)
        (fun i hi => by have := h i (mem_range.mp hi); omega)
  exact Eq.trans (pack_sum k f) (Nat.mod_eq_of_lt (b.trans_lt l))
end Next672.Oct
end

end
