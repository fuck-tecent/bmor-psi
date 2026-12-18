import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Octets
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierBig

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
variable {k a i q : ℕ} {f g : ℕ → ℕ}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def flags (k a v : ℕ) : ℕ :=
  ((v+(128-a)*stripe k) &&& (128*stripe k)) >>> 7

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def plus (k q x y : ℕ) : ℕ :=
  if q=2 then x ^^^ y else let v := x+y; v-q*flags k q v

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def support (k q v : ℕ) : ℕ := if q=2 then v else flags k 1 v
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def count (k q v : ℕ) : ℕ := support k q v % 255

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma flags_sound (ha : a ≤ 128) (h : fits k 128 f) :
    flags k a (pack k f) = pack k (fun i => if a≤f i then 1 else 0) := by
  have t : fits k 256 (fun i => f i + (128-a)) :=
    fun i hi => by dsimp only;have := h i hi;omega
  have e : ∀ j : Fin 256, (j.val &&& 128) = if 128 ≤ j.val then 128 else 0 :=
    by decide +kernel
  have t' : (pack k (fun i => f i+(128-a)) &&& pack k (fun _ => 128)) =
      128 * pack k (fun i => if a≤f i then 1 else 0) := by
    rw [pack_and t (show fits k 256 (fun _=>128) from fun _ _ => (by decide : 128 < 256)),pack_mul]
    apply pack_eq
    intro i hi
    have m := e ⟨_,t i hi⟩
    dsimp at m
    rw [m]
    split_ifs <;> omega
  rw [flags,stripe_mul,stripe_mul,pack_add,t',Nat.shiftRight_eq_div_pow,show 2^7 = 128 by rfl,
    Nat.mul_div_cancel_left _ (by decide : 0<128)]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma plus_sound (hq : 0<q) (qu : q ≤ 64) (h : fits k q f) (u : fits k q g) :
    plus k q (pack k f) (pack k g) = pack k (fun i => (f i+g i) % q) := by
  unfold plus
  split
  · next he =>
      subst q
      have small : ∀ x y : Fin 2, (x.val ^^^ y.val)=(x.val+y.val) % 2 := by decide +kernel
      rw [pack_xor (h.up (by decide)) (u.up (by decide))]
      exact pack_eq fun i hi => small ⟨_,h i hi⟩ ⟨_,u i hi⟩
  · have t : fits k 128 (fun i => f i+g i) :=
      fun i hi => by dsimp only;have := h i hi;have := u i hi;omega
    dsimp only
    rw [pack_add,flags_sound (by omega) t,pack_mul]
    apply Nat.sub_eq_of_eq_add
    rw [pack_add]
    apply pack_eq
    intro i hi
    have h₁ := h i hi
    have h₂ := u i hi
    split
    · next le =>
        rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega : f i+g i-q<q)]
        omega
    · next lt => rw [Nat.mod_eq_of_lt (by omega : f i+g i<q)];omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma support_sound (hq : q≤64) (h : fits k q f) :
    support k q (pack k f) = pack k (fun i => if f i=0 then 0 else 1) := by
  unfold support
  split
  · next e =>
      apply pack_eq
      intro i hi
      have := h i hi
      split <;> omega
  · rw [flags_sound (by decide : 1≤128) (h.up (by omega))]
    apply pack_eq
    intro i _
    split_ifs <;> omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma count_sound (hq : q≤64) (hk : k<255) (h : fits k q f) :
    count k q (pack k f) = ∑ i ∈ range k, if f i=0 then 0 else 1 := by
  rw [count,support_sound hq h]
  exact sum_read (a:=2) (by intro i _; dsimp only;split <;> decide) (by omega)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def code {q : ℕ} (k : ℕ) (v : ℕ → ZMod q) := pack k (fun i => (v i).val)

variable [NeZero q]
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma vfit (k : ℕ) (v : ℕ → ZMod q) : fits k q (fun i => (v i).val) :=
  fun i _ => ZMod.val_lt (v i)

omit [NeZero q] in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma code_eq {x y : ℕ → ZMod q} (e : ∀ i < k, x i=y i) :
    code k x = code k y :=
  pack_eq fun _ h => congrArg ZMod.val (e _ h)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma code_inj (hq : q≤64) {x y : ℕ → ZMod q} (e : code k x = code k y)
    (hi : i<k) : x i=y i :=
  ZMod.val_injective q (pack_inj ((vfit k x).up (by omega)) ((vfit k y).up (by omega)) e hi)

omit [NeZero q] in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
@[simp] lemma code_zero (k : ℕ) : code (q:=q) k 0 = 0 := by simp [code]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma code_plus (hq : q≤64) (k : ℕ) (x y : ℕ → ZMod q) :
    plus k q (code k x) (code k y) = code k (x+y) := by
  unfold code
  rw [plus_sound (NeZero.pos q) hq (vfit k x) (vfit k y)]
  apply pack_eq
  intro i _
  simp [ZMod.val_add]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma code_count (hq : q≤64) (hk : k<255) (x : ℕ → ZMod q) :
    count k q (code k x) = ∑ i ∈ range k, if x i=0 then 0 else 1 := by
  rw [code,count_sound hq hk (vfit k x)]
  simp

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma count_add (hq : q≤64) (hk : k<255) (x y : ℕ → ZMod q) :
    count k q (code k (x+y)) ≤ count k q (code k x)+count k q (code k y) := by
  rw [code_count hq hk,code_count hq hk,code_count hq hk,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  split_ifs <;> first | omega | simp_all

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma code_sum (hk : k*(q-1)<255) (x : ℕ → ZMod q) :
    (↑(code k x % 255) : ZMod q) = ∑ i ∈ range k, x i := by
  rw [code,sum_read (vfit k x) hk,Nat.cast_sum]
  simp

end Next672.Oct
end

end

section

noncomputable section
namespace Next672.Oct
open Finset
variable {k u i n q p t : ℕ}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def ord (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => if x % p=0 then 1+ord p h (x/p) else 0

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma ord_val (pr : p.Prime) {h x : ℕ} (hx : 0<x) (l : x<p^(h+1)) :
    ord p h x = x.factorization p := by
  induction h generalizing x with
  | zero =>
    rw [pow_one] at l
    rw [ord,Nat.factorization_eq_zero_of_lt l]
  | succ h ih =>
    rw [ord]
    split
    · next h0 =>
        have d := Nat.dvd_of_mod_eq_zero h0
        have hp := Nat.div_pos (Nat.le_of_dvd hx d) pr.pos
        have b : x/p < p^(h+1) := by
          rw [pow_succ'] at l
          apply Nat.lt_of_mul_lt_mul_left (a:=p);rwa [Nat.mul_div_cancel' d]
        rw [ih hp b]
        have e := Nat.factorization_mul pr.ne_zero hp.ne'
        rw [Nat.mul_div_cancel' d] at e
        rw [e,Finsupp.add_apply,pr.factorization_self]
    · next h0 => rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h0 (Nat.mod_eq_zero_of_dvd d))]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def vf (p x : ℕ) :=
  x/p+x/p^2+x/p^3+x/p^4+x/p^5+x/p^6

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma vf_val (pr : p.Prime) (l : n<128) : vf p n = n.factorial.factorization p := by
  by_cases hn : n=0
  · simp [hn,vf]
  have b := (show n<2^7 by omega).trans_le (Nat.pow_le_pow_left pr.two_le 7)
  rw [Nat.factorization_factorial pr (Nat.log_lt_of_lt_pow hn b)]
  norm_num [vf,sum_Ico_succ_top]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def small (n q p t i : ℕ) :=
  if n<t then 0 else if i=t then (q-(vf p t+vf p (n-t)) % q) % q
  else ord p 6 (gap i t) % q

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma neg_val [NeZero q] (x : ZMod q) : (-x).val=(q-x.val) % q := by
  conv_lhs => rw [show -x= (↑(q-x.val):ZMod q) by
    rw [Nat.cast_sub (ZMod.val_le x),ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]]
  rw [ZMod.val_natCast]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma small_val [NeZero q] (pr : p.Prime) (l : n<128) (hi : i≤n) :
    small n q p t i = (column n q p t i).val := by
  unfold small column
  split
  · simp
  split
  · rw [neg_val,ZMod.val_natCast,vf_val pr (show t<128 by omega),
      vf_val pr (show n-t<128 by omega),indexFac,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply]
  · have sm : gap i t < p^(6+1) :=
      (show gap i t<2^(6+1) by unfold gap;omega).trans_le (Nat.pow_le_pow_left pr.two_le _)
    rw [ord_val pr (by unfold gap;omega) sm,ZMod.val_natCast]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def word (n q p t : ℕ) := pack (n+1) (small n q p t)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def changeCol (n q p a t : ℕ) := pack (n+1) (fun i => (a*small n q p t i) % q)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma word_eq [NeZero q] (pr : p.Prime) (l : n<128) (t : ℕ) :
    word n q p t = code (n+1) (column n q p t) :=
  pack_eq fun _ h => small_val pr l (Nat.le_of_lt_succ h)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma change_eq [NeZero q] (pr : p.Prime) (l : n<128) (a t : ℕ) :
    changeCol n q p a t =
      code (n+1) (fun i => (a:ZMod q)*column n q p t i) := by
  apply pack_eq
  intro i hi
  rw [small_val pr l (Nat.le_of_lt_succ hi),ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma word_iff [NeZero q] (hq : q≤64) (pr : p.Prime) (l : n<128) :
    word n q p t = word n q p u ↔
      ∀ i ≤ n, column n q p t i=column n q p u i := by
  rw [word_eq pr l,word_eq pr l]
  exact ⟨fun h _ hi => code_inj hq h (Nat.lt_succ_of_le hi),
    fun h => code_eq (fun _ hi => h _ (Nat.le_of_lt_succ hi))⟩

end Next672.Oct
end

end
