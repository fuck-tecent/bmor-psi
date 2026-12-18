import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.OctRow
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.GapBits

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

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
structure Key where
  r : ℕ
  m : ℕ
  g : ℕ
  tab : ℕ

namespace Key
variable {q n : ℕ} (K : Key)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def digit (x : ℕ) := read K.tab (x % K.r)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def chi (q x : ℕ) : ZMod q := ↑(K.digit x)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def expChar (z : ZMod q) : ZMod K.r := (K.g : ZMod K.r)^z.val

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def Valid (n q : ℕ) : Prop :=
  K.r.Prime ∧ n<K.r ∧ q*K.m=K.r-1 ∧ K.g^q % K.r=1 ∧
  (∀ a b : Fin q, K.g^a.val % K.r=K.g^b.val % K.r → a.val=b.val) ∧
  (∀ i : Fin K.r, i.val≠0 → K.g^(read K.tab i.val) % K.r=i.val^K.m % K.r)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
instance (n q : ℕ) : Decidable (K.Valid n q) := by unfold Valid;infer_instance

variable {K} [NeZero q]
namespace Valid
variable (h : K.Valid n q)
include h

omit [NeZero q] in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma root : (K.g:ZMod K.r)^q=1 := by
  rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod K.r)]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  rw [h.2.2.2.1,Nat.mod_eq_of_lt h.1.one_lt]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_mod (a : ℕ) : (K.g:ZMod K.r)^(a % q)=(K.g:ZMod K.r)^a := by
  conv_rhs => rw [←Nat.mod_add_div a q,pow_add,pow_mul,h.root,one_pow,mul_one]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_nat (a : ℕ) : K.expChar (a:ZMod q)=(K.g:ZMod K.r)^a := by
  rw [expChar,ZMod.val_natCast,h.exp_mod]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_add (x y : ZMod q) : K.expChar (x+y) = K.expChar x * K.expChar y := by
  rw [expChar,ZMod.val_add,h.exp_mod,pow_add];rfl

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_mul (x y : ZMod q) : K.expChar (x*y) = (K.expChar x)^y.val := by
  rw [expChar,ZMod.val_mul,h.exp_mod,pow_mul];rfl

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_inj : Function.Injective (K.expChar (q:=q)) := by
  intro x y e
  unfold expChar at e
  rw [←Nat.cast_pow,←Nat.cast_pow] at e
  exact ZMod.val_injective _ (h.2.2.2.2.1 ⟨_,ZMod.val_lt x⟩ ⟨_,ZMod.val_lt y⟩
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp e))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma label {x : ℕ} (nz : (x:ZMod K.r)≠0) :
    K.expChar (K.chi q x) = (x:ZMod K.r)^K.m := by
  have ne : x % K.r ≠ 0 := fun e => nz ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero e))
  have t := h.2.2.2.2.2 ⟨_,Nat.mod_lt x h.1.pos⟩ ne
  rw [chi,h.exp_nat,←Nat.cast_pow,←Nat.cast_pow]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  exact Eq.trans t ((Nat.mod_modEq x K.r).pow K.m)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma exp_sum (s : Finset ℕ) (f : ℕ → ZMod q) :
    K.expChar (∑ p ∈ s, f p) = ∏ p ∈ s, K.expChar (f p) := by
  induction s using Finset.induction_on with
  | empty => simp [expChar]
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,h.exp_add,ih]

end Valid

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def smallPrimes (n : ℕ) := (range (n+1)).filter Nat.Prime

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
def net (K : Key) (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) : ZMod q :=
  ∑ p ∈ smallPrimes n, K.chi q p * column n q p (f p) i

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
theorem encode_basis (h : K.Valid n q) (f : ℕ → ℕ) (i : ℕ) :
    K.expChar (K.net n q f i) = (basisCoef n q f i:ZMod K.r)^K.m := by
  rw [net,h.exp_sum,basisCoef,Nat.cast_prod,←prod_pow]
  apply prod_congr rfl
  intro p hp
  have pl := (mem_range.mp (mem_filter.mp hp).1).trans_le h.2.1
  have pp := (mem_filter.mp hp).2.pos
  have nz : (p:ZMod K.r)≠0 := by
    intro e
    exact pl.not_ge (Nat.le_of_dvd pp ((ZMod.natCast_eq_zero_iff _ _).mp e))
  rw [h.exp_mul,h.label nz,Nat.cast_pow,←pow_mul,mul_comm, pow_mul]

end Key
open Key
namespace Necessary
variable {P : AP} {q : ℕ} [NeZero q] {K : Key}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma row_term (h : K.Valid P.n q) (hw : P.IsPower q) {i : ℕ} (hi : i ≤ P.n)
    (ne : (P.term i:ZMod K.r)≠0) :
    K.expChar (K.net P.n q P.peak i) = (P.term i:ZMod K.r)^K.m := by
  obtain ⟨z,ez⟩ := P.representatives hw (NeZero.pos q) hi
  have hm := (minuscule h.1 h.2.2.1 ez).resolve_left
    (fun e => ne ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero e)))
  rw [encode_basis h,←Nat.cast_pow,←Nat.cast_pow]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm).symm

omit [NeZero q] in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 100000 in
lemma net_sum (K : Key) (hw : P.IsPower q) :
    ∑ i ∈ range (P.n+1), K.net P.n q P.peak i = 0 := by
  unfold net
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  rw [←mul_sum]
  have z : ∑ i ∈ range (P.n+1), column P.n q p (P.peak p) i = 0 := by
    have e := P.power_total hw p
    rw [P.vf_total,Nat.cast_sum] at e
    refine Eq.trans (sum_congr rfl ?_) e
    intro i hi
    exact (P.column_peak hw p (Nat.le_of_lt_succ (mem_range.mp hi))).symm
  rw [z,mul_zero]

end Necessary
end Next672.Oct
end

end

section

noncomputable section
namespace Next672.Oct
open Finset
namespace Key
variable {n q : ℕ} {K : Key}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def hole (K : Key) (j : ℕ) := if j=K.r then K.r else if j=0 then 0 else K.r-j
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def line (K : Key) (q j i : ℕ) : ZMod q := if j=K.r then 0 else K.chi q (j+i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma hole_ne {i j : ℕ} (hj : j<K.r) (hi : i<K.r) (off : i≠K.hole j) :
    ((j+i:ℕ) : ZMod K.r) ≠ 0 := by
  intro e
  have u := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  unfold hole at off
  split_ifs at off <;> by_cases he : j+i<K.r
  all_goals first | omega | rw [Nat.mod_eq_of_lt he] at u;omega |
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at u;omega

variable [NeZero q]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem line_of_ap {P : AP} (h : K.Valid P.n q) (hw : P.IsPower q) :
    ∃ j ≤ K.r, ∃ e : ZMod q, ∀ i ≤ P.n, i≠K.hole j →
      K.net P.n q P.peak i = K.line q j i + e := by
  let _ : Fact (Nat.Prime K.r) := ⟨h.1⟩
  by_cases hd : (P.d:ZMod K.r)=0
  · have ha : (P.a:ZMod K.r)≠0 := by
      intro e
      have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e)
        ((ZMod.natCast_eq_zero_iff _ _).mp hd)
      rw [P.cop.gcd_eq_one] at d
      exact h.1.ne_one (Nat.dvd_one.mp d)
    refine ⟨K.r,le_rfl,K.chi q P.a,fun i hi _ => ?_⟩
    have a : (P.term i:ZMod K.r)=(P.a:ZMod K.r) := by simp [AP.term,hd]
    apply h.exp_inj
    rw [Necessary.row_term h hw hi (a.symm ▸ ha),a,line,ite_eq_left rfl,zero_add,h.label ha]
  · let j := ((P.a:ZMod K.r)/(P.d:ZMod K.r)).val
    have l : j<K.r := ZMod.val_lt _
    refine ⟨j,l.le,K.chi q P.d,fun i hi off => ?_⟩
    have nz := hole_ne l (hi.trans_lt h.2.1) off
    have a : (P.term i:ZMod K.r)=((j+i:ℕ):ZMod K.r)*(P.d:ZMod K.r) := by
      rw [AP.term,Nat.cast_add,Nat.cast_mul,Nat.cast_add,add_mul]
      dsimp only [j]
      rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd]
    have ne : (P.term i:ZMod K.r)≠0 := by rw [a];exact mul_ne_zero nz hd
    apply h.exp_inj
    rw [Necessary.row_term h hw hi ne,a,mul_pow,line,ite_eq_right l.ne,h.exp_add,h.label nz,h.label hd]

end Key
variable {k i j a q : ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma take_pack (v k : ℕ) : v % 256^k=pack k (read v) := by
  induction k generalizing v with
  | zero => simp [pack,Nat.mod_one]
  | succ k ih =>
    rw [pack,pow_succ',← Nat.mod_add_div (v % (256*256^k)) 256,
      Nat.mod_mod_of_dvd v (dvd_mul_right _ _),Nat.mod_mul_right_div_self,ih]
    congr 1
    congr 1
    apply pack_eq
    intro i _
    rw [read_n,read_n,pow_succ',Nat.div_div_eq_div_mul]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def window (v k j : ℕ) := (v >>> (8*j)) % 256^k

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma window_eq (v k j : ℕ) : window v k j=pack k (fun i => read v (j+i)) := by
  rw [window,take_pack]
  apply pack_eq
  intro i _
  rw [read,read,mul_add,Nat.shiftRight_add]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma pack_single (a : ℕ) (h : j<k) :
    a <<< (8*j) = pack k (fun i => if i=j then a else 0) := by
  rw [Nat.shiftLeft_eq,pow_mul,show 2^8=256 by rfl]
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pack]
    cases j with
    | zero => simp
    | succ j =>
      have e := ih (show j<k by omega)
      simp only [Ne.symm (Nat.succ_ne_zero _),ite_false,Nat.succ.injEq,zero_add]
      rw [pow_succ,←mul_assoc,e,mul_comm]

namespace Key
variable {n : ℕ} {K : Key}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def Padded (K : Key) (n q : ℕ) : Prop :=
  (∀ i : Fin K.r, read K.tab i < q) ∧
  (∀ i : Fin (n+1), read K.tab (K.r+i.val) = read K.tab i)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
instance (K : Key) (n q : ℕ) : Decidable (K.Padded n q) := by unfold Padded;infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def headWord (K : Key) (k j : ℕ) := if j=K.r then 0 else window K.tab k j

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma head_eq [NeZero q] (h : K.Valid n q) (u : K.Padded n q) (l : j≤K.r) :
    K.headWord (n+1) j = code (n+1) (K.line q j) := by
  by_cases eq : j=K.r
  · simp [headWord,line,code,eq]
  rw [headWord,ite_eq_right eq,window_eq,code]
  apply pack_eq
  intro i hi
  have b := h.2.1
  rw [line,ite_eq_right eq,chi,digit,ZMod.val_natCast,
    Nat.mod_eq_of_lt (u.1 ⟨_,Nat.mod_lt (j+i) h.1.pos⟩)]
  change read K.tab (j+i) = read K.tab ((j+i) % K.r)
  by_cases hj : j+i<K.r
  · rw [Nat.mod_eq_of_lt hj]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : j+i-K.r<K.r)]
  have e := u.2 ⟨j+i-K.r,by omega⟩
  dsimp only at e
  rwa [Nat.add_sub_of_le (by omega : K.r ≤ j+i)] at e

end Key
end Next672.Oct
end

end
