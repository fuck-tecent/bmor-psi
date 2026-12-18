import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.OctLine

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

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && below f k

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma below_true {f : ℕ → Bool} {i k : ℕ} (h : below f k = true) (hi : i<k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at h
    by_cases e : i=k
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def repair (k q hole b : ℕ) (f : ℕ → Bool) : Bool :=
  let w := b % 255 % q
  if w=0 then f b
  else if hole<k then f (plus k q b ((q-w) <<< (8*hole))) else true

variable {k q t : ℕ} [NeZero q]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem repair_true (hq : q≤64) (hk : k*(q-1)<255) (x b : ℕ → ZMod q)
    (hx : ∑ i ∈ range k, x i = 0) (ho : ∀ i < k, i≠t → x i=b i)
    (f : ℕ → Bool) (ht : repair k q t (code k b) f = true) :
    f (code k x) = true := by
  let d := x-b
  let u := ∑ i ∈ range k, b i
  have e : code k b % 255 % q=u.val := by
    rw [←ZMod.val_natCast,code_sum hk]
  have off (i : ℕ) (hi : i ∈ range k) (ne : i≠t) : d i=0 :=
    sub_eq_zero.mpr (ho i (mem_range.mp hi) ne)
  have ed : ∑ i ∈ range k, d i = -u := by
    simp only [d,u,Pi.sub_apply,sum_sub_distrib,hx,zero_sub]
  unfold repair at ht
  dsimp only at ht
  rw [e] at ht
  by_cases hole : t<k
  · rw [sum_eq_single_of_mem t (mem_range.mpr hole) off] at ed
    have v : code k d = (-u).val <<< (8*t) := by
      rw [pack_single _ hole,code]
      apply pack_eq
      intro i hi
      split
      · next h => rw [h,ed]
      · next h => rw [off i (mem_range.mpr hi) h,ZMod.val_zero]
    have a : code k x = plus k q (code k b) ((-u).val <<< (8*t)) := by
      rw [←v,code_plus hq,show b+d=x by dsimp only [d];abel]
    by_cases z : u.val=0
    · have t0 := ZMod.val_injective q (show u.val=(0:ZMod q).val by simpa using z)
      rw [ite_eq_left z] at ht
      have dm : code k d=0 := by rw [v,t0];simp
      rw [show x=b+d by dsimp only [d];abel,←code_plus hq,dm,←code_zero (q:=q) k,
        code_plus hq,add_zero]
      exact ht
    · rw [ite_eq_right z,ite_eq_left hole] at ht
      rw [a,neg_val,Nat.mod_eq_of_lt (by have := ZMod.val_lt u;omega : q-u.val<q)]
      exact ht
  · have a (i : ℕ) (hi : i<k) : x i=b i := ho i hi (by omega)
    have t0 : u=0 := (sum_congr rfl (fun i hi => (a i (mem_range.mp hi)).symm)).trans hx
    rw [t0,ZMod.val_zero,ite_eq_left rfl] at ht
    rwa [code_eq a]

namespace Key
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
def tests (K : Key) (n q : ℕ) (f : ℕ → Bool) : Bool :=
  below (fun j =>
    let w := K.headWord (n+1) j
    below (fun e => repair (n+1) q (K.hole j) (plus (n+1) q w (e*stripe (n+1))) f) q)
    (K.r+1)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem tests_true {K : Key} {P : AP} (h : K.Valid P.n q) (u : K.Padded P.n q)
    (hq : q≤64) (hk : (P.n+1)*(q-1)<255) (hw : P.IsPower q)
    (f : ℕ → Bool) (ht : K.tests P.n q f=true) :
    f (code (P.n+1) (K.net P.n q P.peak)) = true := by
  obtain ⟨j,l,e,he⟩ := line_of_ap h hw
  unfold tests at ht
  have b := below_true ht (Nat.lt_succ_of_le l)
  dsimp only at b
  have m := below_true b (ZMod.val_lt e)
  rw [head_eq h u l,show e.val*stripe (P.n+1)=code (P.n+1) (fun _=>e) by
    rw [stripe_mul];rfl,code_plus hq] at m
  exact repair_true hq hk _ _ (Necessary.net_sum K hw)
    (fun i hi => he i (Nat.le_of_lt_succ hi)) f m

end Key
end Next672.Oct
end

end

section

noncomputable section
namespace Next672.Oct
open Finset

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def sig (n q : ℕ) (ps : List ℕ) (f : ℕ → ℕ) := ps.map fun p => word n q p (f p)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def Extends (n q : ℕ) (ps : List ℕ) (f : ℕ → ℕ) (A : List (ℕ → ℕ)) : Prop :=
  sig n q ps f ∈ A.map (sig n q ps)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def FitsRows (n q : ℕ) := n<128 ∧ q≤64 ∧ (n+1)*(q-1)<255
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
instance (n q : ℕ) : Decidable (FitsRows n q) := by unfold FitsRows;infer_instance

namespace Key
variable {n q p t : ℕ} {ps : List ℕ} {K : Key}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def value (K : Key) (n q p t : ℕ) : ℕ → ZMod q :=
  fun i => K.chi q p * column n q p t i

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def bill (K : Key) (n q : ℕ) (f : ℕ → ℕ) (ps : List ℕ) : ℕ → ZMod q :=
  (ps.map (fun p => K.value n q p (f p))).sum

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def debit (K : Key) (n q p t : ℕ) : ℕ :=
  if K.digit p % q=0 then 0 else if q=2 then word n q p t
  else changeCol n q p (q-K.digit p % q) t

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def discount (K : Key) (n q : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => plus (n+1) q (K.debit n q p (f p)) (K.discount n q f ps)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def tickets (K : Key) (n q p : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n+2)).map (fun t => (word n q p t,K.debit n q p t))).eraseDups

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def maxCost (k q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | v::vs => max (count k q v.2) (maxCost k q vs)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def limitCost (K : Key) (n q : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => maxCost (n+1) q (K.tickets n q p) + K.limitCost n q ps

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma tickets_mem (K : Key) (q p : ℕ) (l : t≤n+1) :
    (word n q p t,K.debit n q p t) ∈ K.tickets n q p :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma maxCost_le {v : ℕ × ℕ} {vs : List (ℕ × ℕ)} (k q : ℕ) (h : v ∈ vs) :
    count k q v.2 ≤ maxCost k q vs := by
  induction vs with
  | nil => simp at h
  | cons a s ih =>
    rw [maxCost]
    rcases List.mem_cons.mp h with rfl|l
    · exact le_max_left _ _
    · exact le_trans (ih l) (le_max_right _ _)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma bill_cons (K : Key) (n q p : ℕ) (f : ℕ → ℕ) (ps : List ℕ) :
    K.bill n q f (p::ps) = K.value n q p (f p) + K.bill n q f ps := by
  simp [bill]

variable [NeZero q]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma debit_eq (K : Key) (l : n<128) (pr : p.Prime) (q t : ℕ) [NeZero q] :
    K.debit n q p t = code (n+1) (-K.value n q p t) := by
  unfold debit
  split
  · next h =>
      have e : K.chi q p=0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      simp [value,e,code]
  · next h =>
      split
      · next e =>
          subst q
          have c : -K.chi 2 p = 1 := by
            apply ZMod.val_injective 2
            rw [neg_val,chi,ZMod.val_natCast,show K.digit p % 2=1 by omega]
            decide
          rw [word_eq pr l]
          apply code_eq
          intro i _
          rw [Pi.neg_apply,value,←neg_mul,c,one_mul]
      · rw [change_eq pr l]
        apply code_eq
        intro i _
        have e : (↑(q-K.digit p % q):ZMod q) = -K.chi q p := by
          rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le,ZMod.natCast_self,zero_sub,
            ←ZMod.val_natCast,ZMod.natCast_zmod_val]
          rfl
        rw [e,Pi.neg_apply,neg_mul];rfl

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma discount_eq (K : Key) (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f g : ℕ → ℕ} (h : sig n q ps f = sig n q ps g) :
    K.discount n q f ps = code (n+1) (-K.bill n q g ps) := by
  induction ps with
  | nil => simp [bill,discount]
  | cons p ps ih =>
    have prp := pr p List.mem_cons_self
    have l := List.cons.inj (show word n q p (f p) :: sig n q ps f =
      word n q p (g p) :: sig n q ps g from h)
    have a := (word_iff fit.2.1 prp fit.1).mp l.1
    have b : K.debit n q p (f p)=code (n+1) (-K.value n q p (g p)) := by
      rw [debit_eq K fit.1 prp]
      apply code_eq
      intro i hi
      simp only [Pi.neg_apply,value,a i (Nat.le_of_lt_succ hi)]
    rw [discount,b,ih (fun p hp => pr p (List.mem_cons_of_mem _ hp)) l.2,
      code_plus fit.2.1,bill_cons,neg_add]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma bound (K : Key) (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f : ℕ → ℕ} (l : ∀ p, f p≤n+1) :
    count (n+1) q (code (n+1) (K.bill n q f ps)) ≤ K.limitCost n q ps := by
  have hk : n+1<255 := by have := fit.1;omega
  induction ps with
  | nil => rw [code_count fit.2.1 hk];simp [bill,limitCost]
  | cons p ps ih =>
    have e := maxCost_le (n+1) q (K.tickets_mem q p (l p))
    dsimp only at e
    rw [debit_eq K fit.1 (pr p List.mem_cons_self),code_count fit.2.1 hk] at e
    simp only [Pi.neg_apply,neg_eq_zero] at e
    rw [limitCost,bill_cons]
    apply le_trans (count_add fit.2.1 hk _ _)
    apply Nat.add_le_add _ (ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)))
    rwa [code_count fit.2.1 hk]

end Key
end Next672.Oct
end

end
