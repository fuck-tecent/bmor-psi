import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.OctCost
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Patterns
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SStatement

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
namespace Key
variable {n q p t : ℕ} {ps old fresh : List ℕ} {K : Key}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def walk (K : Key) (n q : ℕ) (out : List (List ℕ)) : List ℕ → List ℕ → ℕ → Bool
  | [], acc, v => if v=0 then out.contains acc else true
  | p::ps,acc,v => if K.limitCost n q (p::ps)<count (n+1) q v then true
    else (K.tickets n q p).all fun a =>
      K.walk n q out ps (a.1::acc) (plus (n+1) q v a.2)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def Covers (K : Key) (n q : ℕ) (ps : List ℕ) : Prop :=
  ps.Nodup ∧ (∀ p ∈ ps, Nat.Prime p ∧ p≤n) ∧
  (∀ p : Fin (n+1), Nat.Prime p.val → p.val ∉ ps → K.digit p.val % q=0)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
instance (K : Key) (n q : ℕ) (ps : List ℕ) : Decidable (K.Covers n q ps) := by
  unfold Covers;infer_instance

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def stage (K : Key) (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) :=
  let out := B.map (sig n q (fresh.reverse++old))
  K.tests n q fun v => A.all fun f =>
    K.walk n q out fresh (sig n q old f) (plus (n+1) q v (K.discount n q f old))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma net_bill (h : K.Covers n q (old++fresh)) (f : ℕ → ℕ) :
    K.net n q f = K.bill n q f old + K.bill n q f fresh := by
  have sub : (old++fresh).toFinset ⊆ smallPrimes n := by
    intro p hp
    have d := h.2.1 p (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le d.2),d.1⟩
  have e : ∑ p ∈ (old++fresh).toFinset, K.value n q p (f p) =
      ∑ p ∈ smallPrimes n, K.value n q p (f p) := by
    apply sum_subset sub
    intro p hp np
    have a := h.2.2 ⟨p,mem_range.mp (mem_filter.mp hp).1⟩ (mem_filter.mp hp).2
      (fun m => np (List.mem_toFinset.mpr m))
    have z : K.chi q p=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero a)
    funext i
    rw [value,z,zero_mul,Pi.zero_apply]
  rw [List.sum_toFinset _ h.1,List.map_append,List.sum_append] at e
  rw [bill,bill,e]
  funext i
  simp [net,value,Finset.sum_apply]

variable [NeZero q]
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem walk_true (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f : ℕ → ℕ} (l : ∀ p, f p≤n+1) (out : List (List ℕ)) (acc : List ℕ)
    (h : K.walk n q out ps acc (code (n+1) (K.bill n q f ps))=true) :
    sig n q ps.reverse f ++ acc ∈ out := by
  induction ps generalizing acc with
  | nil =>
    simpa [walk,bill,sig] using h
  | cons p ps ih =>
    rw [walk,ite_eq_right (not_lt.mpr (K.bound fit pr l))] at h
    have e := List.all_eq_true.mp h _ (K.tickets_mem q p (l p))
    dsimp only at e
    rw [debit_eq K fit.1 (pr p List.mem_cons_self),code_plus fit.2.1,bill_cons, add_right_comm,add_neg_cancel,zero_add] at e
    simpa [sig] using ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)) _ e

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem stage_true {P : AP} {A B : List (ℕ → ℕ)} (fit : FitsRows P.n q)
    (h : K.Valid P.n q) (u : K.Padded P.n q) (c : K.Covers P.n q (old++fresh))
    (t : K.stage P.n q old fresh A B=true)
    (hw : P.IsPower q) (ha : Extends P.n q old P.peak A) :
    Extends P.n q (fresh.reverse++old) P.peak B := by
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp ha
  unfold stage at t
  dsimp only at t
  have e := List.all_eq_true.mp (tests_true h u fit.2.1 fit.2.2 hw _ t) f hf
  have pr₁ (p : ℕ) (hp : p ∈ old) := (c.2.1 p (List.mem_append.mpr (.inl hp))).1
  have pr₂ (p : ℕ) (hp : p ∈ fresh) := (c.2.1 p (List.mem_append.mpr (.inr hp))).1
  rw [K.discount_eq fit pr₁ eq,code_plus fit.2.1,net_bill c, add_right_comm,add_neg_cancel,zero_add,eq] at e
  have v := walk_true fit pr₂ P.peak_le _ _ e
  simpa only [Extends,sig,List.map_append] using v
end Key
end Next672.Oct
end

end

section

noncomputable section
namespace Next672.Oct
variable {n q : ℕ} {ps old fresh : List ℕ} {A B : List (ℕ → ℕ)}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def Reached (n q : ℕ) (ps : List ℕ) (A : List (ℕ → ℕ)) : Prop :=
  ∀ P : AP, P.n=n → P.IsPower q → Extends n q ps P.peak A

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def centers (n q : ℕ) : List ℕ :=
  if q=2 then [0,n,n+1] else List.range (n+2)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def seeds (n q : ℕ) := (centers n q).map fun t => fun _ : ℕ => t

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def Complete (n : ℕ) (ps : List ℕ) : Prop :=
  ∀ p : Fin (n+1), Nat.Prime p.val → p.val ∈ ps
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
instance (n : ℕ) (ps : List ℕ) : Decidable (Complete n ps) := by
  unfold Complete;infer_instance

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def Classified (n q : ℕ) : Prop :=
  ∀ P : AP, P.n=n → P.IsPower q → ∃ t ∈ centers n q, P.Pattern q t

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def Pass (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) (K : Key) : Prop :=
  K.Valid n q ∧ K.Padded n q ∧ K.Covers n q (old++fresh) ∧ K.stage n q old fresh A B=true

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
instance (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) (K : Key) :
    Decidable (Pass n q old fresh A B K) := by unfold Pass;infer_instance

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem start (n q : ℕ) : Reached n q [] [fun _ => 0] := by
  intro P _ _
  simp [Extends,sig]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem extend [NeZero q] (fit : FitsRows n q) (re : Reached n q old A) (fresh : List ℕ)
    (B : List (ℕ → ℕ)) (K : Key) (pass : Pass n q old fresh A B K) :
    Reached n q (fresh.reverse++old) B := by
  intro P e hw
  subst n
  exact Key.stage_true fit pass.1 pass.2.1 pass.2.2.1 pass.2.2.2 hw (re P rfl hw)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma entry {p : ℕ} {f g : ℕ → ℕ} (h : sig n q ps f = sig n q ps g) (a : p ∈ ps) :
    word n q p (f p) = word n q p (g p) := by
  induction ps with
  | nil => simp at a
  | cons r rs ih =>
    have e := List.cons.inj (show word n q r (f r)::sig n q rs f = word n q r (g r)::sig n q rs g from h)
    rcases List.mem_cons.mp a with rfl|l
    · exact e.1
    · exact ih e.2 l

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem finish [NeZero q] (fit : FitsRows n q) (re : Reached n q ps (seeds n q))
    (all : Complete n ps) : Classified n q := by
  intro P e hw
  subst n
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp (re P rfl hw)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  refine ⟨t,ht,fun p pr l => ?_⟩
  have a : p ∈ ps := all ⟨p,Nat.lt_succ_of_le l⟩ pr
  have m : word P.n q p t = word P.n q p (P.peak p) :=
    entry eq a
  exact (word_iff fit.2.1 pr fit.1).mp m.symm

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem Classified.square (cl : Classified n 2) (hn : 12≤n) : Step672.NoPower (n+1) 2 := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,by omega,hc⟩
  have hw : P.IsPower 2 := ⟨y,e⟩
  obtain ⟨t,l,h⟩ := cl P rfl hw
  apply P.square_endpoints hw hn
  simp [centers] at l
  rcases l with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
end Next672.Oct
end

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_10 : Classified 9 11 := by
  have fit : FitsRows 9 11 := by decide +kernel
  have h0 := start 9 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 11)
    ⟨23,2,4,0x5030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_11 : Classified 10 11 := by
  have fit : FitsRows 10 11 := by decide +kernel
  have h0 := start 10 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 11)
    ⟨23,2,4,0x705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_12 : Classified 11 11 := by
  have fit : FitsRows 11 11 := by decide +kernel
  have h0 := start 11 11
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 11)
    ⟨23,2,4,0xa0705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_13 : Classified 12 11 := by
  have fit : FitsRows 12 11 := by decide +kernel
  have h0 := start 12 11
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 12 11)
    ⟨23,2,4,0xa0a0705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_6 : Classified 5 11 := by
  have fit : FitsRows 5 11 := by decide +kernel
  have h0 := start 5 11
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 11)
    ⟨23,2,4,0x60208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_7 : Classified 6 11 := by
  have fit : FitsRows 6 11 := by decide +kernel
  have h0 := start 6 11
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 11)
    ⟨23,2,4,0x9060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_8 : Classified 7 11 := by
  have fit : FitsRows 7 11 := by decide +kernel
  have h0 := start 7 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 11)
    ⟨23,2,4,0x409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_11_9 : Classified 8 11 := by
  have fit : FitsRows 8 11 := by decide +kernel
  have h0 := start 8 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 11)
    ⟨23,2,4,0x30409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end
