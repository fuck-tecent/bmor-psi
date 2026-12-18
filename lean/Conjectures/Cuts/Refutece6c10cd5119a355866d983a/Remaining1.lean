import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SQBits
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SQNone

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.SQ

open Oct Finset

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def options (n p : ℕ) := ((List.range (n+2)).map (word n 2 p)).eraseDups

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def coeff (a b c d i : ℕ) : ℕ := 2^read a i*(3^read b i*(5^read c i*7^read d i))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def agree (n a b c d t : ℕ) : Bool :=
  a == word n 2 2 t && b == word n 2 3 t && c == word n 2 5 t && d == word n 2 7 t

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def smallTest (n : ℕ) : Bool :=
  (options n 2).all fun a =>
  (options n 3).all fun b =>
  (options n 5).all fun c =>
  (options n 7).all fun d =>
  common 8 2 (coeff a b c d) n == 0 || common 3 3 (coeff a b c d) n == 0 ||
    (centers n 2).any (agree n a b c d)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem ok (P : AP) (p : ℕ) : word P.n 2 p (P.peak p) ∈ options P.n p := by
  rw [options,List.mem_eraseDups]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (P.peak_le _)),rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem allSmall :
    (range 9).filter Nat.Prime = ({2,3,5,7}:Finset ℕ) := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def used (P : AP) (p : ℕ) := word P.n 2 p (P.peak p)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem coeff_eq (P : AP) (l : P.n≤8) {i : ℕ} (hi : i≤P.n) :
    basisCoef P.n 2 P.peak i=coeff (used P 2) (used P 3) (used P 5) (used P 7) i := by
  have sub : (range (P.n+1)).filter Nat.Prime ⊆ (range 9).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter,mem_range] at hp ⊢
    exact ⟨by omega,hp.2⟩
  have exp (p : ℕ) (pr : p.Prime) :
      read (used P p) i = (column P.n 2 p (P.peak p) i).val := by
    unfold used
    rw [word_eq pr (by omega),Next672.Oct.code]
    exact read_pack ((vfit _ _).up (by decide)) (Nat.lt_succ_of_le hi)
  unfold basisCoef
  rw [prod_subset sub,allSmall]
  · simp [coeff,exp 2 (by decide),exp 3 (by decide),exp 5 (by decide),exp 7 (by decide)]
  · intro p hp he
    have pr := (mem_filter.mp hp).2
    have ll : P.n<p := by
      by_contra! h
      exact he (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)
    simp [column_large hi pr ll]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem result (n : ℕ) (l : n≤8) (h : smallTest n=true) : Classified n 2 := by
  intro P e hw
  subst n
  have hC : ∀ i≤P.n, ∃ x : ℕ, P.term i =
      coeff (used P 2) (used P 3) (used P 5) (used P 7) i*x^2 := by
    intro i hi
    rw [←coeff_eq P l hi]
    exact P.representatives hw (by decide) hi
  have h8 := compatible (m:=8) (p:=2) P _ (by decide) (by decide) (by decide) hC
  have h3 := compatible (m:=3) (p:=3) P _ (by decide) (by decide) (by decide) hC
  unfold smallTest at h
  have ha := List.all_eq_true.mp h _ (ok P 2)
  have hb := List.all_eq_true.mp ha _ (ok P 3)
  have hc := List.all_eq_true.mp hb _ (ok P 5)
  have hd := List.all_eq_true.mp hc _ (ok P 7)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,agree,Bool.and_eq_true] at hd
  rcases hd with ((h0|h0)|⟨t,ht,⟨⟨u,v⟩,w⟩,z⟩)
  · exact (h8 h0).elim
  · exact (h3 h0).elim
  refine ⟨t,ht,fun p pr le => ?_⟩
  apply (word_iff (by decide : 2≤64) pr (by omega)).mp
  have pp : p∈(range 9).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  rw [allSmall] at pp
  simp at pp
  rcases pp with rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · exact w
  · exact z

end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem short5 : Oct.Classified 5 2 := result _ (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem short6 : Oct.Classified 6 2 := result _ (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem short7 : Oct.Classified 7 2 := result _ (by decide) (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem short8 : Oct.Classified 8 2 := result _ (by decide) (by decide +kernel)
end Next672.SQ
end

end

section

noncomputable section
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset Oct SQ
variable {k q l : ℕ}

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem frames_empty {n : ℕ} (h : 5≤n) (u : n≤11) {B : ℕ → ℕ} (H : Frame n B) : False := by
  interval_cases n
  · exact H.elim no6 1 2 3 60 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no7 2 4 5 120 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no8 2 5 7 840 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no9 2 3 5 5040 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no9 2 3 5 15120 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no11 2 4 7 10080 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no12 4 9 11 332640 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem short_square {n : ℕ} (h : 5≤n) (u : n≤11) : NoPower (n+1) 2 := by
  have c : Classified n 2 := by
    by_cases l : 9≤n
    · exact square_class (k:=n+1) (by omega) (by omega)
    interval_cases n
    · exact short5
    · exact short6
    · exact short7
    · exact short8
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,by omega,hc⟩
  have hw : P.IsPower 2 := ⟨y,e⟩
  obtain ⟨t,ht,hp⟩ := c P rfl hw
  have f : P.Pattern 2 0 ∨ P.Pattern 2 P.n := by
    simp [centers] at ht
    rcases ht with rfl|rfl|rfl
    · exact .inl hp
    · exact .inr hp
    · exact (P.square_zero hw hp (Nat.lt_succ_self _)).elim
  obtain ⟨B,H⟩ := orient P hw f
  exact frames_empty h u H

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem all_squares (hk : 4≤k) : NoPower k 2 := by
  by_cases hi : 13≤k
  · exact square_from_13 hi
  by_cases lo : k≤5
  · exact small_complete (by omega) Nat.prime_two (by omega)
  have z := short_square (n:=k-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at z

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem all_from_5 (hk : 5≤k) (hl : 2≤l) : NoPower k l := by
  rcases Nat.even_or_odd l with h|h
  · exact Step672.of_dvd (even_iff_two_dvd.mp h) (all_squares (by omega))
  · exact all_odd_from_5 hk hl h

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem reduction1 (h : NoPower 4 3) : Remaining8 := by
  intro ⟨k,q⟩ hz
  simp [pairs8] at hz
  rcases hz with ⟨rfl,rfl⟩|⟨lo,rfl⟩
  · exact h
  · exact all_squares (by omega)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem finset_of_1 (h : NoPower 4 3) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_8 (reduction1 h)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem equivalent_last :
    (∀ k l : ℕ, l > 1 → k ≥ 4 → NoPower k l) ↔ NoPower 4 3 := by
  constructor
  · exact fun z => z 4 3 (by decide) (by decide)
  intro rem k l hl hk
  by_cases long : 5≤k
  · exact all_from_5 long hl
  have k4 : k=4 := by omega
  subst k
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  by_cases p3 : p=3
  · rwa [p3]
  exact small_complete (by omega) pr (by omega)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 100000 in
theorem finset_of_sextic (h : Sextic) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_1 (four_of_sextic h)
end Next672
end

end
