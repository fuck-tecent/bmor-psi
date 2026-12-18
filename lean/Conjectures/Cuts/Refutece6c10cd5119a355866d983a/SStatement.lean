import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.GapTests
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SLargePrime

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
def miss (q d N : ℕ) : ℕ → ℕ → Bool
  | 0, a => d*a^q != N
  | h+1, a => let b := a+2^h
              if N < d*b^q then miss q d N h a else miss q d N h b

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem miss_sound {q d N z : ℕ} (hq : 0<q) (hd : 0<d) (ez : N=d*z^q) :
    ∀ h a, a≤z → z<a+2^h → miss q d N h a = false := by
  intro h
  induction h with
  | zero =>
    intro a h₁ h₂
    have e : z=a := by norm_num at h₂;omega
    simp [miss,ez,e]
  | succ h ih =>
    intro a h₁ h₂
    rw [pow_succ] at h₂
    simp only [miss]
    split
    · next e =>
        have ht : z < a+2^h := by
          by_contra! f
          exact e.not_ge (ez ▸ Nat.mul_le_mul_left d (Nat.pow_le_pow_left f q))
        exact ih a h₁ ht
    · next e =>
        have ht : a+2^h ≤ z := by
          by_contra! f
          apply e
          rw [ez]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left f hq.ne') hd
        exact ih _ ht (by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
def rowClear (q h x y : ℕ) : Bool :=
  let X := x^q
  let Y := y^q
  let D := X-Y
  miss q 2 (X+Y) h 0 && miss q 2 D h 0 &&
    miss q 1 (4*D) h 0 && miss q 1 (8*D) h 0 && miss q 1 (12*D) h 0 &&
    miss q 1 (24*D) h 0 && miss q 1 (48*D) h 0 && miss q 1 (240*D) h 0

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
def SmallCheck (q h b : ℕ) :=
  ∀ x : Fin b, ∀ y : Fin x.val, 0<y.val → rowClear q h x.val y.val = true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
instance (q h b : ℕ) : Decidable (SmallCheck q h b) := by unfold SmallCheck;infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
lemma avoid {q h N d z : ℕ} (hq : 0<q) (hd : 0<d)
    (hit : miss q d N h 0=true) (cap : N < (2^h)^q) : N≠d*z^q := by
  intro he
  have m : z<2^h := lt_of_not_ge fun b =>
    (Nat.pow_le_pow_left b q).not_gt
      ((Nat.le_mul_of_pos_left _ hd).trans_lt (he ▸ cap))
  have hv := miss_sound hq hd he h 0 (Nat.zero_le _) (by omega)
  rw [hit] at hv
  contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem smallCheck_sound {q h b : ℕ} (hq : 0<q)
    (big : 240 * 2^(exponentBound q) ≤ (2^h)^q)
    (xb : 2^(exponentBound q) ≤ b^q) (pass : SmallCheck q h b) : NoBounded q := by
  intro x y z hy hxy lx
  have xlt : x<b := lt_of_not_ge fun e => lx.not_ge (xb.trans (Nat.pow_le_pow_left e _))
  have test := pass ⟨x,xlt⟩ ⟨y,hxy⟩ hy
  change rowClear q h x y = true at test
  simp only [rowClear,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨t₁,t₂⟩,t₄⟩,t₈⟩,t₁₂⟩,t₂₄⟩,t₄₈⟩,t₂₄₀⟩ := test
  have ly := Nat.pow_lt_pow_left hxy hq.ne'
  constructor
  · rintro (e|e)
    · exact avoid hq (by decide) t₁ (by omega) e
    · exact avoid (z:=z) hq (by decide) t₂ (by omega) (by omega)
  · intro a ha e
    unfold EqScaled at e
    have ht : a*(x^q-y^q) = 1*z^q := by rw [Nat.mul_sub];omega
    have hm : a*(x^q-y^q) < (2^h)^q := by
      have t : a ≤ 240 := by unfold Coeff at ha;omega
      exact (Nat.mul_le_mul_right _ t).trans_lt (by omega)
    apply avoid hq (by decide) _ hm ht
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Next672

end

section

namespace Next672
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem b19 : NoBounded 19 := smallCheck_sound (b:=8) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem b17 : NoBounded 17 := smallCheck_sound (b:=10) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem b13 : NoBounded 13 := smallCheck_sound (b:=20) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem b11 : NoBounded 11 := smallCheck_sound (b:=35) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Next672

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def NoPower (k l : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → a.Coprime d →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*d)) ≠ y^l

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem prime_range {k q : ℕ} (hk : 35 ≤ k) (hq : 2 ≤ q)
    (h : (q = 2 ∧ 110 ≤ k) ∨ (q = 3 ∧ 39 ≤ k) ∨ 5 ≤ q) : NoPower k q := by
  intro a d ha hd hc y hy
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  apply P.no_power hq (by change (q = 2 ∧ 109 ≤ k-1) ∨ (q = 3 ∧ 38 ≤ k-1) ∨ 5 ≤ q;omega)
  exact ⟨y,by simpa [P,AP.total,AP.term,Nat.sub_add_cancel (show 1 ≤ k by omega)] using hy⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem of_dvd {k l q : ℕ} (hq : q ∣ l) (hs : NoPower k q) : NoPower k l := by
  obtain ⟨m,rfl⟩ := hq
  intro a d ha hd hc y
  rw [pow_mul']
  exact hs a d ha hd hc _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem long_progressions {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 110 ≤ k) (hl : 2 ≤ l) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^l := by
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  have hh := hq.eq_two_or_odd
  exact of_dvd hql (prime_range (by omega) hq.two_le (by have := hq.two_le; omega)) a d ha hd hc y

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
structure ShortRanges : Prop where
  short : ∀ k q : ℕ, 4 ≤ k → k ≤ 34 → q.Prime → NoPower k q
  square : ∀ k : ℕ, 35 ≤ k → k ≤ 109 → NoPower k 2
  cube : ∀ k : ℕ, 35 ≤ k → k ≤ 38 → NoPower k 3

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem complete_of_short (s : ShortRanges) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply of_dvd hql
  by_cases h0 : k ≤ 34
  · exact s.short k q hk h0 hq
  by_cases h2 : q = 2 ∧ k ≤ 109
  · rw [h2.1]; exact s.square k (by omega) h2.2
  by_cases h3 : q = 3 ∧ k ≤ 38
  · rw [h3.1]; exact s.cube k (by omega) h3.2
  have := hq.eq_two_or_odd
  have := hq.two_le
  exact prime_range (by omega) hq.two_le (by omega)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
structure Published : Prop where
  ghp : ∀ k q : ℕ, 4 ≤ k → k ≤ 34 → q.Prime → NoPower k q
  htt : ∀ k : ℕ, 35 ≤ k → k ≤ 38 → NoPower k 3
  consecutive : ∀ k a : ℕ, 35 ≤ k → k ≤ 109 → 0 < a →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*1)) ≠ y^2
  hlst : ∀ k a d : ℕ, 4 ≤ k → k ≤ 109 → 2 ≤ a → 2 ≤ d → a.Coprime d →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*d)) ≠ y^2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem Published.toShort (s : Published) : ShortRanges := by
  refine ⟨s.ghp,?_,s.htt⟩
  intro k hk hu a d ha hd hc y
  by_cases h1 : d = 1
  · subst d; exact s.consecutive k a hk hu ha y
  by_cases ha1 : a = 1
  · have hc' := Nat.coprime_add_self_left.mpr hc
    have hh := s.hlst (k-1) (a+d) d (by omega) (by omega) (by omega) (by omega) hc' y
    have he : (∏ i ∈ range k, (a+i*d)) = ∏ i ∈ range (k-1), (a+d+i*d) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), prod_range_succ']
      simp only [zero_mul,add_zero,ha1,mul_one]
      apply prod_congr rfl; intro i _; ring
    rw [he]
    exact hh
  exact s.hlst k a d (by omega) hu (by omega) (by omega) hc y

end Step672
end

end
