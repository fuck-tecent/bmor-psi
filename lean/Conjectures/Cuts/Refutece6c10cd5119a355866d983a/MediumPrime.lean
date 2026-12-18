import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Normal
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.High

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def PairTest (n q r m s t : ℕ) : Prop :=
  ∀ a b : Fin (n+2), Normal n r m (TwoCol n q a b) →
    Normal n s t (TwoCol n q a b) → ∃ u : Fin (n+2), MatchTwo n q a b u
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
instance (n q r m s t : ℕ) : Decidable (PairTest n q r m s t) := by
  unfold PairTest;infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma small_pair {n q : ℕ} (hn : n=3 ∨ n=4) (hq : Listed q) :
    ∃ r m s t : ℕ, r.Prime ∧ q*m=r-1 ∧ s.Prime ∧ q*t=s-1 ∧ PairTest n q r m s t := by
  rcases hn with rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,2,11,2,by decide +kernel⟩
  · exact ⟨29,4,29,4,by decide +kernel⟩
  · exact ⟨23,2,23,2,by decide +kernel⟩
  · exact ⟨53,4,53,4,by decide +kernel⟩
  · exact ⟨103,6,103,6,by decide +kernel⟩
  · exact ⟨191,10,191,10,by decide +kernel⟩
  · exact ⟨11,2,31,6,by decide +kernel⟩
  · exact ⟨29,4,29,4,by decide +kernel⟩
  · exact ⟨23,2,23,2,by decide +kernel⟩
  · exact ⟨79,6,79,6,by decide +kernel⟩
  · exact ⟨103,6,103,6,by decide +kernel⟩
  · exact ⟨191,10,191,10,by decide +kernel⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem AP.small_listed (P : AP) {q : ℕ} (hn : P.n ≤ 4) (hw : P.IsPower q)
    (hq : Listed q) : False := by
  obtain ⟨r,m,s,t,pr,er,ps,es,h⟩ :=
    small_pair (show P.n=3 ∨ P.n=4 by have := P.hn;omega) hq
  have ap : 0<q := by unfold Listed at hq;omega
  have c : basisCoef P.n q P.peak = TwoCol P.n q (P.peak 2) (P.peak 3) :=
    funext (P.two_basis hn q)
  have e₁ := P.normal hw ap pr er
  have e₂ := P.normal hw ap ps es
  rw [c] at e₁ e₂
  obtain ⟨u,hu⟩ := h ⟨_,Nat.lt_succ_of_le (P.peak_le 2)⟩
    ⟨_,Nat.lt_succ_of_le (P.peak_le 3)⟩ e₁ e₂
  exact P.listed_pattern hw (P.from_match (t:=u) hn hu) hq

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem small_listed {k q : ℕ} (hk : k=4 ∨ k=5) (hq : Listed q) : Step672.NoPower k q := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  exact P.small_listed (by dsimp [P];omega) hp hq
end Next672

end

section

noncomputable section
namespace Next672

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def Sextic : Prop :=
  ∀ X Y W : ℤ, 0 < X → 0 < W →
    Y^2 = X^6-3*X^3*W^3+9*W^6 → X = 2*W

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma exceptional {r s t u : ℤ} (hr : 0< r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (e : 6*r^3 + 4*t^3 = 2*s^3) (f : s^3 + 9*u^3 = 8*t^3)
    (barrier : Sextic) : s^3 = 27*u^3 := by
  have h : 4*r^3=s^3-3*u^3 := by omega
  have x : (4*r*t)^3 = 2*(s^3-3*u^3)*(s^3+9*u^3) := by
    rw [←h,f];ring
  have y : (2*(s^6+27*u^6))^2 =
      (4*r*t)^6 - 3*(4*r*t)^3*(2*s*u)^3 + 9*(2*s*u)^6 := by
    rw [show (4*r*t)^6 = ((4*r*t)^3)^2 by ring,x];ring
  have eq := barrier _ _ _ (by positivity) (by positivity) y
  rw [eq] at x
  have zz : (s^3-27*u^3)*(s^3+u^3)=0 := by linarith only [x]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (by positivity))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def order4 (a b i j k l : ℕ) :=
  TwoCol 3 3 a b i=6 ∧ TwoCol 3 3 a b j=1 ∧ TwoCol 3 3 a b k=4 ∧ TwoCol 3 3 a b l=9
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
instance (a b i j k l : ℕ) : Decidable (order4 a b i j k l) := by unfold order4;infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma check_four : ∀ a b : Fin 5, (∃ x y : Fin 7, AtPair 3 3 7 2 a b x y) →
    (∃ t : Fin 5, MatchTwo 3 3 a b t) ∨ order4 a b 0 1 2 3 ∨ order4 a b 3 2 1 0 :=
  by decide +kernel

namespace AP
variable (P : AP)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma exc_order (hn : P.n=3) (hw : P.IsPower 3)
    {i j k l : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hl : l ≤ 3)
    (e : P.term i + P.term k = 2*P.term j) (f : P.term j + P.term l = 2*P.term k)
    (cop : (P.term j).Coprime (P.term k))
    (o : order4 (P.peak 2) (P.peak 3) i j k l) (barrier : Sextic) : False := by
  have obtainRoot (p : ℕ) (hp : p ≤ 3) :
      ∃ z : ℕ, 0 < z ∧ P.term p = TwoCol 3 3 (P.peak 2) (P.peak 3) p * z^3 := by
    obtain ⟨z,eq⟩ := P.representatives hw (by decide) (show p ≤ P.n by omega)
    rw [P.two_basis (by omega),hn] at eq
    have pos := P.term_pos p
    exact ⟨z,by by_contra! dz;rw [Nat.eq_zero_of_le_zero dz] at eq;norm_num at eq;omega,eq⟩
  obtain ⟨r,hr,rr⟩ := obtainRoot i hi
  obtain ⟨s,hs,ss⟩ := obtainRoot j hj
  obtain ⟨t,ht,tt⟩ := obtainRoot k hk
  obtain ⟨u,hu,uu⟩ := obtainRoot l hl
  obtain ⟨a,b,c,d⟩ := o
  rw [a] at rr
  rw [b,one_mul] at ss
  rw [c] at tt
  rw [d] at uu
  rw [rr,tt,ss] at e
  rw [ss,uu,tt,←mul_assoc] at f
  have eq : s^3 = 27*u^3 := by
    have z := exceptional (r:=r) (s:=s) (t:=t) (u:=u)
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hu)
      (by exact_mod_cast e) (by exact_mod_cast (show s^3 + 9*u^3 = 8*t^3 from f)) barrier
    exact_mod_cast z
  apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
  exact ⟨3,Nat.prime_three,by rw [ss,eq];omega,by rw [tt];omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem four_cubic (hn : P.n=3) (hw : P.IsPower 3) (barrier : Sextic) : False := by
  have le : P.n ≤ 4 := by omega
  have e := P.two_necessary le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 5 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 5 := by have := P.peak_le 3;omega
  rcases check_four ⟨_,u⟩ ⟨_,v⟩ e with ⟨t,m⟩|o|o
  · apply P.cubic_pattern (t:=t) hw
    · apply P.from_match le;rw [hn];exact m
    · intro h;omega
  · exact P.exc_order hn hw (i:=0) (j:=1) (k:=2) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1).symm o barrier
  · exact P.exc_order hn hw (i:=3) (j:=2) (k:=1) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1) o barrier
end AP

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem four_of_sextic (barrier : Sextic) : Step672.NoPower 4 3 := by
  intro a d ha hd hc y h
  let P : AP := ⟨a,d,3,ha,hd,by decide,hc⟩
  exact P.four_cubic rfl ⟨y,h⟩ barrier
end Next672
end

end

section

noncomputable section
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma vf_non_two (hn : P.n ≤ 33) {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    P.n.factorial.factorization p ≤ 15 := by
  have h : P.n < p^4 :=
    (show P.n < 3^4 by omega).trans_le (Nat.pow_le_pow_left h3 _)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  calc
    _ ≤ ∑ j ∈ Ico 1 4, 33 / 3^j := by
      apply sum_le_sum
      intro j _
      exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left
        (Nat.pow_le_pow_left h3 _) (by positivity))
    _ ≤ 15 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma vf_low_n (hn : P.n ≤ 17) :
    P.n.factorial.factorization 2 ≤ 16 := by
  have h : P.n < 2^5 := by omega
  rw [Nat.factorization_factorial Nat.prime_two (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  exact le_trans (b := ∑ j ∈ Ico 1 5, 17 / 2^j)
    (sum_le_sum fun j _ => Nat.div_le_div_right hn) (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma odd_in_base : ∃ p ∈ P.base, 3 ≤ p := by
  have hn := P.hn
  have a := P.ha
  have d := P.hd
  obtain ⟨p,hp,h₁⟩ := Nat.exists_prime_and_dvd (show P.term 1 ≠ 1 by unfold term; omega)
  obtain ⟨r,hr,h₂⟩ := Nat.exists_prime_and_dvd (show P.term 2 ≠ 1 by unfold term; omega)
  by_cases h : 3 ≤ p
  · exact ⟨p,P.term_in_total hp (by omega) h₁,h⟩
  refine ⟨r,P.term_in_total hr (by omega) h₂,?_⟩
  by_contra! ha
  have e : p=r := by have := hp.two_le; have := hr.two_le; omega
  subst r
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h₂,h₁⟩ (P.adjacent_cop 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma leader_odd {q p : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 33)
    (hp : p ∈ P.base) (h3 : 3 ≤ p) : 8 ≤ P.e p := by
  have h₁ := P.delete_bound hp
  have h₂ := P.vf_lower hw hp
  have h₃ := P.vf_non_two hn (P.prime _ hp) h3
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma big_medium {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 33) :
    P.BigFactor := by
  obtain ⟨p,hp,h3⟩ := P.odd_in_base
  have top : 3^8 ≤ P.top :=
    (Nat.pow_le_pow_left h3 8).trans ((Nat.pow_le_pow_right (P.prime _ hp).pos
      (P.leader_odd hw hq hn hp h3)).trans (P.prime_power_le _))
  by_contra h
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter,mem_range]
    exact ⟨Nat.lt_succ_of_le (le_of_not_gt (fun hn => h ⟨p,hp,hn⟩)),P.prime _ hp⟩
  have pos : (0:ℝ) < P.n := by exact_mod_cast P.n_pos
  have low : ∀ (m : ℕ), P.n^m < P.top → (m:ℝ)*log P.n < P.ht := by
    intro m hv
    have h := log_lt_log (by positivity) (show (P.n:ℝ)^m < P.top by exact_mod_cast hv)
    rwa [log_pow] at h
  rcases le_or_gt P.n 7 with h7|h7
  · have b := (Nat.mul_le_mul_left 3 (card_le_card sub)).trans (prime_card_upto P.n P.hn hn)
    have b' : 3 * (P.base.card:ℝ) ≤ 2*(P.n:ℝ) := by exact_mod_cast b
    have l := low 3 ((Nat.pow_le_pow_left h7 3).trans_lt (lt_of_lt_of_le (by decide) top))
    norm_num at l
    linarith only [P.card_lower, mul_le_mul_of_nonneg_right b' P.ht_pos.le,
      mul_lt_mul_of_pos_left l pos]
  · have count : ∀ n : Fin 34, 8 ≤ n.val →
        2 * ((range (n.val+1)).filter Nat.Prime).card ≤ n.val := by decide +kernel
    have b : 2*P.base.card ≤ P.n :=
      (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (count ⟨P.n,by omega⟩ (by simp;omega))
    have b' : 2 * (P.base.card:ℝ) ≤ P.n := by exact_mod_cast b
    have l := low 2 ((Nat.pow_le_pow_left hn 2).trans_lt (lt_of_lt_of_le (by decide) top))
    norm_num at l
    linarith only [P.card_lower, mul_le_mul_of_nonneg_right b' P.ht_pos.le,
      mul_lt_mul_of_pos_left l pos]
end AP
end Next672
end

end
