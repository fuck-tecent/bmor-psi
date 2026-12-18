import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KMap
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumPrime
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Remaining1

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma rz (n : ℤ) : R3.Reg (n:M) := by
  simpa only [map_intCast] using R3.reg n

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cast_g {n : ℤ} (d : 3∣n) : R3.G (n:M) 4 := by
  obtain ⟨a,rfl⟩ := d
  push_cast
  exact (v3.g.mul_reg (rz a)).mono (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cast_sq {n : ℤ} (d : ¬3∣n) : R3.Cong 4 ((n:M)^2) 1 := by
  have p : 3∣n^2-1 := by
    have f : 3∣n-1 ∨ 3∣n+1 := by omega
    rw [show n^2-1=(n-1)*(n+1) by ring]
    rcases f with s|s
    · exact dvd_mul_of_dvd_left s _
    · exact dvd_mul_of_dvd_right s _
  simpa [Place.Cong] using cast_g p

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma extract (a : ℤ) (h : a≠0) : ∃ k : ℤ, 0≤k ∧ ∃ z : ℤ, ¬3∣z ∧ (a:M)=(z:M)*θ^k := by
  suffices aux : ∀ n : ℕ, ∀ b : ℤ, b.natAbs≤n → b≠0 →
      ∃ k : ℤ, 0≤k ∧ ∃ z : ℤ, ¬3∣z ∧ (b:M)=(z:M)*θ^k from aux a.natAbs a le_rfl h
  intro n
  induction n with
  | zero => intro b l v;omega
  | succ n ih =>
    intro b l v
    by_cases d : 3∣b
    · obtain ⟨c,rfl⟩ := d
      obtain ⟨k,hk,z,hz,p⟩ := ih c (by omega) (by omega)
      refine ⟨k+3,by omega,z,hz,?_⟩
      rw [Int.cast_mul,p,zpow_add₀ θne,show θ^(3:ℤ)=3 by norm_num;exact θ3]
      push_cast
      ring
    · exact ⟨0,le_rfl,b,d,by simp⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem rational_sextic {X W Y : ℤ} (w : ¬3∣W) (p : 3∣X-2*W)
    (e : Y^2=X^6-3*X^3*W^3+9*W^6) : X=2*W := by
  by_contra a
  obtain ⟨k,hk,z,hz,j⟩ := extract (X-2*W) (sub_ne_zero.mpr a)
  have s := cast_sq w
  have t := sq_unit (s.unit R3.u1 (by decide))
  have n := t.ne
  have g : (X:M)/W-2=((X-2*W:ℤ):M)/W := by push_cast;field_simp
  have c : R3.Cong 4 ((X:M)/W) 2 := by rw [Place.Cong,g];exact (cast_g p).div_u t
  have l : (X:M)/W-2=(z/W:M)*θ^k := by rw [g,j];ring
  have u : R3.Cong 4 ((z/W:M)^2) 1 := by
    rw [div_pow,div_eq_mul_inv]
    have r := s.inv (t.pow 2) R3.u1
    rw [inv_one] at r
    exact (cast_sq hz).mul_one r (by decide)
  apply sextic_gap c (by simp) (y:=(Y:M)/W^3) (by simp) _ hk l u
  field_simp
  exact_mod_cast (show Y^2=X^3*(X^3-W^3*3)+W^6*9 by rw [e];ring)

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma table9 : ∀ s t r u : ZMod 9, 3*s^3≠0 → 4*r^3=s^3-3*u^3 →
    s^3+9*u^3=8*t^3 → 3*(2*s*u)≠0 ∧ 3*(4*r*t-2*(2*s*u))=0 := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma mod9 {n : ℤ} : 3*(n:ZMod 9)=0 ↔ 3∣n := by
  rw [show (3:ZMod 9)*n=((3*n:ℤ):ZMod 9) by push_cast;rfl,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma residues {r s t u : ℤ} (hs : ¬3∣s^3) (h : 4*r^3=s^3-3*u^3)
    (f : s^3 + 9*u^3 = 8*t^3) : ¬3∣2*s*u ∧ 3∣4*r*t-2*(2*s*u) := by
  rw [←mod9,←mod9]
  rw [←mod9] at hs
  push_cast at hs ⊢
  exact table9 _ _ _ _ hs (by simpa using congrArg (fun z:ℤ => (z:ZMod 9)) h)
    (by simpa using congrArg (fun z:ℤ => (z:ZMod 9)) f)

end Next672.K6

namespace Next672
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma exceptional_prime {r s t u : ℤ} (_hr : 0< r) (hs : 0<s) (_ht : 0<t) (hu : 0<u)
    (e : 6*r^3 + 4*t^3 = 2*s^3) (f : s^3 + 9*u^3 = 8*t^3)
    (nz : ¬3∣s^3) : s^3 = 27*u^3 := by
  have h : 4*r^3=s^3-3*u^3 := by omega
  have x : (4*r*t)^3 = 2*(s^3-3*u^3)*(s^3+9*u^3) := by
    rw [←h,f];ring
  have y : (2*(s^6+27*u^6))^2 =
      (4*r*t)^6 - 3*(4*r*t)^3*(2*s*u)^3 + 9*(2*s*u)^6 := by
    rw [show (4*r*t)^6 = ((4*r*t)^3)^2 by ring,x];ring
  obtain ⟨w,d⟩ := K6.residues nz h f
  have eq := K6.rational_sextic w d y
  rw [eq] at x
  have zz : (s^3-27*u^3)*(s^3+u^3)=0 := by linarith only [x]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (by positivity))

namespace AP
variable (P : AP)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma exc_prime (hn : P.n=3) (hw : P.IsPower 3)
    {i j k l : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hl : l ≤ 3)
    (e : P.term i + P.term k = 2*P.term j) (f : P.term j + P.term l = 2*P.term k)
    (cop : (P.term j).Coprime (P.term k))
    (o : order4 (P.peak 2) (P.peak 3) i j k l) : False := by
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
    have ns : ¬3∣s^3 := by
      intro v
      apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
      exact ⟨3,Nat.prime_three,by rw [ss];exact v,by rw [tt];omega⟩
    have z := exceptional_prime (r:=r) (s:=s) (t:=t) (u:=u)
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hu)
      (by exact_mod_cast e) (by exact_mod_cast (show s^3 + 9*u^3 = 8*t^3 from f))
      (by exact_mod_cast ns)
    exact_mod_cast z
  apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
  exact ⟨3,Nat.prime_three,by rw [ss,eq];omega,by rw [tt];omega⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem four_proved (hn : P.n=3) (hw : P.IsPower 3) : False := by
  have le : P.n ≤ 4 := by omega
  have e := P.two_necessary le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 5 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 5 := by have := P.peak_le 3;omega
  rcases check_four ⟨_,u⟩ ⟨_,v⟩ e with ⟨t,m⟩|o|o
  · apply P.cubic_pattern (t:=t) hw
    · apply P.from_match le;rw [hn];exact m
    · intro h;omega
  · exact P.exc_prime hn hw (i:=0) (j:=1) (k:=2) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1).symm o
  · exact P.exc_prime hn hw (i:=3) (j:=2) (k:=1) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1) o
end AP

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem four_cube : Step672.NoPower 4 3 := by
  intro a d ha hd hc y h
  let P : AP := ⟨a,d,3,ha,hd,by decide,hc⟩
  exact P.four_proved rfl ⟨y,h⟩
end Next672
end

end

section

namespace Next672
open Finset

set_option maxRecDepth 100000 in
theorem erdos_672 {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : Nat.gcd a d = 1)
    (hk : 4 ≤ k) (hl : 1 < l) (q : ℕ) :
    (∏ i ∈ range k, (a + i*d)) ≠ q^l :=
  equivalent_last.mpr four_cube k l hl hk a d ha hd hc q

set_option maxRecDepth 100000 in
theorem erdos_672_finset :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → Step672.FinsetForm k l :=
  finset_of_1 four_cube

set_option maxRecDepth 100000 in
theorem erdos_672_explicit :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → ∀ s : Finset ℕ, s.card = k →
      ∀ n : ℕ, n > 0 → ∀ d : ℕ, d > 0 → n.gcd d = 1 →
      (s : Set ℕ) = {n + i • d | (i : ℕ) (_ : (i : ℕ∞) < (k : ℕ∞))} →
      ∀ q : ℕ, ∏ i ∈ s, i ≠ q ^ l :=
  ⟨fun _ k l hl hk s _ n hn d hd h => erdos_672_finset.mp trivial k l hl hk s n d hn hd h,
    fun _ => trivial⟩
end Next672

end
