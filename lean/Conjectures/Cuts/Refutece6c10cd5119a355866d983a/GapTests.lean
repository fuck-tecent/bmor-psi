import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.AnchorEnd
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumCert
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
namespace Next672

variable {q x y z a T U V : ℕ}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
def PrimeWindow (q : ℕ) := q=5 ∨ 7≤q
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
def EqTwo (q x y z : ℕ) :=
  x^q+y^q = 2*z^q ∨ x^q = y^q + 2*z^q
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
def EqScaled (q a x y z : ℕ) := a*x^q = a*y^q + z^q
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
def NoBounded (q : ℕ) : Prop :=
  ∀ x y z : ℕ, 0<y → y<x → x^q < 2^(exponentBound q) →
    ¬EqTwo q x y z ∧ ∀ a : ℕ, Coeff a → ¬EqScaled q a x y z

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma Coeff.pos (h : Coeff a) : 0<a := by unfold Coeff at h;omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma Coeff.odd_val (h : Coeff a) (p : Nat.Primes) (hp : p.val ≠ 2) :
    a.factorization p.val ≤ 1 := by
  have d : a ∣ 240 := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have m := (Nat.factorization_le_iff_dvd h.pos.ne' (by decide : 240≠0)).mpr d p.val
  have eq : (240:ℕ).factorization p.val =
      (if p.val=3 then 1 else 0) + (if p.val=5 then 1 else 0) := by
    rw [show (240:ℕ)=2^4*(3*5) by decide,Nat.factorization_mul (by decide : 2^4≠0)
      (by decide : 3*5≠0),Nat.factorization_mul (by decide : 3≠0) (by decide : 5≠0),
      Nat.prime_two.factorization_pow,Nat.prime_three.factorization,
      (by decide : Nat.Prime 5).factorization,Finsupp.add_apply,Finsupp.add_apply,
      Finsupp.single_eq_of_ne hp,zero_add,Finsupp.single_apply,Finsupp.single_apply]
    simp only [eq_comm]
  split_ifs at eq <;> omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma scaled_cost (ha : Coeff a) (hv : 0<V) (h : a*V=z^q) :
    WeakCover (q-1) V 2 := by
  intro p
  by_cases he : p.val=2
  · right;right;rw [he,Nat.prime_two.factorization,Finsupp.single_eq_same]
  have e := congrArg (fun i : ℕ => i.factorization p.val) h
  change (a*V).factorization p.val = (z^q).factorization p.val at e
  rw [Nat.factorization_mul ha.pos.ne' hv.ne',Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul] at e
  have m := ha.odd_val p he
  by_cases h' : z.factorization p.val=0
  · rw [h',mul_zero] at e;omega
  · have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h')
    omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma twice_cost : WeakCover (q-1) (2*z^q) 2 := by
  intro p
  by_cases he : p.val=2
  · right;right;rw [he,Nat.prime_two.factorization,Finsupp.single_eq_same]
  by_cases zn : z^q=0
  · right;left;simp [zn]
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) zn,Nat.factorization_pow,
    Nat.prime_two.factorization,Finsupp.add_apply,Finsupp.single_eq_of_ne he,
    zero_add,Finsupp.smul_apply,smul_eq_mul]
  by_cases h' : z.factorization p.val=0
  · simp [h']
  · have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h')
    omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma cmp_bounds (hq : PrimeWindow q) (hy : 0<y) (hxy : y<x) (cop : x.Coprime y)
    (hv : 0<V) (hv' : V=x^q+y^q ∨ x^q=y^q+V) (cost : WeakCover (q-1) V 2) :
    x^q < 2^(exponentBound q) := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have hx : 0<x := by omega
  have yl := Nat.pow_lt_pow_left hxy hp.ne'
  have cc : (y^q).Coprime (x^q) := (cop.symm.pow_left q).pow_right q
  have c : (y^q).Coprime V := by
    rcases hv' with e|e
    · rw [e,Nat.add_comm,Nat.coprime_self_add_right];exact cc
    · rwa [e,Nat.coprime_self_add_right] at cc
  have v : V≤2*x^q := by omega
  rcases hv' with e|e
  · exact two_powers hx hy hv hq yl.le v c (X:=-(↑(y^q):ℤ)) (Y:=-(V:ℤ))
      (by simp) (by simp) (by omega) cost
  · exact two_powers hx hy hv hq yl.le v c (X:=(↑(y^q):ℤ)) (Y:=-(V:ℤ))
      (by simp) (by simp) (by omega) cost

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma rule_two (hq : PrimeWindow q) (bound : NoBounded q) (hy : 0<y) (hxy : y<x)
    (cop : x.Coprime y) (eq : EqTwo q x y z) : False := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have e := Nat.pow_lt_pow_left hxy hp.ne'
  have b : x^q < 2^(exponentBound q) := by
    apply cmp_bounds hq hy hxy cop (V:=2*z^q) _ _ twice_cost
    all_goals unfold EqTwo at eq;omega
  exact (bound x y z hy hxy b).1 eq

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
lemma rule_scaled (hq : PrimeWindow q) (bound : NoBounded q) (ha : Coeff a) (hy : 0<y)
    (hxy : y<x) (cop : x.Coprime y) (eq : EqScaled q a x y z) : False := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have e := Nat.pow_lt_pow_left hxy hp.ne'
  have e₁ : a*(x^q-y^q)=z^q := by
    rw [Nat.mul_sub];unfold EqScaled at eq;omega
  have b := cmp_bounds hq hy hxy cop (Nat.sub_pos_of_lt e) (.inr (by omega))
    (scaled_cost ha (by omega) e₁)
  exact (bound x y z hy hxy b).2 a ha eq

end Next672
end

end

section

noncomputable section
namespace Next672.Gap
variable {q a p d x z u v : ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma split_sum (hq : q=5 ∨ q=7) (x d : ℤ) :
    ∃ g : ℤ, x^q+(d-x)^q = d*((q:ℤ)*x^(q-1)+d*g) := by
  rcases hq with rfl|rfl
  · refine ⟨d^3-5*d^2*x+10*d*x^2-10*x^3,?_⟩
    norm_num;ring
  · refine ⟨d^5-7*d^4*x+21*d^3*x^2-35*d^2*x^3+35*d*x^4-21*x^5,?_⟩
    norm_num;ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma primes_of_small (pr : p.Prime) (h : p ∣ 960) : p=2 ∨ p=3 ∨ p=5 := by
  rw [show 960=2^6*(3*5) by decide,pr.dvd_mul,pr.dvd_mul] at h
  rcases h with h|h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma small_inj (hp : p=2 ∨ p=3 ∨ p=5) (hq : q=5 ∨ q=7) :
    ∀ x d : ZMod p, x^q+(d-x)^q=0 → d=0 := by
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma absorb (hq : q=5 ∨ q=7) (ha : a ∣ 960) (g : ℤ)
    (e : (x:ℤ)^q+((d:ℤ)-x)^q=(d:ℤ)*((q:ℤ)*(x:ℤ)^(q-1)+(d:ℤ)*g))
    (cop : x.Coprime d) (pr : p.Prime) (div : p ∣ a*d)
    (div' : p ∣ ((q:ℤ)*(x:ℤ)^(q-1)+(d:ℤ)*g).natAbs) : p=q := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr div')
  push_cast at h
  have pd : p ∣ d := by
    rcases pr.dvd_mul.mp div with pa|pd
    · have hp := primes_of_small pr (pa.trans ha)
      have t := congrArg (fun i : ℤ => (i:ZMod p)) e
      push_cast at t
      rw [h,mul_zero] at t
      exact (ZMod.natCast_eq_zero_iff _ _).mp (small_inj hp hq _ _ t)
    · exact pd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr pd,zero_mul,add_zero] at h
  have dv : p ∣ q*x^(q-1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rwa [Nat.cast_mul,Nat.cast_pow]
  rcases pr.dvd_mul.mp dv with pq|px
  · exact (Nat.prime_dvd_prime_iff_eq pr (by rcases hq with rfl|rfl <;> decide : q.Prime)).mp pq
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,pr.dvd_of_dvd_pow px,pd⟩) cop)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma extract (hq : q.Prime) (hu : 0<u) (hz : 0<z) (eq : u*v=z^q)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p=q) :
    ∃ i w : ℕ, i<q ∧ u=q^i*w^q := by
  let i := u.factorization q % q
  refine ⟨i,?_⟩
  have ev : 0<v := Nat.pos_of_mul_pos_left (show 0<u*v by rw [eq];exact pow_pos hz _)
  have c (p : ℕ) (pr : p.Prime) : (q^i).factorization p = u.factorization p % q := by
    rw [hq.factorization_pow]
    by_cases he : p=q
    · rw [he,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne he]
    by_cases pd : p ∣ u
    · have pn : ¬p ∣ v := fun a => he (h p pr pd a)
      have r := congrArg (fun y : ℕ => y.factorization p) eq
      change (u*v).factorization p=(z^q).factorization p at r
      rw [Nat.factorization_mul hu.ne' ev.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd pn,add_zero,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul] at r
      rw [r,Nat.mul_mod_right]
    · rw [Nat.factorization_eq_zero_of_not_dvd pd,Nat.zero_mod]
  obtain ⟨w,hw⟩ := scaled_by_partial hu (pow_pos hq.pos _) c
  exact ⟨w,Nat.mod_lt _ hq.pos,hw⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma form (hq : q=5 ∨ q=7) (ha : a ∣ 960) (ap : 0<a) (dp : 0<d)
    (cop : x.Coprime d) (zp : 0<z)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) :
    ∃ i w : ℕ, i<q ∧ a*d=q^i*w^q := by
  obtain ⟨g,he⟩ := split_sum hq (x:ℤ) (d:ℤ)
  rw [he,←mul_assoc] at e
  have ee := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ee
  exact extract (by rcases hq with rfl|rfl <;> decide) (mul_pos ap dp) zp ee
    (fun _ => absorb hq ha g he cop)
end Next672.Gap
end

end

section

namespace Next672.Gap
variable {a : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def Good (q a : ℕ) : Prop := Coeff a ∨ a=2^(q-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem clear5 (ha : Good 5 a) : Check 5 a 32768 28 rs5 := by
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem clear7 (ha : Good 7 a) : Check 7 a 256 6 rs7 := by
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide +kernel

end Next672.Gap

end
