import Conjectures.Goldbach.Anon16Fermat7p11.Part1Arithmetic

/- Both auxiliary primes are used to locate the surviving points.
The nontrivial unramified pair survives at the negative nodal sign. -/
namespace F711.Primes
variable {p : ℕ} [Fact p.Prime]

def character (d e i j : ℕ) (r : ZMod p) : ZMod p :=
  ((if d=7 then 1-r else 1)*(1+r)^i*(1+r^2)^j)^e

def checkPair (e : ℕ) (u r s : ZMod p) : Prop :=
  u+r=0 ∨ u+s=0 ∨ (u+r)^e=(u+s)^e

def cross (d e i j : ℕ) (a b r s : ZMod p) : Prop :=
  a+r*b=0 ∨ a+s*b=0 ∨
    (a+r*b)^e*character d e i j s = (a+s*b)^e*character d e i j r

def casesLeft (d i j : ℕ) : Prop :=
  (d=1 ∧ i=0 ∧ j=0) ∨ (d=7 ∧ i=0 ∧ j=0) ∨ (d=1 ∧ i=3 ∧ j=7)

def shape (a b : ZMod p) : Prop :=
  (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=1) ∨ (a= -1 ∧ b=1)

theorem locate {x y : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (hc : IsCoprime x y) (hl : casesLeft d i.val j.val)
    (e : ℕ) (hp : 11*e=p-1) (r s t u v w : ZMod p)
    (hr : Phi r = 0) (hs : Phi s = 0) (ht : Phi t = 0)
    (hu : Phi u = 0) (hv : Phi v = 0) (hw : Phi w = 0)
    (eqs : ∀ d i j, casesLeft d i j →
      character d e i j r = character d e i j s ∧
      character d e i j t = character d e i j u ∧
      character d e i j v = character d e i j w)
    (tab : ∀ a, checkPair e a r s → checkPair e a t u → checkPair e a v w →
      a=0 ∨ a=1 ∨ a= -1)
    (fin : ∀ d i j, casesLeft d i j → ∀ a b, shape a b → cross d e i j a b r t →
      cross d e i j a b r v → (if d=1 ∧ i=0 then a*b=0 else a+b=0)) :
    (p:ℤ) ∣ (if d=1 ∧ i.val=0 then x*y else x+y) := by
  have val (z : ZMod p) (hz : Phi z = 0) : (x:ZMod p)+z*y=0 ∨
      ((x:ZMod p)+z*y)^e=character d e i.val j.val z := by
    obtain ⟨b,hb⟩ := he (ZMod p) z hz
    rw [hb]
    by_cases h : b = 0
    · left; simp [h]
    · right
      rw [mul_pow,← pow_mul,hp,ZMod.pow_card_sub_one_eq_one h,mul_one]
      rfl
  have project : ∃ a b z : ZMod p, z ≠ 0 ∧ (x:ZMod p)=a*z ∧ (y:ZMod p)=b*z ∧ shape a b := by
    by_cases hy : (y:ZMod p) = 0
    · have hx : (x:ZMod p) ≠ 0 := by
        intro h
        obtain ⟨m,n,hm⟩ := hc
        have e := congrArg (Int.castRingHom (ZMod p)) hm
        simp [hy,h] at e
      exact ⟨1,0,x,hx,(one_mul _).symm,by rw [hy,zero_mul],Or.inl ⟨rfl,rfl⟩⟩
    let a := (x:ZMod p)/y
    have hx : a*y=x := div_mul_cancel₀ _ hy
    have pair (r s : ZMod p) (hr : Phi r = 0) (hs : Phi s = 0)
        (eq : character d e i.val j.val r = character d e i.val j.val s) : checkPair e a r s := by
      have h : (a+r)*y=x+r*y := by rw [add_mul,hx]
      have h' : (a+s)*y=x+s*y := by rw [add_mul,hx]
      rcases val r hr with z|z
      · exact Or.inl ((mul_eq_zero.mp (h.trans z)).resolve_right hy)
      rcases val s hs with z'|z'
      · exact Or.inr (Or.inl ((mul_eq_zero.mp (h'.trans z')).resolve_right hy))
      refine Or.inr (Or.inr (mul_right_cancel₀ (pow_ne_zero e hy) ?_))
      rw [← mul_pow,← mul_pow,h,h',z,z',eq]
    obtain ⟨e₁,e₂,e₃⟩ := eqs _ _ _ hl
    refine ⟨a,1,y,hy,hx.symm,(one_mul _).symm,Or.inr ?_⟩
    rcases tab a (pair _ _ hr hs e₁) (pair _ _ ht hu e₂) (pair _ _ hv hw e₃) with h|h|h
    · exact Or.inl ⟨h,rfl⟩
    · exact Or.inr (Or.inl ⟨h,rfl⟩)
    · exact Or.inr (Or.inr ⟨h,rfl⟩)
  obtain ⟨a,b,z,hz,hx,hy,hab⟩ := project
  have cmp (r s : ZMod p) (hr : Phi r = 0) (hs : Phi s = 0) : cross d e i.val j.val a b r s := by
    have h : (a+r*b)*z=x+r*y := by rw [add_mul,← hx,mul_assoc,← hy]
    have h' : (a+s*b)*z=x+s*y := by rw [add_mul,← hx,mul_assoc,← hy]
    rcases val r hr with u|u
    · exact Or.inl ((mul_eq_zero.mp (h.trans u)).resolve_right hz)
    rcases val s hs with v|v
    · exact Or.inr (Or.inl ((mul_eq_zero.mp (h'.trans v)).resolve_right hz))
    refine Or.inr (Or.inr ?_)
    rw [← u,← v,← h,← h',mul_pow,mul_pow]
    ring
  have H := fin _ _ _ hl _ _ hab (cmp _ _ hr ht) (cmp _ _ hr hv)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  split at H <;> rename_i h
  · rw [ite_eq_left h,Int.cast_mul,hx,hy,mul_mul_mul_comm,H,zero_mul]
  · rw [ite_eq_right h,Int.cast_add,hx,hy,← add_mul,H,zero_mul]

section
local instance : Fact (Nat.Prime 463) := ⟨by norm_num⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4000 in
private theorem table463 (a : ZMod 463) :
    checkPair 42 a 34 286 → checkPair 42 a 118 412 → checkPair 42 a 230 308 →
    a=0 ∨ a=1 ∨ a= -1 := by
  unfold checkPair
  revert a
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem prime463 {x y : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (hc : IsCoprime x y) (hl : casesLeft d i.val j.val) :
    (463:ℤ) ∣ (if d=1 ∧ i.val=0 then x*y else x+y) := by
  refine locate (p := 463) he hc hl 42 (by decide) 34 286 118 412 230 308
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ table463 ?_
  · rintro d i j (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide +kernel
  · rintro d i j h a b h'
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold cross <;> decide +kernel

end

section
local instance : Fact (Nat.Prime 617) := ⟨by norm_num⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4000 in
private theorem table617 (a : ZMod 617) :
    checkPair 56 a 142 491 → checkPair 56 a 408 555 → checkPair 56 a 420 451 →
    a=0 ∨ a=1 ∨ a= -1 := by
  unfold checkPair
  revert a
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem prime617 {x y : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (hc : IsCoprime x y) (hl : casesLeft d i.val j.val) :
    (617:ℤ) ∣ (if d=1 ∧ i.val=0 then x*y else x+y) := by
  refine locate (p := 617) he hc hl 56 (by decide) 142 491 408 555 420 451
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ table617 ?_
  · rintro d i j (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide +kernel
  · rintro d i j h a b h'
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold cross <;> decide +kernel

end

end F711.Primes

namespace F711.Primes
theorem both {x y : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (hc : IsCoprime x y) (hl : casesLeft d i.val j.val) :
    (285671:ℤ) ∣ (if d=1 ∧ i.val=0 then x*y else x+y) := by
  have cop : IsCoprime (463:ℤ) 617 := ⟨4,-3,by decide⟩
  exact cop.mul_dvd (prime463 he hc hl) (prime617 he hc hl)

theorem power {x y a : ℤ} {d : ℕ} (hd : d=1 ∨ d=7)
    (ha : (d:ℤ)*(x+y)=a^11) (hs : (285671:ℤ) ∣ x+y) :
    (285671:ℤ)^11 ∣ x+y := by
  have cop : IsCoprime (463:ℤ) 617 := ⟨4,-3,by decide⟩
  have h : (285671:ℤ) ∣ a^11 := by rw [← ha];exact dvd_mul_of_dvd_right hs _
  have p : Prime (463:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 463)
  have q : Prime (617:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 617)
  have ha' : (285671:ℤ) ∣ a := cop.mul_dvd (p.dvd_of_dvd_pow
    ((show (463:ℤ) ∣ 285671 by decide).trans h)) (q.dvd_of_dvd_pow
    ((show (617:ℤ) ∣ 285671 by decide).trans h))
  have hc : IsCoprime (285671:ℤ) d := by
    rcases hd with rfl|rfl
    · exact ⟨0,1,by decide⟩
    · exact ⟨1,-40810,by decide⟩
  apply hc.pow_left.dvd_of_dvd_mul_left
  rw [ha]
  exact pow_dvd_pow_of_dvd ha' _
end F711.Primes
