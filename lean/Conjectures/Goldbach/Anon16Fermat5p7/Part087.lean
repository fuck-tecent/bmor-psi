import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Rify

section
namespace F57Cubic

structure SqPoly (k r s t u : ℤ) : Prop where
  cert : ∃ l m n q : ℤ, l ≠ 0 ∧
    s*l^2 = k*r*(m^2-2*l*n) ∧
    t*l^2 = k^2*r*(n^2-2*m*q) ∧
    u*l^2 = k^3*r*q^2

theorem sq_even {r k s l m n : ℤ} (hr : Odd r) (hk : Odd k)
    (hs : Even s) (h : s*l^2 = k*r*(m^2-2*n)) : Even m := by
  have e := hs.mul_right (l^2)
  rw [h,Int.even_mul] at e
  have h' := e.resolve_left (Int.not_even_iff_odd.mpr (hk.mul hr))
  have h'' := h'.add ((even_two : Even (2:ℤ)).mul_right n)
  rw [sub_add_cancel,Int.even_pow] at h''
  exact h''.1

theorem all_even {k r s t u l m n q : ℤ}
    (hk : Odd k) (hr : Odd r) (hs : Even s) (ht : Even t) (hu : Even u)
    (e₁ : s*l^2 = k*r*(m^2-2*l*n)) (e₂ : t*l^2 = k^2*r*(n^2-2*m*q))
    (e₃ : u*l^2 = k^3*r*q^2) : Even m ∧ Even n ∧ Even q := by
  refine ⟨sq_even (n:=l*n) hr hk hs (by rw [e₁, mul_assoc 2]),
    sq_even (n:=m*q) hr hk.pow ht (by rw [e₂, mul_assoc 2]),
    sq_even (n:=0) hr hk.pow hu (by simpa using e₃)⟩

theorem cancel_four {s l : ℤ} (hl : Odd l) (h : (4:ℤ) ∣ s*l^2) : (4:ℤ) ∣ s := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨q,hq⟩ := h
  rw [ha] at hq
  exact ⟨q - s*(a^2+a), by linear_combination hq⟩

theorem SqPoly.four {k r s t u : ℤ}
    (h : SqPoly k r s t u)
    (hk : Odd k) (hr : Odd r) (hs : Even s) (ht : Even t) (hu : Even u) :
    (4:ℤ) ∣ s ∧ (4:ℤ) ∣ t ∧ (4:ℤ) ∣ u := by
  obtain ⟨l,m,n,q,hl,e₁,e₂,e₃⟩ := h.cert
  clear h
  induction l using WellFounded.induction (measure Int.natAbs).wf generalizing m n q with
  | h l ih =>
    obtain ⟨hm,hn,hq⟩ := all_even hk hr hs ht hu e₁ e₂ e₃
    obtain ⟨a,rfl⟩ := hm
    obtain ⟨b,rfl⟩ := hn
    obtain ⟨c,rfl⟩ := hq
    rcases Int.even_or_odd l with ⟨p,rfl⟩ | ho
    · have hp : p ≠ 0 := by omega
      apply ih p (by change p.natAbs < (p+p).natAbs; omega) a b c hp
      · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide); linear_combination e₁
      · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide); linear_combination e₂
      · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide); linear_combination e₃
    · exact ⟨cancel_four ho ⟨k*r*(a^2-l*b),by rw [e₁];ring⟩,
        cancel_four ho ⟨k^2*r*(b^2-2*a*c),by rw [e₂];ring⟩,
        cancel_four ho ⟨k^3*r*c^2,by rw [e₃];ring⟩⟩
end F57Cubic
end

section
namespace F57Cubic

theorem descent {k r s t u a : ℤ} (h : SqPoly k (a*r) (a*s) (a*t) (a*u)) (ha : a ≠ 0) :
    SqPoly k r s t u := by
  obtain ⟨l,m,n,q,hl,e₁,e₂,e₃⟩ := h.cert
  refine ⟨l,m,n,q,hl,?_,?_,?_⟩
  · apply mul_left_cancel₀ ha; linear_combination e₁
  · apply mul_left_cancel₀ ha; linear_combination e₂
  · apply mul_left_cancel₀ ha; linear_combination e₃

theorem two_even {x y : ℤ} (h : (4:ℤ) ∣ 2*x + 4*y) : Even x := by
  rw [Int.even_iff]; omega

def R0 (a b c d h : ℤ) := 112*a*c^4*d^2*h - 336*a*b*c^2*d^3*h + 112*a*b^2*d^4*h + 28*a*b^5*c*h^2 + 112*a^2*c*d^4*h - 56*a^2*b^3*c^2*h^2 - 28*a^2*b^4*d*h^2 + 28*a^3*b*c^3*h^2 + 84*a^3*b^2*c*d*h^2 - 28*a^4*c^2*d*h^2 - 28*a^4*b*d^2*h^2 + 1*a^7*h^3 - 4*b^7*h^2 - 112*b*c^5*d*h + 224*b^2*c^3*d^2*h - 112*b^3*c*d^3*h + 16*c^7*h - 64*d^7
def R1 (a b c d h : ℤ) := 16*a*c^5*d*h - 176*a*b*c^3*d^2*h + 272*a*b^2*c*d^3*h + 4*a*b^6*h^2 + 80*a^2*c^2*d^3*h - 128*a^2*b*d^4*h - 24*a^2*b^4*c*h^2 + 36*a^3*b^2*c^2*h^2 + 24*a^3*b^3*d*h^2 - 8*a^4*c^3*h^2 - 48*a^4*b*c*d*h^2 + 12*a^5*d^2*h^2 + 96*b^2*c^4*d*h - 144*b^3*c^2*d^2*h + 32*b^4*d^3*h - 16*b*c^6*h + 64*c*d^6
def R2 (a b c d h : ℤ) := 16*a*c^6*h - 96*a*b*c^4*d*h + 144*a*b^2*c^2*d^2*h - 32*a*b^3*d^3*h + 96*a^2*c^3*d^2*h - 192*a^2*b*c*d^3*h + 48*a^3*d^4*h - 64*b*d^6
def R3 (a b c d h : ℤ) := 64*a*d^6

theorem case1 {a b c d h k : ℤ} (hk : Odd k) (hh : Odd h) (hb : Odd b)
    (hyp : SqPoly k (R0 (2*a) b c d h) (R1 (2*a) b c d h) (R2 (2*a) b c d h) (R3 (2*a) b c d h)) :
    Even a := by
  let z0 : ℤ := 28*a*c^4*d^2*h - 84*a*b*c^2*d^3*h + 28*a*b^2*d^4*h + 7*a*b^5*c*h^2 + 56*a^2*c*d^4*h - 28*a^2*b^3*c^2*h^2 - 14*a^2*b^4*d*h^2 + 28*a^3*b*c^3*h^2 + 84*a^3*b^2*c*d*h^2 - 56*a^4*c^2*d*h^2 - 56*a^4*b*d^2*h^2 + 16*a^7*h^3 - 14*b*c^5*d*h + 28*b^2*c^3*d^2*h - 14*b^3*c*d^3*h + 2*c^7*h - 8*d^7
  let z1 : ℤ := 2*a*c^5*d*h - 22*a*b*c^3*d^2*h + 34*a*b^2*c*d^3*h + 20*a^2*c^2*d^3*h - 32*a^2*b*d^4*h - 6*a^2*b^4*c*h^2 + 18*a^3*b^2*c^2*h^2 + 12*a^3*b^3*d*h^2 - 8*a^4*c^3*h^2 - 48*a^4*b*c*d*h^2 + 24*a^5*d^2*h^2 + 6*b^2*c^4*d*h - 9*b^3*c^2*d^2*h + 2*b^4*d^3*h - 1*b*c^6*h + 4*c*d^6
  let z2 : ℤ := 2*a*c^6*h - 12*a*b*c^4*d*h + 18*a*b^2*c^2*d^2*h - 4*a*b^3*d^3*h + 24*a^2*c^3*d^2*h - 48*a^2*b*c*d^3*h + 24*a^3*d^4*h - 4*b*d^6
  let z3 : ℤ := 8*a*d^6
  have e0 : R0 (2*a) b c d h = 4*(-1*b^7*h^2 + 2*z0) := by
    unfold R0 z0;ring
  have e1 : R1 (2*a) b c d h = 4*(2*(1*a*b^6*h^2) + 4*z1) := by
    unfold R1 z1;ring
  have e2 : R2 (2*a) b c d h = 4*(2*(0) + 4*z2) := by
    unfold R2 z2;ring
  have e3 : R3 (2*a) b c d h = 4*(2*(0) + 4*z3) := by
    unfold R3 z3;ring
  rw [e0,e1,e2,e3] at hyp
  have hq := descent hyp (by decide)
  have hn : ¬Even b := Int.not_even_iff_odd.mpr hb
  have hh' : ¬Even h := Int.not_even_iff_odd.mpr hh
  have hr : Odd (-1*b^7*h^2 + 2*z0) := by
    rw [← Int.not_even_iff_odd]; simp [Int.even_add,Int.even_mul,Int.even_pow,hn,hh']
  obtain ⟨hs,ht,hu⟩ := hq.four hk hr
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩]) (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
  have ea : Even a := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh'] using two_even hs
  exact ea

theorem case2 {a b c d h k : ℤ} (hk : Odd k) (hh : Odd h) (hc : Odd c)
    (hyp : SqPoly k (R0 (2*a) (2*b) c d h) (R1 (2*a) (2*b) c d h) (R2 (2*a) (2*b) c d h) (R3 (2*a) (2*b) c d h)) :
    Even a ∧ Even b := by
  let z0 : ℤ := 7*a*c^4*d^2*h - 42*a*b*c^2*d^3*h + 28*a*b^2*d^4*h + 56*a*b^5*c*h^2 + 14*a^2*c*d^4*h - 56*a^2*b^3*c^2*h^2 - 56*a^2*b^4*d*h^2 + 14*a^3*b*c^3*h^2 + 84*a^3*b^2*c*d*h^2 - 14*a^4*c^2*d*h^2 - 28*a^4*b*d^2*h^2 + 4*a^7*h^3 - 16*b^7*h^2 - 7*b*c^5*d*h + 28*b^2*c^3*d^2*h - 28*b^3*c*d^3*h - 2*d^7
  let z1 : ℤ := -11*a*b*c^3*d^2*h + 34*a*b^2*c*d^3*h + 8*a*b^6*h^2 + 5*a^2*c^2*d^3*h - 16*a^2*b*d^4*h - 24*a^2*b^4*c*h^2 + 18*a^3*b^2*c^2*h^2 + 24*a^3*b^3*d*h^2 - 2*a^4*c^3*h^2 - 24*a^4*b*c*d*h^2 + 6*a^5*d^2*h^2 + 6*b^2*c^4*d*h - 18*b^3*c^2*d^2*h + 8*b^4*d^3*h + 1*c*d^6
  let z2 : ℤ := -6*a*b*c^4*d*h + 18*a*b^2*c^2*d^2*h - 8*a*b^3*d^3*h + 6*a^2*c^3*d^2*h - 24*a^2*b*c*d^3*h + 6*a^3*d^4*h - 2*b*d^6
  let z3 : ℤ := 2*a*d^6
  have e0 : R0 (2*a) (2*b) c d h = 16*(1*c^7*h + 2*z0) := by
    unfold R0 z0;ring
  have e1 : R1 (2*a) (2*b) c d h = 16*(2*(1*a*c^5*d*h - 1*b*c^6*h) + 4*z1) := by
    unfold R1 z1;ring
  have e2 : R2 (2*a) (2*b) c d h = 16*(2*(1*a*c^6*h) + 4*z2) := by
    unfold R2 z2;ring
  have e3 : R3 (2*a) (2*b) c d h = 16*(2*(0) + 4*z3) := by
    unfold R3 z3;ring
  rw [e0,e1,e2,e3] at hyp
  have hq := descent hyp (by decide)
  have hn : ¬Even c := Int.not_even_iff_odd.mpr hc
  have hh' : ¬Even h := Int.not_even_iff_odd.mpr hh
  have hr : Odd (1*c^7*h + 2*z0) := by
    rw [← Int.not_even_iff_odd]; simp [Int.even_add,Int.even_mul,Int.even_pow,hn,hh']
  obtain ⟨hs,ht,hu⟩ := hq.four hk hr
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩]) (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
  have ea : Even a := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh'] using two_even ht
  have eb : Even b := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh',ea,Int.even_sub] using two_even hs
  exact ⟨ea,eb⟩

theorem case3 {a b c d h k : ℤ} (hk : Odd k) (hh : Odd h) (hd : Odd d)
    (hyp : SqPoly k (R0 (2*a) (2*b) (2*c) d h) (R1 (2*a) (2*b) (2*c) d h) (R2 (2*a) (2*b) (2*c) d h) (R3 (2*a) (2*b) (2*c) d h)) :
    Even a ∧ Even b ∧ Even c := by
  let z0 : ℤ := 28*a*c^4*d^2*h - 42*a*b*c^2*d^3*h + 7*a*b^2*d^4*h + 28*a*b^5*c*h^2 + 7*a^2*c*d^4*h - 56*a^2*b^3*c^2*h^2 - 14*a^2*b^4*d*h^2 + 28*a^3*b*c^3*h^2 + 42*a^3*b^2*c*d*h^2 - 14*a^4*c^2*d*h^2 - 7*a^4*b*d^2*h^2 + 1*a^7*h^3 - 4*b^7*h^2 - 56*b*c^5*d*h + 56*b^2*c^3*d^2*h - 14*b^3*c*d^3*h + 16*c^7*h
  let z1 : ℤ := 4*a*c^5*d*h - 22*a*b*c^3*d^2*h + 17*a*b^2*c*d^3*h + 2*a*b^6*h^2 + 5*a^2*c^2*d^3*h - 4*a^2*b*d^4*h - 12*a^2*b^4*c*h^2 + 18*a^3*b^2*c^2*h^2 + 6*a^3*b^3*d*h^2 - 4*a^4*c^3*h^2 - 12*a^4*b*c*d*h^2 + 24*b^2*c^4*d*h - 18*b^3*c^2*d^2*h + 2*b^4*d^3*h - 8*b*c^6*h
  let z2 : ℤ := 8*a*c^6*h - 24*a*b*c^4*d*h + 18*a*b^2*c^2*d^2*h - 2*a*b^3*d^3*h + 12*a^2*c^3*d^2*h - 12*a^2*b*c*d^3*h
  let z3 : ℤ := 0
  have e0 : R0 (2*a) (2*b) (2*c) d h = 64*(-1*d^7 + 2*z0) := by
    unfold R0 z0;ring
  have e1 : R1 (2*a) (2*b) (2*c) d h = 64*(2*(3*a^5*d^2*h^2 + 1*c*d^6) + 4*z1) := by
    unfold R1 z1;ring
  have e2 : R2 (2*a) (2*b) (2*c) d h = 64*(2*(3*a^3*d^4*h - 1*b*d^6) + 4*z2) := by
    unfold R2 z2;ring
  have e3 : R3 (2*a) (2*b) (2*c) d h = 64*(2*(1*a*d^6) + 4*z3) := by
    unfold R3 z3;ring
  rw [e0,e1,e2,e3] at hyp
  have hq := descent hyp (by decide)
  have hn : ¬Even d := Int.not_even_iff_odd.mpr hd
  have hh' : ¬Even h := Int.not_even_iff_odd.mpr hh
  have hr : Odd (-1*d^7 + 2*z0) := by
    rw [← Int.not_even_iff_odd]; simp [Int.even_add,Int.even_mul,Int.even_pow,hn,hh']
  obtain ⟨hs,ht,hu⟩ := hq.four hk hr
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩]) (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
    (by simp [Int.even_add,Int.even_mul,show Even (4:ℤ) from ⟨2,rfl⟩])
  have ea : Even a := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh'] using two_even hu
  have eb : Even b := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh',ea,Int.even_sub] using two_even ht
  have ec : Even c := by
    simpa [Int.even_add,Int.even_mul,Int.even_pow,hn,hh',ea,Int.even_sub] using two_even hs
  exact ⟨ea,eb,ec⟩


def Primitive (a b c d : ℤ) : Prop := Odd a ∨ Odd b ∨ Odd c ∨ Odd d

def Capped (a b c d : ℤ) : Prop :=
  Odd a ∨ (4:ℤ) ∣ a ∧ (Odd b ∨ (4:ℤ) ∣ b ∧ (Odd c ∨ (4:ℤ) ∣ c ∧ Odd d))

theorem capped {a b c d h k : ℤ} (hk : Odd k) (hh : Odd h) (hprim : Primitive a b c d)
    (hyp : SqPoly k (R0 a b c d h) (R1 a b c d h) (R2 a b c d h) (R3 a b c d h)) :
    Capped a b c d := by
  have hf : ∀ x : ℤ, Even x → (4:ℤ) ∣ 2*x := by
    intro x hx
    rw [Int.even_iff] at hx; omega
  rcases Int.even_or_odd a with ha|ha
  case inr => exact .inl ha
  have hprim' := Or.resolve_left hprim (Int.not_odd_iff_even.mpr ha)
  obtain ⟨a,rfl⟩ := even_iff_two_dvd.mp ha
  rcases Int.even_or_odd b with hb|hb
  case inr => exact .inr ⟨hf _ (case1 hk hh hb hyp),.inl hb⟩
  have hprim'' := hprim'.resolve_left (Int.not_odd_iff_even.mpr hb)
  obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp hb
  rcases Int.even_or_odd c with hc|hc
  case inr =>
    obtain ⟨ha,hb⟩ := case2 hk hh hc hyp
    exact .inr ⟨hf _ ha,.inr ⟨hf _ hb,.inl hc⟩⟩
  have hd := hprim''.resolve_left (Int.not_odd_iff_even.mpr hc)
  obtain ⟨c,rfl⟩ := even_iff_two_dvd.mp hc
  obtain ⟨ha,hb,hc⟩ := case3 hk hh hd hyp
  exact .inr ⟨hf _ ha,.inr ⟨hf _ hb,.inr ⟨hf _ hc,hd⟩⟩⟩

end F57Cubic
end
