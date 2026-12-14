import Conjectures.Goldbach.FctCube9.QuadBEnd
import Conjectures.Goldbach.FctCube9.RationalEnd

namespace FctCube9.Quad
open FctCube9.Rational

def Scale (s t h : ℤ) : Prop :=
  (h=1 ∧ s % 2≠t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1)

theorem odd_B_impossible {s t Y : ℤ} (hs : s % 2=1) (ht : t % 2=1)
    (hy : -s^4+6*s^2*t^2+3*t^4=2^2*Y^3) : False := by
  have h1 : ∀ a b : ZMod 16, a.val % 2=1 → b.val % 2=1 →
    -a^4+6*a^2*b^2+3*b^4=8 := by decide
  have hl (u : ℤ) (hh : u % 2=1) : (u:ZMod 16).val % 2=1 := by
    have zz : ((u:ZMod 16).val:ℤ)=u % 16 := by rw [ZMod.val_intCast]; omega
    omega
  have hh := congrArg (fun u : ℤ => (u:ZMod 16)) hy
  push_cast at hh
  rw [h1 s t (hl _ hs) (hl _ ht)] at hh
  exact (show ∀ u : ZMod 16, 8≠2^2*u^3 by decide) Y hh

theorem three_impossible (fiber : Fiber) {s t h Y σ : ℤ} (hst : IsCoprime s t)
    (hs : ¬(3:ℤ)∣s) (ht : t≠0) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ s % 2≠t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*σ*s^2*t^2-3*t^4=h^2*Y^3) (ht3 : (3:ℤ)∣t) : False := by
  obtain ⟨X,Z,H⟩ := branch_three hst hs ht hσ hh hy ht3
  have hd : Cases (-3*σ) := by unfold Cases; omega
  have hx := (classify_E fiber hd H).1
  omega

theorem classify_A (fiber : Fiber) {s t h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬(3:ℤ)∣s) (hh : Scale s t h)
    (hy : s^4+6*s^2*t^2-3*t^4=h^2*Y^3) :
    t=0 ∨ s^2=t^2 := by
  by_cases ht : t=0
  · exact .inl ht
  by_cases ht3 : (3:ℤ)∣t
  · unfold Scale at hh
    exact (three_impossible (Y:=Y) fiber hst hs ht (Or.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)= -1)
      (by omega : (h=1 ∧ s % 2≠t % 2) ∨ (h=2 ∧ 1= (1:ℤ) ∧ s % 2=1 ∧ t % 2=1))
      (by simpa using hy) ht3).elim
  right
  exact branch_A hst hs hh hy ht3 (fun X Z hE =>
    (classify_E fiber (d:=1) (Or.inl rfl) (by simpa using hE : E ((1:ℤ):ℚ) X Z)).2)

theorem classify_B (fiber : Fiber) {s t h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬(3:ℤ)∣s) (hh : Scale s t h)
    (hy : -s^4+6*s^2*t^2+3*t^4=h^2*Y^3) : t=0 := by
  rcases hh with ⟨rfl,hp⟩|⟨rfl,hso,hto⟩
  · by_contra ht
    by_cases ht3 : (3:ℤ)∣t
    · exact three_impossible (Y:= -Y) (h:=1) (σ:= -1) fiber hst hs ht (.inr rfl)
        (.inl ⟨rfl,hp⟩) (by linear_combination -hy) ht3
    · exact branch_B_impossible (Y:= -Y) hst hs hp (by linear_combination -hy) ht3
  · exact (odd_B_impossible hso hto hy).elim

theorem sq_one_of_dvd {s t : ℤ} (hst : IsCoprime s t) (hd : s∣t) : s^2=1 := by
  have hu : IsUnit s := hst.isUnit_of_dvd' (dvd_refl s) hd
  rcases Int.isUnit_iff.mp hu with h|h <;> rw [h] <;> decide

theorem cube_one {n : ℤ} (h : n^3=1) : n=1 := by
  have h' : (n-1)*(n^2+n+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h'|h'
  · omega
  · nlinarith [sq_nonneg (2*n+1)]

theorem A_unit (fiber : Fiber) {s t h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬(3:ℤ)∣s) (hh : (h=1 ∧ s % 2≠t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*s^2*t^2-3*t^4=h^2*Y^3) : Y=1 := by
  apply cube_one
  rcases classify_A fiber hst hs hh hy with rfl|ht
  · have h1 : h=1 := by omega
    have h2 := sq_one_of_dvd hst (dvd_zero _)
    rw [show (4:ℕ)=2*2 by decide,pow_mul,h2,h1] at hy
    norm_num at hy
    exact hy.symm
  · have hd : s∣t := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
      · rw [h]
      · rw [h]; simp
    have h2 := sq_one_of_dvd hst hd
    have h3 : t^2=1 := ht.symm.trans h2
    have h4 : h=2 := by have := sq_mod2 s; have := sq_mod2 t; omega
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,h2,h3,h4] at hy
    linarith

theorem B_unit (fiber : Fiber) {s t h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬(3:ℤ)∣s) (hh : (h=1 ∧ s % 2≠t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1))
    (hy : -s^4+6*s^2*t^2+3*t^4=h^2*Y^3) : Y= -1 := by
  have ht := classify_B fiber hst hs hh hy
  subst t
  have h1 : h=1 := by omega
  have h2 := sq_one_of_dvd hst (dvd_zero _)
  rw [show (4:ℕ)=2*2 by decide,pow_mul,h2,h1] at hy
  norm_num at hy
  have := cube_one (n:= -Y) (by linear_combination hy)
  omega





end FctCube9.Quad
