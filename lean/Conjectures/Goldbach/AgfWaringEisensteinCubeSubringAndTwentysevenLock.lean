import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace EisLock
abbrev R := QuadraticAlgebra ℤ (-1) (-1)
def L (z : R) := z.re + z.im

lemma six (z : R) : (6 : ℤ) ∣ (z^3).im := by
  have he : (z^3).im = 3*z.re*z.im*(z.re-z.im) := by
    rw [pow_succ,sq]
    simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul]
    ring
  rw [he]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  push_cast
  exact (show ∀ x y : ZMod 6, 3*x*y*(x-y)=0 by decide +kernel) _ _

lemma lock (z : R) (hz : ¬ ((⟨1,-1⟩ : R) ∣ z)) :
    9 ∣ L (z^3) - 1 ∨ 9 ∣ L (z^3) + 1 := by
  have hn : ¬ 3 ∣ L z := by
    rintro ⟨t,ht⟩
    apply hz
    refine ⟨⟨z.re-t,t⟩,?_⟩
    unfold L at ht
    ext <;> simp <;> linarith
  have he : L (z^3) = (L z)^3 - 9*z.re*z.im^2 := by
    rw [pow_succ z,sq]
    simp only [L,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul]
    ring
  have : L z = 3*(L z/3) + 1 ∨ L z = 3*((L z/3)+1) - 1 := by omega
  rcases this with h|h
  · left
    set k := L z/3
    refine ⟨3*k^3+3*k^2+k-z.re*z.im^2,?_⟩
    rw [he,h]
    ring
  · right
    set k := (L z/3)+1
    refine ⟨3*k^3-3*k^2+k-z.re*z.im^2,?_⟩
    rw [he,h]
    ring

lemma lift (z : R) (hz : 9 ∣ L z) (hi : 6 ∣ z.im) : (⟨3,-3⟩ : R) ∣ z := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨s,hs⟩ := hi
  refine ⟨⟨2*t-2*s,t⟩,?_⟩
  unfold L at ht
  ext <;> simp <;> linarith

end EisLock
open EisLock

theorem Conjectures.Goldbach.AgfWaringEisensteinCubeSubringAndTwentysevenLock : (by
  classical
  exact
    (∀ z : QuadraticAlgebra ℤ (-1) (-1), (6 : ℤ) ∣ (z ^ 3).im) ∧
    (∀ p : QuadraticAlgebra ℤ (-1) (-1), ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p) →
      ((⟨3, -3⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ (p ^ 3 - 1)) ∨
      ((⟨3, -3⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ (p ^ 3 + 1))) ∧
    (¬ ∃ p₁ p₂ p₃ p₄ : QuadraticAlgebra ℤ (-1) (-1),
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p₁) ∧
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p₂) ∧
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p₃) ∧
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p₄) ∧
      p₁ ^ 3 + p₂ ^ 3 + p₃ ^ 3 + p₄ ^ 3 = ⟨1, 0⟩)) := by
  refine ⟨six,?_,?_⟩
  · intro p hp
    have hr : (1:R).re = 1 := rfl
    have hi : (1:R).im = 0 := rfl
    rcases lock p hp with h|h
    · left
      exact EisLock.lift _ (by simpa [hr,hi,L,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h) (by simpa [hi] using six p)
    · right
      exact EisLock.lift _ (by simpa [hr,hi,L,add_assoc,add_comm,add_left_comm] using h) (by simpa [hi] using six p)
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    have h1 := lock a ha
    have h2 := lock b hb
    have h3 := lock c hc
    have h4 := lock d hd
    have hs : L (a^3) + L (b^3) + L (c^3) + L (d^3) = 1 := by
      have h := congrArg L he
      simp [L] at h ⊢
      linarith
    omega
