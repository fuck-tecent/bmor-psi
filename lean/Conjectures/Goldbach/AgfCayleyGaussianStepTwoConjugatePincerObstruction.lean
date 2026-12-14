import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace GaussianPincer

theorem fromNorm (z : GaussianInt) (h : z.norm.natAbs.Prime) : Prime z := by
  have hp := (Nat.prime_iff.mp h).irreducible
  apply irreducible_iff_prime.mp
  refine ⟨fun u => hp.not_isUnit (Nat.isUnit_iff.mpr (Zsqrtd.norm_eq_one_iff.mpr u)), ?_⟩
  intro x y e
  rw [e, Zsqrtd.norm_mul, Int.natAbs_mul] at hp
  simpa only [Nat.isUnit_iff, Zsqrtd.norm_eq_one_iff] using hp.isUnit_or_isUnit rfl

theorem avoid {a b : ℤ} (hb : 3 ≤ b) (h : Prime (⟨a,b⟩ : GaussianInt)) :
    ¬ (5 : ℤ) ∣ a - 2*b ∧ ¬ (5 : ℤ) ∣ a + 2*b := by
  have no (x y : GaussianInt) (hx : x.norm = 5)
      (e : (⟨a,b⟩ : GaussianInt) = x*y) : False := by
    rcases h.irreducible.isUnit_or_isUnit e with u | u
    · have := (Zsqrtd.norm_eq_one_iff' (by decide) x).mpr u
      omega
    · have he := congrArg Zsqrtd.norm e
      rw [Zsqrtd.norm_mul, hx, (Zsqrtd.norm_eq_one_iff' (by decide) y).mpr u] at he
      change a*a - (-1)*b*b = 5*1 at he
      nlinarith [sq_nonneg a]
  constructor
  · rintro ⟨t,ht⟩
    apply no ⟨2,1⟩ ⟨2*t+b,-t⟩ rfl
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · rintro ⟨t,ht⟩
    apply no ⟨2,-1⟩ ⟨2*t-b,t⟩ rfl
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

theorem missing (x : ℤ) (h : ∀ j : Fin 4, ¬ (5 : ℤ) ∣ x + 2 * (j : ℤ)) :
    (5 : ℤ) ∣ x + 8 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num at h0 h1 h2 h3
  omega

end GaussianPincer

open GaussianPincer in
theorem Conjectures.Goldbach.AgfCayleyGaussianStepTwoConjugatePincerObstruction : (by
  classical
  exact
    (∀ a b : ℤ, 3 ≤ b → ¬ ((5 : ℤ) ∣ b) →
      ¬ (∀ j : Fin 4, Prime (⟨a + 2 * (j : ℤ), b⟩ : GaussianInt))) ∧
    (∀ a b : ℤ, 3 ≤ b →
      ¬ (∀ j : Fin 5, Prime (⟨a + 2 * (j : ℤ), b⟩ : GaussianInt))) ∧
    (∀ j : Fin 4, Prime (⟨2 + 2 * (j : ℤ), 5⟩ : GaussianInt))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb hn h
    have x := missing (a - 2*b) (fun j => by
      rw [sub_add_eq_add_sub]
      exact (avoid hb (h j)).1)
    have y := missing (a + 2*b) (fun j => by
      rw [add_right_comm]
      exact (avoid hb (h j)).2)
    omega
  · intro a b hb h
    have x := missing (a - 2*b) (fun j => by
      rw [sub_add_eq_add_sub]
      exact (avoid hb (h j.castSucc)).1)
    have y := (avoid hb (h 4)).1
    norm_num at y
    omega
  · intro j
    fin_cases j <;> apply fromNorm <;> decide
