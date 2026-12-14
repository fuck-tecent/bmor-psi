import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


theorem Conjectures.Goldbach.AntoMatCirculantThreeFactorizationAndDesert : (by
  classical
  exact
    let detC : ℤ → ℤ → ℤ → ℤ := fun a b c => a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c
    let Q3 : ℤ → ℤ → ℤ → ℤ := fun a b c => a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a
    (∀ a b c : ℤ, detC a b c = (a + b + c) * Q3 a b c ∧ 0 ≤ Q3 a b c) ∧
    (∀ a b c : ℤ, 0 < detC a b c → (detC a b c).natAbs.Prime →
      (a + b + c = 1 ∨ (Q3 a b c = 1 ∧ (a - b) ^ 2 ≤ 1))) ∧
    (¬ ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      0 < detC a₁ b₁ c₁ ∧ (detC a₁ b₁ c₁).natAbs.Prime ∧
      0 < detC a₂ b₂ c₂ ∧ (detC a₂ b₂ c₂).natAbs.Prime ∧
      a₁ + a₂ = 10 ∧ b₁ + b₂ = 0 ∧ c₁ + c₂ = 0)) := by
  intro D Q
  have fac (a b c : ℤ) : D a b c = (a + b + c) * Q a b c ∧ 0 ≤ Q a b c := by
    dsimp [D, Q]
    exact ⟨by ring, by nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]⟩
  have cls (a b c : ℤ) (hp : 0 < D a b c) (h : (D a b c).natAbs.Prime) :
      a + b + c = 1 ∨ (Q a b c = 1 ∧ (a-b)^2 ≤ 1 ∧ (a+b+c).natAbs.Prime) := by
    obtain ⟨f, g⟩ := fac a b c
    rw [f] at hp h
    have hs : 0 < a+b+c := by
      by_contra! hh
      exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hh g)
    rw [Int.natAbs_mul, Nat.prime_mul_iff] at h
    rcases h with ⟨hs',h1⟩ | ⟨_,h1⟩
    · have e : Q a b c = 1 := by omega
      refine Or.inr ⟨e, ?_, hs'⟩
      dsimp [Q] at e
      by_contra! bad
      have : a-b ≤ -2 ∨ 2 ≤ a-b := by
        by_contra! hh
        have : a-b = -1 ∨ a-b = 0 ∨ a-b = 1 := by omega
        rcases this with t|t|t <;> rw [t] at bad <;> norm_num at bad
      rcases this with t|t <;> nlinarith [sq_nonneg (b-c),sq_nonneg (c-a)]
    · left; omega
  refine ⟨fac, fun a b c p h => (cls a b c p h).imp_right (fun e => ⟨e.1,e.2.1⟩), ?_⟩
  rintro ⟨a,b,c,d,e,f,h₁,p₁,h₂,p₂,ad,be,cf⟩
  have nine (s : ℤ) (p : s.natAbs.Prime) : s ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ (9 : ℤ).natAbs.Prime) p
  rcases cls a b c h₁ p₁ with u|⟨_,v,t⟩ <;>
    rcases cls d e f h₂ p₂ with i|⟨_,j,l⟩
  · omega
  · exact nine _ l (by omega)
  · exact nine _ t (by omega)
  · nlinarith [show (a-b)+(d-e) = 10 by omega, sq_nonneg ((a-b)-(d-e))]
