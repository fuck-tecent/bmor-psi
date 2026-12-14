import Main
import Conjectures.Goldbach.Ogp00Additive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.Ogp00SignLiouville : (
by
  classical
  exact
    ∃ a d u c B N : ℝ, 0 < a ∧ 0 < d ∧ 0 < u ∧ 0 < c ∧ 0 < B ∧ ∀ X : ℝ, N ≤ X →
    let L := Real.log X
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ L^a → 1 ≤ l → (l : ℝ) ≤ L^d →
    ∀ A Y : ℝ, ((A = 1 ∧ Y = X) ∨ (A = X ∧ X*L^(-u) ≤ Y ∧ Y ≤ X)) →
    let S := (Finset.Icc ⌈A⌉₊ ⌊if A = 1 then X else X+Y⌋₊).filter (fun n : ℕ => Int.ModEq (l : ℤ) n b)
    let F := fun n : ℕ => (-1 : ℤ)^n.primeFactorsList.length
    ∀ v w : ℤ, v^2 = 1 → w^2 = 1 →
    let T := S.filter (fun n => F n = v ∧ F (n+h) = w)
    |(l : ℝ)*T.card/Y - 1/4| ≤ B*L^(-c)
) := by
  classical
  let Ω := fun n : ℕ => (n.primeFactorsList.length : ℤ)
  have okΩ : (∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y → Ω (x*y) = Ω x + Ω y) ∧
      ∀ p : ℕ, Nat.Prime p → (0:ℝ) < p → Int.ModEq (↑(2:ℕ) : ℤ) (Ω p) 1 := by
    constructor
    · intro x y hx hy _
      simp only [Ω, (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq,
        List.length_append, Nat.cast_add]
    · intro p hp _
      simp only [Ω, Nat.primeFactorsList_prime hp, List.length_singleton, Nat.cast_one]
      exact Int.ModEq.refl _
  obtain ⟨a,d,u,c,B,N,ha,hd,hu,hc,hB,H⟩ :=
    Conjectures.Goldbach.Ogp00Additive 2 2 1 1 0 le_rfl le_rfl (by decide) (by decide)
  refine ⟨a,d,u,c,B,N,ha,hd,hu,hc,hB,?_⟩
  intro X hX L h l b hh hhl hl hll A Y hY S F v w hv hw
  let bit := fun t : ℤ => if t = 1 then (0:ℤ) else 1
  have matchSign (n : ℕ) (t : ℤ) (ht : t^2 = 1) :
      F n = t ↔ Int.ModEq (↑(2:ℕ) : ℤ) (Ω n) (bit t) := by
    have ht' : t = 1 ∨ t = -1 := sq_eq_one_iff.mp ht
    have hh' : F n = (-1 : ℤ)^(n.primeFactorsList.length % 2) := by
      change (-1:ℤ)^n.primeFactorsList.length = _
      conv_lhs => rw [← Nat.mod_add_div n.primeFactorsList.length 2, pow_add, pow_mul]
      norm_num
    rw [hh', Int.ModEq]
    simp only [Ω, bit, Nat.cast_ofNat]
    have hcases : n.primeFactorsList.length % 2 = 0 ∨ n.primeFactorsList.length % 2 = 1 := by omega
    rcases ht' with rfl | rfl <;> rcases hcases with he | he <;> rw [he] <;> norm_num <;> omega
  have heq : (S.filter (fun n => F n = v ∧ F (n+h) = w)) =
      S.filter (fun n => Int.ModEq (↑(2:ℕ) : ℤ) (Ω n) (bit v) ∧
        Int.ModEq (↑(2:ℕ) : ℤ) (Ω (n+h)) (bit w)) := by
    apply Finset.filter_congr
    intro n _
    exact and_congr (matchSign n v hv) (matchSign (n+h) w hw)
  have hbound := H X hX h l b hh hhl hl hll A Y hY Ω Ω (bit v) (bit w) okΩ okΩ
  rw [show (↑(2:ℕ) : ℝ) * ↑(2:ℕ) = 4 by norm_num] at hbound
  dsimp only
  rw [heq]
  exact hbound
