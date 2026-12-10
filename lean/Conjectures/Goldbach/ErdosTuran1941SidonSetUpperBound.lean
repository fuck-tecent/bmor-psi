import Mathlib
import Conjectures.Goldbach.R32SidonLindstrom
open Finset
theorem Conjectures.Goldbach.ErdosTuran1941SidonSetUpperBound : (letI := Classical.propDecidable;
∀ N : ℕ, 1 ≤ N →
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∀ a1 a2 b1 b2 : ℕ, a1 ∈ A → a2 ∈ A → b1 ∈ A → b2 ∈ A →
      a1 ≤ a2 → b1 ≤ b2 → a1 + a2 = b1 + b2 → a1 = b1 ∧ a2 = b2) →
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + ((N : ℝ) ^ ((1 : ℝ) / 4)) + 1) := by
  classical
  intro N hN A hA hs
  have h := Conjectures.Goldbach.R32SidonLindstrom N A hA (by
    intro a ha b hb c hc d hd eq
    rcases le_total a b with h₁|h₁ <;> rcases le_total c d with h₂|h₂
    · obtain ⟨rfl,rfl⟩ := hs a b c d ha hb hc hd h₁ h₂ eq
      rfl
    · obtain ⟨rfl,rfl⟩ := hs a b d c ha hb hd hc h₁ h₂ (by omega)
      simp only [Multiset.coe_eq_coe]; exact List.Perm.swap ..
    · obtain ⟨rfl,rfl⟩ := hs b a c d hb ha hc hd h₁ h₂ (by omega)
      simp only [Multiset.coe_eq_coe]; exact List.Perm.swap ..
    · obtain ⟨rfl,rfl⟩ := hs b a d c hb ha hd hc h₁ h₂ (by omega)
      rfl)
  have cast (n:ℕ) : (n.sqrt:ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have h4 : Real.sqrt (Real.sqrt N) = (N:ℝ)^((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    norm_num
  have hb := (cast N.sqrt).trans (Real.sqrt_le_sqrt (cast N))
  rw [h4] at hb
  have h' : (A.card:ℝ) ≤ (N.sqrt:ℝ)+(N.sqrt.sqrt:ℝ)+1 := by exact_mod_cast h
  linarith [cast N]