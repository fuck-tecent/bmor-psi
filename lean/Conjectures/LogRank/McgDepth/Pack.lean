import Conjectures.LogRank.McgPacking

namespace MCdepth
open Finset
variable {n : ℕ}
abbrev SetN (n : ℕ) := Finset (Fin n)
noncomputable def val (a : SetN n → ℝ) (X : SetN n) := ∑ S ∈ X.powerset, a S
noncomputable def terms (a : SetN n → ℝ) := by
  classical
  exact univ.filter fun S => S ≠ ∅ ∧ a S ≠ 0

def Packed (f : SetN n → ℝ) (b : ℕ) :=
  ∀ (X : SetN n) (w : SetN n → ℝ),
    (∀ T, 0 ≤ w T) → (∀ T, 0 < w T → Disjoint X T ∧ f (X ∪ T) ≠ f X) →
    (∀ i : Fin n, (∑ T ∈ univ.filter (fun T : SetN n => i ∈ T), w T) ≤ 1) →
    (∑ T, w T) ≤ (b : ℝ)

theorem bound : ∃ C : ℕ, 0 < C ∧ ∀ n (a : SetN n → ℝ),
    (∀ X, val a X = 0 ∨ val a X = 1) →
    Packed (val a) (C * (1 + Nat.log 2 (terms a).card)^2) := by
  obtain ⟨C,hC,h⟩ := Conjectures.LogRank.McgPacking
  refine ⟨C,hC,?_⟩
  intro n a hf X w h1 h2 h3
  push_cast
  exact h n a hf X w h1 h2 h3

theorem capacity {f : SetN n → ℝ} {b : ℕ} (pack : Packed f b)
    {J : Type} [Fintype J] (X : SetN n) (A : J → SetN n) (w : J → ℕ)
    (hA : ∀ j, Disjoint X (A j) ∧ f (X ∪ A j) ≠ f X)
    (d : ℕ) (hd : 0 < d)
    (hw : ∀ i, (∑ j, if i ∈ A j then w j else 0) ≤ d) :
    (∑ j, w j) ≤ b*d := by
  classical
  let W (T : SetN n) := (∑ j, if A j = T then (w j : ℝ) else 0) / d
  have p := pack X W (by intro;unfold W;positivity) (by
    intro T ht
    by_cases e : ∃ j, A j = T
    · obtain ⟨j,rfl⟩ := e
      exact hA j
    · push Not at e
      simp [W,e] at ht) (by
    intro i
    unfold W
    rw [← sum_div,sum_comm,div_le_iff₀ (by positivity : (0:ℝ) < d),one_mul]
    simpa [Finset.sum_ite_eq,Finset.mem_filter] using
      (show (∑ j, if i ∈ A j then (w j : ℝ) else 0) ≤ d by exact_mod_cast hw i))
  unfold W at p
  rw [← sum_div, sum_comm,div_le_iff₀ (by positivity : (0:ℝ) < d)] at p
  simp at p
  exact_mod_cast p
end MCdepth
