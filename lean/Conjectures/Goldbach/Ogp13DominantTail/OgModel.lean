import Conjectures.Goldbach.Ogp13DominantTail.OgDefs

noncomputable section
namespace OG
open Polynomial

variable {m d : ℕ}

def sumZ (ρ : ℝ) (w : Fin m → ℂ) (y : Fin d → ℂ) : Fin m ⊕ Fin d → ℂ :=
  Sum.elim (fun i => (ρ : ℂ)*w i) y
def sumP (a : Fin m → ℂ) (b : Fin d → Polynomial ℂ) : Fin m ⊕ Fin d → Polynomial ℂ :=
  Sum.elim (fun i => C (a i)) b

def bound (K : ℕ) := (K+K+K)*K
def Block (K : ℕ) (f : ℕ → ℂ) (ρ : ℝ) (a w : Fin m → ℂ)
    (b : Fin d → Polynomial ℂ) (y : Fin d → ℂ) : Prop :=
  0 < ρ ∧ (m = 0 → d = 0) ∧ Function.Injective w ∧ Function.Injective y ∧
  (∀ i, a i ≠ 0 ∧ ‖w i‖ = 1) ∧
  (∀ i, y i ≠ 0 ∧ ‖y i‖ < ρ ∧ b i ≠ 0 ∧ (b i).natDegree < K) ∧
  ∀ n < bound K, f n = (ρ : ℂ)^n * AP.powerSum a w n + expSum y b n

def Check (mode : ℕ) (a w : Fin m → ℂ) (M : ℕ) : Prop :=
  if mode = 0 then True else if mode = 1 then AP.Good a w M else ¬ AP.Pass a w M

def Witness (mode : ℕ) (M K : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ m ≤ K, ∃ d ≤ K, ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → Polynomial ℂ)
    (y : Fin d → ℂ), Block K f ρ a w b y ∧ Check mode a w M

theorem split_sum (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → Polynomial ℂ)
    (y : Fin d → ℂ) (n : ℕ) :
    expSum (sumZ ρ w y) (sumP a b) n =
      (ρ : ℂ)^n * AP.powerSum a w n + expSum y b n := by
  unfold expSum AP.powerSum
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sumP, sumZ, Sum.elim_inl, eval_C, mul_pow]
  ring

end OG
