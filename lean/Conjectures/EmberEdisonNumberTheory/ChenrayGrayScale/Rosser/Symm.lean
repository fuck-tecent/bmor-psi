import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

def esym : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | g :: gs, r + 1 => esym gs (r + 1) + g * esym gs r

def prodc : List ℝ → ℝ
  | [] => 1
  | g :: gs => (1 - g) * prodc gs

def lsum : List ℝ → ℝ
  | [] => 0
  | g :: gs => g + lsum gs

def altS (gs : List ℝ) : ℕ → ℝ
  | 0 => 1
  | R + 1 => altS gs R + (-1) ^ (R + 1) * esym gs (R + 1)

@[simp] lemma esym_zero (gs : List ℝ) : esym gs 0 = 1 := by cases gs <;> rfl

lemma esym_nonneg : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g) → ∀ r, 0 ≤ esym gs r
  | [], _, 0 => by simp [esym]
  | [], _, _ + 1 => by simp [esym]
  | g :: gs, _, 0 => by simp
  | g :: gs, h, r + 1 => by
    have h' : ∀ g ∈ gs, 0 ≤ g := fun x hx => h x (by simp [hx])
    simp only [esym]
    exact add_nonneg (esym_nonneg h' _) (mul_nonneg (h g (by simp)) (esym_nonneg h' _))

lemma prodc_bounds : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g ∧ g ≤ 1) → 0 ≤ prodc gs ∧ prodc gs ≤ 1
  | [], _ => by simp [prodc]
  | g :: gs, h => by
    have ih := prodc_bounds (gs := gs) fun x hx => h x (by simp [hx])
    have hg := h g (by simp)
    simp only [prodc]
    constructor <;> nlinarith

lemma altS_cons (g : ℝ) (gs : List ℝ) :
    ∀ R, altS (g :: gs) (R + 1) = altS gs (R + 1) - g * altS gs R
  | 0 => by simp [altS, esym]; ring
  | R + 1 => by
    have ih := altS_cons g gs R
    show altS (g :: gs) (R + 1) + (-1) ^ (R + 2) * esym (g :: gs) (R + 2) =
      altS gs (R + 1) + (-1) ^ (R + 2) * esym gs (R + 2) -
        g * (altS gs R + (-1) ^ (R + 1) * esym gs (R + 1))
    rw [ih]; simp only [esym]; ring

theorem bonferroni : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g ∧ g ≤ 1) → ∀ R,
    0 ≤ (-1) ^ R * (altS gs R - prodc gs) ∧ (-1) ^ R * (altS gs R - prodc gs) ≤ esym gs (R + 1)
  | [], _, R => by
    have : altS [] R = 1 := by
      induction R with
      | zero => rfl
      | succ R ih => simp [altS, ih, esym]
    simp [this, prodc, esym]
  | g :: gs, h, 0 => by
    have h' : ∀ x ∈ gs, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (by simp [hx])
    have hg := h g (by simp)
    have ih := bonferroni h' 0
    have hP := prodc_bounds h'
    simp only [pow_zero, one_mul, altS, prodc, esym, esym_zero] at ih ⊢
    constructor <;> nlinarith
  | g :: gs, h, R + 1 => by
    have h' : ∀ x ∈ gs, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (by simp [hx])
    have hg := h g (by simp)
    have ih1 := bonferroni h' (R + 1)
    have ih0 := bonferroni h' R
    have e : (-1) ^ (R + 1) * (altS (g :: gs) (R + 1) - prodc (g :: gs)) =
        (-1) ^ (R + 1) * (altS gs (R + 1) - prodc gs) + g * ((-1) ^ R * (altS gs R - prodc gs)) := by
      rw [altS_cons]; simp only [prodc]; ring
    rw [e]
    have e2 : esym (g :: gs) (R + 1 + 1) = esym gs (R + 1 + 1) + g * esym gs (R + 1) := rfl
    rw [e2]
    constructor <;> nlinarith [ih0.1, ih0.2, ih1.1, ih1.2]

lemma pow_bernoulli {M g : ℝ} (hM : 0 ≤ M) (hg : 0 ≤ g) :
    ∀ n : ℕ, M ^ (n + 1) + (n + 1) * g * M ^ n ≤ (M + g) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_bernoulli hM hg n
    have h1 : 0 ≤ M ^ n := pow_nonneg hM n
    have h2 : M ^ (n + 1) ≤ (M + g) ^ (n + 1) := pow_le_pow_left₀ hM (by linarith) _
    have e1 : M ^ (n + 1 + 1) = M ^ (n + 1) * M := pow_succ M (n + 1)
    have e2 : M ^ (n + 1) = M ^ n * M := pow_succ M n
    rw [pow_succ (M + g) (n + 1), e1]
    push_cast
    have key := mul_le_mul_of_nonneg_right ih (show 0 ≤ M + g by linarith)
    rw [e2] at key ⊢
    have h3 : 0 ≤ (n + 1 : ℝ) * g * g * M ^ n := by positivity
    nlinarith [key, h3]

theorem esym_le : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g) → ∀ r,
    esym gs r ≤ lsum gs ^ r / r.factorial
  | [], _, 0 => by simp [esym, lsum]
  | [], _, r + 1 => by simp [esym, lsum]
  | g :: gs, _, 0 => by simp
  | g :: gs, h, r + 1 => by
    have h' : ∀ x ∈ gs, 0 ≤ x := fun x hx => h x (by simp [hx])
    have hg := h g (by simp)
    have hM : 0 ≤ lsum gs := by
      clear h; induction gs with
      | nil => simp [lsum]
      | cons a as ih =>
        simp only [lsum]
        exact add_nonneg (h' a (by simp)) (ih fun x hx => h' x (by simp [hx]))
    have ih1 := esym_le h' (r + 1)
    have ih0 := esym_le h' r
    simp only [esym, lsum]
    have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hf1 : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hb := pow_bernoulli hM hg r
    rw [add_comm g (lsum gs)]
    calc esym gs (r + 1) + g * esym gs r
        ≤ lsum gs ^ (r + 1) / (r + 1).factorial + g * (lsum gs ^ r / r.factorial) :=
          (add_le_add) ih1 (mul_le_mul_of_nonneg_left ih0 hg)
      _ = (lsum gs ^ (r + 1) + (r + 1) * g * lsum gs ^ r) / (r + 1).factorial := by
          rw [hf1]; field_simp
      _ ≤ (lsum gs + g) ^ (r + 1) / (r + 1).factorial :=
          div_le_div_of_nonneg_right hb (by positivity)

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser
