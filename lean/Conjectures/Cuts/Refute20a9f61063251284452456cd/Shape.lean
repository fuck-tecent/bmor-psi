import Conjectures.Cuts.Refute20a9f61063251284452456cd.Euler

/-!
The small-prime model has a squarefree root on each of the two prime sets. The
remaining Euler factors are geometric. All coefficient inequalities here are
prior to taking Dirichlet polynomial means.
-/
noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

variable {R : Type} [NormedCommRing R] [NormMulClass R] [NormOneClass R]

structure Flat (f : ArithmeticFunction R) : Prop where
  mult : IsMultiplicative f
  le : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖f (p^k)‖ ≤ 1

def Away (f : ArithmeticFunction R) (p : ℕ) : Prop :=
  ∀ k : ℕ, f (p^(k+1)) = 0

variable {f g : ArithmeticFunction R} {p : ℕ}

theorem Flat.bound (hf : Flat f) (n : ℕ) : ‖f n‖ ≤ 1 := by
  by_cases hz : n = 0
  · simp [hz]
  rw [product_formula hf.mult hz (le_refl n),norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun p hp => hf.le _ (mem_primes.mp hp).1 _)

omit [NormMulClass R] [NormOneClass R] in
theorem Away.left (hf : Away f p) (h₁ : f 1 = 1) (hp : p.Prime) (g : ArithmeticFunction R)
    (k : ℕ) : (f*g) (p^k) = g (p^k) := by
  rw [mul_local _ _ hp, sum_range_succ']
  unfold Away at hf
  simp [hf,h₁]

omit [NormMulClass R] [NormOneClass R] in
theorem Away.right (hg : Away g p) (h₁ : g 1 = 1) (hp : p.Prime) (f : ArithmeticFunction R)
    (k : ℕ) : (f*g) (p^k) = f (p^k) := by
  rw [mul_comm]
  exact hg.left h₁ hp f k

omit [NormMulClass R] [NormOneClass R] in
theorem Flat.disjoint (hf : Flat f) (hg : Flat g)
    (h : ∀ p : ℕ, p.Prime → Away f p ∨ Away g p) : Flat (f*g) := by
  refine ⟨hf.mult.mul hg.mult, fun p hp k => ?_⟩
  rcases h p hp with hl | hr
  · rw [hl.left hf.mult.1 hp]; exact hg.le p hp k
  · rw [hr.right hg.mult.1 hp]; exact hf.le p hp k

omit [NormOneClass R] in
theorem Flat.pair (hf : Flat f) (hg : Flat g)
    (p : ℕ) (hp : p.Prime) (k : ℕ) : ‖(f*g) (p^k)‖ ≤ k+1 := by
  rw [mul_local _ _ hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (k+1), (1:ℝ) := sum_le_sum fun j _ => by
      rw [norm_mul]
      simpa using mul_le_mul (hf.le p hp j) (hg.le p hp (k-j)) (norm_nonneg _) zero_le_one
    _ = _ := by simp

omit [NormMulClass R] [NormOneClass R] in
theorem Flat.prime (hf : Flat f) (hg : Flat g) (hp : p.Prime) :
    (f*g) p = f p + g p := by
  simpa [sum_range_succ,hf.mult.1,hg.mult.1,add_comm] using mul_local f g hp 1

/-- Block with first-order local coefficient `1/m`. -/
def root (m : ℕ) (A : Finset ℕ) : ArithmeticFunction ℝ :=
  linear (fun p => if p ∈ A then (m:ℝ)⁻¹ else 0)

/-- Unrestricted powers on all remaining primes. -/
def residual (A : Finset ℕ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => if p ∈ A then 0 else 1)

def liftC (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n, by simp⟩

@[simp] theorem lift_apply (f : ArithmeticFunction ℝ) (n : ℕ) : liftC f n = f n := rfl

theorem lift_mult {f : ArithmeticFunction ℝ} (hf : IsMultiplicative f) :
    IsMultiplicative (liftC f) := by
  refine ⟨by simp [hf.1], ?_⟩
  intro x y h
  simp [hf.2 h]

theorem lift_flat {f : ArithmeticFunction ℝ} (hf : Flat f) : Flat (liftC f) :=
  ⟨lift_mult hf.mult, fun p hp k => by simpa using hf.le p hp k⟩

theorem lift_mul (f g : ArithmeticFunction ℝ) : liftC (f*g) = liftC f * liftC g := by
  ext n
  simp [ArithmeticFunction.mul_apply]

variable {m : ℕ} {A B : Finset ℕ}

theorem root_bound (m : ℕ) (A : Finset ℕ) : Flat (root m A ^ m) := by
  refine ⟨(linear_mult _).pow, fun p hp k => ?_⟩
  rw [root,linear_power _ hp,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases hm : m = 0
  · subst m
    cases k <;> simp
  have hm' : (0:ℝ) < m := by positivity
  have h : |(if p ∈ A then (m:ℝ)⁻¹ else 0) ^ k| ≤ ((m:ℝ)^k)⁻¹ := by
    rw [abs_pow, ← inv_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    split <;> simp [abs_of_nonneg,hm'.le, inv_nonneg]
  have h' : |(m.choose k : ℝ)| ≤ (m:ℝ)^k := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_pow m k
  exact (mul_le_mul h' h (abs_nonneg _) (by positivity)).trans
    (mul_inv_cancel₀ (by positivity)).le

theorem root_unit (hm : 0 < m) (A : Finset ℕ) (hp : p.Prime) :
    (root m A ^ m) p = if p ∈ A then 1 else 0 := by
  have h := linear_power (fun p => if p ∈ A then (m:ℝ)⁻¹ else 0) hp m 1
  simpa [root,mul_ite,show (m:ℝ) ≠ 0 by positivity] using h

theorem root_away (m : ℕ) (hp : p.Prime) (ha : p ∉ A) : Away (root m A ^ m) p := by
  intro j
  simp [root,linear_power _ hp,ha]

theorem root_zero (hp : p.Prime) (ha : p ∉ A) (k : ℕ) : root m A (p^(k+1)) = 0 := by
  simp [root,linear_local _ hp,ha]

theorem root_nonneg (m : ℕ) (A : Finset ℕ) (n : ℕ) : 0 ≤ root m A n := by
  by_cases h : Squarefree n
  · simp only [root,linear,coe_mk,h,ite_true,prodPrimeFactors_apply h.ne_zero]
    exact prod_nonneg fun p _ => by split <;> positivity
  simp [root,linear,h]

theorem root_flat (hm : 0 < m) (A : Finset ℕ) : Flat (root m A) := by
  refine ⟨linear_mult _, fun p hp k => ?_⟩
  cases k with
  | zero => simp [root,(linear_mult _).1]
  | succ k =>
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    simp only [root,linear_local _ hp]
    split_ifs <;> simp [inv_le_one_of_one_le₀ hm']

theorem residual_local (A : Finset ℕ) (hp : p.Prime) (j : ℕ) :
    residual A (p^(j+1)) = if p ∈ A then 0 else 1 := by
  simp only [residual,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),prod_singleton,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp]

theorem residual_away (hp : p.Prime) (ha : p ∈ A) : Away (residual A) p := by
  intro j
  simp [residual_local _ hp,ha]

theorem residual_nonneg (A : Finset ℕ) (n : ℕ) : 0 ≤ residual A n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [residual,prodPrimeFactors_apply hn]
  exact prod_nonneg fun p _ => by split <;> positivity

theorem residual_flat (A : Finset ℕ) : Flat (residual A) := by
  refine ⟨IsMultiplicative.prodPrimeFactors _, fun p hp k => ?_⟩
  cases k with
  | zero => simp [residual,(IsMultiplicative.prodPrimeFactors _).1]
  | succ k => rw [residual_local A hp]; split <;> simp

def both (m : ℕ) (A B : Finset ℕ) : ArithmeticFunction ℝ := root m A ^ m * root m B ^ m

def full (m : ℕ) (A B : Finset ℕ) : ArithmeticFunction ℝ := both m A B * residual (A∪B)

theorem both_flat (m : ℕ) (hd : Disjoint A B) : Flat (both m A B) := by
  apply (root_bound m A).disjoint (root_bound m B)
  exact fun p hp => (em (p ∈ A)).elim
    (fun h => .inr (root_away _ hp (disjoint_left.mp hd h))) (fun h => .inl (root_away _ hp h))

theorem both_away (m : ℕ) (hp : p.Prime) (h : p ∉ A ∪ B) : Away (both m A B) p := by
  intro j
  rw [both,(root_away m hp (show p ∉ A by simp_all)).left (root_bound m A).mult.1 hp]
  exact root_away m hp (show p ∉ B by simp_all) j

theorem full_flat (m : ℕ) (hd : Disjoint A B) : Flat (full m A B) := by
  apply (both_flat m hd).disjoint (residual_flat (A∪B))
  exact fun p hp => (em (p ∈ A∪B)).elim
    (fun h => .inr (residual_away hp h)) (fun h => .inl (both_away m hp h))

theorem both_unit (hm : 0 < m) (hd : Disjoint A B) (hp : p.Prime) :
    both m A B p = if p ∈ A ∪ B then 1 else 0 := by
  rw [both,(root_bound m A).prime (root_bound m B) hp,root_unit hm _ hp,root_unit hm _ hp]
  by_cases ha : p ∈ A
  · simp [ha,disjoint_left.mp hd ha]
  simp [ha]

theorem full_unit (hm : 0 < m) (hd : Disjoint A B) (hp : p.Prime) :
    full m A B p = 1 := by
  have h := residual_local (A∪B) hp 0
  rw [full,(both_flat m hd).prime (residual_flat _) hp,both_unit hm hd hp]
  rw [pow_one] at h
  rw [h]
  split <;> simp

theorem full_outside (m : ℕ) (hp : p.Prime) (h : p ∉ A ∪ B) (k : ℕ) :
    full m A B (p^(k+1)) = 1 := by
  rw [full, (both_away m hp h).left ((root_bound m A).mult.mul (root_bound m B).mult).1 hp,
    residual_local _ hp, ite_eq_right h]

end Shift20.Dir
