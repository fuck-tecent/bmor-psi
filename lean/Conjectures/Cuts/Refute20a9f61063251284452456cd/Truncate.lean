import Mathlib

/-! Pointwise comparison, truncation, and prime-power coefficients for finite Euler models. -/

noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

variable {R : Type} [CommSemiring R]

def truncate (X : ℕ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ X then f n else 0, by simp⟩

def Supported (f : ArithmeticFunction R) (X : ℕ) : Prop :=
  ∀ n, f n ≠ 0 → n ≤ X

def Agree (n : ℕ) (f g : ArithmeticFunction R) : Prop :=
  ∀ d, d ∣ n → f d = g d

def Major (f : ArithmeticFunction ℂ) (g : ArithmeticFunction ℝ) : Prop :=
  ∀ n, ‖f n‖ ≤ g n

theorem factor {n : ℕ} {d : ℕ × ℕ} (hd : d ∈ n.divisorsAntidiagonal) :
    d.1 ∣ n ∧ d.2 ∣ n ∧ d.1 * d.2 = n ∧ n ≠ 0 := by
  obtain ⟨h,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  exact ⟨⟨d.2,h.symm⟩,⟨d.1, h.symm.trans (mul_comm _ _)⟩,h,hn⟩

theorem supported_truncate (X : ℕ) (f : ArithmeticFunction R) :
    Supported (truncate X f) X := by
  intro n h
  by_contra h'
  exact h (by simp [truncate,h'])

theorem Supported.mul {X Y : ℕ} {f g : ArithmeticFunction R}
    (hf : Supported f X) (hg : Supported g Y) : Supported (f*g) (X*Y) := by
  intro n hn
  by_contra hc
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro d hd
  by_cases h : f d.1 = 0
  · simp [h]
  by_cases h' : g d.2 = 0
  · simp [h']
  exact (hc ((factor hd).2.2.1 ▸ Nat.mul_le_mul (hf _ h) (hg _ h'))).elim

theorem Supported.pow {X : ℕ} {f : ArithmeticFunction R}
    (hf : Supported f X) (k : ℕ) : Supported (f^k) (X^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    intro n hn
    by_contra h
    exact hn (by simp [show n ≠ 1 by omega])
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem truncate_agree {n X : ℕ} {f : ArithmeticFunction R}
    (h : ∀ d, d ∣ n → f d ≠ 0 → d ≤ X) : Agree n (truncate X f) f := by
  intro d hd
  by_cases hz : f d = 0
  · simp [truncate,hz]
  simp [truncate,h d hd hz]

theorem truncate_agree_le {n X : ℕ} (f : ArithmeticFunction R) (hn : 0 < n) (h : n ≤ X) :
    Agree n (truncate X f) f :=
  truncate_agree fun _ hd _ => (Nat.le_of_dvd hn hd).trans h

theorem Agree.mul {n : ℕ} {f f' g g' : ArithmeticFunction R}
    (hf : Agree n f f') (hg : Agree n g g') : Agree n (f*g) (f'*g') := by
  intro d hd
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  exact sum_congr rfl fun a ha => congrArg₂ (· * ·)
    (hf _ ((factor ha).1.trans hd)) (hg _ ((factor ha).2.1.trans hd))

theorem Agree.pow {n : ℕ} {f g : ArithmeticFunction R}
    (hf : Agree n f g) (k : ℕ) : Agree n (f^k) (g^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem Agree.eq {n : ℕ} {f g : ArithmeticFunction R}
    (hf : Agree n f g) : f n = g n := hf n (dvd_refl n)

theorem Major.nonneg {f : ArithmeticFunction ℂ} {g : ArithmeticFunction ℝ}
    (hf : Major f g) (n : ℕ) : 0 ≤ g n :=
  (norm_nonneg _).trans (hf n)

theorem Major.truncate {f : ArithmeticFunction ℂ} {g : ArithmeticFunction ℝ}
    (hf : Major f g) (X : ℕ) : Major (truncate X f) g := by
  intro n
  by_cases h : n ≤ X
  · simpa [Dir.truncate,h] using hf n
  simpa [Dir.truncate,h] using hf.nonneg n

theorem Major.mul {f g : ArithmeticFunction ℂ} {F G : ArithmeticFunction ℝ}
    (hf : Major f F) (hg : Major g G) : Major (f*g) (F*G) := by
  intro n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hf d.1) (hg d.2) (norm_nonneg _) (hf.nonneg _)

theorem Major.pow {f : ArithmeticFunction ℂ} {F : ArithmeticFunction ℝ}
    (hf : Major f F) (k : ℕ) : Major (f^k) (F^k) := by
  induction k with
  | zero =>
    intro n
    by_cases h : n = 1 <;> simp [h]
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hf

/-- The squarefree Euler model with local factor `1 + a p X`. -/
def linear (a : ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if Squarefree n then prodPrimeFactors a n else 0, by simp⟩

theorem linear_mult (a : ℕ → R) : IsMultiplicative (linear a) := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [linear], ?_⟩
  intro m n hm hn hmn
  simp only [linear, coe_mk, Nat.squarefree_mul hmn,
    (IsMultiplicative.prodPrimeFactors a).map_mul_of_coprime hmn]
  split_ifs <;> simp_all

theorem linear_local (a : ℕ → R) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    linear a (p ^ (j+1)) = if j = 0 then a p else 0 := by
  simp [linear, Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero j),
    (Nat.prime_iff.mp hp).squarefree,
    prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp]

theorem mul_local (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f*g) (p^k) = ∑ j ∈ range (k+1), f (p^j) * g (p^(k-j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j),
    Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun j hj => by
    rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hj)) hp.pos]

theorem linear_power (a : ℕ → R) {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    (linear a ^ m) (p ^ k) = (m.choose k : R) * (a p)^k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp [hp.ne_one]
  | succ m ih =>
    cases k with
    | zero => simp [(linear_mult a).pow.1]
    | succ k =>
      rw [pow_succ', mul_local _ _ hp, sum_range_succ', sum_eq_single_of_mem 0
        (mem_range.mpr (Nat.succ_pos _))]
      · simp only [linear_local a hp, ih, pow_zero, (linear_mult a).1, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.cast_add, ite_true]
        ring
      intro j hj hj'
      simp [linear_local a hp, hj']

theorem major_linear {a : ℕ → ℂ} {b : ℕ → ℝ} (hab : ∀ p, ‖a p‖ ≤ b p) :
    Major (linear a) (linear b) := by
  intro n
  by_cases h : Squarefree n
  · simp only [linear, coe_mk,h, ite_true,prodPrimeFactors_apply h.ne_zero,norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hab p)
  simp [linear,h]

end Shift20.Dir
