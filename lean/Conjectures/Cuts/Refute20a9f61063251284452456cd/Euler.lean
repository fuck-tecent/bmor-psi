import Conjectures.Cuts.Refute20a9f61063251284452456cd.Truncate

/-! Finite Euler product estimates for squared Dirichlet coefficients. -/

noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

def primes (N : ℕ) : Finset ℕ := (range (N+1)).filter Nat.Prime

theorem mem_primes {p N : ℕ} : p ∈ primes N ↔ p.Prime ∧ p ≤ N := by
  simp [primes, and_comm]

theorem factor_subset {n N : ℕ} (h : n ≤ N) :
    n.factorization.support ⊆ primes N := by
  intro p hp
  obtain ⟨pp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_primes.mpr ⟨pp, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans h⟩

theorem product_formula {S : Type*} [CommMonoidWithZero S] {f : ArithmeticFunction S}
    (hf : IsMultiplicative f) {n N : ℕ} (hn : n ≠ 0) (h : n ≤ N) :
    f n = ∏ p ∈ primes N, f (p ^ n.factorization p) := by
  rw [hf.multiplicative_factorization f hn]
  exact Finsupp.prod_of_support_subset _ (factor_subset h) _ (fun _ _ => by simp [hf.1])

theorem euler_finite {f : ArithmeticFunction ℝ}
    (hf : IsMultiplicative f) (hp : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n ≤ ∏ p ∈ primes N, ∑ j ∈ range (N+2), f (p^j) := by
  rw [Finset.prod_sum (primes N) (fun _ => range (N+2)) (fun p j => f (p^j))]
  let ef : ℕ → (p : ℕ) → p ∈ primes N → ℕ := fun n p _ => n.factorization p
  apply sum_le_sum_of_injOn ef
  · intro a ha b hb hab
    obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
    obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
    apply Nat.factorization_inj (show a ≠ 0 by omega) (show b ≠ 0 by omega)
    ext p
    by_cases h : p ∈ primes N
    · exact congrFun (congrFun hab p) h
    have h₁ : p ∉ a.factorization.support := fun H => h (factor_subset ha' H)
    have h₂ : p ∉ b.factorization.support := fun H => h (factor_subset hb' H)
    simp only [Finsupp.notMem_support_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
    exact mem_pi.mpr fun p _ => mem_range.mpr
      ((Nat.factorization_lt p (by omega : n ≠ 0)).trans (by omega))
  · intro n hn
    obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
    rw [product_formula hf (by omega : n ≠ 0) hn']
    exact (prod_attach (primes N) (fun p => f (p^n.factorization p))).symm.le
  · exact fun _ _ _ => prod_nonneg fun _ _ => hp _

private def rem (j : ℕ) : ℝ := (2*j^2 + 16*j + 36) * ((1:ℝ)/2)^j

theorem kernel_sum (N : ℕ) :
    ∑ j ∈ range N, ((j:ℝ)+3)^2 * ((1:ℝ)/2)^j ≤ 36 := by
  have h : ∀ j : ℕ, ((j:ℝ)+3)^2 * ((1:ℝ)/2)^j = rem j - rem (j+1) := by
    intro j
    simp only [rem,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  simp_rw [h]
  rw [sum_range_sub']
  have h₀ : rem 0 = 36 := by norm_num [rem]
  have h₁ : 0 ≤ rem N := by unfold rem; positivity
  linarith

def eulerLoss : ℝ := 2304 * ∑' n : ℕ, 1 / (n:ℝ)^2

theorem loss_nonneg : 0 ≤ eulerLoss := by unfold eulerLoss; positivity

def Tail (f : ArithmeticFunction ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ,
    f (p^(j+2)) ≤ 64 / (p:ℝ)^2 * (((j:ℝ)+3)^2 * (1/2:ℝ)^j)

theorem exponent_bound {f : ArithmeticFunction ℝ}
    (hf : IsMultiplicative f) (hp : ∀ n, 0 ≤ f n) (ht : Tail f) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n ≤ Real.exp ((∑ p ∈ primes N, f p) + eulerLoss) := by
  have H : ∀ p : ℕ, p.Prime →
      ∑ j ∈ range (N+2), f (p^j) ≤ Real.exp (f p + 2304 * (1/(p:ℝ)^2)) := by
    intro p pp
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [sum_range_succ',sum_range_succ',pow_zero,pow_one,hf.1]
    have hs : ∑ j ∈ range N, f (p^(j+2)) ≤ 64 / (p:ℝ)^2 * 36 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_sum N) (by positivity))
      rw [mul_sum]
      exact sum_le_sum fun j _ => ht p pp j
    change (∑ j ∈ range N, f (p^(j+2))) + f p + 1 ≤ _
    rw [show 2304 * (1 / (p:ℝ)^2) = 64 / (p:ℝ)^2 * 36 by ring]
    linarith only [hs]
  refine (euler_finite hf hp N).trans ?_
  calc
    _ ≤ ∏ p ∈ primes N, Real.exp (f p + 2304 * (1/(p:ℝ)^2)) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hp _)
        (fun _ hp => H _ (mem_primes.mp hp).1)
    _ = Real.exp ((∑ p ∈ primes N, f p) +
           2304 * ∑ p ∈ primes N, 1/(p:ℝ)^2) := by
      rw [← Real.exp_sum, sum_add_distrib, mul_sum]
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      unfold eulerLoss
      gcongr
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
        (fun _ _ => by positivity)

variable {R : Type*} [NormedCommRing R]

def sq (f : ArithmeticFunction R) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖f n‖^2 / (n:ℝ), by simp⟩

theorem sq_apply (f : ArithmeticFunction R) (n : ℕ) :
    sq f n = ‖f n‖^2 / (n:ℝ) := rfl

theorem sq_nonneg' (f : ArithmeticFunction R) (n : ℕ) : 0 ≤ sq f n := by
  rw [sq_apply]; positivity

variable [NormMulClass R] [NormOneClass R]

theorem sq_mult {f : ArithmeticFunction R} (hf : IsMultiplicative f) :
    IsMultiplicative (sq f) := by
  refine ⟨by simp [sq_apply,hf.1], ?_⟩
  intro x y h
  rw [sq_apply,sq_apply,sq_apply,hf.2 h, norm_mul,mul_pow,Nat.cast_mul,mul_div_mul_comm]

omit [NormMulClass R] [NormOneClass R] in
theorem sq_tail {f : ArithmeticFunction R}
    (hf : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖f (p^k)‖ ≤ k+1) : Tail (sq f) := by
  intro p hp j
  rw [sq_apply,Nat.cast_pow]
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₃ : (0:ℝ) < p := by linarith
  have h₄ : ‖f (p^(j+2))‖ ≤ (j:ℝ)+3 := by
    linarith only [(show ‖f (p^(j+2))‖ ≤ (j:ℝ)+2+1 by simpa using hf p hp (j+2))]
  calc
    _ ≤ ((j:ℝ)+3)^2 / ((p:ℝ)^2 * (2:ℝ)^j) := by
      rw [pow_add (p:ℝ), mul_comm ((p:ℝ)^j)]
      gcongr
    _ = 1 / (p:ℝ)^2 * (((j:ℝ)+3)^2 * (1/2:ℝ)^j) := by rw [div_pow]; ring
    _ ≤ _ := by gcongr; norm_num

theorem squared_bound {f : ArithmeticFunction R} (hf : IsMultiplicative f)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖f (p^k)‖ ≤ k+1) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖f n‖^2 / (n:ℝ) ≤
    Real.exp ((∑ p ∈ primes N, ‖f p‖^2 / (p:ℝ)) + eulerLoss) :=
  exponent_bound (sq_mult hf) (sq_nonneg' _) (sq_tail hb) N

end Shift20.Dir
