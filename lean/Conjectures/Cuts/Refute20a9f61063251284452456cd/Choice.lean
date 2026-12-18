import Conjectures.Cuts.Refute20a9f61063251284452456cd.Eval

/-!
Each copy of the squarefree root is restricted to integers having at most H
distinct prime factors. For a convolution at an integer with at most H prime
factors every divisor is retained. The remaining diagonals are charged using
the multiplicative majorant `2^ω`.
-/
noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

def few (H : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n.primeFactors.card ≤ H then f n else 0, by simp⟩

theorem few_major {f : ArithmeticFunction ℂ} {F : ArithmeticFunction ℝ}
    (hf : Major f F) (H : ℕ) : Major (few H f) F := by
  intro n
  by_cases h : n.primeFactors.card ≤ H
  · simpa [few,h] using hf n
  simpa [few,h] using hf.nonneg n

theorem few_agree {n H : ℕ} (f : ArithmeticFunction ℂ)
    (hn : n ≠ 0) (h : n.primeFactors.card ≤ H) : Agree n (few H f) f := by
  intro d hd
  simp [few,(card_le_card (Nat.primeFactors_mono hd hn)).trans h]

def piece (m H : ℕ) (A : Finset ℕ) := few H (liftC (root m A))
def rest (R : ℕ) (A : Finset ℕ) := truncate R (liftC (residual A))
def approx (m H R : ℕ) (A B : Finset ℕ) :=
  piece m H A ^ m * piece m H B ^ m * rest R (A∪B)
def pair (m H : ℕ) (A B : Finset ℕ) (s : ℝ) :=
  piece m H A ^ m * piece m H B ^ m * twist s (piece m H B ^ m)
def ideal (m : ℕ) (A B : Finset ℕ) (s : ℝ) :=
  liftC (both m A B) * twist s (liftC (root m B ^ m))
def large (m : ℕ) (A B : Finset ℕ) := both m A B * root m B ^ m

theorem piece_major (m H : ℕ) (A : Finset ℕ) : Major (piece m H A) (root m A) :=
  few_major (major_lift (root_nonneg m A)) H

theorem rest_major (R : ℕ) (A : Finset ℕ) : Major (rest R A) (residual A) :=
  (major_lift (residual_nonneg A)).truncate R

theorem approx_major (m H R : ℕ) (A B : Finset ℕ) :
    Major (approx m H R A B) (full m A B) :=
  (((piece_major m H A).pow m).mul ((piece_major m H B).pow m)).mul (rest_major R _)

theorem pair_major (m H : ℕ) (A B : Finset ℕ) (s : ℝ) :
    Major (pair m H A B s) (large m A B) :=
  (((piece_major m H A).pow m).mul ((piece_major m H B).pow m)).mul
    (major_twist ((piece_major m H B).pow m) s)

theorem piece_supported {z : ℕ} (hz : 0 < z) (m H : ℕ) {A : Finset ℕ} (hA : A ⊆ primes z) :
    Supported (piece m H A) (z^H) := by
  intro n hn
  by_cases h : n.primeFactors.card ≤ H
  · by_cases hs : Squarefree n
    · have ha : n.primeFactors ⊆ A := by
        simp only [piece,few,coe_mk,h,ite_true,liftC,root,linear,hs,
          prodPrimeFactors_apply hs.ne_zero,Ne,Complex.ofReal_eq_zero] at hn
        intro p hp
        by_contra hx
        exact (prod_ne_zero_iff.mp hn p hp) (ite_eq_right hx)
      calc
        n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
        _ ≤ ∏ _p ∈ n.primeFactors, z :=
          prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => (mem_primes.mp (hA (ha hp))).2
        _ = z ^ n.primeFactors.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right hz h
    exact (hn (by simp [piece,few,h,liftC,root,linear,hs])).elim
  exact (hn (by simp [piece,few,h])).elim

theorem rest_supported (R : ℕ) (A : Finset ℕ) : Supported (rest R A) R :=
  supported_truncate _ _

theorem lift_pow (f : ArithmeticFunction ℝ) (m : ℕ) :
    liftC (f^m) = liftC f ^ m := by
  induction m with
  | zero => ext n; by_cases h : n = 1 <;> simp [h]
  | succ m ih => rw [pow_succ,pow_succ,lift_mul,ih]

theorem Agree.twist_eq {n : ℕ} {f g : ArithmeticFunction ℂ}
    (hf : Agree n f g) (s : ℝ) : Agree n (twist s f) (twist s g) := by
  intro d hd
  rw [twist_apply,twist_apply,hf _ hd]

theorem pair_agree {n H : ℕ} (hn : n ≠ 0) (hx : n.primeFactors.card ≤ H)
    (m : ℕ) (A B : Finset ℕ) (s : ℝ) :
    pair m H A B s n = ideal m A B s n := by
  have h (C : Finset ℕ) := (few_agree (liftC (root m C)) hn hx).pow m
  rw [ideal,both,lift_mul,lift_pow,lift_pow]
  exact (((h A).mul (h B)).mul ((h B).twist_eq s)).eq

theorem approx_agree {n H R : ℕ} (hn : 0 < n) (hx : n.primeFactors.card ≤ H)
    (hr : n ≤ R) (m : ℕ) (A B : Finset ℕ) :
    approx m H R A B n = liftC (full m A B) n := by
  have h (C : Finset ℕ) := (few_agree (liftC (root m C)) hn.ne' hx).pow m
  rw [full,both,lift_mul,lift_mul,lift_pow,lift_pow]
  exact (((h A).mul (h B)).mul (truncate_agree_le _ hn hr)).eq

theorem full_exact {m n : ℕ} (hm : 0 < m) (hn : n ≠ 0) {A B : Finset ℕ}
    (hd : Disjoint A B) (hx : ∀ p ∈ A ∪ B, ¬ p^2 ∣ n) : full m A B n = 1 := by
  rw [product_formula (full_flat m hd).mult hn (le_refl n)]
  refine prod_eq_one fun p hp => ?_
  have pp := (mem_primes.mp hp).1
  cases h : n.factorization p with
  | zero => simp [(full_flat m hd).mult.1]
  | succ j =>
    by_cases ha : p ∈ A ∪ B
    · have hl := mt (pp.pow_dvd_iff_le_factorization hn).mpr (hx p ha)
      rw [show j = 0 by omega,pow_one]
      exact full_unit hm hd pp
    exact full_outside m pp ha j

theorem ideal_le (m : ℕ) {A B : Finset ℕ} (hd : Disjoint A B) (s : ℝ)
    (p : ℕ) (hp : p.Prime) (k : ℕ) : ‖ideal m A B s (p^k)‖ ≤ k+1 :=
  (lift_flat (both_flat m hd)).pair (twist_flat (lift_flat (root_bound m B)) s) p hp k

theorem ideal_mult (m : ℕ) {A B : Finset ℕ} (hd : Disjoint A B) (s : ℝ) :
    IsMultiplicative (ideal m A B s) :=
  (lift_flat (both_flat m hd)).mult.mul (twist_flat (lift_flat (root_bound m B)) s).mult

theorem ideal_prime {m : ℕ} (hm : 0 < m) {A B : Finset ℕ} (hd : Disjoint A B) (s : ℝ)
    {p : ℕ} (hp : p.Prime) :
    ‖ideal m A B s p‖^2 = (if p ∈ A then 1 else 0) +
      (if p ∈ B then 2 + 2*Real.cos (s*Real.log p) else 0) := by
  rw [ideal, (lift_flat (both_flat m hd)).prime
    (twist_flat (lift_flat (root_bound m B)) s) hp,twist_apply,lift_apply,lift_apply,
    both_unit hm hd hp,root_unit hm B hp]
  by_cases hb : p ∈ B
  · have ha := disjoint_left.mp hd.symm hb
    simp only [mem_union,hb,ha,false_or,ite_true,ite_false,Complex.ofReal_one,mul_one,zero_add]
    rw [norm_add_sq_real]
    have ht (x : ℝ) : ‖(1:ℂ) + Shift18.e (-s*x)‖^2 = 2 + 2*Real.cos (s*x) := by
      rw [norm_add_sq_real]
      simp [Shift18.e,Complex.exp_re,Complex.norm_exp,Real.cos_neg]
      ring
    simpa only [norm_add_sq_real] using ht (Real.log p)
  by_cases ha : p ∈ A <;> simp [ha,hb]

def amplify (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (2:ℝ)^n.primeFactors.card * ‖f n‖^2 / n, by simp⟩

theorem amplify_mult {f : ArithmeticFunction ℝ} (hf : IsMultiplicative f) :
    IsMultiplicative (amplify f) := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [amplify,hf.1],?_⟩
  intro x y hx hy h
  simp only [amplify,coe_mk,Nat.primeFactors_mul hx hy, card_union_of_disjoint h.disjoint_primeFactors,
    hf.2 h,norm_mul,mul_pow,pow_add,Nat.cast_mul]
  ring

theorem amplify_tail {f : ArithmeticFunction ℝ}
    (hf : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖f (p^k)‖ ≤ k+1) : Tail (amplify f) := by
  intro p hp j
  rw [amplify,coe_mk,Nat.primeFactors_prime_pow (by omega) hp,card_singleton,pow_one,Nat.cast_pow]
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₃ : (0:ℝ) < p := by linarith
  have h₄ : ‖f (p^(j+2))‖ ≤ (j:ℝ)+3 := by
    linarith only [(show ‖f (p^(j+2))‖ ≤ (j:ℝ)+2+1 by simpa using hf p hp (j+2))]
  calc
    _ ≤ 2 * ((j:ℝ)+3)^2 / ((p:ℝ)^2 * (2:ℝ)^j) := by
      rw [pow_add (p:ℝ),mul_comm ((p:ℝ)^j)]
      gcongr
    _ = 2 / (p:ℝ)^2 * (((j:ℝ)+3)^2 * (1/2:ℝ)^j) := by rw [div_pow]; ring
    _ ≤ _ := by gcongr; norm_num

theorem huge_bound {f : ArithmeticFunction ℝ} (hf : IsMultiplicative f)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖f (p^k)‖ ≤ k+1) (H K : ℕ) :
    ∑ n ∈ Icc 1 K, (if H < n.primeFactors.card then ‖f n‖^2 / (n:ℝ) else 0) ≤
      Real.exp (8 * (∑ p ∈ primes K, 1/(p:ℝ)) + eulerLoss) / 2^H := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^H)).mpr
  rw [sum_mul]
  refine le_trans (b := ∑ n ∈ Icc 1 K, amplify f n) (sum_le_sum fun n hn => ?_) ?_
  · simp only [amplify,coe_mk]
    split
    next hx =>
      rw [mul_div_assoc, mul_comm _ (2^H)]
      gcongr
      norm_num
    next => simp; positivity
  have ht := exponent_bound (amplify_mult hf) (fun n => by simp [amplify]; positivity)
    (amplify_tail hb) K
  refine ht.trans (Real.exp_le_exp.mpr (add_le_add_left ?_ _))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have pp := (mem_primes.mp hp).1
  have h : ‖f p‖ ≤ 2 := by simpa [one_add_one_eq_two] using hb p pp 1
  rw [amplify,coe_mk,pp.primeFactors,card_singleton,pow_one,← mul_div_assoc,mul_one]
  gcongr
  nlinarith [norm_nonneg (f p)]

end Shift20.Dir
