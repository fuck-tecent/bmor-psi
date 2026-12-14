import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSRadius
open Finset Filter Real MeasureTheory ChenG3SwitchedUpper
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x R d q n : ℕ} {γ C : ℝ}

def price (x : ℕ) := log (2*(x:ℝ)) / series (2*x)
def pay (x R n : ℕ) := price x *
  (∑ t ∈ (Dset (2*x) R).filter (fun t => Nat.ModEq t n (2*x)), lambda (2*x) R t)^2
def bill (x R : ℕ) (B : Finset (ℕ × ℕ)) :=
  ∑ m ∈ DsetSquare (2*x) R, (3:ℝ)^m.primeFactors.card * |pairRem B (2*x) m|

lemma price_nn (hx : 1 ≤ x) : 0 ≤ price x :=
  div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ 2*x by omega))) (Boundary.series_pos x).le

lemma pay_nn (hx : 1 ≤ x) (R n : ℕ) : 0 ≤ pay x R n :=
  mul_nonneg (price_nn hx) (sq_nonneg _)

lemma a_le (hr : 1 ≤ R) (hr' : R < x) (hn : n ≤ x) : a x n ≤ pay x R n := by
  unfold a
  split
  · rename_i hp
    have hh : (Dset (2*x) R).filter (fun t => Nat.ModEq t n (2*x)) = {1} := by
      ext t
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨ht,hm⟩
        have hle := (mem_Dset_iff.mp ht).2.1
        exact (hp.eq_one_or_self_of_dvd t ((Nat.modEq_iff_dvd' (by omega : n ≤ 2*x)).mp hm)).resolve_right
          (by omega)
      rintro rfl
      exact ⟨one_mem_Dset hr,(Nat.modEq_iff_dvd' (by omega)).mpr (one_dvd _)⟩
    rw [pay,hh,sum_singleton,lambda_one hr,one_pow,mul_one,price]
    exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast Nat.sub_le (2*x) n)) (Boundary.series_pos x).le
  exact pay_nn (by omega) _ _

lemma square_upper (hx : 1 ≤ x) (hr : 1 ≤ R) (hC : price x ≤ C * selbergG (2*x) R)
    (B : Finset (ℕ × ℕ)) :
    (∑ z ∈ B, pay x R (z.1*z.2)) ≤ C * B.card + price x * bill x R B := by
  unfold pay
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (selberg_upper_sieve (even_two_mul x) hr B)
    (price_nn hx)).trans
  rw [mul_add]
  apply add_le_add_left
  have hg : 0 < selbergG (2*x) R := zero_lt_one.trans_le (one_le_selbergG hr)
  rw [←mul_div_assoc,mul_comm (price x),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hg).mpr hC)
    (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

lemma divisor_cost (hn : 0 < n) :
    (3:ℝ)^n.primeFactors.card ≤ (n.divisors.card:ℝ)^2 := by
  have h : 2^n.primeFactors.card ≤ n.divisors.card := by
    rw [←card_powerset]
    apply card_le_card_of_injOn (fun S : Finset ℕ => ∏ p ∈ S, p)
    · intro S hS
      exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset S n.primeFactors (fun p => p)
        (mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd _),hn.ne'⟩
    intro S hS T hT he
    have h₁ := primeFactors_prod_primes S
      (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp))
    have h₂ := primeFactors_prod_primes T
      (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp))
    exact h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂)
  calc
    _ ≤ (2^2:ℝ)^n.primeFactors.card := by gcongr; norm_num
    _ = ((2:ℝ)^n.primeFactors.card)^2 := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ _ := by gcongr; exact_mod_cast h

lemma cheap : ∀ᶠ x : ℕ in atTop, price x ≤ (log x)^2 := by
  filter_upwards [eventually_ge_atTop 2,Boundary.log_inf.eventually_ge_atTop (1/Boundary.constant)]
    with x hx hx'
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ) ≤ x)
  have hc := Boundary.const_pos
  change 1 / Boundary.constant ≤ log x at hx'
  rw [price,log_mul (by positivity) (by positivity)]
  calc
    _ ≤ (2*log x)/(2*Boundary.constant) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (Boundary.series_lb x)
    _ = log x * (1 / Boundary.constant) := by field_simp
    _ ≤ _ := by rw [sq];gcongr

end Upper
end PrimeSimplex
end
