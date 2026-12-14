import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxCRT

/-! Uniform error for auxiliary prime sets with bounded total reciprocal mass.
Large primes have large binary order, so only the mass, not the number of
primes in the set, enters the estimate. -/

noncomputable section
open Finset Filter
open scoped BigOperators
namespace Five.Aux

def loss {ι : Type} [Fintype ι] (p : ι → ℕ) (C : ℝ) : ℝ :=
  4 * (∑ i, (2 / (p i : ℝ) / (p i : ℝ)^(1/4 : ℝ) + 8 / (p i : ℝ)^2)) +
  16 * C^2 * (∑ i, (2 / (p i : ℝ)) * (1 / (orderOf (2 : ZMod (p i)) : ℝ)))

private theorem order_large {p : ℕ} [Fact p.Prime] (hp : p % 8 = 7)
    {n : ℕ} (hn : 2^n < p) :
    n ≤ orderOf (2 : ZMod p) := by
  by_contra! hc
  have h₂ : 2^orderOf (2 : ZMod p) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hc.le) hn
  have h₁ : 1 < 2^orderOf (2 : ZMod p) :=
    one_lt_pow₀ (by decide) (local_order_pos hp).ne'
  have h : 2^orderOf (2 : ZMod p) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact pow_orderOf_eq_one _
  exact h₁.ne (h.eq_of_lt_of_lt h₂ (by omega)).symm

private theorem excess_le {p n : ℕ} (hn : 0 < n) (hp : n < p) (h4 : n^4 < p) :
    2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ) + 8 / (p : ℝ)^2 ≤
      (10 / (n : ℝ)) * (1 / (p : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' : (n : ℝ) ≤ p := by exact_mod_cast hp.le
  have hp₀ := hn'.trans_le hp'
  have h4' : (n : ℝ)^4 ≤ p := by exact_mod_cast h4.le
  have h : (n : ℝ) ≤ (p : ℝ)^(1/4 : ℝ) := by
    have hi := Real.rpow_le_rpow (by positivity) h4' (by norm_num : 0 ≤ (1/4 : ℝ))
    rw [← Real.rpow_natCast_mul hn'.le] at hi
    norm_num at hi
    simpa using hi
  calc
    _ = 2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ) + 8 / (p : ℝ) / p := by ring
    _ ≤ 2 / (p : ℝ) / n + 8 / (p : ℝ) / n := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) hn' h)
        (div_le_div_of_nonneg_left (by positivity) hn' hp')
    _ = _ := by ring

private theorem collision_le {p : ℕ} [Fact p.Prime] (hp : p % 8 = 7)
    {n : ℕ} (hn : 0 < n) (hnp : 2^n < p) :
    (2 / (p : ℝ)) * (1 / (orderOf (2 : ZMod p) : ℝ)) ≤
      (2 / (n : ℝ)) * (1 / (p : ℝ)) := by
  have h : (n : ℝ) ≤ orderOf (2 : ZMod p) := by exact_mod_cast order_large hp hnp
  calc
    _ ≤ (2 / (p : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h) (by positivity)
    _ = _ := by ring

theorem loss_small {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
      (C : ℝ), (∀ i, p i % 8 = 7) → (∀ i, P < p i) → (∑ i, 1 / (p i : ℝ)) ≤ K+1 →
        0 ≤ C → C ≤ Real.exp (2*(K+1)) → loss p C ≤ ε := by
  let A := Real.exp (2*(K+1))
  obtain ⟨n, hn⟩ := exists_nat_gt ((40+32*A^2)*(K+1)/ε)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  filter_upwards [eventually_ge_atTop (2^n+n^4+n)] with P hP
  intro ι _ p _ C h7 hp hsum hC hA
  have h₁ : (∑ i, (2 / (p i : ℝ) / (p i : ℝ)^(1/4 : ℝ) + 8 / (p i : ℝ)^2)) ≤
      10 / n * (K+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 10 / n))
    rw [mul_sum]
    exact sum_le_sum fun i _ => excess_le hn₀ ((Nat.le_add_left _ _).trans_lt
      (hP.trans_lt (hp i))) ((Nat.le_add_left _ _).trans_lt ((Nat.le_add_right _ _).trans_lt
      (hP.trans_lt (hp i))))
  have h₂ : (∑ i, (2 / (p i : ℝ)) * (1 / (orderOf (2 : ZMod (p i)) : ℝ))) ≤
      2 / n * (K+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 / n))
    rw [mul_sum]
    refine sum_le_sum fun i _ => collision_le (h7 i) hn₀ ?_
    have := hp i
    omega
  calc
    _ ≤ 4 * (10 / n * (K+1)) + 16*A^2 * (2 / n * (K+1)) := by
      unfold loss
      refine add_le_add (by gcongr) ?_
      exact mul_le_mul (by gcongr) h₂ (by positivity) (by positivity)
    _ = (40+32*A^2)*(K+1)/n := by ring
    _ ≤ ε := (div_le_iff₀ hn').mpr (by rw [mul_comm ε]; exact ((div_lt_iff₀ he).mp hn).le)

end Five.Aux
