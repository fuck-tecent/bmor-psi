import Conjectures.Goldbach.Ogp12SmallPrimes.Boundary
import Conjectures.Goldbach.Ogp12SmallPrimes.Local
import Conjectures.Goldbach.Ogp12SmallPrimes.First

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (moduli unitModuli log_large logarithmic_power mem_moduli)
noncomputable section

def UnitSaving (θ E : ℝ) (f : ℕ → ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → ∀ c : ℕ → ℕ,
    ∑ q ∈ unitModuli X θ c, |f b X q (c q)| ≤ X / Real.log X ^ j

def FirstError (θ : ℝ) (b : ℕ) (X : ℝ) (q c : ℕ) := first b X θ q c - model b X q c

def SecondSaving (θ E : ℝ) (S : ℕ → Prop) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ,
    ∑ q ∈ unitModuli X θ c, |second b X θ q (c q)| ≤ X / Real.log X ^ j

def Estimates (θ E : ℝ) (S : ℕ → Prop) : Prop := UnitSaving θ E (FirstError θ) ∧ SecondSaving θ E S

def Endpoint (θ E : ℝ) (S : ℕ → Prop) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ,
    ∑ q ∈ moduli X θ, error b X q (c q) ≤ X / Real.log X ^ j

variable {X θ E : ℝ} {b : ℕ} {S : ℕ → Prop}

theorem unit_sums (est : Estimates θ E S) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ,
      (∑ q ∈ unitModuli X θ c, |FirstError θ b X q (c q)|) +
      (∑ q ∈ unitModuli X θ c, |second b X θ q (c q)|) ≤ X / Real.log X ^ j + X / Real.log X ^ j := by
  filter_upwards [est.1 j, est.2 j] with X hi hii
  exact fun b hb hbx hS c => add_le_add (hi b hb hbx c) (hii b hb hbx hS c)

theorem endpoint_budget (hb : 1 ≤ b) (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) :
    ∑ q ∈ moduli X θ, error b X q (c q) ≤ (∑ _q ∈ moduli X θ, cost X) +
      ((∑ q ∈ unitModuli X θ c, |FirstError θ b X q (c q)|) +
      ∑ q ∈ unitModuli X θ c, |second b X θ q (c q)|) := by
  rw [← sum_add_distrib, unitModuli, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  split
  next =>
    refine (abs_sub_le _ (first b X θ q (c q) + second b X θ q (c q)) _).trans
      (add_le_add (boundary hb hx hl hbx hθ hθ' q (c q)) ?_)
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  next hc =>
    have hx1 : 1 ≤ X := by linarith
    obtain ⟨hq, hqx⟩ := (mem_moduli hx1).mp hq
    rw [add_zero, error, model, scale, density, ite_eq_right hc, zero_div, zero_mul,
      sub_zero, abs_of_nonneg (primeLog_nonneg _ _ _ _)]
    refine nonunit_bound hb hx hl hq (hqx.trans ?_) hc
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

theorem endpoint (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (est : Estimates θ E S) : Endpoint θ E S := by
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 3, cost_negligible hθ' (j + 1),
    unit_sums est (j + 1), logarithmic_power (by norm_num : (0 : ℝ) < 3 / 8) 1 ⌈E⌉₊]
    with X hx hl hcost hs hcut
  intro b hb hbx hS c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hL : 1 ≤ Real.log X := by linarith
  have hbig : (b : ℝ) ≤ X ^ (3 / 8 : ℝ) := by
    rw [one_mul] at hcut
    refine hbx.trans ((Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil E)).trans ?_)
    rwa [Real.rpow_natCast]
  refine (endpoint_budget hb hx hL hbig hθ hθ' c).trans ((add_le_add hcost (hs b hb hbx hS c)).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
