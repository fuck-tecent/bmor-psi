import Conjectures.Goldbach.GmxRoughFifthMass.BernoulliAtoms
import Conjectures.Goldbach.GmxRoughFifthMass.SieveCore

/-!
A finite lower envelope for the Selberg dual. Below the support cutoff
the positive part makes all omitted terms vanish. Above the cutoff the
value at that cutoff is a uniform lower bound, also for a = 0.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Real Finset Atoms Rows Sieve

variable {q : ℕ} {K x a η H : ℝ}

theorem G_truncated (q : ℕ) (hx : x ≤ K) :
    G q x = survival q * ∑ s ∈ truncated q K, cut c (exp (-x)) s ^ 2 / c s := by
  rw [G, Atoms.expect, truncated, sum_filter, mul_sum]
  apply sum_congr rfl
  intro s hs
  split
  · rw [atom, pulse, neg_sub, sub_eq_add_neg (log (c s)), exp_add, exp_log (c_pos hs), cut,
      mul_comm (c s)]
    ring
  · next h =>
    rw [pulse_zero (sub_nonpos.mpr (hx.trans (le_of_not_ge h))), mul_zero, mul_zero]

theorem dual_eq_G (q : ℕ) (η : ℝ) (hx : x ≤ K) :
    survival q * dual (truncated q K) c η (exp (-x)) =
      G q x + survival q * exp (-2*x) / η := by
  rw [G_truncated q hx, dual, mul_add, sq, ← exp_add,
    show -x + -x = -2*x by ring, mul_div_assoc]

theorem dual_cap (q : ℕ) (hη : 0 < η) (ha : a ≤ exp (-K)) :
    G q K ≤ survival q * dual (truncated q K) c η a := by
  rw [G_truncated q le_rfl, dual]
  apply mul_le_mul_of_nonneg_left _ (survival_pos _).le
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (div_nonneg (sq_nonneg _) hη.le)
  intro s hs
  have hc := (c_pos (mem_truncated.mp hs).1).le
  apply div_le_div_of_nonneg_right _ hc
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right ha hc)) le_rfl) _

/-- Two tests suffice for the entire nonnegative half-line of dual variables. -/
theorem dual_from_G (hη : 0 < η) (hcap : H ≤ G q K)
    (htest : ∀ x : ℝ, x ≤ K → H ≤ G q x + survival q * exp (-2*x) / η)
    (a : ℝ) (ha : 0 ≤ a) :
    H ≤ survival q * dual (truncated q K) c η a := by
  rcases le_or_gt a (exp (-K)) with h|h
  · exact hcap.trans (dual_cap q hη h)
  have ha' : 0 < a := ha.lt_of_ne fun e => (exp_pos _).not_ge (h.le.trans e.ge)
  have hx : -log a ≤ K := neg_le.mp ((Real.lt_log_iff_exp_lt ha').mpr h).le
  have hh := htest _ hx
  rw [← dual_eq_G q η hx, neg_neg, exp_log ha'] at hh
  exact hh

theorem scaled_penalty {q : ℕ} {L B β v : ℝ} (x : ℝ)
    (hq : 3 ≤ q) (hβ : log (q : ℝ) ≤ β) (hB : 0 < B)
    (hvq : v ≤ survival q) :
    v * exp (L/2 - β - 2*x) / (31/10 * B) ≤
      survival q * exp (-2*x) / (Tail.principal L * B * ((q : ℝ)-1)) := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) - 1 := by linarith
  have hqβ : (q : ℝ) - 1 ≤ exp β :=
    (sub_le_self _ zero_le_one).trans ((Real.log_le_iff_le_exp (by linarith : (0:ℝ) < q)).mp hβ)
  refine le_trans ?_ (div_le_div₀ (mul_nonneg (survival_pos q).le (exp_pos _).le)
    le_rfl (by unfold Tail.principal; positivity)
    (mul_le_mul_of_nonneg_left hqβ (by unfold Tail.principal; positivity : 0 ≤ Tail.principal L * B)))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hvq (exp_pos _).le) (by positivity : 0 ≤ 31/10 * B))
  rw [Tail.principal, show L/2 - β - 2*x = -2*x - (-(L/2) + β) by ring, exp_sub, exp_add]
  field_simp
  exact le_rfl

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
