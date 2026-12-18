import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterOrderBounds
import Mathlib.Analysis.SpecialFunctions.Exp

namespace SelectionLeinster

open BigOperators LeinsterLattice

theorem prod_pow_binary {S : Type*} [Fintype S] (f : S → ℕ) :
    (∏ s, (2:ℝ)^(f s)) = (2:ℝ)^(∑ s, f s) :=
  Finset.prod_pow_eq_pow_sum _ f 2

theorem paired_weight_of_dims {S : Type*} [Fintype S]
    (d l r r' : S → ℕ) (hl : ∀ s, l s ≤ d s)
    (hr : ∀ s, r s ≤ l s) (hr' : ∀ s, r' s ≤ l s) :
    (∏ s, (phi (r s) (2^(d s)) : ℝ)*(phi (r' s) (2^(d s)) : ℝ)) ≤
      (2:ℝ)^(6*Fintype.card S+∑ s, 2*d s*l s) := by
  have h (s : S) :
      (phi (r s) (2^(d s)) : ℝ)*(phi (r' s) (2^(d s)) : ℝ) ≤
        2^6*(2:ℝ)^(2*d s*l s) := by
    apply (mul_le_mul (phi_le_of_subdim (hr s) (hl s)) (phi_le_of_subdim (hr' s) (hl s))
      (by positivity) (by positivity)).trans_eq
    rw [mul_mul_mul_comm, ← pow_add]
    rw [show d s*l s+d s*l s=2*d s*l s by ring]
    norm_num
  calc
    _ ≤ ∏ s, 2^6*(2:ℝ)^(2*d s*l s) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun s _ => h s)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        prod_pow_binary, ← pow_mul, ← pow_add]

theorem product_constant_ratio {S : Type*} [Fintype S]
    (d l : S → ℕ) (b : ℕ) (hl : ∀ s, l s ≤ d s) (hb : ∀ s, b ≤ d s) :
    (∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℝ) + (phi (l s) (2^(d s)) : ℝ)^2)) /
      (∏ s, (Nat.card (SingleFactor (d s) (l s)) : ℝ)) ≤
        Real.exp ((Fintype.card S : ℝ)*256/(2:ℝ)^(b*b)) := by
  rw [← Finset.prod_div_distrib]
  have h (s : S) :
      ((Nat.card (SingleFactor (d s) (l s)) : ℝ) + (phi (l s) (2^(d s)) : ℝ)^2) /
        (Nat.card (SingleFactor (d s) (l s)) : ℝ) ≤
        Real.exp (256/(2:ℝ)^(b*b)) := by
    have hp : (0:ℝ) < Nat.card (SingleFactor (d s) (l s)) := (by positivity : (0:ℝ)<(1/4:ℝ)*2^(2*d s*l s+d s*d s)) |>.trans_le
      (single_factor_card_bounds _ _).1
    rw [add_div, div_self hp.ne']
    have hdiv : 256/(2:ℝ)^(d s*d s) ≤ 256/(2:ℝ)^(b*b) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (hb s) (hb s)))
    have hr := (phi_square_relative (d s) (l s) (hl s)).trans hdiv
    exact (add_le_add_right hr 1).trans (by
      simpa only [add_comm] using Real.add_one_le_exp (256/(2:ℝ)^(b*b)))
  calc
    _ ≤ ∏ _ : S, Real.exp (256/(2:ℝ)^(b*b)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun s _ => h s)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring

end SelectionLeinster
