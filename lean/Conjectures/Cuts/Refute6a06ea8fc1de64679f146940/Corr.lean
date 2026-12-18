import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Base
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Poly

namespace GU
open Finset

private theorem corrShift {V : Type} [Fintype V] [AddCommGroup V] (f : V → ℂ) :
    ‖∑ x, f x‖ ^ 2 ≤ ∑ h, ‖∑ x, f (x+h) * star (f x)‖ := by
  have he : (∑ x, f x) * star (∑ x, f x) = ∑ h, ∑ x, f (x+h) * star (f x) := by
    rw [star_sum,mul_sum,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact (Fintype.sum_equiv (Equiv.addLeft x)
      (fun h => f (x+h) * star (f x)) (fun y => f y * star (f x)) (fun _ => rfl)).symm
  calc
    _ = ‖(∑ x, f x) * star (∑ x, f x)‖ := by rw [norm_mul,norm_star,pow_two]
    _ ≤ _ := by rw [he]; exact norm_sum_le _ _

private theorem corrPhase {p n : ℕ} [Fact p.Prime] (y : Fin n → ZMod p) :
    ZMod.stdAddChar (-(∑ i, y i)) = ∏ i, ZMod.stdAddChar (-(y i)) := by
  have aux (s : Finset (Fin n)) :
      ZMod.stdAddChar (-(∑ i ∈ s, y i)) = ∏ i ∈ s, ZMod.stdAddChar (-(y i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,prod_insert ha,neg_add,AddChar.map_add_eq_mul,ih]
  exact aux univ

private theorem corrTerm {p n : ℕ} [Fact p.Prime] (m : ℕ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) (h b : Fin n → ZMod p) (c : ZMod p)
    (he : ∀ x : Fin n → ZMod p, MvPolynomial.eval (x+h) ψ - MvPolynomial.eval x ψ =
      c + ∑ i, b i * x i) :
    let f := fun x => exampleFn m p n x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))
    ‖∑ x, f (x+h) * star (f x)‖ = ∏ i, ‖inner m (h i) (b i)‖ := by
  intro f
  have eq : (∑ x, f (x+h) * star (f x)) =
      ZMod.stdAddChar (-c) * ∏ i, inner m (h i) (b i) := by
    unfold inner
    rw [Fintype.prod_sum (κ := fun _ : Fin n => ZMod p),mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have sc : star (ZMod.stdAddChar (-(MvPolynomial.eval x ψ))) =
        ZMod.stdAddChar (MvPolynomial.eval x ψ) := by
      simpa only [neg_neg, starRingEnd_apply] using
        (AddChar.map_neg_eq_conj ZMod.stdAddChar (-(MvPolynomial.eval x ψ))).symm
    have ph : ZMod.stdAddChar (-(MvPolynomial.eval (x+h) ψ)) *
        ZMod.stdAddChar (MvPolynomial.eval x ψ) =
        ZMod.stdAddChar (-c) * ∏ i, ZMod.stdAddChar (-(b i * x i)) := by
      rw [← AddChar.map_add_eq_mul, show -(MvPolynomial.eval (x+h) ψ) + MvPolynomial.eval x ψ = -(MvPolynomial.eval (x+h) ψ - MvPolynomial.eval x ψ) by ring, he x, neg_add,
        AddChar.map_add_eq_mul, corrPhase (fun i => b i * x i)]
    unfold f
    rw [star_mul,sc]
    unfold exampleFn
    simp only [Pi.add_apply,star_prod,prod_mul_distrib]
    linear_combination (∏ i, atom m (x i + h i)) * (∏ i, star (atom m (x i))) * ph
  rw [eq,norm_mul,AddChar.norm_apply,one_mul,norm_prod]

theorem corr_sum (m p n : ℕ) [Fact p.Prime] (ψ : MvPolynomial (Fin n) (ZMod p))
    (hd : ψ.totalDegree ≤ 2) :
    ∃ B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p),
      ‖(1/(p^n : ℂ)) * ∑ x : Fin n → ZMod p,
        exampleFn m p n x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ ^ 2 ≤
        (∑ h : Fin n → ZMod p, ∏ i, ‖inner m (h i) (B h i)‖) / ((p:ℝ)^n)^2 := by
  obtain ⟨B,hB⟩ := poly_diff ψ hd
  refine ⟨B,?_⟩
  rw [norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast,mul_pow,div_pow,one_pow,
      one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (corrShift (fun x => exampleFn m p n x *
    ZMod.stdAddChar (-(MvPolynomial.eval x ψ)))).trans_eq ?_
  refine sum_congr rfl fun h _ => ?_
  obtain ⟨c,hc⟩ := hB h
  exact corrTerm m ψ h (B h) c hc
end GU
