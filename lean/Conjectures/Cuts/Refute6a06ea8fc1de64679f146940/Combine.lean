import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Rows
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.U3
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Inner
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Corr
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Weight

namespace GU
open Finset

theorem inner_le {p : ℕ} [Fact p.Prime] (m : ℕ) (h b : ZMod p) :
    ‖inner m h b‖ ≤ (p : ℝ) := by
  unfold inner
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [norm_mul, AddChar.norm_apply, mul_one, norm_mul, norm_star]
      exact mul_le_one₀ (atom_le m _) (norm_nonneg _) (atom_le m _)
    _ = p := by simp [ZMod.card]

theorem point {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : 2 ≤ m) (hp : 100*m^3 ≤ p)
    (h b : ZMod p) (u : ZMod p) (hu : u = b ∨ u = m*b - h) :
    ‖inner m h b‖ ≤ (p:ℝ) * weight m u := by
  by_cases far : ∀ H : ℤ, (H : ZMod p) = h → |H| ≤ (p : ℤ) →
      ∀ k : ℤ, (m:ℝ)/p ≤ |(((H:ℝ)/m - b.val)/p) - k|
  · apply (inner_bound m hm h b far).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (weight_ge m hm u) (by positivity)
  push Not at far
  obtain ⟨H,he,hH,k,hk⟩ := far
  have e := weight_near m hm hp h b H k he hH hk
  apply (inner_le m h b).trans
  exact le_mul_of_one_le_right (by positivity) (hu.elim (fun h => h.symm ▸ e.1)
    (fun h => h.symm ▸ e.2))

theorem corr (m p n : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hp : 100*m^3 ≤ p)
    (ψ : MvPolynomial (Fin n) (ZMod p)) (hd : ψ.totalDegree ≤ 2) :
    ‖(1/(p^n : ℂ)) * ∑ x : Fin n → ZMod p,
        exampleFn m p n x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ ^ 2 ≤
        (10 / (m:ℝ)) ^ n := by
  classical
  obtain ⟨B,hB⟩ := corr_sum m p n ψ hd
  obtain ⟨s,hs⟩ := choose_rows (m : ZMod p) B
  let L := fun h : Fin n → ZMod p => fun i => if i ∈ s then B h i else (m:ZMod p)*B h i - h i
  let W := fun h : Fin n → ZMod p => ∏ i, ((p:ℝ) * weight m (h i))
  have wp (x : ZMod p) : 0 ≤ weight m x := (by positivity : (0:ℝ) ≤ 1/m).trans (weight_ge m hm x)
  have pos : 0 < p := (Fact.out : p.Prime).pos
  apply hB.trans
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((p:ℝ)^n)^2)).mpr
  calc
    _ ≤ ∑ h, W (L h) := by
      apply sum_le_sum
      intro h _
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply point m hm hp
      unfold L
      split <;> simp
    _ = ∑ h, W h := Equiv.sum_comp (Equiv.ofBijective L hs) W
    _ = ((p:ℝ) * ∑ t : ZMod p, weight m t) ^ n := by
      unfold W
      rw [← Fintype.prod_sum (fun (_ : Fin n) (t : ZMod p) => (p:ℝ) * weight m t)]
      simp only [← mul_sum, prod_const, card_univ, Fintype.card_fin]
    _ ≤ ((p:ℝ) * (p * (10 / (m:ℝ)))) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun x _ => wp x)))
        (mul_le_mul_of_nonneg_left (weight_sum m hm hp) (by positivity)) _
    _ = (10 / (m:ℝ)) ^ n * ((p:ℝ)^n)^2 := by rw [mul_pow,mul_pow]; ring
end GU
