import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Chips
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem rpow_prod_eq {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (s : Finset (Fin m)) (r : ℝ) :
    (∏ i ∈ s, f i)^r = ∏ i ∈ s, (f i)^r := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hf i) (prod_nonneg (fun j _ => hf j)),ih]

theorem interpolate {w c : Fin m → ℝ} {v : Fin m → Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hc : ∀ j, 0 ≤ c j) (hv : ∀ i j, 0 ≤ v i j)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j, b ≤ c j*∏ i, v i j) :
    b ≤ (∑ j, w j*c j) * ∏ i, ∑ j, w j*v i j := by
  calc
    b = b ^ ∑ j, w j := by rw [ht,Real.rpow_one]
    _ = ∏ j, b ^ w j := Real.rpow_sum_of_nonneg hb (fun j _ => hw j)
    _ ≤ ∏ j, (c j*∏ i, v i j) ^ w j := prod_le_prod₀
      (fun j _ => Real.rpow_nonneg hb _) (fun j _ => Real.rpow_le_rpow hb (h j) (hw j))
    _ = (∏ j, c j ^ w j) * ∏ i, ∏ j, (v i j) ^ w j := by
      refine (prod_congr rfl (g:=fun j => (c j ^ w j) * ∏ i, (v i j) ^ w j) ?_).trans ?_
      · intro j _
        rw [Real.mul_rpow (hc j) (prod_nonneg (fun i _ => hv i j)),
          rpow_prod_eq (fun i => hv i j)]
      · rw [prod_mul_distrib, prod_comm (f:=fun j i => (v i j) ^ w j)]
    _ ≤ _ := mul_le_mul
      (Real.geom_mean_le_arith_mean_weighted univ w c (fun j _ => hw j) ht (fun j _ => hc j))
      (prod_le_prod₀ (fun i _ => prod_nonneg (fun j _ => Real.rpow_nonneg (hv i j) _))
        (fun i _ => Real.geom_mean_le_arith_mean_weighted univ w (v i)
          (fun j _ => hw j) ht (fun j _ => hv i j)))
      (prod_nonneg (fun i _ => prod_nonneg (fun j _ => Real.rpow_nonneg (hv i j) _)))
      (sum_nonneg (fun j _ => mul_nonneg (hw j) (hc j)))

theorem integral_interpolate {u x c : Fin m → ℕ} {v : Fin m → Fin m → ℕ}
    {d B P z : ℕ} (hd : 0<d) (hB : 0<B) (hp : 0<P)
    (ht : ∑ j, u j = d*B)
    (hx : ∀ i, ∑ j, u j*v i j = B*P*x i)
    (hz : ∀ j, z * P^m ≤ c j*∏ i, v i j) :
    z * (d*B) * d^m ≤ (∑ j, c j*u j) * ∏ i, x i := by
  let w : Fin m → ℝ := fun j => u j / ((d:ℝ)*B)
  have h1 : ∑ j, w j = 1 := by
    unfold w
    rw [← sum_div, ← Nat.cast_sum, ht, Nat.cast_mul, div_self (by positivity)]
  have J := interpolate (w:=w) (c:=fun j => (c j:ℝ)) (v:=fun i j => (v i j:ℝ))
    (by intro j; unfold w; positivity) h1 (fun j => Nat.cast_nonneg _)
    (fun i j => Nat.cast_nonneg _) (b:=(z:ℝ)*P^m) (by positivity)
    (fun j => by exact_mod_cast hz j)
  have e (i : Fin m) : (∑ j, w j*(v i j:ℝ)) = (P:ℝ)/d*x i := by
    simp only [w,div_mul_eq_mul_div,← sum_div, ← Nat.cast_mul,← Nat.cast_sum,hx]
    push_cast
    field_simp
  have g : (∑ j, w j*(c j:ℝ)) = ((∑ j, c j*u j:ℕ):ℝ) / ((d:ℝ)*B) := by
    simp only [w,div_mul_eq_mul_div,← sum_div,mul_comm (u _ : ℝ),Nat.cast_sum,Nat.cast_mul]
  simp only [e, g, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    div_pow, ← Nat.cast_prod] at J
  have h : (z:ℝ)*(d*B)*d^m ≤ ((∑ j, c j*u j:ℕ):ℝ)*((∏ i, x i:ℕ):ℝ) := by
    field_simp at J
    rwa [mul_assoc (z:ℝ) (d:ℝ) (B:ℝ)] at J
  exact_mod_cast h

end
end RadicalSieve.Mesh
