import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Perspective

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/- All vertex estimates use the same integer unit. Rounding to the
outer unit takes place after the sum over the integer simplex. -/
def fine : ℕ := 10^140
def unitCost : ℕ := 10^12
def stepCount : ℕ := 10^10
def narrow : ℕ := 9998
def whole : ℕ := 220001

def budget (s : Finset (Fin m → ℕ)) (f : (Fin m → ℕ) → ℝ) (b : ℕ) :=
  (unitCost:ℝ) * (∑ x ∈ s, f x) ≤ b

def price (a c : Fin m → ℕ) (B d : ℕ) (o : Fin m) (b : ℕ) : Prop :=
  unitCost * (a o * (d*B + (∑ i, a i) + m)^m * ∑ i, c i) ≤
    b * ((∏ i, a i)*m.factorial*(fine * B * d^m))

theorem cap_point {d B z : ℕ} {x : Fin m → ℕ} {g : ℝ} {n : ℕ}
    (hx : ∀ i, 0<x i)
    (hg : g * ((∏ i, x i:ℕ):ℝ) ≤ ((z*10000*d:ℕ):ℝ))
    (hn : (z*10000*fine)*(d*B)*d^m ≤ n*(∏ i, x i)) :
    ((fine*B*d^m:ℕ):ℝ)*g ≤ n := by
  have h : (z*10000*d)*(fine*B*d^m) ≤ n*(∏ i, x i) :=
    le_trans (le_of_eq (by ring)) hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<((∏ i, x i:ℕ):ℝ) from
    Nat.cast_pos.mpr (prod_pos (fun i _ => hx i)))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h

theorem poly_bound {s : Finset (Fin m → ℕ)} {a c : Fin m → ℕ}
    {t : (Fin m → ℕ) → Fin m → ℕ} {B d b z : ℕ} {f : (Fin m → ℕ) → ℝ}
    (hd : 0<d) (hB : 0<B) (ha : ∀ i, 0<a i)
    (ht : ∀ x ∈ s, ∑ i, a i*t x i = d*B) (hi : Set.InjOn t s)
    (hx : ∀ x ∈ s, ∀ i, 0<x i)
    (hf : ∀ x ∈ s, f x * ((∏ i, x i:ℕ):ℝ) ≤ ((z*10000*d:ℕ):ℝ))
    (he : ∀ x ∈ s, (z*10000*fine)*(d*B)*d^m ≤ (∑ i, c i*(a i*t x i))*(∏ i, x i))
    {o : Fin m} (hcost : price a c B d o b) :
    budget s f b := by
  have h := sum_le_sum (s:=s) fun x h => cap_point (hx x h) (hf x h) (he x h)
  rw [← mul_sum, ← Nat.cast_sum] at h
  let A := (∏ i, a i)*m.factorial
  have hA : 0<A := Nat.mul_pos (prod_pos (fun i _ => ha i)) (Nat.factorial_pos m)
  have hu : 0<fine*B*d^m := Nat.mul_pos (Nat.mul_pos (by decide) hB) (pow_pos hd m)
  unfold budget
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos hA hu))
  have h₀ := Nat.mul_le_mul_left unitCost (chip_bound o c ha ht hi)
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (h₀.trans hcost)
  rw [Nat.cast_mul b] at h₁
  refine le_trans ?_ h₁
  change _ ≤ ((unitCost * (A * ∑ x ∈ s, ∑ i, c i*(a i*t x i)):ℕ):ℝ)
  rw [Nat.cast_mul unitCost, Nat.cast_mul A,Nat.cast_mul A]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg A)) (Nat.cast_nonneg unitCost))

end
end RadicalSieve.Mesh
