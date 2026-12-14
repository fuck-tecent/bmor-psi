import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.ScaledRows
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Rectangles

open Finset HD8006
namespace Estermann
noncomputable section

def rowHits (q f a b x : ℕ) : ℝ :=
  ∑ y ∈ Icc a b, if x*y ≡ f [MOD q] then (1:ℝ) else 0

def rowWeight (q f x : ℕ) : ℝ :=
  if x.gcd q ∣ f then (x.gcd q : ℝ)/q else 0

def rowError (q f a b x : ℕ) : ℝ :=
  rowHits q f a b x - ((Icc a b).card:ℝ) * rowWeight q f x

theorem hits_scaled (g Q s a b u : ℕ) (hg : 0 < g) :
    rowHits (g*Q) (g*s) a b (g*u) = rowHits Q s a b u := by
  unfold rowHits
  simp only [Nat.mul_assoc, Nat.ModEq.mul_left_cancel_iff' hg.ne']

theorem unit_hits_sum (Q s L H a b : ℕ) :
    ∑ u ∈ (Ioc L H).filter (fun u => u.Coprime Q), rowHits Q s a b u =
      (unitRectCount Q s (L+1) H a b : ℝ) := by
  have hi : Icc (L+1) H = Ioc L H := by ext; simp
  unfold unitRectCount
  rw [hi, ← sum_boole, Finset.product_eq_sprod, sum_product, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hc : u.Coprime Q
  · rw [ite_eq_left hc]
    apply sum_congr rfl
    intro y _
    change (if u*y % Q = s % Q then (1:ℝ) else 0) =
      (if u.Coprime Q ∧ u*y % Q = s % Q then 1 else 0)
    by_cases hy : u*y % Q = s % Q
    · rw [ite_eq_left hy, ite_eq_left ⟨hc,hy⟩]
    · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]
  · rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (fun h => hc h.1)

theorem layer_error {g Q s L H a b : ℕ} (hg : 0 < g) (hQ : 0 < Q) :
    ∑ x ∈ (Ioc L H).filter (fun x => x.gcd (g*Q)=g), rowError (g*Q) (g*s) a b x =
    (unitRectCount Q s (L/g+1) (H/g) a b : ℝ) -
      ((Icc a b).card:ℝ) * unitCount Q (L/g+1) (H/g) / Q := by
  rw [sum_gcd_layer hg]
  let U := (Ioc (L/g) (H/g)).filter fun u => u.Coprime Q
  have hU : (U.card : ℝ) = unitCount Q (L/g+1) (H/g) := by
    unfold U unitCount
    congr 2
    ext u
    simp
  calc
    _ = ∑ u ∈ U, (rowHits Q s a b u - ((Icc a b).card:ℝ)/Q) := by
      apply sum_congr rfl
      intro u hu
      have hc := (mem_filter.mp hu).2
      have hw : rowWeight (g*Q) (g*s) (g*u) = 1/(Q:ℝ) := by
        simp only [rowWeight, Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one,dvd_mul_right,
          ite_true, Nat.cast_mul]
        field_simp
      rw [rowError, hits_scaled _ _ _ _ _ _ hg, hw, mul_one_div]
    _ = _ := by
      rw [sum_sub_distrib, unit_hits_sum, sum_const, nsmul_eq_mul, hU]
      ring
end
end Estermann
