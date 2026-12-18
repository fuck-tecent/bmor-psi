import Conjectures.TriangleLogSaving.X10.NumeratorX
import Conjectures.TriangleLogSaving.X10.DenomX
import Conjectures.TriangleLogSaving.X10.ProdX

noncomputable section
namespace X10
open Finset Polynomial
open scoped Classical

namespace Intp

def point (q j : ℕ) : ℝ := (j:ℝ)-q

lemma mass_basis (q j u : ℕ) (hj : j ≤ 2*q) (hu : 1≤u) (huq : u≤q) :
    mass u (Lagrange.basis (range (2*q+1)) (point q) j) ≤ 2 * (48:ℝ)^u := by
  unfold Lagrange.basis Lagrange.basisDivisor point
  rw [prod_mul_distrib,← map_prod, mass_scale]
  refine (mul_le_mul (denominator q j hj) (numerator q j hj (u:ℝ) (by positivity))
    (mass_nonneg (by positivity) _) (by positivity)).trans ?_
  calc
    _ ≤ ((q.factorial:ℝ)^2)⁻¹ * (2 * ((48:ℝ)^u * (q.factorial:ℝ)^2)) := by
      gcongr
      exact squares u q hu huq
    _ = _ := by have h : (0:ℝ) < q.factorial := by positivity
                field_simp

lemma mass_bound (q u : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ q) (hu : 1≤u)
    (huq : u≤q) (B : ℝ) (hB : 0≤B)
    (h : ∀ j < 2*q+1, |p.eval (point q j)| ≤ B) :
    mass u p ≤ 2*(2*(q:ℝ)+1)*48^u * B := by
  have hinj : Set.InjOn (point q) (range (2*q+1) : Set ℕ) := by
    intro i _ j _ h'
    exact Nat.cast_injective (sub_left_inj.mp h')
  have hd : p.degree < ↑(range (2*q+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 2*q+1 by omega))
  rw [Lagrange.eq_interpolate hinj hd,Lagrange.interpolate_apply]
  refine (mass_sum (by positivity) _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (2*q+1), B*(2*(48:ℝ)^u) := by
      refine sum_le_sum (fun j hj => ?_)
      rw [mass_scale]
      have h' := mem_range.mp hj
      exact mul_le_mul (h j h') (mass_basis q j u (by omega) hu huq)
        (mass_nonneg (by positivity) _) hB
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

lemma shift_deg {p : ℝ[X]} (x h : ℝ) :
    (p.comp (C x + C h * X)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have hs : (C x + C h * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hs).trans_eq (Nat.mul_one _)

lemma centered (q u : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ q)
    (hu : 1 ≤ u) (huq : u ≤ q) (x H B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i : ℕ, i ≤ q → |p.eval (x+(i:ℝ)*H)| ≤ B ∧ |p.eval (x-(i:ℝ)*H)| ≤ B) :
    mass u (p.comp (C x + C H * X)) ≤ 2*(2*(q:ℝ)+1)*48^u * B := by
  refine mass_bound q u _ ((shift_deg _ _).trans hp) hu huq B hB ?_
  intro j hj
  rw [eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,point]
  by_cases hj' : q ≤ j
  · have hi := (h (j-q) (by omega)).1
    rw [Nat.cast_sub hj',mul_comm] at hi
    exact hi
  · have hi := (h (q-j) (by omega)).2
    rw [Nat.cast_sub (by omega)] at hi
    rwa [show x+H*((j:ℝ)-q)=x-((q:ℝ)-j)*H by ring]

end Intp
open Intp

theorem central (q : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ q) (x H B y : ℝ)
    (hH : 0 < H) (hB : 0 ≤ B)
    (h : ∀ i : ℕ, i ≤ q → |p.eval (x+(i:ℝ)*H)| ≤ B ∧ |p.eval (x-(i:ℝ)*H)| ≤ B)
    (hy : |y-x| ≤ H) : |p.eval y| ≤ 96*(2*(q:ℝ)+1)*B := by
  by_cases hq : q = 0
  · subst q
    have hp' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    have hv := (h 0 le_rfl).1
    rw [hp',eval_C] at hv ⊢
    push_cast
    linarith
  have hm := centered q 1 p hp le_rfl (by omega) x H B hB h
  have hz : |(y-x)/H| ≤ ((1:ℕ):ℝ) := by
    rw [Nat.cast_one, abs_div,abs_of_pos hH,div_le_one hH]; exact hy
  have hf := (mass_val _ hz).trans hm
  rw [eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
    show x + H*((y-x)/H) = y by field_simp; ring] at hf
  exact hf.trans_eq (by ring)

end X10
end
