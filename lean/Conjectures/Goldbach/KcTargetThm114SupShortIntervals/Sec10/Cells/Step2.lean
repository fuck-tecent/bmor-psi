import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Proposition 10.17, Step 2 (the square): expanding the square of `S^h_{Y,T}` over the
cofactors of both signs.  Block (e), owner KTe.

With `x = (a, m, n)` and `y = (b, r, s)` running over `A_Y × I₁ × I₂`,
`∑_q |S^h_{Y,T}(q)|² = ∑_{x,y} [∃ q, N - mn = aq ∧ N - rs = bq] t(x) conj(t(y))`, where
`t(a,m,n) = ϕ(a/Y) h(a) α_m β_n 1_{T_a}(mn)`; this is the last expression in (3.2) with the
condition `(N - mn)/a = (N - rs)/b ∈ ℤ` and the factor `h(a) conj(h(b)) 1_{T_a}(mn) 1_{T_b}(rs)`. -/

namespace KcSec10.Cells

open Finset
open Classical

/-- The term `t(a,m,n) = ϕ(a/Y) h(a) α_m β_n 1_{T_a}(mn)`. -/
noncomputable def termT (Y : ℕ) (ϕ : ℝ → ℝ) (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ)
    (x : ℕ × ℕ × ℕ) : ℂ :=
  if (T x.1).1 ≤ ((x.2.1 * x.2.2 : ℕ) : ℝ) ∧ ((x.2.1 * x.2.2 : ℕ) : ℝ) ≤ (T x.1).2 then
    ((ϕ ((x.1 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h x.1 * α x.2.1 * β x.2.2
  else 0

/-- The cofactor equation `N - mn = a q`. -/
def CofEq (N : ℕ) (x : ℕ × ℕ × ℕ) (q : ℤ) : Prop :=
  (N : ℤ) - (x.2.1 : ℤ) * (x.2.2 : ℤ) = (x.1 : ℤ) * q

lemma SYT_eq_sum_triples (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (q : ℤ) :
    KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q =
      ∑ x ∈ KcThm26.AY N k lam Y ×ˢ I₁ ×ˢ I₂,
        if CofEq N x q then termT Y ϕ α β h T x else 0 := by
  unfold KcThm114.SYT
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold termT CofEq
  simp only
  by_cases h1 : (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q <;>
    by_cases h2 : (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2 <;> simp [h1, h2]

/-- **Proposition 10.17, Step 2.**  The square over the cofactors in `Q` is the sum over pairs
of triples with a common cofactor in `Q`. -/
theorem step2_expand (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (Q : Finset ℤ) :
    ((∑ q ∈ Q, ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ KcThm26.AY N k lam Y ×ˢ I₁ ×ˢ I₂, ∑ y ∈ KcThm26.AY N k lam Y ×ˢ I₁ ×ˢ I₂,
        if (∃ q ∈ Q, CofEq N x q ∧ CofEq N y q) then
          termT Y ϕ α β h T x * (starRingEnd ℂ) (termT Y ϕ α β h T y)
        else 0 := by
  set Tr := KcThm26.AY N k lam Y ×ˢ I₁ ×ˢ I₂
  set t := termT Y ϕ α β h T
  have hsq : ∀ q, ((‖KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ Tr, ∑ y ∈ Tr, (if CofEq N x q ∧ CofEq N y q then t x * (starRingEnd ℂ) (t y)
        else 0) := by
    intro q
    rw [Complex.ofReal_pow, ← Complex.mul_conj', SYT_eq_sum_triples, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : CofEq N x q <;> by_cases hy : CofEq N y q <;> simp [hx, hy, t]
  rw [Complex.ofReal_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  -- at most one cofactor solves `N - mn = a q`, as `a ≠ 0`
  have ha0 : (x.1 : ℤ) ≠ 0 := by
    have hxA : x.1 ∈ KcThm26.AY N k lam Y := (Finset.mem_product.mp hx).1
    have hInA := (Finset.mem_filter.mp hxA).2
    have : x.1 ≠ 0 := fun h0 => by
      have := hInA.1; rw [h0] at this; exact not_squarefree_zero this
    exact_mod_cast this
  by_cases hE : ∃ q ∈ Q, CofEq N x q ∧ CofEq N y q
  · obtain ⟨q0, hq0, hx0, hy0⟩ := hE
    rw [if_pos ⟨q0, hq0, hx0, hy0⟩, Finset.sum_eq_single q0]
    · rw [if_pos ⟨hx0, hy0⟩]
    · intro q _ hq
      rw [if_neg]
      rintro ⟨hxq, _⟩
      apply hq
      unfold CofEq at hx0 hxq
      exact mul_left_cancel₀ ha0 (hxq.symm.trans hx0)
    · intro h; exact absurd hq0 h
  · rw [if_neg hE]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hE ⟨q, hq, h1, h2⟩

end KcSec10.Cells
