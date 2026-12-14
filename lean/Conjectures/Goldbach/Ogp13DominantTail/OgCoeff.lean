import Conjectures.Goldbach.Ogp13DominantTail.OgDefs

namespace OG
open Polynomial Finset

/-- A shift minus the frequency of a polynomial-exponential term lowers its
polynomial degree, with the zero polynomial as the terminal case. -/
private theorem drop_degree {w : ℂ} (hw : w ≠ 0) {p : ℂ[X]} (hp : p ≠ 0) :
    (C w * taylor 1 p - C w * p).degree < p.degree := by
  rw [← mul_sub, degree_C_mul hw]
  exact degree_sub_lt_right (degree_taylor _ _) hp (leadingCoeff_taylor _ _)

private theorem coeff_aux {ι : Type} [DecidableEq ι] (z : ι → ℂ)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (z i))
    (i : ι) (S : Finset ι) (hi : i ∉ S) (a : ℂ) (q : ι → ℂ[X])
    (hv : ∀ n : ℕ, IsAlgebraic ℚ (a * z i ^ n + ∑ l ∈ S, (q l).eval (n : ℂ) * z l ^ n)) :
    IsAlgebraic ℚ a := by
  induction S using Finset.induction_on generalizing a q with
  | empty => simpa using hv 0
  | @insert j S hj ih =>
    have hij : i ≠ j := fun he => hi (mem_insert.mpr (.inl he))
    have hi' : i ∉ S := fun he => hi (mem_insert.mpr (.inr he))
    induction hdeg : (q j).degree using WellFoundedLT.induction generalizing a q with
    | ind d hd =>
      by_cases he : q j = 0
      · apply ih hi' a q
        intro n
        simpa only [sum_insert hj, he, eval_zero, zero_mul, zero_add] using hv n
      let r (l : ι) := C (z l) * taylor 1 (q l) - C (z j) * q l
      have hlt : (r j).degree < d := hdeg ▸ drop_degree (hz0 j) he
      have hr (n : ℕ) : IsAlgebraic ℚ (a * (z i - z j) * z i ^ n +
          ∑ l ∈ insert j S, (r l).eval (n : ℂ) * z l ^ n) := by
        have hh := (hv (n+1)).sub ((hv n).mul (ha j))
        rw [add_mul, sum_mul, add_sub_add_comm, ← sum_sub_distrib] at hh
        convert hh using 1
        refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l _ => ?_)
        · rw [pow_succ]
          ring
        · simp only [r, eval_sub, eval_mul, eval_C, taylor_eval, Nat.cast_add, Nat.cast_one,
            pow_succ]
          ring
      have hg := hd _ hlt _ r hr rfl
      have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne hij)
      simpa only [mul_assoc, mul_inv_cancel₀ hne, mul_one] using
        hg.mul ((ha i).sub (ha j)).inv

theorem alg_coeff {ι : Type} [Fintype ι] {z : ι → ℂ} {q : ι → Polynomial ℂ}
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (z i))
    (hv : ∀ n, IsAlgebraic ℚ (expSum z q n)) (i : ι) (hc : (q i).natDegree = 0) :
    IsAlgebraic ℚ ((q i).eval 0) := by
  classical
  apply coeff_aux z hz hz0 ha i (univ.erase i) (notMem_erase _ _) _ q
  intro n
  have heval : (q i).eval (n : ℂ) = (q i).eval 0 := by
    rw [eq_C_of_natDegree_eq_zero hc, eval_C, eval_C]
  have h := hv n
  unfold expSum at h
  rw [← add_sum_erase _ _ (mem_univ i), heval] at h
  exact h

end OG
