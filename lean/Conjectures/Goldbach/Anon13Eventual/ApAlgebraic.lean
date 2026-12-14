import Conjectures.Goldbach.Anon13Eventual.ApModel
import Conjectures.Goldbach.Anon13Eventual.ApPeriod

namespace AP
open Finset
open scoped ComplexConjugate

private theorem alg_norm {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (‖z‖ : ℂ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.mul_conj']
  exact hz.mul (hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

/-- The difference of a shift and multiplication by one frequency removes
that frequency while preserving algebraicity of the values. -/
private theorem coeff_aux {ι : Type} [DecidableEq ι] (z : ι → ℂ)
    (hinj : Function.Injective z) (hz : ∀ i, IsAlgebraic ℚ (z i))
    (i : ι) (S : Finset ι) (hi : i ∉ S) (a : ι → ℂ)
    (h : ∀ n : ℕ, IsAlgebraic ℚ (∑ l ∈ insert i S, a l * z l ^ n)) :
    IsAlgebraic ℚ (a i) := by
  induction S using Finset.induction_on generalizing a with
  | empty => simpa using h 0
  | @insert j S hj ih =>
    have hij : i ≠ j := fun he => hi (mem_insert.mpr (.inl he))
    have hi' : i ∉ S := fun he => hi (mem_insert.mpr (.inr he))
    have hj' : j ∉ insert i S := by simp [hij.symm, hj]
    have hdiff (n : ℕ) :
        IsAlgebraic ℚ (∑ l ∈ insert i S, a l * (z l - z j) * z l ^ n) := by
      have ht := (h (n+1)).sub ((h n).mul (hz j))
      have he : (∑ l ∈ insert i (insert j S), a l * (z l - z j) * z l ^ n) =
          (∑ l ∈ insert i (insert j S), a l * z l ^ (n+1)) -
          (∑ l ∈ insert i (insert j S), a l * z l ^ n) * z j := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [pow_succ]
        ring
      rw [← he, insert_comm, sum_insert hj', sub_self, mul_zero, zero_mul, zero_add] at ht
      exact ht
    have hg := ih hi' (fun l => a l * (z l - z j)) hdiff
    have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    simpa only [mul_assoc, mul_inv_cancel₀ hne, mul_one] using
      hg.mul ((hz i).sub (hz j)).inv

private theorem coeff_alg {ι : Type} [Fintype ι] (a z : ι → ℂ)
    (hinj : Function.Injective z) (hz : ∀ i, IsAlgebraic ℚ (z i))
    (h : ∀ n, IsAlgebraic ℚ (powerSum a z n)) (i : ι) :
    IsAlgebraic ℚ (a i) := by
  classical
  apply coeff_aux z hinj hz i (univ.erase i) (notMem_erase _ _) a
  rw [insert_erase (mem_univ _)]
  exact h

theorem block_alg {c : List ℤ} {m d r : ℕ} {A Z : Fin c.length → ℂ}
    {ρ : ℝ} {a w : Fin m → ℂ} {b y : Fin d → ℂ}
    (h : Block r A Z ρ a w b y) (hZ : Roots c Z) (hz : ∀ i, IsAlgebraic ℚ (Z i))
    (hr : ∀ n : ℕ, IsAlgebraic ℚ ((ρ : ℂ)^n * powerSum a w n + powerSum b y n)) :
    Sep w ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧ (∀ i, IsAlgebraic ℚ (a i)) := by
  obtain ⟨hρ, _, hw, hy, hw', hy', _⟩ := h
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hnorm (i : Fin m) : ‖(ρ : ℂ) * w i‖ = ρ := by
    rw [norm_mul, (hw' i).2.1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
  have ht (i : Fin m) : IsAlgebraic ℚ ((ρ : ℂ) * w i) := by
    obtain ⟨j, hj⟩ := (hw' i).2.2
    rw [hj]
    exact (hz j).pow _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    simpa [hi] using (hw' i).2.1
  · intro i j hij n hn he
    obtain ⟨k, hk⟩ := (hw' i).2.2
    obtain ⟨l, hl⟩ := (hw' j).2.2
    have hne : Z l ≠ 0 := by
      intro hl0
      rw [hl0, zero_pow (period_pos c.length).ne'] at hl
      have h' := hnorm j
      rw [hl, norm_zero] at h'
      exact hρ.ne h'
    have hp : (Z k ^ period c.length)^n = (Z l ^ period c.length)^n := by
      rw [← hk, ← hl, mul_pow, mul_pow, he]
    apply hij
    apply hw
    apply mul_left_cancel₀ hρ'
    rw [hk, hl]
    exact separate c (hZ.2 k) (hZ.2 l) hne hn hp
  · intro i
    have hp : IsAlgebraic ℚ (ρ : ℂ) := by simpa only [hnorm] using alg_norm (ht i)
    simpa only [← mul_assoc, inv_mul_cancel₀ hρ', one_mul] using hp.inv.mul (ht i)
  · let z := Sum.elim (fun i => (ρ : ℂ) * w i) y
    have hi : Function.Injective z := by
      refine Sum.elim_injective.mpr ⟨fun i j e => hw (mul_left_cancel₀ hρ' e), hy, ?_⟩
      intro i j e
      have he := hnorm i
      rw [e] at he
      exact (hy' j).1.ne he
    have hz' (i) : IsAlgebraic ℚ (z i) := by
      cases i with
      | inl i => exact ht i
      | inr i =>
        obtain ⟨j, hj⟩ := (hy' i).2
        change IsAlgebraic ℚ (y i)
        rw [hj]
        exact (hz j).pow _
    have hs (n) : IsAlgebraic ℚ (powerSum (Sum.elim a b) z n) := by
      have he : powerSum (Sum.elim a b) z n =
          (ρ : ℂ)^n * powerSum a w n + powerSum b y n := by
        unfold powerSum
        rw [Fintype.sum_sum_type, mul_sum]
        refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
        change a i * ((ρ : ℂ) * w i)^n = _
        rw [mul_pow]
        ring
      rw [he]
      exact hr n
    exact fun i => coeff_alg (Sum.elim a b) z hi hz' hs (.inl i)

end AP
