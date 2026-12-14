import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshDefs

/-! A product fiber is contained in a product of divisor sets. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

theorem wt_abs_le : ∀ᶠ x : ℕ in atTop, ∀ (w : Option Bool) {n : ℕ},
    1 ≤ n → n ≤ x → |wt w n| ≤ L x := by
  filter_upwards [eventually_ge_atTop 1,log_small 1] with x hx hlog
  rw [pow_one] at hlog
  intro w n hn hnx
  have hL := one_le_L hx
  match w with
  | none =>
    exact (show |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))).trans hL
  | some false => simpa only [wt, abs_one] using hL
  | some true =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [wt, abs_of_nonneg (Real.log_nonneg hn')]
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one hn') (by exact_mod_cast hnx)).trans hlog

theorem prodWt_sum : ∀ᶠ x : ℕ in atTop,
    ∀ {ι : Type} [Fintype ι] (w : ι → Option Bool) (S : Finset (ι → ℕ)) {m : ℕ},
    Fintype.card ι ≤ 8 → 0 < m → m ≤ x → (∀ p ∈ S, ∏ i, p i = m) →
    |∑ p ∈ S, prodWt w p| ≤ L x ^ 16 := by
  filter_upwards [wt_abs_le,tau_at 1] with x hw ht
  intro ι _ w S m hι hm hmx hS
  have hL := one_le_L (le_trans hm hmx)
  have hL0 := zero_le_one.trans hL
  have hd : ∀ p ∈ S, ∀ i, p i ∈ m.divisors := by
    intro p hp i
    exact Nat.mem_divisors.mpr ⟨(hS p hp) ▸ dvd_prod_of_mem p (mem_univ i), hm.ne'⟩
  have hs : (S.card : ℝ) ≤ L x ^ 8 := by
    have hv : S ⊆ Fintype.piFinset (fun _ : ι => m.divisors) :=
      fun p hp => Fintype.mem_piFinset.mpr (hd p hp)
    refine (Nat.cast_le.mpr (card_le_card hv)).trans ?_
    rw [Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (ht m (by simpa using hmx)) _).trans
      (pow_le_pow_right₀ hL hι)
  have hpw : ∀ p ∈ S, |prodWt w p| ≤ L x ^ 8 := by
    intro p hp
    rw [prodWt,abs_prod]
    calc
      _ ≤ ∏ _i : ι, L x := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        exact hw (w i) (Nat.pos_of_mem_divisors (hd p hp i))
          ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (hd p hp i))).trans hmx)
      _ ≤ _ := by rw [prod_const,card_univ]; exact pow_le_pow_right₀ hL hι
  calc
    _ ≤ ∑ p ∈ S, |prodWt w p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, L x ^ 8 := sum_le_sum hpw
    _ = (S.card : ℝ) * L x ^ 8 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ L x ^ 8 * L x ^ 8 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := (pow_add (L x) 8 8).symm

end TDAP.Mesh
end
