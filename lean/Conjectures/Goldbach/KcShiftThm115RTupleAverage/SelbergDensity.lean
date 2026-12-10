import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

open Finset

namespace KcShiftTuple

noncomputable def primesTo (z : ℝ) := (Ioc 0 ⌊z⌋₊).filter Nat.Prime

noncomputable def selbergPrimes (w z : ℝ) (d : ℕ) := (primesTo z).filter (fun p : ℕ => w < (p : ℝ) ∧ ¬p ∣ d)

theorem selberg_log_moment {w z : ℝ} (hz : 1 ≤ z) (d s : ℕ) :
    ∑ p ∈ selbergPrimes w z d, ((s : ℝ)/p) * Real.log p ≤
      s * (Real.log z + Real.log 4 + 4) := by
  have h := (abs_le.mp (Mertens.sum_log_prime_div_eq_log hz)).2
  calc _ = (s : ℝ) * ∑ p ∈ selbergPrimes w z d, Real.log p / p := by
             rw [mul_sum]; apply sum_congr rfl; intros; ring
       _ ≤ (s : ℝ) * ∑ p ∈ primesTo z, Real.log p / p := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
             intro p hp _
             have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
             exact div_nonneg (Real.log_nonneg hp₁) (by positivity)
       _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [primesTo]; linarith only [h]) (by positivity)

/-- Mertens gives the required dimension-s saving when primes dividing the
discriminant are excluded. Primes exceeding w among its divisors cost at
most one in the reciprocal sum whenever the discriminant has at most w factors. -/
theorem selberg_density (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (w z : ℝ) (d : ℕ),
    2 ≤ w → w ≤ z → d ≠ 0 → (d.primeFactors.card : ℝ) ≤ w → (s : ℝ) ≤ w →
    (∏ p ∈ selbergPrimes w z d, (1-(s : ℝ)/p)) ≤
      C * (Real.log w / Real.log z)^s := by
  classical
  obtain ⟨M,hM⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨Real.exp (s*(2*M+1)),Real.exp_pos _,?_⟩
  intro w z d hw hwz hd hsd hsw
  have hw₀ : 0 < w := by linarith
  have hz₀ : 0 < z := hw₀.trans_le hwz
  let P := selbergPrimes w z d
  let Z := primesTo z
  let W := primesTo w
  let B := Z.filter (fun p : ℕ => w < (p : ℝ) ∧ p ∣ d)
  let invp := fun p : ℕ => (1 : ℝ)/p
  have hB : B ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2.2,hd⟩
  have hb : (∑ p ∈ B, invp p) ≤ 1 := calc
    _ ≤ ∑ _p ∈ B, 1 / w := sum_le_sum (fun p hp => one_div_le_one_div_of_le hw₀ (mem_filter.mp hp).2.1.le)
    _ = (B.card : ℝ)/w := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hw₀).mpr ((by exact_mod_cast card_le_card hB : (B.card : ℝ) ≤ d.primeFactors.card).trans hsd)
  have hsub : Z ⊆ (W ∪ B) ∪ P := by
    intro p hp
    by_cases hw' : (p : ℝ) ≤ w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos, Nat.le_floor hw'⟩,(mem_filter.mp hp).2⟩))
    · by_cases hpd : p ∣ d
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge hw',hpd⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge hw',hpd⟩)
  have hcount : (∑ p ∈ Z, invp p) ≤ (∑ p ∈ W, invp p) + (∑ p ∈ B, invp p) + ∑ p ∈ P, invp p := by
    have hdis : Disjoint W B := disjoint_left.mpr (fun p hW hB =>
      (mem_filter.mp hB).2.1.not_ge ((Nat.le_floor_iff hw₀.le).mp (mem_Ioc.mp (mem_filter.mp hW).1).2))
    have hdis' : Disjoint (W ∪ B) P := by
      rw [disjoint_left]
      intro p hp hP
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp hP).2.1.not_ge ((Nat.le_floor_iff hw₀.le).mp (mem_Ioc.mp (mem_filter.mp h).1).2)
      · exact (mem_filter.mp hP).2.2 (mem_filter.mp h).2.2
    rw [← sum_union hdis, ← sum_union hdis']
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by dsimp [invp]; positivity)
  have hlow : Real.log (Real.log z) - Real.log (Real.log w) - (2*M+1) ≤ ∑ p ∈ P, invp p := by
    have h₁ := (abs_le.mp (hM z (hw.trans hwz))).1
    have h₂ := (abs_le.mp (hM w hw)).2
    change -M ≤ (∑ p ∈ Z, invp p) - _ at h₁
    change (∑ p ∈ W, invp p) - _ ≤ M at h₂
    linarith
  have hp (p : ℕ) (h : p ∈ P) : 0 ≤ 1-(s : ℝ)/p := by
    have hp' := (mem_filter.mp h).2.1
    exact sub_nonneg.mpr ((div_le_one (hw₀.trans hp')).mpr (hsw.trans hp'.le))
  calc _ ≤ ∏ p ∈ P, Real.exp (-(s : ℝ)*invp p) := by
              apply prod_le_prod₀ hp
              intro p _
              convert Real.add_one_le_exp (-(s : ℝ)*invp p) using 1
              dsimp [invp]; ring
       _ = Real.exp (-(s : ℝ)*(∑ p ∈ P, invp p)) := by rw [mul_sum,Real.exp_sum]
       _ ≤ Real.exp (-(s : ℝ)*(Real.log (Real.log z)-Real.log (Real.log w)-(2*M+1))) :=
           Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr (Nat.cast_nonneg s)))
       _ = _ := by
           have hlw : 0 < Real.log w := Real.log_pos (by linarith)
           have hlz : 0 < Real.log z := Real.log_pos (by linarith)
           rw [div_pow, ← Real.exp_log hlw, ← Real.exp_log hlz]
           simp only [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
           congr 1; ring

end KcShiftTuple
