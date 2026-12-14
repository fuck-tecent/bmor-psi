import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadPrimes

/- Part of the proof of collision_good is adapted from bebr2,
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   3d66228a124229649a7c69a2420d669724ac1ba8 (blk7_euler). -/

namespace GBDiag
open Filter Finset

private theorem inv_sq_tail (w : ℕ) (hw : 0 < w)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, w < p) :
    ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / w := by
  let n := w + Pr.sup id
  let F (p : ℕ) : ℝ := -1 / ((p : ℝ) - 1)
  have hsub : Pr ⊆ Finset.Ico (w + 1) (n + 1) := by
    intro p hp
    have h : p ≤ Pr.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ico.mpr ⟨hPr p hp, Nat.lt_succ_of_le (by unfold n; omega)⟩
  have hwn : w + 1 ≤ n + 1 := by unfold n; omega
  calc
    _ ≤ ∑ p ∈ Finset.Ico (w + 1) (n + 1), (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Finset.Ico (w + 1) (n + 1), (F (p + 1) - F p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast lt_of_le_of_lt hw (Finset.mem_Ico.mp hp).1
      have hp0 : (0 : ℝ) < p := by linarith
      have hp' : 0 < (p : ℝ) - 1 := by linarith
      simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ = F (n + 1) - F (w + 1) := Finset.sum_Ico_sub F hwn
    _ ≤ 1 / w := by
      simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
      linarith [show 0 ≤ (1 : ℝ) / n by positivity]

/-- Uniform cost of the factors with a quadratic saving. -/
theorem collision_good (w : ℕ) (hw : 4 ≤ w) (K : ℝ) (hK : 0 ≤ K) (hKw : 2 * K ≤ w)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime ∧ w < p) :
    (∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2)) - 1 ≤ 4 * K / w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hsum : ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / w :=
    (inv_sq_tail w (by omega) Pr (fun p hp => (hPr p hp).2)).trans
      (div_le_div_of_nonneg_right (by norm_num) hw0.le)
  set x := ∑ p ∈ Pr, K / (p : ℝ) ^ 2 with hxdef
  have hx : x ≤ 2 * K / w := by
    calc x = K * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [hxdef, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ K * (2 / w) := mul_le_mul_of_nonneg_left hsum hK
      _ = 2 * K / w := by ring
  have hprod : ∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2) ≤ Real.exp x := by
    rw [hxdef, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      positivity
    · intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun p _ => by positivity)
  have hx1 : x ≤ 1 := by
    refine hx.trans ?_
    rw [div_le_one hw0]
    exact hKw
  have hexp : Real.exp x ≤ 1 + 2 * x := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    have h2 : x ^ 2 ≤ x := by nlinarith
    have h3 := (abs_le.mp h).2
    linarith
  have : 4 * K / w = 2 * (2 * K / w) := by ring
  linarith

/-- Primes at which only a linear saving is available are charged to the
    exceptional prime factors of the nonzero discriminant. -/
theorem collision_ell {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ (Pr : Finset ℕ), (∀ p ∈ Pr, p.Prime ∧ w < p) →
      ∀ J : ℤ, J ≠ 0 →
        (∏ p ∈ Pr, (1 + K / (p : ℝ) ^ (if (p : ℤ) ∣ J then 1 else 2 : ℕ))) - 1 ≤
          (1 + ε) * (ell w K J - 1) + ε := by
  filter_upwards [eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * K)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * K / ε))]
    with w hw hwK hwε Pr hPr J hJ
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hδ : 4 * K / w ≤ ε :=
    (div_le_iff₀ hw0).mpr (by rw [mul_comm ε]; exact (div_le_iff₀ hε).mp hwε)
  let F (p : ℕ) : ℝ := 1 + K / (p : ℝ) ^ (if (p : ℤ) ∣ J then 1 else 2 : ℕ)
  have hbad : ∏ p ∈ Pr.filter (fun p : ℕ => (p : ℤ) ∣ J), F p ≤ ell w K J := by
    calc
      _ = ∏ p ∈ Pr.filter (fun p : ℕ => (p : ℤ) ∣ J), (1 + K / (p : ℝ)) := by
        apply prod_congr rfl
        intro p hp
        simp only [F, (mem_filter.mp hp).2, ↓reduceIte, pow_one]
      _ ≤ ell w K J := by
        apply prod_le_prod_of_subset_of_one_le₀
        · intro p hp
          obtain ⟨hpPr, hd⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨(hPr p hpPr).1, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hJ⟩,
            (hPr p hpPr).2⟩
        · exact fun _ _ => by positivity
        · exact fun _ _ _ => le_add_of_nonneg_right (by positivity)
  have hgood : ∏ p ∈ Pr.filter (fun p : ℕ => ¬ (p : ℤ) ∣ J), F p ≤ 1 + ε := by
    calc
      _ = ∏ p ∈ Pr.filter (fun p : ℕ => ¬ (p : ℤ) ∣ J), (1 + K / (p : ℝ) ^ 2) := by
        apply prod_congr rfl
        intro p hp
        simp only [F, (mem_filter.mp hp).2, ↓reduceIte]
      _ ≤ 1 + ε := by
        have h := collision_good w hw K hK hwK (Pr.filter (fun p => ¬ (p : ℤ) ∣ J))
          (fun p hp => hPr p (mem_filter.mp hp).1)
        linarith
  change (∏ p ∈ Pr, F p) - 1 ≤ _
  rw [← prod_filter_mul_prod_filter_not Pr (fun p => (p : ℤ) ∣ J)]
  have hm := mul_le_mul hbad hgood (Finset.prod_nonneg (fun i _ => by unfold F; positivity))
    (zero_le_one.trans (ell_ge_one w hK J))
  refine (sub_le_sub hm (le_refl 1)).trans ?_
  exact le_of_eq (by ring)
end GBDiag
