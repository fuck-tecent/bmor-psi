import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.SmallQAndSW
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompBoxRemoval
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompFinalUnres
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispSetup
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompBranch1BC
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompBranch2Weil

theorem Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions : (letI := Classical.propDecidable;
∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
  ∃ C_cm : ℝ, 0 < C_cm ∧
    ∀ (M N x Q : ℝ) (a : ℤ) (α : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → 1 ≤ Int.natAbs a → (Int.natAbs a : ℝ) ≤ x / 12 →
      ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
          N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
       (Real.exp ((Real.log x) ^ ε) ≤ N ∧
          N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
          Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
          (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
        ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
              (fun n : ℕ =>
                x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
         (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
           (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
             ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
               (fun n : ℕ =>
                 x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                 Nat.Coprime (m * n) q),
               α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ ≤
        C_cm * x / ((Real.log x) ^ A)) ∧
      (∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
          (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
        ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ _ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
              (fun n : ℕ =>
                x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              α m) -
         (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
           (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
             ∑ _ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
               (fun n : ℕ =>
                 x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                 Nat.Coprime (m * n) q),
               α m)‖ ≤
        C_cm * x / ((Real.log x) ^ A))) := by
  intro k ε A hk hε hε10 hA
  have hUnres : FouvryRadziwillComp.CompUnresBoundProp :=
    FouvryRadziwillComp.comp_unres_bound_of_parts
      FouvryRadziwillComp.deltaComp_small_Q_bound
      FouvryRadziwillComp.calEStar_admissible_bound
      FouvryRadziwillComp.deltaComp_sq_le_dispersion
      FouvryRadziwillComp.deltaComp_sq_le_dispersion_noErr1
      FouvryRadziwillComp.compWErr1Core_bettin_chandee_bound
      FouvryRadziwillComp.compWErr1Core_weil_bound
  obtain ⟨C_cm, hC_cm, hbound⟩ :=
    FouvryRadziwillComp.deltaCompHyp_of_unres hUnres k ε A hk hε hε10 hA
  refine ⟨C_cm, hC_cm, fun M N x Q a α h2N hNM hxlo hxhi h1Q ha1 hax hbranch hα => ?_⟩
  obtain ⟨hLam, hOne⟩ := hbound M N x Q a α h2N hNM hxlo hxhi h1Q ha1 hax hbranch hα
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hLam
    unfold FouvryRadziwillComp.deltaCompHyp FouvryRadziwillComp.compSet
      FouvryRadziwillComp.errCompHyp
    refine Finset.sum_congr (by ext q; simp only [Finset.mem_filter]) fun q _ => ?_
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => rfl
    · congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => rfl
  · refine le_trans (le_of_eq ?_) hOne
    unfold FouvryRadziwillComp.deltaCompHyp FouvryRadziwillComp.compSet
      FouvryRadziwillComp.errCompHyp
    refine Finset.sum_congr (by ext q; simp only [Finset.mem_filter]) fun q _ => ?_
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => ?_
      simp only [mul_one]
    · congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => ?_
      simp only [mul_one]
