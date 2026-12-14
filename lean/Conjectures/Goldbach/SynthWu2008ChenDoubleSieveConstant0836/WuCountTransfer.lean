import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WuCountTransfer

open Finset
open scoped Classical

/-- Wu's ordinary count includes the unit as a possible prime complement. -/
noncomputable def ordinary (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ 0 < N - p ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2)

theorem ordinary_eq_frozen (N : ℕ) :
    (letI := Classical.propDecidable;
     ordinary N = (Ico 2 N).filter (fun p : ℕ =>
      Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)) := by
  apply Finset.ext
  intro p
  unfold ordinary
  rw [Finset.mem_filter, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _,
    Finset.mem_range, Finset.mem_Ico]
  rw [ArithmeticFunction.cardFactors_apply]
  constructor
  · rintro ⟨_, hp, hpos, hlen⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp, hlen⟩
  · rintro ⟨⟨_, hlt⟩, hp, hlen⟩
    exact ⟨by omega, hp, by omega, hlen⟩

/-- The exact normalization of `wuSingularSeries` in the Wu development. -/
noncomputable def fullSeries (N : ℕ) : ℝ :=
  (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
    ∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ p ∣ N),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def truncSeries (N P : ℕ) : ℝ :=
  letI := Classical.propDecidable;
  (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
    ∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def cutoff (N : ℕ) : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)))

theorem trunc_nonneg (N P : ℕ) : 0 ≤ truncSeries N P := by
  apply mul_nonneg <;> apply prod_nonneg <;> intro p hp
  · have hm := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp
    have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hm.1).1
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    apply sub_nonneg.mpr
    apply (div_le_one (sq_pos_of_pos h₁)).mpr
    nlinarith
  · have hm := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp
    have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hm.1).1
    exact div_nonneg (by linarith) (by linarith)

theorem cutoff_ge (P₀ : ℕ) {N : ℕ} (hN : ⌈Real.exp (P₀ : ℝ)⌉₊ ≤ N) :
    P₀ ≤ cutoff N := by
  have he : Real.exp (P₀ : ℝ) ≤ (N : ℝ) := Nat.ceil_le.mp hN
  have hpos : 0 < (N : ℝ) := (Real.exp_pos _).trans_le he
  have hlog : (P₀ : ℝ) ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hpos).2 he
  exact (Nat.le_floor hlog).trans (le_max_right _ _)

abbrev FrozenCount : Prop :=
    (letI := Classical.propDecidable;
     ∀ (ε : ℝ), 0 < ε → ε < (418 : ℝ) / 1000 →
       ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
         ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
           let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
           let sing : ℝ :=
             2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
               (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
                 (((p : ℝ) - 1) / ((p : ℝ) - 2)));
           (((418 : ℝ) / 1000) - ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
             (((Finset.Ico 2 N).filter (fun p : ℕ =>
               Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)).card : ℝ))

/-- Transfer a numerical ordinary-count estimate and a tail bound for
the Euler factors to the frozen proposition. -/
theorem of_lower_count (c ζ : ℝ) (P₀ : ℕ) (hc₀ : 0 ≤ c)
    (hmargin : (836 / 1000 : ℝ) ≤ c * ζ)
    (hcount : ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      c * (fullSeries N * N / Real.log N ^ 2) ≤ ((ordinary N).card : ℝ))
    (hprod : ∀ N : ℕ, 512 ≤ N → P₀ ≤ cutoff N →
      ζ * truncSeries N (cutoff N) ≤ fullSeries N) : FrozenCount := by
  intro ε hε _
  obtain ⟨T, hT, hc⟩ := hcount
  refine ⟨max T ⌈Real.exp (P₀ : ℝ)⌉₊, (by omega : 16 ≤ T).trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hTN := (le_max_left _ _).trans hN
  have hP := cutoff_ge P₀ ((le_max_right _ _).trans hN)
  have hEuler := hprod N (hT.trans hTN) hP
  have hnumeric : ((418 : ℝ) / 1000 - ε) * 2 ≤ c * ζ := by
    linarith
  have hpre :
      (((418 : ℝ) / 1000 - ε) * 2) * truncSeries N (cutoff N) ≤
        c * fullSeries N := calc
    _ ≤ (c * ζ) * truncSeries N (cutoff N) :=
      mul_le_mul_of_nonneg_right hnumeric (trunc_nonneg _ _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEuler hc₀
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpre (Nat.cast_nonneg N)) (sq_nonneg (Real.log (N : ℝ)))
  have hsource := hc N hTN (even_iff_two_dvd.mpr hEven)
  rw [ordinary_eq_frozen N] at hsource
  dsimp only
  refine le_trans ?_ hsource
  convert hscaled using 1 <;> (try simp only [truncSeries, cutoff]) <;> ring

theorem of_ordinary_count
    (hcount : ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (847774 / 1000000 : ℝ) * (fullSeries N * N / Real.log N ^ 2) ≤ ((ordinary N).card : ℝ))
    (hprod : ∀ N : ℕ, 512 ≤ N → 100 ≤ cutoff N →
      (99 / 100 : ℝ) * truncSeries N (cutoff N) ≤ fullSeries N) : FrozenCount :=
  of_lower_count (847774 / 1000000) (99 / 100) 100 (by norm_num) (by norm_num) hcount hprod

theorem of_count_0837
    (hcount : ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (837 / 1000 : ℝ) * (fullSeries N * N / Real.log N ^ 2) ≤ ((ordinary N).card : ℝ))
    (hprod : ∀ N : ℕ, 512 ≤ N → 1000 ≤ cutoff N →
      (999 / 1000 : ℝ) * truncSeries N (cutoff N) ≤ fullSeries N) : FrozenCount :=
  of_lower_count (837 / 1000) (999 / 1000) 1000 (by norm_num) (by norm_num) hcount hprod

end WuCountTransfer
