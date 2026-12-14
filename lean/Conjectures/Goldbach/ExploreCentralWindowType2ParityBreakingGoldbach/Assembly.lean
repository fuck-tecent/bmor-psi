import Mathlib
import Conjectures.Goldbach.ExploreRoughGoldbachThreeWayAccountingIdentity
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.LowerRoughSieve
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.UpperSkewSieve

/-! Assembly of `ExploreCentralWindowType2ParityBreakingGoldbach` from the
three-way accounting identity, Rosser lower sieve (`LowerRoughSieve`), and
Selberg upper sieve (`UpperSkewSieve`) under GRH. -/

namespace Conjectures.Goldbach.ExploreCentralWindowType2

open Finset Filter
open scoped BigOperators

noncomputable section

private lemma accounting_hypotheses_eventually :
    ∀ᶠ N : ℕ in atTop,
      let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
      let A : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50)
      8 ≤ N ∧ 2 ≤ B ∧ B ≤ A ∧ A ≤ B ^ 2 ∧ A ^ 2 ≤ (N : ℝ) ∧ A ^ 3 ≤ 2 * (N : ℝ) := by
  have hPowB := ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hPowB, eventually_ge_atTop (16 : ℕ)] with N hB2 hN16
  change (2 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) at hB2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  dsimp only
  refine ⟨by omega, hB2, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one (N : ℝ))
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have h1 : (N : ℝ) ^ (((9 : ℝ) / 50) * (3 : ℕ)) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one (N : ℝ))
    linarith only [h1, hNpos]

private lemma singVal_eq_any (N : ℕ) (inst1 : DecidablePred Nat.Prime)
    (inst2 : DecidablePred (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N))) :
    singVal N =
      2 * (∏ p ∈ @Finset.filter ℕ Nat.Prime inst1 (Finset.Icc 3 (singP N)),
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)) inst2
            (Finset.Icc 3 (singP N)), (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  unfold singVal
  congr 1
  · congr 1
    exact Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  · exact Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl)

private lemma filter_sum_ite_eq_card {α : Type*} (s : Finset α) (P Q : α → Prop)
    (instP : DecidablePred P) (instQ : DecidablePred Q)
    (instPQ : DecidablePred (fun x => P x ∧ Q x)) :
    (∑ x ∈ @Finset.filter α P instP s, @ite ℝ (Q x) (instQ x) 1 0) =
      ((@Finset.filter α (fun x => P x ∧ Q x) instPQ s).card : ℝ) := by
  have h1 : (∑ x ∈ @Finset.filter α P instP s, @ite ℝ (Q x) (instQ x) 1 0) =
      ∑ _x ∈ @Finset.filter α Q instQ (@Finset.filter α P instP s), (1 : ℝ) := by
    rw [← Finset.sum_filter]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun t : Finset α => (t.card : ℝ)) (by
    ext x; simp only [Finset.mem_filter, and_assoc])

private lemma sum_congr_decidable {α : Type*} (s : Finset α) (P : α → Prop)
    (inst1 inst2 : DecidablePred P) (f g : α → ℝ) (hfg : ∀ x ∈ s, f x = g x) :
    (∑ x ∈ @Finset.filter α P inst1 s, f x) = ∑ x ∈ @Finset.filter α P inst2 s, g x :=
  Finset.sum_congr (by ext x; simp only [Finset.mem_filter])
    (fun x hx => hfg x (Finset.mem_filter.mp hx).1)

private lemma ite_eq_ite_decidable (P : Prop) (inst1 inst2 : Decidable P) (a b : ℝ) :
    @ite ℝ P inst1 a b = @ite ℝ P inst2 a b := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private lemma t2_sum_eq_card (N : ℕ) (B A : ℝ)
    (instR : DecidablePred (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)))
    (instW : DecidablePred (fun n : ℕ =>
      ¬ Nat.Prime n ∧ ∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A))
    (instP : DecidablePred (fun n : ℕ => Nat.Prime (2 * N - n)))
    (instAll : DecidablePred (fun n : ℕ =>
      (∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) ∧
      ¬ Nat.Prime n ∧
      (∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A) ∧
      Nat.Prime (2 * N - n))) :
    (∑ n ∈ @Finset.filter ℕ _ instW (@Finset.filter ℕ _ instR (Finset.Icc N (2 * N - 2))),
        @ite ℝ (Nat.Prime (2 * N - n)) (instP n) 1 0) =
      ((@Finset.filter ℕ _ instAll (Finset.Icc N (2 * N - 2))).card : ℝ) := by
  have h1 : (∑ n ∈ @Finset.filter ℕ _ instW (@Finset.filter ℕ _ instR (Finset.Icc N (2 * N - 2))),
        @ite ℝ (Nat.Prime (2 * N - n)) (instP n) 1 0) =
      ∑ _n ∈ @Finset.filter ℕ _ instP
        (@Finset.filter ℕ _ instW (@Finset.filter ℕ _ instR (Finset.Icc N (2 * N - 2)))), (1 : ℝ) := by
    rw [← Finset.sum_filter]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine congrArg (fun t : Finset ℕ => (t.card : ℝ)) ?_
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hI, hR⟩, hNP, hD⟩, hQ⟩
    exact ⟨hI, hR, hNP, hD, hQ⟩
  · rintro ⟨hI, hR, hNP, hD, hQ⟩
    exact ⟨⟨⟨hI, hR⟩, hNP, hD⟩, hQ⟩

/-- Main parity-breaking theorem parameterized by GRH. -/
theorem main_of_grh (hGRH : GrhHyp) : (letI := Classical.propDecidable;
∀ (N₁ : ℕ), 16 ≤ N₁ →
  (∀ (N : ℕ), N₁ ≤ N →
    let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100);
    let A : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50);
    let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
    let sing : ℝ :=
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)));
    let T_II : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter (fun n : ℕ =>
      (∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) ∧
      ¬ Nat.Prime n ∧
      (∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A) ∧
      Nat.Prime (2 * N - n));
    (T_II.card : ℝ) ≤ ((23 : ℝ) / 10) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N →
      let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      ((1 : ℝ) / 100) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        (((Finset.Icc N (2 * N - 2)).filter
          (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))).card : ℝ)) := by
  intro N₁ hN₁ hT2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((rough_goldbach_count_eventually_ge hGRH).and
      ((skew_goldbach_count_eventually_le hGRH).and accounting_hypotheses_eventually))
  refine ⟨max N₁ (max N₂ 16), (le_max_right N₂ 16).trans (le_max_right N₁ _), ?_⟩
  intro N hN
  have hNN1 : N₁ ≤ N := (le_max_left N₁ _).trans hN
  have hNN2 : N₂ ≤ N := ((le_max_left N₂ 16).trans (le_max_right N₁ _)).trans hN
  obtain ⟨hRough, hSkew, hAcc⟩ := hN₂ N hNN2
  obtain ⟨h8, hB2, hBA, hAB2, hA2N, hA3N⟩ := hAcc
  have hId := Conjectures.Goldbach.ExploreRoughGoldbachThreeWayAccountingIdentity
    N ((N : ℝ) ^ ((17 : ℝ) / 100)) ((N : ℝ) ^ ((9 : ℝ) / 50))
    (fun n => @ite ℝ (Nat.Prime (2 * N - n)) (Nat.decidablePrime _) 1 0)
    h8 hB2 hBA hAB2 hA2N hA3N
  dsimp only at hId hRough hSkew
  have hGoldEq := filter_sum_ite_eq_card (Finset.Icc N (2 * N - 2)) Nat.Prime
    (fun p => Nat.Prime (2 * N - p)) (fun p => Classical.propDecidable _)
    (fun p => Nat.decidablePrime _) (fun p => Classical.propDecidable _)
  have hT2Eq := t2_sum_eq_card N ((N : ℝ) ^ ((17 : ℝ) / 100)) ((N : ℝ) ^ ((9 : ℝ) / 50))
    (fun n => Classical.propDecidable _) (fun n => Classical.propDecidable _)
    (fun n => Nat.decidablePrime _) (fun n => Classical.propDecidable _)
  have hSkewEq :
      (∑ p₁ ∈ @Finset.filter ℕ
            (fun p₁ : ℕ => Nat.Prime p₁ ∧ (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (p₁ : ℝ) ∧
              (p₁ : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 50))
            (fun p₁ => Classical.propDecidable _) (Finset.Icc 2 (2 * N)),
        ∑ p₂ ∈ @Finset.filter ℕ (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2)
            (fun p₂ => Classical.propDecidable _)
            (@Finset.filter ℕ (fun p₂ : ℕ => Nat.Prime p₂ ∧
                (2 * (N : ℝ)) / (N : ℝ) ^ ((9 : ℝ) / 50) < (p₂ : ℝ))
              (fun p₂ => Classical.propDecidable _) (Finset.Icc 2 (2 * N))),
          @ite ℝ (Nat.Prime (2 * N - p₁ * p₂)) (Nat.decidablePrime _) 1 0) =
      (∑ p₁ ∈ (Finset.Icc 2 (2 * N)).filter
            (fun p₁ : ℕ => Nat.Prime p₁ ∧ (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (p₁ : ℝ) ∧
              (p₁ : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 50)),
        ∑ p₂ ∈ ((Finset.Icc 2 (2 * N)).filter
            (fun p₂ : ℕ => Nat.Prime p₂ ∧
              (2 * (N : ℝ)) / (N : ℝ) ^ ((9 : ℝ) / 50) < (p₂ : ℝ))).filter
            (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2),
          @ite ℝ (Nat.Prime (2 * N - p₁ * p₂)) (Nat.decidablePrime _) 1 0) := by
    apply Finset.sum_congr (by ext p₁; simp only [Finset.mem_filter])
    intro p₁ _
    exact Finset.sum_congr (by ext p₂; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  let S : ℝ :=
    2 * (∏ p ∈ @Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable _)
          (Finset.Icc 3 (singP N)), (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N))
          (fun p => Classical.propDecidable _) (Finset.Icc 3 (singP N)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))
  have hSingEq : singVal N = S :=
    singVal_eq_any N (fun p => Classical.propDecidable _) (fun p => Classical.propDecidable _)
  have hT2N :
      (((@Finset.filter ℕ (fun n : ℕ =>
          (∀ r : ℕ, Nat.Prime r → r ∣ n → (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (r : ℝ)) ∧
          ¬ Nat.Prime n ∧
          (∃ d ∈ Nat.divisors n, (N : ℝ) ^ ((9 : ℝ) / 50) ≤ (d : ℝ) ∧
            (d : ℝ) ≤ (2 * (N : ℝ)) / (N : ℝ) ^ ((9 : ℝ) / 50)) ∧
          Nat.Prime (2 * N - n))
          (fun n => Classical.propDecidable _) (Finset.Icc N (2 * N - 2))).card : ℝ)) ≤
      ((23 : ℝ) / 10) * S * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := hT2 N hNN1
  rw [← hSingEq] at hT2N
  change ((1 : ℝ) / 100) * S * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ _
  rw [← hSingEq]
  have hBaseNN : 0 ≤ singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have := singVal_ge_one N
    positivity
  have hMargin :
      ((1 : ℝ) / 100) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        ((26485 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
        ((23 : ℝ) / 10) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
        ((3375 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have hDiffEq :
        ((26485 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
        ((23 : ℝ) / 10) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
        ((3375 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) =
        ((11 : ℝ) / 1000) * (singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by ring
    have hLhsEq : ((1 : ℝ) / 100) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) =
        ((1 : ℝ) / 100) * (singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by ring
    rw [hDiffEq, hLhsEq]
    exact mul_le_mul_of_nonneg_right (by norm_num) hBaseNN
  have hId' :
      (((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))
          (fun p => Classical.propDecidable _) (Finset.Icc N (2 * N - 2))).card : ℝ)) =
      (∑ n ∈ @Finset.filter ℕ
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (r : ℝ))
          (fun n => Classical.propDecidable _) (Finset.Icc N (2 * N - 2)),
        @ite ℝ (Nat.Prime (2 * N - n)) (Nat.decidablePrime _) 1 0) -
      (((@Finset.filter ℕ (fun n : ℕ =>
          (∀ r : ℕ, Nat.Prime r → r ∣ n → (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (r : ℝ)) ∧
          ¬ Nat.Prime n ∧
          (∃ d ∈ Nat.divisors n, (N : ℝ) ^ ((9 : ℝ) / 50) ≤ (d : ℝ) ∧
            (d : ℝ) ≤ (2 * (N : ℝ)) / (N : ℝ) ^ ((9 : ℝ) / 50)) ∧
          Nat.Prime (2 * N - n))
          (fun n => Classical.propDecidable _) (Finset.Icc N (2 * N - 2))).card : ℝ)) -
      (∑ p₁ ∈ (Finset.Icc 2 (2 * N)).filter
          (fun p₁ : ℕ => Nat.Prime p₁ ∧ (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (p₁ : ℝ) ∧
            (p₁ : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 50)),
        ∑ p₂ ∈ ((Finset.Icc 2 (2 * N)).filter
            (fun p₂ : ℕ => Nat.Prime p₂ ∧
              (2 * (N : ℝ)) / (N : ℝ) ^ ((9 : ℝ) / 50) < (p₂ : ℝ))).filter
            (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2),
          @ite ℝ (Nat.Prime (2 * N - p₁ * p₂)) (Nat.decidablePrime _) 1 0) := by
    rw [← hGoldEq, ← hT2Eq, ← hSkewEq]
    exact hId
  exact hMargin.trans ((sub_le_sub (sub_le_sub hRough hT2N) hSkew).trans_eq hId'.symm)

end
end Conjectures.Goldbach.ExploreCentralWindowType2
