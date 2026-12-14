import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputSieve

namespace KcNestedSieve

open Finset Filter CaiBuchstabSwitching CaiSieveDirect
open scoped BigOperators Classical Topology

noncomputable section

def inputMain (b : ℤ) (d X e : ℕ) (z : ℝ) : ℝ :=
  (d : ℝ) * (X : ℝ) / ((d * e).totient : ℝ) *
    eulerProd (inputDensity b.natAbs d) (inputPrimes z)

lemma input_bjs (τ : ℝ) (hτ : 0 < τ) :
    ∃ u : ℝ, 2 < u ∧
      ∀ (b : ℤ) (d X e : ℕ) (z D E : ℝ),
        0 < d → 0 < e → b.natAbs.Coprime (d * e) → u ≤ z → z ≤ D → 0 ≤ E →
        (∀ p ∈ inputPrimes z, ¬ p ∣ e) →
        (∀ q : ℕ, 0 < q → (q : ℝ) ≤
          (e : ℝ) * (∏ p ∈ inputPrimes u, (p : ℝ)) * D → inputDivError b d X q ≤ E) →
        let s := Real.log D / Real.log z
        let err := (2 : ℝ) ^ (inputPrimes u).card * D * E
        inputLayer b d X e z ≤ (buchstabF cBuchstab s + τ) * inputMain b d X e z + err ∧
        (z ^ 2 ≤ D → (buchstabf cBuchstab s - τ) * inputMain b d X e z - err ≤
          inputLayer b d X e z) := by
  let M := max 1 bjsLyapBound
  let δ : ℝ := min (1 / 74) (τ / M)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hτ hM)
  have hδ' : δ ≤ 1 / 74 := min_le_left _ _
  have hδM : δ * M ≤ τ := (le_div_iff₀ hM).mp (min_le_right _ _)
  obtain ⟨u, hu, hMert⟩ := input_mertens δ hδ
  refine ⟨u, hu, ?_⟩
  intro b d X e z D E hd he hBe huz hzD hE hndvd herr s err
  let P := inputPrimes z
  let Q := inputPrimes u
  let R := P \ Q
  let I := (Icc 1 X).filter (fun v => e ∣ v)
  let g := inputDensity b.natAbs d
  let T : ℝ := (d : ℝ) * (X : ℝ) / ((d * e).totient : ℝ)
  have hz : 1 < z := (by linarith : 1 < u).trans_le huz
  have hD : 1 < D := hz.trans_le hzD
  have hQ : Q ⊆ P := fun p hp => mem_inputPrimes.mpr
    ⟨(mem_inputPrimes.mp hp).1, (mem_inputPrimes.mp hp).2.trans_le huz⟩
  have hunion : Q ∪ R = P := by
    ext p
    exact ⟨fun h => (mem_union.mp h).elim (fun h => hQ h) (fun h => (mem_sdiff.mp h).1),
      fun h => by
        by_cases hp : p ∈ Q
        · exact mem_union_left _ hp
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, hp⟩)⟩
  have hdisj : Disjoint Q R := disjoint_left.mpr fun p hp hr => (mem_sdiff.mp hr).2 hp
  have hprime (p : ℕ) (hp : p ∈ Q ∪ R) : p.Prime := (mem_inputPrimes.mp (hunion ▸ hp)).1
  have hRlt (p : ℕ) (hp : p ∈ R) : (p : ℝ) < z := (mem_inputPrimes.mp (mem_sdiff.mp hp).1).2
  have hQnn := inputEuler_nonneg b.natAbs d (P := Q) (fun p hp => (mem_inputPrimes.mp hp).1)
  have hPnn := inputEuler_nonneg b.natAbs d (P := P) (fun p hp => (mem_inputPrimes.mp hp).1)
  have hT : 0 ≤ T := by unfold T; positivity
  have hG := hMert b.natAbs d R fun p hp => by
    have h := mem_sdiff.mp hp
    have hpr := (mem_inputPrimes.mp h.1).1
    exact ⟨hpr, le_of_not_gt fun hlt => h.2 (mem_inputPrimes.mpr ⟨hpr, hlt⟩)⟩
  have ha (n : ℕ) (_ : n ∈ I) : 0 ≤ inputWeight b d n := inputWeight_nonneg _ _ _
  have hg (p : ℕ) (hp : p ∈ R) : 0 ≤ g p ∧ g p ≤ 1 :=
    inputDensity_unit (hprime p (mem_union_right Q hp))
  have hremPr (p : ℕ) (hp : p ∈ Q ∪ R) : p.Prime ∧ ¬ p ∣ e :=
    ⟨hprime p hp, hndvd p (show p ∈ P from hunion ▸ hp)⟩
  have hD₀ : 0 ≤ D := zero_le_one.trans hD.le
  have hremPlus := input_riRem_bound (W := DPlus D) hdisj hd he hBe hE hD₀ hremPr
    (fun A hA => DPlus_prod_lt D A hD (mem_filter.mp hA).2) herr
  have hremMinus := input_riRem_bound (W := DMinus D) hdisj hd he hBe hE hD₀ hremPr
    (fun A hA => DMinus_prod_lt D A hD (mem_filter.mp hA).2
      (fun _ p hp => (hRlt p (mem_powerset.mp (mem_filter.mp hA).1 hp)).trans_le hzD)) herr
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos hz).le
  have hdec₀ : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos _).le (h_bjs_nonneg _)
  have hdec₁ := exp_two_mul_h_bjs_le_one hs
  have hcoef (a : ℝ) (ha : a ≤ bjsLyapBound) : δ * a * Real.exp 2 * h_bjs s ≤ τ := by
    calc
      _ = (δ * a) * (Real.exp 2 * h_bjs s) := by ring
      _ ≤ (δ * M) * (Real.exp 2 * h_bjs s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha.trans (le_max_right _ _)) hδ.le) hdec₀
      _ ≤ δ * M * 1 := mul_le_mul_of_nonneg_left hdec₁ (mul_nonneg hδ.le hM.le)
      _ ≤ τ := by rw [mul_one]; exact hδM
  have hF := upper_explicit_with_X hdisj (inputWeight b d) g
    hT hz hzD hδ hδ' ha hprime hQnn hRlt hg hG
  dsimp only at hF
  rw [hunion] at hF
  have hUpper : inputLayer b d X e z ≤ (buchstabF cBuchstab s + τ) * inputMain b d X e z + err := by
    refine hF.trans (add_le_add ?_ hremPlus)
    unfold inputMain
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hcoef _ (C1_bjs_le_lyapBound hδ hδ')))
      (mul_nonneg hT hPnn)
  refine ⟨hUpper, fun hDz => ?_⟩
  have hf := lower_explicit_with_X hdisj (inputWeight b d) g
    hT hz hDz hδ hδ' ha hprime hQnn hRlt hg hG
  dsimp only at hf
  rw [hunion] at hf
  refine le_trans (sub_le_sub ?_ hremMinus) hf
  unfold inputMain
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (hcoef _ (C2_bjs_le_lyapBound hδ hδ')))
    (mul_nonneg hT hPnn)

end
end KcNestedSieve
