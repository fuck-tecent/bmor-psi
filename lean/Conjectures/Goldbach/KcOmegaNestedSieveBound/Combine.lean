import Conjectures.Goldbach.KcOmegaNestedSieveBound.RowBounds
import Conjectures.Goldbach.KcOmegaNestedSieveBound.BetaProbability

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

lemma exceptional_mass (b : ℤ) (m : ℕ) {η ε E : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hE : 0 ≤ E) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, η * x ≤ Y →
      E ≤ ε * massScale b m x Y := by
  let A := (2 : ℝ) ^ evenShiftFactor b * (m.factorial : ℝ)
  let c := ε * singular b * η / (A * (E + 1))
  have hA : 0 < A := by unfold A; positivity
  have hS := singular_pos b
  have hc : 0 < c := by unfold c; positivity
  have hl := Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)) hc
  filter_upwards [eventually_ge_atTop (2 : ℝ), hl,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with x hx hlog hll
  intro Y hY
  have hxpos : 0 < x := by linarith
  have hL := Real.log_pos (by linarith : 1 < x)
  have hYpos : 0 < Y := (mul_pos hη hxpos).trans_le hY
  rw [Real.rpow_one, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hxpos.le] at hlog
  have hlbound : (E + 1) * Real.log x ^ 2 * A ≤ ε * singular b * η * x := by
    calc
      _ = Real.log x ^ 2 * (A * (E + 1)) := by ring
      _ ≤ (c * x) * (A * (E + 1)) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by unfold c; field_simp <;> ring
  have hEbound : E ≤ ε * (singular b * Y / Real.log x ^ 2) / A := by
    rw [le_div_iff₀ hA, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hL)]
    have hYe := mul_le_mul_of_nonneg_left hY (mul_nonneg hε.le hS.le)
    linarith only [hlbound, hYe, mul_nonneg (sq_nonneg (Real.log x)) hA.le]
  have hmass : ε * massScale b m x Y =
      (ε * (singular b * Y / Real.log x ^ 2) / A) * Real.log (Real.log x) ^ m := by
    unfold A massScale
    ring
  rw [hmass]
  exact hEbound.trans (le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ hll))

lemma sum_row_bounds (b : ℤ) (r K : ℕ) (x Y : ℝ) (W Wp : ℕ → Finset ℕ)
    (hY : 0 ≤ Y)
    (hsharp : ∀ d : ℕ, valid b d → (d : ℝ) ≤ (3 * x) ^ shortExponent →
      ((countingFiber b 1 d Y).card : ℝ) ≤
        mainCoeff * (singular b * Y / Real.log x ^ 2) * (rho d / (d : ℝ)))
    (hcoarse : ∀ d : ℕ, valid b d → ArithmeticFunction.cardFactors d = r →
      ((countingFiber b 1 d Y).card : ℝ) ≤
        coarseCoeff r * (singular b * Y / Real.log x ^ 2) * (rho d / (d : ℝ))) :
    (∑ d ∈ countingRows r K b Y W Wp, ((countingFiber b 1 d Y).card : ℝ)) ≤
      mainCoeff * (singular b * Y / Real.log x ^ 2) *
        (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) +
      coarseCoeff r * (singular b * Y / Real.log x ^ 2) *
        (∑ d ∈ (countingRows r K b Y W Wp).filter
          (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ)), rho d / (d : ℝ)) := by
  let S := countingRows r K b Y W Wp
  let P (d : ℕ) : Prop := (3 * x) ^ shortExponent < (d : ℝ)
  let a := mainCoeff * (singular b * Y / Real.log x ^ 2)
  let c := coarseCoeff r * (singular b * Y / Real.log x ^ 2)
  let f (d : ℕ) := rho d / (d : ℝ)
  change (∑ d ∈ S, ((countingFiber b 1 d Y).card : ℝ)) ≤
    a * (∑ d ∈ S, f d) + c * (∑ d ∈ S.filter P, f d)
  rw [mul_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨_, hv, hr, _⟩ := mem_filter.mp hd
  have hS := (singular_pos b).le
  have hf : 0 ≤ f d := div_nonneg (rho_nonneg _) (Nat.cast_nonneg _)
  have ha : 0 ≤ a := by unfold a mainCoeff; positivity
  by_cases hP : P d
  · rw [if_pos hP]
    exact (hcoarse d hv hr).trans (le_add_of_nonneg_left (mul_nonneg ha hf))
  · rw [if_neg hP, add_zero]
    exact hsharp d hv (le_of_not_gt hP)

theorem nested_from_bounds (b σ : ℤ) (r K : ℕ) (η C ε : ℝ)
    (hb : b ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hK : 7 ≤ K)
    (hη : 0 < η) (hε : 0 < ε)
    (hsharp : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
      valid b d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 50000 : ℝ) →
      pairCount b 1 d (N : ℝ) ≤
        (3997 / 1000 : ℝ) * singular b * rho d * (N : ℝ) / Real.log (N : ℝ) ^ 2)
    (hharmonic : evenShiftFactor b ≤ r → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ), Y ≤ 3 * x →
        WindowHyp b K x C W Wp v →
        (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) ≤
          (1 - trueBeta (r - evenShiftFactor b) K v + ρ) *
            harmonicScale b (r - evenShiftFactor b) x) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, (b.natAbs : ℝ) ≤ x →
      ∀ (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ),
        WindowHyp b K x C W Wp v → evenShiftFactor b ≤ r →
        ∀ Y : ℝ, η * x ≤ Y → Y ≤ 3 * x →
          nestedCount r K b σ Y W Wp ≤
            (4 * (1 - beta (r - evenShiftFactor b) K v) + ε) *
              massScale b (r - evenShiftFactor b) x Y := by
  by_cases hr : evenShiftFactor b ≤ r
  · let m := r - evenShiftFactor b
    let E : ℝ := ((max (2 ^ (r + 1)) (2 * b.natAbs + 2) : ℕ) + 1 : ℝ) ^ 2
    have hC : 0 < coarseCoeff r := by unfold coarseCoeff; positivity
    have hM : 0 ≤ mainCoeff := by norm_num [mainCoeff]
    apply eventually_atTop.mp
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      exceptional_mass b m (E := E) hη (show 0 < ε / 2 by positivity) (sq_nonneg _),
      sharp_row_bound b hη hsharp, coarse_row_bound b r hη hb,
      hharmonic hr (ε / 16) (by positivity),
      tail_mass b r hb hr (show 0 < ε / (4 * coarseCoeff r) by positivity)]
      with x hx hll hExc hSharp hCoarse hHar hTail
    intro _ W Wp v hW _ Y hY₀ hY₁
    have hY : 0 ≤ Y := (mul_nonneg hη.le (by linarith)).trans hY₀
    have hsing := singular_pos b
    have hbNN := hW.increment_nonneg
    have ht₀ := hW.nonneg K (mem_Icc.mpr ⟨hK, le_rfl⟩)
    have ht₁ := hW.last_le_half
    have htot := sum_increment hK v
    have hB := beta_comparison m K v hbNN ht₀ ht₁ htot
    have hT : 0 ≤ 1 - trueBeta m K v :=
      sub_nonneg.mpr (trueBeta_le_one htot hbNN (by linarith))
    let F := singular b * Y / Real.log x ^ 2
    let H := massScale b m x Y
    have hF : 0 ≤ F := by unfold F; positivity
    have hL₂ : 0 ≤ Real.log (Real.log x) := zero_le_one.trans hll
    have hH : 0 ≤ H := by unfold H massScale; positivity
    have hFH : F * harmonicScale b m x = H := by unfold F harmonicScale H massScale; ring
    have hExc' : E ≤ ε / 2 * H := hExc Y hY₀
    have hneg : ((b.natAbs : ℝ) + 1) ^ 2 ≤ E := by
      unfold E
      apply pow_le_pow_left₀ (by positivity)
      have hMax := le_max_right (2 ^ (r + 1)) (2 * b.natAbs + 2)
      exact_mod_cast (show b.natAbs + 1 ≤ max (2 ^ (r + 1)) (2 * b.natAbs + 2) + 1 by omega)
    rcases hσ with rfl | rfl
    · have hrow := sum_row_bounds b r K x Y W Wp hY (fun d => hSharp Y d hY₀)
        (fun d => hCoarse Y d hY₀)
      have hnum : mainCoeff * (1 - trueBeta m K v) ≤ 4 * (1 - beta m K v) := hB
      have h1 := mul_le_mul_of_nonneg_left (hHar Y W Wp v hY₁ hW) (mul_nonneg hM hF)
      have h2 := mul_le_mul_of_nonneg_left (hTail Y K W Wp hY₁) (mul_nonneg hC.le hF)
      have hmain : (∑ d ∈ countingRows r K b Y W Wp, ((countingFiber b 1 d Y).card : ℝ)) ≤
          (mainCoeff * (1 - trueBeta m K v + ε / 16) + ε / 4) * H := by
        have h := hrow.trans (add_le_add h1 h2)
        refine h.trans_eq ?_
        have hc : coarseCoeff r * (ε / (4 * coarseCoeff r)) = ε / 4 := by
          field_simp [hC.ne']
        calc
          _ = (mainCoeff * (1 - trueBeta m K v + ε / 16) +
                coarseCoeff r * (ε / (4 * coarseCoeff r))) * (F * harmonicScale b m x) := by ring
          _ = _ := by rw [hc, hFH]
      calc
        _ ≤ _ := nestedCount_pos_le b r K Y W Wp hb
        _ ≤ _ := add_le_add hmain hExc'
        _ ≤ _ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ hH
          have hme : mainCoeff * (ε / 16) ≤ ε / 4 := by unfold mainCoeff; linarith
          linarith only [hnum, hme]
    · have hb' : 0 ≤ 4 * (1 - beta m K v) :=
        (mul_nonneg hM hT).trans hB
      exact (nestedCount_neg_le b r K Y W Wp).trans (hneg.trans (hExc'.trans
        (mul_le_mul_of_nonneg_right (by linarith) hH)))
  · exact ⟨0, fun _ _ _ _ _ _ _ hr' => (hr hr').elim⟩

end
end KcNestedSieve
