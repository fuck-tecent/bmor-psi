import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.CloseRate
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.SmallTail
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.LargePart
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.NearSum
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.OmegaTail

namespace Slim
open Finset Filter

private theorem discard {S R D : Finset ℕ} :
    ((S \ (R \ D)).card:ℝ) ≤ ((S \ R).card:ℝ) + D.card := by
  have h : S \ (R \ D) ⊆ (S \ R) ∪ D := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    by_cases hd : x ∈ D
    · exact mem_union.mpr (Or.inr hd)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, fun hr => hn (mem_sdiff.mpr ⟨hr,hd⟩)⟩))
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

private theorem div_bound_subset {S R : Finset ℕ} {B E : ℝ} {Z : ℕ}
    (h : DivBound S B E Z) (hR : R ⊆ S) : DivBound R B E Z := by
  intro r hr hr'
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hR))).trans (h r hr hr')

private theorem mass_tail (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ Z : ℕ in atTop, 1 ≤ Real.log (Z:ℝ) ∧
      ∀ (S : Finset ℕ) (B E : ℝ), 0 < B → 0 ≤ E → E * (Z:ℝ)^2 ≤ B →
        DivBound S B E Z → ∀ (f : ℕ → ℕ), (∀ u ∈ S, 0 < f u ∧ f u ∣ u ∧ f u ≤ Z) →
          ((S.filter (fun u => (Real.log (Z:ℝ)) ^ ε < mass (f u))).card:ℝ) ≤ ρ * B := by
  obtain ⟨C,hC,hnear⟩ := near_harm
  filter_upwards [near_budget hC hρ hε] with Z h
  obtain ⟨hz,hl,hc⟩ := h
  refine ⟨hl, ?_⟩
  intro S B E hB hE he hd f hf
  refine tail_card (f:=fun u => mass (f u))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) ε) (fun u _ => mass_nonneg (f u)) ?_
  refine (mass_bound hB hE he hd f hf).trans ?_
  rw [show ρ * B * Real.log (Z:ℝ) ^ ε = B * (ρ * Real.log (Z:ℝ) ^ ε) by ring]
  exact mul_le_mul_of_nonneg_left ((add_le_add_left (hnear Z hz) 1).trans hc) hB.le

/-- Discard at most a quarter of the budget at each of four steps.
Only upper bounds on counts of multiples are needed, so every later test
can be applied to the surviving sample. -/
theorem concentration (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ J : ℕ, 2 ≤ J ∧ ∀ᶠ y : ℕ in Filter.atTop, let Z := y^J
      ∀ (S : Finset ℕ) (B E : ℝ), 0 < B → 0 ≤ E → E * (Z:ℝ)^2 ≤ B →
        (∀ u ∈ S, 0 < u ∧ u ≤ Z^64) → DivBound S B E Z →
        ∃ R : Finset ℕ, R ⊆ S ∧ ((S \ R).card : ℝ) ≤ ρ * B ∧
          ∀ u ∈ R, Good K ((Real.log (Z:ℝ)) ^ (Real.log 2 + ε)) u := by
  have hr : 0 < ρ / 4 := by positivity
  have ha : 0 < ε / 2 := by positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 2 (4 / (ρ/4)))
  have hj : 2 ≤ J := by exact_mod_cast (le_max_left ..).trans hJ.le
  have hc : 4 ≤ ρ / 4 * J := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp ((le_max_right ..).trans hJ.le)
  obtain ⟨K,hk,hlarge⟩ := large_part _ hr J hj
  refine ⟨K,hk,J,hj,?_⟩
  have ht : Tendsto (fun y : ℕ => y^J) atTop atTop := tendsto_pow_atTop (by omega)
  filter_upwards [hlarge, eventually_ge_atTop 2,
    ht.eventually (mass_tail _ _ hr ha), ht.eventually (omega_tail_count _ _ hr ha)]
    with y ht' hy hm ho
  intro Z S B E hB hE he hS hd
  obtain ⟨R,hR,hcR,htR⟩ := ht' S B E hB hE he hS hd
  let W := R \ S.filter (fun u => Z < smallPart y u)
  have hWR : W ⊆ R := sdiff_subset
  have hW := hWR.trans hR
  have hdW := div_bound_subset hd hW
  have hs (u : ℕ) (hu : u ∈ W) : smallPart y u ≤ Z := by
    by_contra! hn
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hW hu, hn⟩)
  let U := W.filter (fun u => (1 + ε / 2) * Real.log (Real.log (Z:ℝ)) <
    (ArithmeticFunction.cardFactors (smallPart y u) : ℝ))
  let V := W.filter (fun u => (Real.log (Z:ℝ)) ^ (ε/2) < mass (smallPart y u))
  have hU : (U.card:ℝ) ≤ ρ/4 * B :=
    ho W B E hB hE he hdW (smallPart y) (fun u hu =>
      ⟨smallPart_sq y u, smallPart_dvd y u, hs u hu⟩)
  have hV : (V.card:ℝ) ≤ ρ/4 * B :=
    hm.2 W B E hB hE he hdW (smallPart y) (fun u hu =>
      ⟨smallPart_pos y u, smallPart_dvd y u, hs u hu⟩)
  refine ⟨W \ (U ∪ V), sdiff_subset.trans hW, ?_, ?_⟩
  · have hw : ((S \ W).card : ℝ) ≤ ρ/4 * B + ρ/4 * B :=
      discard.trans (add_le_add hcR (small_tail hj hc hy hB hE he hd))
    have huv : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ) + V.card := by exact_mod_cast card_union_le U V
    exact discard.trans ((add_le_add hw (huv.trans (add_le_add hU hV))).trans_eq (by ring))
  intro u hu
  obtain ⟨hw,hh⟩ := mem_sdiff.mp hu
  obtain ⟨t,hpt,heq,hcard⟩ := htR u (hWR hw)
  refine ⟨smallPart y u, t, smallPart_pos y u, hpt, heq, hcard, ?_⟩
  rw [show Real.log 2 + ε = Real.log 2 + 2 * (ε / 2) by ring]
  exact close_rate ha (smallPart_pos y u) hm.1
    (le_of_not_gt fun hn => hh (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, hn⟩))))
    (le_of_not_gt fun hn => hh (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hn⟩))))

end Slim
