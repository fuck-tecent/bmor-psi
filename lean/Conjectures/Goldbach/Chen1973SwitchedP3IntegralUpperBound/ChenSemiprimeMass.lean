import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.VendorMass
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenBudgetGeometry
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeMassDefs

open Finset

namespace ChenP3Mass

noncomputable section

theorem strictPairs_cover {T : ℕ} (hT : 2 ≤ T) {z τ ρ : ℝ}
    (hρ : 1 < ρ) (hz : (T : ℝ)^τ ≤ z) :
    strictPairs T z ⊆ (range (ChenG3SwitchedUpper.numBlocks T τ ρ)).biUnion
      (ChenG3SwitchedUpper.Bblock T τ ρ) := by
  intro p hp
  obtain ⟨r,s⟩ := p
  obtain ⟨_,hr,hs,hzr,hrs,hprod⟩ := mem_filter.mp hp
  have hr2 : r*r < T := (Nat.mul_lt_mul_of_pos_left hrs hr.pos).trans_le hprod
  have hlt : (r : ℝ) < Real.sqrt (T : ℝ) := by
    have hr2' : (r : ℝ)*(r : ℝ) < (T : ℝ) := by exact_mod_cast hr2
    rw [← Real.sqrt_sq (Nat.cast_nonneg r)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  obtain ⟨j,hj, hlo,hhi⟩ := ChenG3SwitchedUpper.exists_block_of_r hT hρ (hz.trans hzr) hlt
  apply mem_biUnion.mpr
  refine ⟨j,mem_range.mpr hj, mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
    ⟨hr.two_le, ?_⟩,hr,hlo,hhi⟩,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨hs.two_le,?_⟩,hs,?_,?_⟩⟩⟩
  · exact (lt_mul_of_one_lt_right hr.pos hs.one_lt).trans_le hprod
  · exact (lt_mul_of_one_lt_left hs.pos hr.one_lt).trans_le hprod
  · exact hlo.trans_lt (by exact_mod_cast hrs)
  · apply (le_div_iff₀ (ChenG3SwitchedUpper.blockStart_pos (by omega) hρ j)).mpr
    have hm : (r : ℝ) * s ≤ T := by exact_mod_cast hprod
    nlinarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg s)]

theorem strictPairs_eventually {τ ρ δ : ℝ} (hτ0 : 1/3 < τ) (hτ1 : τ < 1/2)
    (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) (hδ : 0 < δ) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ z : ℝ, (T : ℝ)^τ ≤ z →
    ((strictPairs T z).card : ℝ) ≤
      (1+δ)^3 * ρ * ((T : ℝ)/Real.log T) * Real.log ((1-τ)/τ) := by
  obtain ⟨C,hC,x₀,h₀,hθ⟩ := ChenG3SwitchedUpper.theta_sub_id_bound
  obtain ⟨T₀,h₂,hs⟩ := ChenG3SwitchedUpper.Bblock_sum_card_le hC h₀ hθ hδ hτ0 hτ1 hρ1 hρ2
  refine ⟨T₀,h₂, fun T hT z hz => le_trans ?_ (hs T hT)⟩
  have hcard := ((card_le_card (strictPairs_cover (h₂.trans hT) hρ1 hz)).trans
    Finset.card_biUnion_le)
  exact_mod_cast hcard

open Filter in
theorem strict_bin_eventually {a b ρ δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1/3)
    (hb : b < 1) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → (X : ℝ)^a ≤ q → (q : ℝ) ≤ (X : ℝ)^b →
    (Real.log X / X) * ((strictPairs (X/q) ((X : ℝ)^(1/3 : ℝ))).card : ℝ) ≤
      ((1+δ)^3 * ρ * Real.log (2-3*a)/(1-b)) / q := by
  let τ : ℝ := 1/(3*(1-a))
  have ha : a < 1 := by linarith
  have hτden : 0 < 3*(1-a) := by linarith
  have hτ0 : 1/3 < τ := by
    dsimp [τ]; rw [lt_div_iff₀ hτden]; linarith
  have hτ1 : τ < 1/2 := by
    dsimp [τ]; rw [div_lt_iff₀ hτden]; linarith
  obtain ⟨T₀,hT₂,hbound⟩ := strictPairs_eventually hτ0 hτ1 hρ1 hρ2 hδ
  filter_upwards [quotient_large_on_bin hb (max T₀ 3), eventually_ge_atTop (2 : ℕ)] with X hlarge hX q hq hqa hqb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hT0 : T₀ ≤ X/q := (le_max_left _ _).trans (hlarge q hq hqb)
  have hT3 : (3 : ℝ) ≤ (X/q : ℕ) := by exact_mod_cast (le_max_right _ _).trans (hlarge q hq hqb)
  have hcast : ((X/q : ℕ) : ℝ) ≤ (X : ℝ)/q := Nat.cast_div_le
  have hcut := bin_cutoff hX0 hqR ha hqa (Nat.cast_nonneg (X/q)) hcast
  have hn := hbound (X/q) hT0 _ hcut
  have hfac : Real.log ((1-τ)/τ) = Real.log (2-3*a) := bin_log_factor ha
  rw [hfac] at hn
  have hlogf : 0 ≤ Real.log (2-3*a) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ (1+δ)^3 * ρ := by positivity
  have htl := quotient_log_upper hX1 hqR hb hqb hT3 hcast
  have h := hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htl hcoef) hlogf)
  have hLog : 0 < Real.log X := Real.log_pos hX1
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hLog.le hX0.le)
  refine h'.trans_eq ?_
  field_simp [ne_of_gt (sub_pos.mpr hb)]

end

end ChenP3Mass
