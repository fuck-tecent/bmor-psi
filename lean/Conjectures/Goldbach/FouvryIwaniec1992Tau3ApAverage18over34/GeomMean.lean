import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSumCrossed
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCrossError
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCrossBound
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomECoeff
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomRows

/-! Transfer from the mixed pairing to its main term.
For nonzero frequencies we have |n| ≤ |a| U H ≤ |a| Q².
Use a quarter of the loss on the error estimate, one quarter on the
coefficient mass, and the remaining half for the frequency weight. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

private lemma weight_le {a n : ℤ} {U H Q : ℕ} (hn : n ∈ ns a U H)
    (hHU : H ≤ U) (hUQ : U ≤ Q) {δ : ℝ} (hδ : 0 < δ) :
    |(n : ℝ)| ^ δ ≤ (a.natAbs : ℝ) ^ δ * (Q : ℝ) ^ δ * (Q : ℝ) ^ δ := by
  have h : |n| ≤ ((a.natAbs * U * H : ℕ) : ℤ) :=
    abs_le.mpr (mem_Icc.mp (mem_erase.mp hn).2)
  have h' : |(n : ℝ)| ≤ (a.natAbs : ℝ) * U * H := by
    have hi := Int.cast_le (R := ℝ) |>.mpr h
    simpa using hi
  refine (Real.rpow_le_rpow (abs_nonneg _) h' hδ.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hHQ := hHU.trans hUQ
  gcongr

private lemma error_cost {K B A Q H U δ ε S : ℝ} (hk : 0 < K) (hb : 0 < B)
    (ha : 0 ≤ A) (hq : 0 < Q) (hh : 0 < H) (hu : 0 < U)
    (hUQ : U ≤ Q) (hδ : 0 < δ) (hε : 4 * δ = ε)
    (hs : S ≤ B * U ^ δ * H ^ 2 * U ^ 2) :
    K * Q ^ (1 + δ) * (S * (A ^ δ * Q ^ δ * Q ^ δ)) ≤
      K * B * A ^ δ * Q ^ ε * (Q * H ^ 2 * U ^ 2) := by
  have hs' : S ≤ B * Q ^ δ * H ^ 2 * U ^ 2 := hs.trans (by gcongr)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ A ^ δ * Q ^ δ * Q ^ δ))
    (by positivity : 0 ≤ K * Q ^ (1 + δ))).trans_eq ?_
  have heq : Q ^ ε = (Q ^ δ) ^ 4 := by
    rw [← Real.rpow_mul_natCast hq.le]
    congr 1
    push_cast
    linarith only [hε]
  rw [heq, Real.rpow_add hq, Real.rpow_one]
  ring

private lemma mean_diff {a : ℤ} (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q V H U : ℕ, 1 ≤ V → 256 * V ≤ Q → 1 ≤ H → H ≤ U →
      U ≤ V → Q ≤ U ^ 2 * V → ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
      (∑ r ∈ rows U,
        ‖crossed r Q β₀ β₀ (trig (ns a U H) (cSum a U H α r)) (fc ((Q : ℝ) / (4 * V))) -
          mainCross r Q ((Q : ℝ) / (4 * V)) (trig (ns a U H) (cSum a U H α r))‖) ≤
        K * (Q : ℝ) ^ ε * ((Q : ℝ) * (H : ℝ) ^ 2 * (U : ℝ) ^ 2) := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hk⟩ := cross_error δ hδ
  obtain ⟨B,hB,hb⟩ := cSum_bounds ha hδ
  have hp : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  refine ⟨K * B * (a.natAbs : ℝ) ^ δ, by positivity, ?_⟩
  intro Q V H U hV hQV hH hHU hUV hQU α hα
  have hq : 0 < Q := by omega
  have hU : 0 < U := hH.trans hHU
  have hUQ : U ≤ Q := by omega
  have hu2 : 256 ≤ U ^ 2 := Nat.le_of_mul_le_mul_right (hQV.trans hQU) hV
  let M := (Q : ℝ) / (4 * V)
  have hm : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * V)).mpr
    have hh : (256 : ℝ) * V ≤ Q := by exact_mod_cast hQV
    linarith only [hh, show (0 : ℝ) ≤ V by positivity]
  have hmq : M ≤ Q := div_le_self (by positivity) (by
    linarith [show (1 : ℝ) ≤ V by exact_mod_cast hV])
  have hs := (hb U H hH hHU α hα).2.2
  refine le_trans ?_ (error_cost hK hB (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hUQ) hδ (by unfold δ; ring) hs)
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : 2 ≤ r := by
    have := (mem_filter.mp hr).2
    omega
  have hn : ∀ n ∈ ns a U H, n ≠ 0 := fun n h => (mem_erase.mp h).1
  refine (hk hr' hm hmq _ _ hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  exact sum_le_sum fun n hn' =>
    mul_le_mul_of_nonneg_left (weight_le hn' hHU hUQ hδ) (norm_nonneg _)

theorem sum_mainCross {a : ℤ} (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q V H U : ℕ, 1 ≤ V → 256 * V ≤ Q → 1 ≤ H → H ≤ U →
      U ≤ V → Q ≤ U ^ 2 * V → ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
      (∑ r ∈ rows U, ‖mainCross r Q ((Q : ℝ) / (4 * V)) (trig (ns a U H) (cSum a U H α r))‖) ≤
        K * (Q : ℝ) ^ ε * (Real.sqrt ((Q : ℝ) * V) * max ((U : ℝ) ^ 2) Q * H * U +
          (Q : ℝ) * (H : ℝ) ^ 2 * (U : ℝ) ^ 2) := by
  obtain ⟨K,hK,hk⟩ := sum_crossed_of_bounds (a := a) crossed_bound (cSum_bounds ha) mass_rows ε hε
  obtain ⟨B,hB,hb⟩ := mean_diff ha ε hε
  refine ⟨max K B, by positivity, ?_⟩
  intro Q V H U hV hQV hH hHU hUV hQU α hα
  let M := (Q : ℝ) / (4 * V)
  let f (r : ℕ) := crossed r Q β₀ β₀ (trig (ns a U H) (cSum a U H α r)) (fc M)
  let g (r : ℕ) := mainCross r Q M (trig (ns a U H) (cSum a U H α r))
  calc
    _ ≤ ∑ r ∈ rows U, (‖f r‖ + ‖f r - g r‖) := by
      refine sum_le_sum fun r _ => ?_
      exact le_trans (le_of_eq (congrArg norm (sub_sub_cancel (f r) (g r)).symm))
        (norm_sub_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, mul_add]
      refine add_le_add ((hk Q V H U hV hQV hH hHU hUV hQU α hα).trans ?_)
        ((hb Q V H U hV hQV hH hHU hUV hQU α hα).trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _

end Dwork.Tau.Mean.Geom
