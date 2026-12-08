import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.LinnikFourUnconditional.A1

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4Mass.lean; lean/Goldbach/Linnik4MassAuxBoxes.lean; lean/Goldbach/Linnik4MassAuxIntegrated.lean; lean/Goldbach/Linnik4MassAuxShell.lean; lean/Goldbach/Linnik4MassAuxWindow.lean; lean/Goldbach/Linnik4Windows.lean; lean/Goldbach/Linnik4WindowsAuxCyclic.lean; lean/Goldbach/Linnik4WindowsAuxLift.lean; lean/Goldbach/Linnik4WindowsAuxMajor.lean; lean/Goldbach/Linnik4WindowsAuxProduct.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings; local continuity witnesses where needed
-/


section
namespace Goldbach.Linnik4Mass
open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Topology
noncomputable section
def arcSet (X : ℕ) : Set ℝ := {α | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}
def shellOf (V : ℕ → Set ℝ) (X : ℕ) : Set ℝ :=
  {α ∈ V X | 2 * level X ≤ ‖F X α‖ ∧ ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}
def ShellGen (V : ℕ → Set ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, MeasurableSet (shellOf V X) ∧
    mass (V X \ shellOf V X) (F X) ≤ x X ^ (1-slack/2) ∧
    ∀ α ∈ shellOf V X, ∀ d : ℕ, 1 ≤ d → d ≤ X → ‖F X α‖ ≤ 2*‖stepError X d α‖
lemma shellOf_subset (V : ℕ → Set ℝ) (X : ℕ) : shellOf V X ⊆ V X := fun _ h => h.1
lemma shellOf_arc {V : ℕ → Set ℝ} {X : ℕ} {α : ℝ} (h : α ∈ shellOf V X) : α ∈ arcSet X := h.2.2
private def liftedArc (q n : ℕ) (k : ℤ) (α : ℝ) : ArcData :=
  ⟨q, n, α - (n : ℝ) / q - k, k⟩
private lemma measurableSet_arc_test (X q n : ℕ) (k : ℤ) :
    MeasurableSet {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
      Bmin X ≤ B X (liftedArc q n k α)} := by
  have hβ : Continuous (fun α => (liftedArc q n k α).β) := by
    unfold liftedArc
    fun_prop
  have hb : Continuous (fun α => B X (liftedArc q n k α)) := by
    unfold B
    change Continuous (fun α => (q : ℝ) * (1 + x X * |(liftedArc q n k α).β|))
    fun_prop
  have he : ∀ α : ℝ, α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k := by
    intro α
    ring
  have htest :
      {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧ Bmin X ≤ B X (liftedArc q n k α)} =
      {α : ℝ | 1 ≤ q ∧ q ≤ Q X ∧ n.Coprime q ∧
        |(liftedArc q n k α).β| ≤ 1 / (((Q X : ℝ) + 1) * q) ∧
        Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    change (_ ∧ _ ∧ _ ∧ _ ∧ (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k)) ∧ _ ↔ _
    rw [show (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k) ↔ True from
      iff_true_intro (he α)]
    simp only [Set.mem_ofPred_eq, liftedArc, and_true, and_assoc]
  rw [htest]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((isClosed_le hβ.abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const hb).measurableSet)))
lemma measurableSet_arcSet (X : ℕ) : MeasurableSet (arcSet X) := by
  have hu : {α : ℝ | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d} =
      ⋃ q : ℕ, ⋃ n : ℕ, ⋃ k : ℤ,
        {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
          Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, n, β, k⟩, ha, hb⟩
      have he := ha.2.2.2.2
      change α = (n : ℝ) / q + β + k at he
      have hβ : α - (n : ℝ) / q - k = β := by linarith only [he]
      exact ⟨q, n, k, by simpa only [liftedArc, hβ] using ha,
        by simpa only [liftedArc, hβ] using hb⟩
    · rintro ⟨q, n, k, ha, hb⟩
      exact ⟨liftedArc q n k α, ha, hb⟩
  change MeasurableSet {α : ℝ | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}
  rw [hu]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun k => measurableSet_arc_test X q n k
lemma measurableSet_shellOf {V : ℕ → Set ℝ} {X : ℕ} (hV : MeasurableSet (V X)) :
    MeasurableSet (shellOf V X) := by
  change MeasurableSet (V X ∩ ({α | 2 * level X ≤ ‖F X α‖} ∩
    {α | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}))
  exact hV.inter
    ((isClosed_le continuous_const (continuous_F X).norm).measurableSet.inter
      (measurableSet_arcSet X))
lemma arc_second_arc :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∃ d : ArcData, Arc (H₀ X massExponents) α d ∧
      3 * Bmin X / 4 ≤ (d.q : ℝ) ∧ (d.q : ℝ) ≤ 5 * x X / Bmin X ∧
      |d.β| ≤ 1 / (d.q : ℝ) ^ 2 := by
  obtain ⟨X₀, _, h₀⟩ := Goldbach.TypeI.second_arc massExponents
  filter_upwards [eventually_atTop.mpr ⟨X₀, h₀⟩] with X hX α hα
  obtain ⟨d, hd, hb⟩ : ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d := hα
  rw [← massExponents_Bmin] at hb ⊢
  exact hX α d hd hb
lemma arc_model_bound (hGRH : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ‖Sg X α‖ ≤ x X ^ (1-rate+slack+loss) := by
  obtain ⟨X₀, hX₀, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of hGRH massExponents
  filter_upwards [eventually_ge_atTop X₀] with X hX α hα
  obtain ⟨d, hd, hb⟩ : ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d := hα
  have hx := one_le_x_of_three (hX₀.trans hX)
  have hx₀ := zero_lt_one.trans_le hx
  have hB := Real.rpow_pos_of_pos hx₀ (rate - slack)
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1-rate+slack) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [rate, slack])
  have hdiv : x X / (B X d) ≤ x X ^ (1-rate+slack) :=
    (div_le_div_of_nonneg_left hx₀.le hB hb).trans_eq (div_Bmin hx₀)
  calc
    _ ≤ x X ^ loss * max (Real.sqrt (x X)) (x X / B X d) := by
      simpa only [massExponents_xi] using (harc X hX α d hd).2.2.2.2
    _ ≤ x X ^ loss * x X ^ (1-rate+slack) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hdiv) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
lemma arc_unit_bound :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) α‖ ≤ x X ^ (1-rate+slack+2*loss) := by
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of massExponents
  filter_upwards [arc_second_arc, eventually_ge_atTop 3, eventually_ge_atTop Xd,
    eventually_log_le 18 loss 1 (by norm_num [loss, slack])] with X harc hX hXd hlog α hα d hd hdX
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  have hB : 0 < Bmin X := Real.rpow_pos_of_pos hx _
  obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc α hα
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    have hdx : (d : ℝ) ≤ x X := Nat.cast_le.mpr hdX
    have hd2x : (d : ℝ) ≤ 2 * x X := by linarith only [hdx, hx]
    exact (Progression.rowScale_le d hd).trans
      (mul_le_mul_of_nonneg_left (PowerSavingShell.one_add_log_le_L hd hd2x) (by norm_num))
  have hdivisors : (d.divisors.card : ℝ) ≤ x X ^ loss := (hdiv X hXd d hd (by omega)).1
  have hbudget : 18 * L X ≤ x X ^ loss := by simpa using hlog
  have hden : max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) ≤ 6 * x X / Bmin X := by
    apply max_le
    · exact hhi.trans (div_le_div_of_nonneg_right (by linarith only [hx]) hB.le)
    · calc
        _ ≤ 2 * (Y X : ℝ) / (3 * Bmin X / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (16 / 3) * x X / Bmin X := by rw [PowerSavingGap.cast_Y]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx]) hB.le
  calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) * max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) :=
      PowerSavingRankRange.unit_expSum_le ps_interval_geom_of hd (Y X) arc ha hβ
    _ ≤ (3 * L X * x X ^ loss) * (6 * x X / Bmin X) := by gcongr
    _ = (18 * L X) * x X ^ loss * (x X / Bmin X) := by ring
    _ ≤ x X ^ loss * x X ^ loss * (x X / Bmin X) := by gcongr
    _ = _ := by rw [div_Bmin hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
theorem shell_gen_of {V : ℕ → Set ℝ} (hVm : ∀ X, MeasurableSet (V X))
    (hBad : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε))
    (hGRH : DirichletLZerosOnLine) : ShellGen V := by
  let ε := slack / 8
  let discardExponent := 1 + rate - slack + 2 * loss
  let modelExponent := 1 - rate + slack + 2 * loss
  let heightExponent := (1 + rate) / 2 - slack
  obtain ⟨X₀, _, harc⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of hGRH massExponents
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 3,
    hBad ε (by norm_num [ε, slack]),
    eventually_const_le 4 (1-slack/2 - (discardExponent-rate+ε))
      (by norm_num [discardExponent, ε, rate, slack, loss]),
    eventually_const_le 2 (heightExponent-modelExponent)
      (by norm_num [heightExponent, modelExponent, rate, slack, loss]),
    arc_model_bound hGRH, arc_unit_bound] with X hX₀ hX hmeasure hfour htwo hmodel hunit
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hE := (hVm X).diff (measurableSet_shellOf (hVm X))
  refine ⟨measurableSet_shellOf (hVm X), ?_, ?_⟩
  · have hpoint : ∀ α ∈ V X \ shellOf V X, ‖F X α‖ ^ 2 ≤ 4 * x X ^ discardExponent := by
      intro α hα
      by_cases hv : 2 * level X ≤ ‖F X α‖
      · obtain ⟨d, hd⟩ := first_arc_exists hX α
        have hb : B X d ≤ Bmin X := le_of_not_ge fun hb =>
          hα.2 ⟨hα.1, hv, d, hd, hb⟩
        have hf := (harc X hX₀ α d hd).2.2.1
        rw [massExponents_xi] at hf
        calc
          _ ≤ (x X ^ loss * Real.sqrt (x X * B X d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
          _ = (x X ^ loss * x X ^ loss) * (x X * B X d) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hx₀.le
              (zero_le_one.trans (harc X hX₀ α d hd).1)), pow_two]
          _ ≤ (x X ^ loss * x X ^ loss) * (x X * Bmin X) := by gcongr
          _ = (x X ^ loss * x X ^ loss) * (x X ^ (1 : ℝ) * Bmin X) := by rw [Real.rpow_one]
          _ = x X ^ discardExponent := by
            rw [Bmin, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
            congr 1
            dsimp [discardExponent]
            ring
          _ ≤ _ := by linarith only [Real.rpow_nonneg hx₀.le discardExponent]
      · calc
          _ ≤ (2 * level X) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hv) 2
          _ = 4 * x X ^ (2 * heightExponent) := by
            change (2 * x X ^ heightExponent) ^ 2 = _
            rw [mul_pow, pow_two (x X ^ heightExponent), ← Real.rpow_add hx₀]
            ring_nf
          _ ≤ _ := by
            gcongr
            norm_num [heightExponent, discardExponent, rate, loss, slack]
    calc
      _ ≤ (4 * x X ^ discardExponent) * haar.real (V X \ shellOf V X) :=
        mass_le_const hE (continuous_F X) hpoint
      _ ≤ (4 * x X ^ discardExponent) * x X ^ (-rate+ε) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono Set.sdiff_subset).trans hmeasure) (by positivity)
      _ = 4 * x X ^ (discardExponent-rate+ε) := by
        rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
      _ ≤ x X ^ (1-slack/2 - (discardExponent-rate+ε)) * x X ^ (discardExponent-rate+ε) :=
        mul_le_mul_of_nonneg_right hfour (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  · intro α hα d hd hdX
    have hdiff : F X α - stepError X d α = expSum (unitDensity d) (Y X) α - Sg X α := by
      rw [Boxes.centered_eq, stepError]
      ring
    have hmod : ‖Sg X α‖ ≤ x X ^ modelExponent :=
      (hmodel α (shellOf_arc hα)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [modelExponent]; norm_num [loss, slack]))
    have hclose : ‖F X α - stepError X d α‖ ≤ level X := by
      calc
        _ ≤ ‖expSum (unitDensity d) (Y X) α‖ + ‖Sg X α‖ := by rw [hdiff]; exact norm_sub_le _ _
        _ ≤ 2 * x X ^ modelExponent := by
          linarith only [hunit α (shellOf_arc hα) d hd hdX, hmod]
        _ ≤ x X ^ (heightExponent-modelExponent) * x X ^ modelExponent :=
          mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = level X := by rw [← Real.rpow_add hx₀, level]; congr 1; dsimp [heightExponent]; ring
    have htriangle := norm_add_le (F X α - stepError X d α) (stepError X d α)
    rw [sub_add_cancel] at htriangle
    linarith only [hα.2.1, hclose, htriangle]
end
end Goldbach.Linnik4Mass
end

section
namespace Goldbach.Linnik4Mass
open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Classical
noncomputable section
private lemma discarded_box_bound :
    ∀ᶠ X : ℕ in atTop, ∀ α ∈ arcSet X, ∀ B : Box X,
      ((B.U : ℝ) ≤ x X ^ shortMax ∨
        ∃ i : Fin (B.j+B.j), B.j ≤ i.val ∧ x X ^ typeI ≤ (B.D i : ℝ)) →
      ‖B.val α‖ ≤ x X ^ (1-typeI+loss) := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  obtain ⟨Xd, _, hd⟩ := ps_divisor_budget_of massExponents
  filter_upwards [arc_second_arc, eventually_ge_atTop 3, eventually_ge_atTop Xd,
    eventually_const_le 4 (rate-slack) (by norm_num [rate, slack]),
    eventually_log_le 16 loss 8 (by norm_num [loss, slack]),
    eventually_log_le (320*C) (loss/2) 9 (by norm_num [loss, slack])] with
    X harc hX hXd hB hshort hlong α hα B hBcase
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hL := TypeI.one_le_L X
  have hp : x X ^ (1-rate+slack) ≤ x X ^ (1-typeI) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [typeI, rate, slack])
  rcases hBcase with hsmall | ⟨i, hi, hlarge⟩
  · have hbudget : 16 * L X ^ 8 ≤ x X ^ loss := by simpa using hshort
    calc
      _ ≤ 16 * L X ^ 8 * (B.U : ℝ) := TypeI.short_box_bound B α
      _ ≤ x X ^ loss * x X ^ (1-typeI) := by
        apply mul_le_mul hbudget
          (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [shortMax, typeI])))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
  · obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc α hα
    let D := B.D i
    let K := Y X / D
    have hD : 1 ≤ D := Boxes.side_pos B i
    have ht₀ : (0 : ℝ) < arc.q := Nat.cast_pos.mpr ha.1
    have ht : 2 ≤ arc.q := by
      change 4 ≤ Bmin X at hB
      have ht' : (2 : ℝ) ≤ arc.q := by linarith only [hB, hlo]
      exact_mod_cast ht'
    have htX : (arc.q : ℝ) ≤ 2 * x X := by
      refine hhi.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).2 ?_)
      change 5 * x X ≤ 2 * x X * x X ^ (rate-slack)
      nlinarith [mul_nonneg hx₀.le (show 0 ≤ x X ^ (rate-slack) - 4 by linarith)]
    have htLog := PowerSavingShell.one_add_log_le_L ha.1 htX
    have htSmall : (arc.q : ℝ) ≤ 5 * x X ^ (1-typeI) := by
      rw [mul_div_assoc, div_Bmin hx₀] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    have hCount : (K : ℝ) ≤ 2 * x X ^ (1-typeI) := by
      have hprod : (K : ℝ) * D ≤ 2 * x X := by
        simpa only [PowerSavingGap.cast_Y, Nat.cast_mul] using
          (Nat.cast_le.mpr (Nat.div_mul_le_self (Y X) D) : (↑(K * D) : ℝ) ≤ ↑(Y X))
      have hpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      calc
        _ ≤ 2 * x X / D := (le_div_iff₀ hpos).2 hprod
        _ ≤ 2 * x X / x X ^ typeI :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlarge
        _ = _ := by
          rw [mul_div_assoc]
          congr 1
          calc
            x X / x X ^ typeI = x X ^ (1 : ℝ) / x X ^ typeI := by rw [Real.rpow_one]
            _ = _ := (Real.rpow_sub hx₀ _ _).symm
    have hLength : (K : ℝ) * D / arc.q ≤ 3 * x X ^ (1-typeI) := by
      have hprod : (K : ℝ) * D ≤ 2 * x X := by
        simpa only [PowerSavingGap.cast_Y, Nat.cast_mul] using
          (Nat.cast_le.mpr (Nat.div_mul_le_self (Y X) D) : (↑(K * D) : ℝ) ≤ ↑(Y X))
      have hpos : 0 < Bmin X := Real.rpow_pos_of_pos hx₀ _
      calc
        _ ≤ (2 * x X) / arc.q := div_le_div_of_nonneg_right hprod ht₀.le
        _ ≤ (2 * x X) / (3 * Bmin X / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (8 / 3) * (x X / Bmin X) := by ring
        _ ≤ _ := by
          rw [div_Bmin hx₀]
          exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
    have hfactor (k : ℕ) (hk : k ∈ Icc 1 K) :
        ((orderedFactorizations (B.j + B.level.val) k).card : ℝ) ≤ x X ^ (loss/2) := by
      obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
      have hk₄ : k ≤ 4 * X := by
        have h := hk₂.trans (Nat.div_le_self (Y X) D)
        unfold Y at h
        omega
      have hj : B.level.val < 4 := B.level.isLt
      exact (hd X hXd k hk₁ hk₄).2 _ (by dsimp [Box.j]; omega) (by dsimp [Box.j]; omega)
    have hphase : (arc.num : ℝ) / arc.q + arc.shift + arc.β = α := by
      linarith only [ha.2.2.2.2]
    have hgeom :
        (∑ k ∈ Icc 1 K, geomMajorant D ((k : ℝ) * α)) ≤
          10 * C * L X * x X ^ (1-typeI) := by
      have h := hblocks arc.q D K arc.num arc.shift arc.β ht hD ha.2.2.1 hβ
      dsimp only at h
      rw [hphase] at h
      have hfirst := mul_le_mul htSmall htLog
        (by exact le_trans (by norm_num) (le_add_of_nonneg_right (Real.log_natCast_nonneg _)))
        (by positivity)
      have hsecond := mul_le_mul hCount htLog
        (by exact le_trans (by norm_num) (le_add_of_nonneg_right (Real.log_natCast_nonneg _)))
        (by positivity)
      have hthird := hLength.trans (le_mul_of_one_le_left (by positivity) hL)
      have hsum : (arc.q : ℝ) * (1 + Real.log arc.q) + (K : ℝ) * (1 + Real.log arc.q) +
          (K : ℝ)*D/arc.q ≤ 10 * L X * x X ^ (1-typeI) := by
        nlinarith only [hfirst, hsecond, hthird]
      exact h.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))
    have hbudget : (320*C) * L X ^ 9 ≤ x X ^ (loss/2) := by
      simpa only [abs_of_pos (show 0 < 320*C by positivity)] using hlong
    calc
      _ ≤ 32 * L X ^ 8 * x X ^ (loss/2) *
          (∑ k ∈ Icc 1 K, geomMajorant D ((k : ℝ) * α)) :=
        TypeI.long_box_bound ps_interval_geom_of B i hi α _ hfactor
      _ ≤ 32 * L X ^ 8 * x X ^ (loss/2) * (10 * C * L X * x X ^ (1-typeI)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((320*C) * L X ^ 9) * (x X ^ (loss/2) * x X ^ (1-typeI)) := by ring
      _ ≤ x X ^ (loss/2) * (x X ^ (loss/2) * x X ^ (1-typeI)) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]; congr 1; ring
def BoxesGen (V : ℕ → Set ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ (n : ℕ) (T : Fin n → Piece),
    (n : ℝ) ≤ x X ^ loss ∧ (∀ i, rectangle X (T i)) ∧
    mass (shellOf V X) (residual X T) ≤ x X ^ (1-slack)
theorem boxes_gen_of {V : ℕ → Set ℝ} (hVm : ∀ X, MeasurableSet (V X))
    (hBad : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε))
    (hGRH : DirichletLZerosOnLine) : BoxesGen V := by
  let ε := slack / 8
  let remainderExponent := 1 - typeI + 2*loss
  filter_upwards [eventually_ge_atTop 3, mass_box_rectangles, discarded_box_bound,
    arc_model_bound hGRH, hBad ε (by norm_num [ε, slack]),
    eventually_log_le 65536 loss 8 (by norm_num [loss, slack]),
    eventually_const_le 2 (typeI-1/4) (by norm_num [typeI]),
    eventually_const_le 4 (1-slack - (2*remainderExponent-rate+ε))
      (by norm_num [remainderExponent, rate, typeI, loss, slack, ε])] with
    X hX hrect hdiscard hmodel hBadAt hcount hmob hbudget
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  obtain ⟨hHB,hcard⟩ := ps_hb_boxes_of X hX
  have hscale : 64 * ((boxes X).card : ℝ) ≤ x X ^ loss :=
    Boxes.count_budget massExponents hX hcard (by simpa [massExponents_xi] using hcount)
  have hz : (z X : ℝ) ≤ x X ^ typeI := by
    rw [← massExponents_typeI]
    exact Boxes.z_bound massExponents hx₀ (by simpa only [massExponents_typeI] using hmob)
  let R := (boxes X).filter fun B => x X ^ shortMax < (B.U : ℝ) ∧
    ∀ i, (B.D i : ℝ) ≤ x X ^ typeI
  have hsub : R ⊆ boxes X := filter_subset _ _
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, rectangle X (T i)) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨_, hU, hD⟩ := mem_filter.mp B.property
    exact hrect B hU hD
  obtain ⟨l, T, hlen, had, hsum⟩ := concatenate_rectangles R (rectangle X) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l:ℝ) ≤ 64*((boxes X).card:ℝ)).trans hscale, had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  have hpoint : ∀ α ∈ shellOf V X, ‖residual X T α‖ ^ 2 ≤ 4 * x X ^ (2*remainderExponent) := by
    intro α hα
    have hnonneg : 0 ≤ x X ^ (1-typeI+loss) := by positivity
    have hbox (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val α‖ ≤ x X ^ (1-typeI+loss) := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      by_cases hshort : (B.U : ℝ) ≤ x X ^ shortMax
      · exact hdiscard α (shellOf_arc hα) B (Or.inl hshort)
      · have hnall : ¬ ∀ i, (B.D i : ℝ) ≤ x X ^ typeI := fun h =>
          hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdiscard α (shellOf_arc hα) B (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi), norm_zero]
          exact hnonneg
    have hdc := norm_sum_le_of_le (boxes X \ R) hbox
    rw [sum_const, nsmul_eq_mul] at hdc
    have hsize₀ : (((boxes X \ R).card : ℕ) : ℝ) ≤ (boxes X).card := by
      exact_mod_cast card_le_card (sdiff_subset : boxes X \ R ⊆ boxes X)
    have hsize : (((boxes X \ R).card : ℕ) : ℝ) ≤ x X ^ loss := by
      linarith only [hscale, hsize₀, Nat.cast_nonneg (α := ℝ) (boxes X).card]
    have hmod : ‖Sg X α‖ ≤ x X ^ (1-typeI+loss) :=
      (hmodel α (shellOf_arc hα)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [rate, typeI, loss, slack]))
    have hone : 1 ≤ x X ^ loss := Real.one_le_rpow hx (by norm_num [loss, slack])
    have hnorm : ‖residual X T α‖ ≤ 2 * x X ^ remainderExponent := by
      rw [hres]
      calc
        _ ≤ ‖∑ B ∈ boxes X \ R, B.val α‖ + ‖Sg X α‖ := norm_sub_le _ _
        _ ≤ x X ^ loss * x X ^ (1-typeI+loss) + x X ^ (1-typeI+loss) := add_le_add (hdc.trans (mul_le_mul_of_nonneg_right hsize hnonneg)) hmod
        _ ≤ 2 * (x X ^ loss * x X ^ (1-typeI+loss)) := by
          linarith only [mul_le_mul_of_nonneg_right hone hnonneg]
        _ = _ := by rw [← Real.rpow_add hx₀]; congr 2; dsimp [remainderExponent]; ring
    calc
      _ ≤ (2 * x X ^ remainderExponent) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = _ := by rw [mul_pow, pow_two (x X ^ remainderExponent), ← Real.rpow_add hx₀]; ring_nf
  calc
    _ ≤ (4 * x X ^ (2*remainderExponent)) * haar.real (shellOf V X) :=
      mass_le_const (measurableSet_shellOf (hVm X)) (continuous_residual X T) hpoint
    _ ≤ (4 * x X ^ (2*remainderExponent)) * x X ^ (-rate+ε) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono (shellOf_subset V X)).trans hBadAt)
        (by positivity)
    _ = 4 * x X ^ (2*remainderExponent-rate+ε) := by
      rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
    _ ≤ x X ^ (1-slack - (2*remainderExponent-rate+ε)) * x X ^ (2*remainderExponent-rate+ε) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
end
end Goldbach.Linnik4Mass
end

section
namespace Goldbach.Linnik4Mass
open Finset Linnik Filter MeasureTheory PowerSavingRankRange LinnikMass
open scoped Classical
noncomputable section
private lemma measurable_torusDist : Measurable torusDist := by
  have hr : Measurable (round : ℝ → ℤ) := by
    rw [show (round : ℝ → ℤ) = fun y => (⌊2*y⌋ + 1)/2 from funext round_eq_div]
    exact (measurable_of_countable (fun n : ℤ => (n+1)/2)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact (measurable_id.sub ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hr)).abs
private def width (k : ℕ) : ℝ := 1 / (2 : ℝ)^k
private def stepSet (d : ℕ) (t : ℝ) : Set ℝ :=
  {α | torusDist ((d : ℝ)*α) ≤ t}
private lemma measurableSet_stepSet (d : ℕ) (t : ℝ) : MeasurableSet (stepSet d t) :=
  measurableSet_le (measurable_torusDist.comp (measurable_const.mul measurable_id)) measurable_const
private lemma dirBlock_dyadic_bound (Z : ℕ) (y : ℝ) :
    ‖dirBlock Z y‖ ≤ ∑ k ∈ range (Nat.log 2 Z + 1),
      if torusDist y ≤ width k then 2 * (2 : ℝ)^k else 0 := by
  let K := Nat.log 2 Z
  let S := (range (K+1)).filter fun k => torusDist y ≤ width k
  have hS : S.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (by omega), (abs_sub_round y).trans (by norm_num [width])⟩⟩
  let k := S.max' hS
  have hk : k ∈ S := max'_mem _ _
  obtain ⟨hkR, hkw⟩ := mem_filter.mp hk
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hkR)
  have hbound := ps_interval_geom_of (Z : ℤ) Z y
  rw [← dirBlock_eq_intervalGeom] at hbound
  have hd : ‖dirBlock Z y‖ ≤ 2 * (2 : ℝ)^k := by
    by_cases h : k = K
    · have hZpow : Z < 2 ^ (K+1) := Nat.lt_pow_succ_log_self (by decide) Z
      have hZpow' : (Z : ℝ) < (2 : ℝ)^(K+1) := by exact_mod_cast hZpow
      rw [pow_succ, mul_comm] at hZpow'
      exact hbound.1.trans (h ▸ hZpow'.le)
    · have hnot : k+1 ∉ S := fun hmem => by
        have := le_max' S (k+1) hmem
        change k+1 ≤ k at this
        omega
      have hw : width (k+1) < torusDist y := lt_of_not_ge fun hle =>
        hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hle⟩)
      have hw₀ : 0 < width (k+1) := by unfold width; positivity
      have hy := hw₀.trans hw
      have he : 1 / (2 * width (k+1)) = (2 : ℝ)^k := by
        unfold width
        rw [pow_succ]
        field_simp
      exact (hbound.2 hy).trans ((one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hw.le (by norm_num))).trans (by
          rw [he]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)))
  refine hd.trans ?_
  refine (show 2 * (2 : ℝ)^k = (if torusDist y ≤ width k then 2 * (2 : ℝ)^k else 0)
    from (if_pos hkw).symm).le.trans ?_
  exact single_le_sum (f := fun l => if torusDist y ≤ width l then 2 * (2 : ℝ)^l else 0)
    (fun l _ => by split_ifs <;> positivity) hkR
private lemma cutoff_mass_bound {X d : ℕ} {C t : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hX : 3 ≤ X) (hd : 1 ≤ d)
    (hdX : d ≤ X) (hdt : (d : ℝ) / x X ≤ t) (hC : 0 < C)
    (hstep : ∀ H : ℕ, 1 ≤ H → d*H ≤ X →
      (∫ α, ‖stepError X d α * negativeBlock H ((d : ℝ)*α)‖ ^ 2 ∂haar) ≤ C*x X*H*L X^4)
    (hshell : ∀ α ∈ S, ‖F X α‖ ≤ 2 * ‖stepError X d α‖) :
    mass (S ∩ stepSet d t) (F X) ≤ 256*C*x X*L X^4*t := by
  let H := rankWindowLength X d t
  let E := S ∩ stepSet d t
  obtain ⟨hH, hprod, hrecip, hwidth⟩ := rankWindowLength_bounds (by omega : 0 < X) hd hdX t
  have hH₀ : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hE : MeasurableSet E := hSm.inter (measurableSet_stepSet _ _)
  have hcoef : 1 / (H : ℝ) ≤ 16*t := by
    apply (div_le_iff₀ hH₀).2
    simpa [max_eq_left hdt] using hrecip
  let v (α : ℝ) := stepError X d α * negativeBlock H ((d : ℝ)*α)
  have hv : Continuous v := by unfold v; (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_stepError; have contAux1 := @Goldbach.LinnikMass.continuous_negativeBlock; have contAux2 := @Goldbach.LinnikMass.continuous_F; have contAux3 := @Goldbach.LinnikMass.continuous_dirBlock; fun_prop))
  have hpoint (α : ℝ) (hα : α ∈ E) : ‖F X α‖ ^ 2 ≤ (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 := by
    have hnear : torusDist ((d : ℝ)*α) ≤ t := hα.2
    have hneg : (H : ℝ)/2 ≤ ‖negativeBlock H ((d : ℝ)*α)‖ := by
      apply negativeBlock_norm_lower
      by_cases h : H = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left hnear hH₀.le).trans (hwidth (by omega)))
    have hm : ‖F X α‖ * (H : ℝ) ≤ 4 * ‖v α‖ := by
      dsimp only [v]
      rw [norm_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (hshell α hα.1) hH₀.le,
        mul_le_mul_of_nonneg_left hneg (norm_nonneg (stepError X d α))]
    have hm' := (le_div_iff₀ hH₀).2 hm
    calc
      _ ≤ (4 * ‖v α‖ / (H : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm' 2
      _ = _ := by ring
  calc
    mass E (F X) ≤ ∫ α in E, (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 ∂haar :=
      integral_mono_ae (integrable_haar_restrict ((continuous_F X).norm.pow 2) E)
        (integrable_haar_restrict (continuous_const.mul (hv.norm.pow 2)) E)
        ((ae_restrict_mem hE).mono hpoint)
    _ ≤ ∫ α, (16 / (H : ℝ)^2) * ‖v α‖ ^ 2 ∂haar :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => by positivity)
        (integrable_haar (continuous_const.mul (hv.norm.pow 2)))
    _ ≤ (16 / (H : ℝ)^2) * (C*x X*H*L X^4) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hstep H hH hprod) (by positivity)
    _ = (16*C*x X*L X^4) * (1 / (H : ℝ)) := by field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ 16*C*x X*L X^4 by positivity)
      nlinarith only [h]
private lemma log_levels_le {X Z : ℕ} (hX : 3 ≤ X) (hZ : 1 ≤ Z) (hZX : Z ≤ X) :
    ((Nat.log 2 Z + 1 : ℕ) : ℝ) ≤ 2 * L X := by
  have hr : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hx := one_le_x_of_three hX
  have hZX' : (Z : ℝ) ≤ x X := Nat.cast_le.mpr hZX
  have hlog := Real.log_le_log hr (show (Z : ℝ) ≤ 2*x X by linarith)
  have htwo : (1 : ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnat := Real.natLog_le_logb Z 2
  rw [Real.logb] at hnat
  norm_num only [Nat.cast_ofNat] at hnat
  have hle : Real.log (2*x X) / Real.log 2 ≤ 2 * Real.log (2*x X) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith only [htwo, mul_nonneg (Real.log_nonneg (show 1 ≤ 2*x X by linarith))
      (show 0 ≤ Real.log 2 - 1/2 by linarith)]
  have h := (hnat.trans (div_le_div_of_nonneg_right hlog (by linarith))).trans hle
  push_cast
  unfold L
  linarith only [h]
lemma set_dirBlock_bound {X Z d : ℕ} {C : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hX : 3 ≤ X) (hZ : 1 ≤ Z) (hZX : Z ≤ X)
    (hd : 1 ≤ d) (hdprod : Z*d ≤ X) (hC : 0 < C)
    (hstep : ∀ H : ℕ, 1 ≤ H → d*H ≤ X →
      (∫ α, ‖stepError X d α * negativeBlock H ((d : ℝ)*α)‖ ^ 2 ∂haar) ≤ C*x X*H*L X^4)
    (hshell : ∀ α ∈ S, ‖F X α‖ ≤ 2 * ‖stepError X d α‖) :
    (∫ α in S, ‖F X α‖ ^ 2 * ‖dirBlock Z ((d : ℝ)*α)‖ ∂haar) ≤ 1024*C*x X*L X^5 := by
  let K := Nat.log 2 Z
  let T (k : ℕ) := stepSet d (width k)
  let v (α : ℝ) := ‖F X α‖ ^ 2
  let G (k : ℕ) := (T k).indicator (fun α => 2 * (2 : ℝ)^k * v α)
  have hv : Continuous v := (continuous_F X).norm.pow 2
  have hint (k : ℕ) : Integrable (G k) (haar.restrict S) :=
    (integrable_haar_restrict (continuous_const.mul hv) _).indicator (measurableSet_stepSet _ _)
  have hdX : d ≤ X := (Nat.le_mul_of_pos_left _ hZ).trans hdprod
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hdt (k : ℕ) (hk : k ∈ range (K+1)) : (d : ℝ) / x X ≤ width k := by
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk').trans
      (Nat.pow_log_le_self 2 (by omega : Z ≠ 0))
    have hpow' : (2 : ℝ)^k ≤ (Z : ℝ) := by exact_mod_cast hpow
    have hmul : (Z : ℝ) * d ≤ x X := by unfold x; exact_mod_cast hdprod
    have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
    calc
      _ ≤ 1 / (Z : ℝ) := by
        apply (div_le_div_iff₀ hx hZr).2
        linarith only [hmul]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow'
  calc
    _ ≤ ∫ α in S, ∑ k ∈ range (K+1), G k α ∂haar := by
      refine integral_mono (integrable_haar_restrict (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_stepError; have contAux1 := @Goldbach.LinnikMass.continuous_negativeBlock; have contAux2 := @Goldbach.LinnikMass.continuous_F; have contAux3 := @Goldbach.LinnikMass.continuous_dirBlock; fun_prop))) _)
        (integrable_finsetSum _ (fun k _ => hint k)) fun α => ?_
      have hy := mul_le_mul_of_nonneg_left (dirBlock_dyadic_bound Z ((d : ℝ)*α)) (sq_nonneg ‖F X α‖)
      refine hy.trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : α ∈ T k
      · have ht : torusDist ((d : ℝ)*α) ≤ width k := h
        dsimp only [G, v]
        rw [if_pos ht, Set.indicator_of_mem h, mul_comm]
      · have ht : ¬ torusDist ((d : ℝ)*α) ≤ width k := h
        dsimp only [G]
        rw [if_neg ht, Set.indicator_of_notMem h, mul_zero]
    _ = ∑ k ∈ range (K+1), 2 * (2 : ℝ)^k * mass (S ∩ T k) (F X) := by
      rw [integral_finsetSum _ (fun k _ => hint k)]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [G]
      rw [integral_indicator (measurableSet_stepSet _ _), Measure.restrict_restrict
        (measurableSet_stepSet _ _), Set.inter_comm, integral_const_mul]
      rfl
    _ ≤ ∑ _k ∈ range (K+1), 512*C*x X*L X^4 := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ ≤ 2*(2 : ℝ)^k * (256*C*x X*L X^4*width k) :=
          mul_le_mul_of_nonneg_left
            (cutoff_mass_bound hSm hX hd hdX (hdt k hk) hC hstep hshell) (by positivity)
        _ = _ := by unfold width; field_simp; ring
    _ = ((K+1 : ℕ) : ℝ) * (512*C*x X*L X^4) := by rw [sum_const, nsmul_eq_mul, card_range]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (log_levels_le hX hZ hZX)
        (show 0 ≤ 512*C*x X*L X^4 by positivity)
      nlinarith only [h]
end
end Goldbach.Linnik4Mass
end

section
namespace Goldbach.Linnik4Mass
open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Classical
noncomputable section
def IntegratedRowGen (V : ℕ → Set ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (M Z : ℕ) (ρ : Coeff),
    2 ≤ M → 1 ≤ Z → Z ≤ X → supported ρ X → (∀ α, (poly ρ α).im = 0) →
    (∫ α in shellOf V X, ‖F X α‖^2 * |row M Z ρ α - (Z : ℝ)^2*(ρ 0).re| ∂haar) ≤
      x X ^ (1+loss) * wiener ρ
theorem integrated_row_gen_of {V : ℕ → Set ℝ} (hVm : ∀ X, MeasurableSet (V X))
    (hBad : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε))
    (hGRH : DirichletLZerosOnLine) : IntegratedRowGen V := by
  obtain ⟨C, hC, hstep⟩ := lk_step_variance_of hGRH
  obtain ⟨Xd, _, hdiv⟩ := sr_divisor_budget_of (loss/2) (by norm_num [loss, slack])
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Xd, shell_gen_of hVm hBad hGRH,
    eventually_log_le (1024*C) (loss/2) 5 (by norm_num [loss, slack])] with
    X hX hXd hshell hlog M Z ρ _ hZ hZX hs hReal
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  let weight (α : ℝ) := ‖F X α‖ ^ 2
  let v (D : ℤ) (n' : ℕ) (α : ℝ) := ‖dirBlock Z (((D.natAbs / n' : ℕ) : ℝ)*α)‖
  let A := ρ.support.erase 0
  have hweight : Continuous weight := (continuous_F X).norm.pow 2
  have hv (D : ℤ) (n' : ℕ) : Continuous (v D n') := by unfold v; (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_dirBlock; have contAux1 := @Goldbach.LinnikMass.continuous_rowKernel; have contAux2 := @Goldbach.LinnikMass.continuous_F; fun_prop))
  have hrow := continuous_row M Z ρ hReal
  have hlog₀ : (1024*C)*L X^5 ≤ x X ^ (loss/2) := by
    simpa only [abs_of_pos (show 0 < 1024*C by positivity)] using hlog
  have hdir (D : ℤ) (hD : D ∈ A) (n' : ℕ) (hn' : n' ∈ rowDivisors Z D) :
      (∫ α in shellOf V X, weight α * v D n' α ∂haar) ≤ 1024*C*x X*L X^5 := by
    obtain ⟨hD₀, hDρ⟩ := mem_erase.mp hD
    obtain ⟨hn'Z, hdiv'⟩ := mem_filter.mp hn'
    have hn'₀ : 0 < n' := hZ.trans (mem_Ico.mp hn'Z).1
    have hD₁ : 0 < D.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD₀)
    let d := D.natAbs / n'
    have hd : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hD₁ hdiv') hn'₀
    have hprod : Z*d ≤ X := calc
      _ ≤ n'*d := Nat.mul_le_mul_right d (mem_Ico.mp hn'Z).1
      _ = D.natAbs := by rw [mul_comm, Nat.div_mul_cancel hdiv']
      _ ≤ X := hs D hDρ
    have hdX : d ≤ X := (Nat.le_mul_of_pos_left _ hZ).trans hprod
    exact set_dirBlock_bound hshell.1 hX hZ hZX hd hprod hC (hstep X d · hX hd)
      fun α hα => hshell.2.2 α hα d hd hdX
  have hsum (D : ℤ) (hD : D ∈ A) :
      (∑ n' ∈ rowDivisors Z D, ∫ α in shellOf V X, weight α * v D n' α ∂haar) ≤
        x X ^ (1+loss) := by
    obtain ⟨hD₀, hDρ⟩ := mem_erase.mp hD
    have hD₁ : 0 < D.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD₀)
    have hD₄ : D.natAbs ≤ 4*X := by have := hs D hDρ; omega
    have hsub : rowDivisors Z D ⊆ D.natAbs.divisors := fun n' hn' =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hn').2, hD₁.ne'⟩
    have hcard : ((rowDivisors Z D).card : ℝ) ≤ x X ^ (loss/2) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hdiv X hXd D.natAbs hD₁ hD₄)
    calc
      _ ≤ ∑ _n' ∈ rowDivisors Z D, 1024*C*x X*L X^5 :=
        sum_le_sum fun n' hn' => hdir D hD n' hn'
      _ = ((rowDivisors Z D).card : ℝ) * (1024*C*x X*L X^5) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ x X ^ (loss/2) * (x X * x X ^ (loss/2)) := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        calc
          1024*C*x X*L X^5 = x X * ((1024*C)*L X^5) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog₀ hx.le
      _ = x X ^ (loss/2) * (x X ^ (1 : ℝ) * x X ^ (loss/2)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  calc
    _ ≤ ∫ α in shellOf V X, ∑ D ∈ A, ‖ρ D‖ *
          ∑ n' ∈ rowDivisors Z D, weight α * v D n' α ∂haar := by
      apply integral_mono (integrable_haar_restrict (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_dirBlock; have contAux1 := @Goldbach.LinnikMass.continuous_rowKernel; have contAux2 := @Goldbach.LinnikMass.continuous_F; fun_prop))) _)
        (integrable_haar_restrict (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_dirBlock; have contAux1 := @Goldbach.LinnikMass.continuous_rowKernel; have contAux2 := @Goldbach.LinnikMass.continuous_F; fun_prop))) _)
      intro α
      have he :
          weight α * (∑ D ∈ A, ‖ρ D‖ * ∑ n' ∈ rowDivisors Z D, v D n' α) =
            ∑ D ∈ A, ‖ρ D‖ * ∑ n' ∈ rowDivisors Z D, weight α * v D n' α := by
        simp only [mul_sum]
        refine sum_congr rfl fun D _ => sum_congr rfl fun n' _ => ?_
        ring
      exact (mul_le_mul_of_nonneg_left (row_majorized_by_divisors M Z ρ hZ hReal α)
        (sq_nonneg _)).trans_eq he
    _ = ∑ D ∈ A, ‖ρ D‖ *
          ∑ n' ∈ rowDivisors Z D, ∫ α in shellOf V X, weight α * v D n' α ∂haar := by
      rw [integral_finsetSum _ (fun _ _ => integrable_haar_restrict (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_dirBlock; have contAux1 := @Goldbach.LinnikMass.continuous_rowKernel; have contAux2 := @Goldbach.LinnikMass.continuous_F; fun_prop))) _)]
      refine sum_congr rfl fun D _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => integrable_haar_restrict (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_dirBlock; have contAux1 := @Goldbach.LinnikMass.continuous_rowKernel; have contAux2 := @Goldbach.LinnikMass.continuous_F; fun_prop))) _)]
    _ ≤ ∑ D ∈ A, ‖ρ D‖ * x X ^ (1+loss) :=
      sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (hsum D hD) (norm_nonneg _)
    _ ≤ x X ^ (1+loss) * wiener ρ := by
      rw [← sum_mul, wiener, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun D _ _ => norm_nonneg (ρ D)) (by positivity)
end
end Goldbach.Linnik4Mass
end

section
namespace Goldbach
open Finset Filter Linnik LinnikMass Linnik4Mass MeasureTheory
open Linnik4 (RowMajorant)
open scoped Classical
noncomputable section
private lemma high_row_mass {V : ℕ → Set ℝ} {X M Z : ℕ} (hVX : MeasurableSet (V X))
    (hX : 3 ≤ X) (hZ : 1 ≤ Z) (ρ : Coeff)
    (hReal : ∀ α, (poly ρ α).im = 0) (hdiag : (Z : ℝ)*(ρ 0).re ≤ theta X / 2)
    (hint : (∫ α in shellOf V X, ‖F X α‖^2 * |row M Z ρ α - (Z : ℝ)^2*(ρ 0).re| ∂haar) ≤
      x X ^ (1+loss) * wiener ρ) :
    mass (shellOf V X ∩ {α | theta X * Z ≤ row M Z ρ α}) (F X) ≤
      2 * x X ^ (1+loss) * (wiener ρ / Z) * x X ^ slack := by
  let E := shellOf V X ∩ {α | theta X * Z ≤ row M Z ρ α}
  let D := (Z : ℝ)^2*(ρ 0).re
  let c := theta X * Z / 2
  have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hθ : 0 < theta X := Real.rpow_pos_of_pos hx _
  have hc : 0 < c := by unfold c; positivity
  have hE : MeasurableSet E :=
    (measurableSet_shellOf hVX).inter
      (isClosed_le continuous_const (continuous_row M Z ρ hReal)).measurableSet
  have hrow (α : ℝ) (hα : α ∈ E) : c ≤ |row M Z ρ α - D| := by
    have hl : theta X * Z ≤ row M Z ρ α := hα.2
    have hdiag' := mul_le_mul_of_nonneg_left hdiag hZr.le
    have hle : c ≤ row M Z ρ α - D := by
      dsimp only [D, c]
      nlinarith only [hl, hdiag']
    exact hle.trans (le_abs_self _)
  have hf : Continuous (fun α => ‖F X α‖ ^ 2) := (continuous_F X).norm.pow 2
  have hr := (continuous_row M Z ρ hReal).sub (continuous_const (y := D))
  have hmul : mass E (F X) * c ≤ x X ^ (1+loss) * wiener ρ := by
    calc
      _ = ∫ α in E, ‖F X α‖^2 * c ∂haar := by rw [integral_mul_const]; rfl
      _ ≤ ∫ α in E, ‖F X α‖^2 * |row M Z ρ α - D| ∂haar :=
        integral_mono_ae (integrable_haar_restrict (hf.mul continuous_const) E)
          (integrable_haar_restrict (hf.mul hr.abs) E)
          ((ae_restrict_mem hE).mono (fun α hα => mul_le_mul_of_nonneg_left (hrow α hα) (sq_nonneg _)))
      _ ≤ ∫ α in shellOf V X, ‖F X α‖^2 * |row M Z ρ α - D| ∂haar :=
        integral_mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
          (Eventually.of_forall fun _ => by positivity) (integrable_haar_restrict (hf.mul hr.abs) _)
      _ ≤ _ := hint
  calc
    _ ≤ (x X ^ (1+loss) * wiener ρ) / c := (le_div_iff₀ hc).2 hmul
    _ = _ := by
      dsimp only [c, theta]
      rw [Real.rpow_neg hx.le]
      field_simp
theorem lk4_mass_gen_of : lk4_mass_gen := by
  intro V hV hBad hRow hGRH
  have hCutoff : lk_cutoff := Linnik.Deviation.cutoff_certificate
  have hVm : ∀ X, MeasurableSet (V X) := fun X => (hV X).1
  obtain ⟨C,hC,hMajor⟩ := hRow
  let κ := (3*rate-1)*shortMin/2
  refine ⟨21, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3, shell_gen_of hVm hBad hGRH, boxes_gen_of hVm hBad hGRH,
    integrated_row_gen_of hVm hBad hGRH, cutoff_for_rows hCutoff, hMajor,
    eventually_log_le (4*C) slack 1 (by norm_num [slack])] with
      X hX hShell hBoxes hIntegrated hCut hRowAt hlog
  obtain ⟨hShellMeas, hDiscard, _⟩ := hShell
  obtain ⟨n,T,hn,hT,hResidual⟩ := hBoxes
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  choose ρ hReal hCoeff hDom hSupp hDiag hWiener using fun i : Fin n =>
    hRowAt (T i).N (hT i).2.2.2.1
  have hSupport (i : Fin n) : supported (ρ i) X :=
    fun k hk => (hSupp i k hk).trans hCut.1
  have hBudget : C * (ell (Y X) : ℝ) ≤ x X ^ slack / 2 := by
    have h := mul_le_mul_of_nonneg_left hCut.2 hC.le
    have hb : 4*C*L X ≤ x X ^ slack := by simpa [abs_of_pos (show 0 < 4*C by positivity)] using hlog
    linarith only [h, hb]
  have hSidePow (i : Fin n) (t : ℝ) (ht : t ≤ 0) :
      ((T i).N : ℝ)^t ≤ x X ^ (shortMin*t) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx₀ _) (hT i).2.2.2.1.1 ht).trans_eq
      (Real.rpow_mul hx₀.le _ _).symm
  have hDiagSmall (i : Fin n) : ((T i).N : ℝ)*((ρ i) 0).re ≤ theta X/2 := by
    let β := -shortMin*(3*rate-1)
    have hpow : ((T i).N : ℝ)^(-(3*rate-1)) ≤ x X ^ β := by
      convert hSidePow i (-(3*rate-1)) (by norm_num [rate]) using 1
      dsimp [β]
      ring_nf
    calc
      _ ≤ C * (ell (Y X) : ℝ) * ((T i).N : ℝ)^(-(3*rate-1)) := hDiag i
      _ ≤ (x X ^ slack / 2) * x X ^ β :=
        mul_le_mul hBudget hpow (by positivity) (by positivity)
      _ = x X ^ (slack+β) / 2 := by rw [div_mul_eq_mul_div, ← Real.rpow_add hx₀]
      _ ≤ _ := by
        unfold theta
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx
          (by norm_num [β, shortMin, shortMax, rate, slack])) (by norm_num)
  have hWienerSmall (i : Fin n) :
      wiener (ρ i) / (T i).N ≤ x X ^ (slack-κ) := by
    have hpow : ((T i).N : ℝ)^(-(3*rate-1)/2) ≤ x X ^ (-κ) := by
      convert hSidePow i (-(3*rate-1)/2) (by norm_num [rate]) using 1
      dsimp [κ]
      ring_nf
    have hB : C * (ell (Y X) : ℝ) ≤ x X ^ slack := by
      linarith only [hBudget, Real.rpow_nonneg hx₀.le slack]
    calc
      _ ≤ C * (ell (Y X) : ℝ) * ((T i).N : ℝ)^(-(3*rate-1)/2) := hWiener i
      _ ≤ x X ^ slack * x X ^ (-κ) := mul_le_mul hB hpow (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀, sub_eq_add_neg]
  let E (i : Fin n) := shellOf V X ∩ {α | theta X * (T i).N ≤ row (T i).M (T i).N (ρ i) α}
  let U := ⋃ i, E i
  let W := shellOf V X \ U
  have hE (i : Fin n) : MeasurableSet (E i) := hShellMeas.inter
    (isClosed_le continuous_const (continuous_row _ _ _ (hReal i))).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  have hUshell : U ⊆ shellOf V X := Set.iUnion_subset fun _ => Set.inter_subset_left
  have hW : MeasurableSet W := hShellMeas.diff hU
  have hWc : W ⊆ circle := Set.sdiff_subset.trans ((shellOf_subset V X).trans (hV X).2)
  have hHigh (i : Fin n) : mass (E i) (F X) ≤ 2 * x X ^ (1-saving-loss) := by
    obtain ⟨hM, hZ, _⟩ := hT i
    calc
      _ ≤ 2 * x X ^ (1+loss) * (wiener (ρ i) / (T i).N) * x X ^ slack :=
        high_row_mass (hVm X) hX hZ _ (hReal i) (hDiagSmall i)
          (hIntegrated (T i).M (T i).N (ρ i) hM hZ (side_le_X (hT i)) (hSupport i) (hReal i))
      _ ≤ 2 * x X ^ (1+loss) * x X ^ (slack-κ) * x X ^ slack := by gcongr; exact hWienerSmall i
      _ = 2 * x X ^ (1+loss+2*slack-κ) := by
        rw [mul_assoc 2, mul_assoc 2, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by norm_num [κ, shortMin, shortMax, rate, slack, saving, loss])) (by norm_num)
  have hHighMass : mass U (F X) ≤ 2 * x X ^ (1-saving) := by
    calc
      _ ≤ ∑ i, mass (E i) (F X) := mass_iUnion_le E hE _ (continuous_F X)
      _ ≤ ∑ _i : Fin n, 2 * x X ^ (1-saving-loss) := sum_le_sum fun i _ => hHigh i
      _ = (n : ℝ) * (2 * x X ^ (1-saving-loss)) := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      _ ≤ x X ^ loss * (2 * x X ^ (1-saving-loss)) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hx₀]; congr 2; ring
  have hLowPiece (i : Fin n) : mass W (T i).val ≤ 8 * x X ^ (1-slack+6*loss) := by
    refine low_row_piece_mass hX (hT i) hW hWc (ρ i) (hCoeff i) fun α hα => ?_
    exact ⟨hDom i α (shellOf_subset V X hα.1),
      le_of_not_ge fun hrow => hα.2 (Set.mem_iUnion.mpr ⟨i, hα.1, hrow⟩)⟩
  have hSum : mass W (fun α => ∑ i, (T i).val α) ≤ 8 * x X ^ (1-slack+8*loss) := by
    have hcount : (∑ _i : Fin n, (1 : ℝ)) ≤ x X ^ loss := by
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hn
    calc
      _ ≤ (x X ^ loss)^2 * (8 * x X ^ (1-slack+6*loss)) := by
        simpa only [Complex.ofReal_one, one_mul] using
          mass_weighted_sum_le univ (fun _ : Fin n => 1) (fun i => (T i).val) W
            (fun _ _ => zero_le_one) (fun i => continuous_piece (T i)) hcount (by positivity)
            (fun i _ => hLowPiece i)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx₀.le, mul_left_comm, ← Real.rpow_add hx₀]
        congr 2
        push_cast
        ring
  have hLowMass : mass W (F X) ≤ 18 * x X ^ (1-saving) := by
    have hsplit : F X = fun α => residual X T α + ∑ i, (T i).val α := by
      funext α
      rw [residual, sub_add_cancel]
    have hb := mass_add_le W (residual X T) (fun α => ∑ i, (T i).val α)
      (continuous_residual X T) (by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_piece; fun_prop)))
    rw [← hsplit] at hb
    have hres := (mass_mono (Set.sdiff_subset : W ⊆ shellOf V X) (continuous_residual X T)).trans
      hResidual
    have ht₁ := Real.rpow_le_rpow_of_exponent_le hx
      (show 1-slack ≤ 1-saving by norm_num [slack, saving])
    have ht₂ := Real.rpow_le_rpow_of_exponent_le hx
      (show 1-slack+8*loss ≤ 1-saving by norm_num [slack, saving, loss])
    linarith only [hb, hres, hSum, ht₁, ht₂]
  have hsplit := mass_partition hShellMeas (shellOf_subset V X) (continuous_F X)
  have hsplit' := mass_partition hU hUshell (continuous_F X)
  have ht := Real.rpow_le_rpow_of_exponent_le hx
    (show 1-slack/2 ≤ 1-saving by norm_num [slack, saving])
  linarith only [hsplit, hsplit', hHighMass, hLowMass, hDiscard, ht]
end
end Goldbach
end

section
namespace Goldbach.Linnik4.Win
open Finset MeasureTheory Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical
noncomputable section
local instance : IsProbabilityMeasure haar := haarProbability
local instance : IsProbabilityMeasure haar₂ := haar₂Probability
structure TSet (B : Set (ℝ × ℝ)) : Prop where
  meas : MeasurableSet B
  perFst : ∀ z t : ℝ, (t + 1, z) ∈ B ↔ (t, z) ∈ B
  perSnd : ∀ z t : ℝ, (z, t + 1) ∈ B ↔ (z, t) ∈ B
def ind (B : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := if y ∈ B then 1 else 0
theorem ind_measurable {B : Set (ℝ × ℝ)} (hB : TSet B) : Measurable (ind B) :=
  measurable_const.ite hB.meas measurable_const
theorem ind_bounds (B : Set (ℝ × ℝ)) (y : ℝ × ℝ) : 0 ≤ ind B y ∧ ind B y ≤ 1 := by
  unfold ind
  split <;> norm_num
theorem ind_periodic_fst {B : Set (ℝ × ℝ)} (hB : TSet B) (z : ℝ) :
    Function.Periodic (fun t => ind B (t, z)) 1 := by
  intro t
  simp only [ind, hB.perFst z t]
theorem ind_periodic_snd {B : Set (ℝ × ℝ)} (hB : TSet B) (z : ℝ) :
    Function.Periodic (fun t => ind B (z, t)) 1 := by
  intro t
  simp only [ind, hB.perSnd z t]
def cint (B : Set (ℝ × ℝ)) (i j : ℕ) (y t : ℝ × ℝ) : ℝ := ind B (y - t) * kernelProduct i j t
def smooth (B : Set (ℝ × ℝ)) (i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  convolutionWeight * ∫ t, cint B i j y t ∂haar₂
def smoothCoeff (B : Set (ℝ × ℝ)) (i j : ℕ) (k l : ℤ) : ℂ :=
  ∫ y, (smooth B i j y : ℂ) * e (-(k : ℝ)*y.1 - (l : ℝ)*y.2) ∂haar₂
theorem cint_bounds (B : Set (ℝ × ℝ)) (i j : ℕ) (y t : ℝ × ℝ) :
    0 ≤ cint B i j y t ∧ cint B i j y t ≤ kernelProduct i j t := by
  have h := ind_bounds B (y - t)
  have hk := (kernelProduct_bounds i j t).1
  exact ⟨mul_nonneg h.1 hk, (mul_le_mul_of_nonneg_right h.2 hk).trans_eq (one_mul _)⟩
theorem cint_integrable {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (cint B i j y) μ := by
  have hm : Measurable (cint B i j y) :=
    ((ind_measurable hB).comp (measurable_const.sub measurable_id)).mul
      (continuous_kernelProduct i j).measurable
  apply integrable_bounded hm.aestronglyMeasurable
  intro t
  rw [Real.norm_of_nonneg (cint_bounds B i j y t).1]
  exact (cint_bounds B i j y t).2.trans (kernelProduct_bounds i j t).2
theorem smooth_bounds {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    0 ≤ smooth B i j y ∧ smooth B i j y ≤ convolutionWeight := by
  unfold smooth
  constructor
  · exact mul_nonneg convolutionWeight_pos.le
      (integral_nonneg fun t => (cint_bounds B i j y t).1)
  · have hK : Integrable (kernelProduct i j) haar₂ := by
      apply integrable_bounded (continuous_kernelProduct i j).aestronglyMeasurable
      intro t
      rw [Real.norm_of_nonneg (kernelProduct_bounds i j t).1]
      exact (kernelProduct_bounds i j t).2
    have hmass : ∫ t, kernelProduct i j t ∂haar₂ = 1 := by
      simp [haar₂, kernelProduct, integral_prod_mul, integral_fejer_haar]
    have h := integral_mono (cint_integrable hB i j y haar₂) hK
      (fun t => (cint_bounds B i j y t).2)
    rw [hmass] at h
    simpa using mul_le_mul_of_nonneg_left h convolutionWeight_pos.le
private lemma smooth_reflect {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    smooth B i j y = convolutionWeight *
      ∫ t, ind B t * kernelProduct i j (y - t) ∂haar₂ := by
  let f (t : ℝ × ℝ) : ℝ := ind B t * kernelProduct i j (y - t)
  have h₁ (z : ℝ) : Function.Periodic (fun t => f (t, z)) 1 := by
    intro t
    change ind B (t + 1, z) *
      (fejerKernel (2^i) (y.1 - (t + 1)) * fejerKernel (2^j) (y.2 - z)) = f (t, z)
    have h := ind_periodic_fst hB z t
    change ind B (t + 1, z) = ind B (t, z) at h
    rw [h, show y.1 - (t + 1) = (y.1 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have h₂ (z : ℝ) : Function.Periodic (fun t => f (z, t)) 1 := by
    intro t
    change ind B (z, t + 1) *
      (fejerKernel (2^i) (y.1 - z) * fejerKernel (2^j) (y.2 - (t + 1))) = f (z, t)
    have h := ind_periodic_snd hB z t
    change ind B (z, t + 1) = ind B (z, t) at h
    rw [h, show y.2 - (t + 1) = (y.2 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have hf : Integrable f haar₂ := by
    have hm : Measurable f :=
      (ind_measurable hB).mul ((continuous_kernelProduct i j).measurable.comp
        (measurable_const.sub measurable_id))
    apply integrable_bounded hm.aestronglyMeasurable
    intro t
    simp only [f, norm_mul, Real.norm_of_nonneg (ind_bounds B t).1,
      Real.norm_of_nonneg (kernelProduct_bounds i j (y - t)).1]
    exact (mul_le_mul_of_nonneg_right (ind_bounds B t).2
      (kernelProduct_bounds i j (y - t)).1).trans (by simpa using (kernelProduct_bounds i j (y - t)).2)
  have heq : (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) = cint B i j y := by
    funext t
    change f (y - t) = cint B i j y t
    simp [f, cint, sub_sub_cancel]
  have hg : Integrable (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) haar₂ :=
    heq.symm ▸ cint_integrable hB i j y haar₂
  have hint := integral_haar₂_reflect y h₁ h₂ hf hg
  rw [heq] at hint
  unfold smooth
  rw [hint]
private lemma continuous_character (p : ℤ × ℤ) : Continuous (character p) :=
  continuous_e.comp ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))
private lemma norm_character (p : ℤ × ℤ) (y : ℝ × ℝ) : ‖character p y‖ = 1 :=
  Exc.norm_e _
private lemma character_sub (p : ℤ × ℤ) (y t : ℝ × ℝ) :
    character p (y - t) = character p y * (starRingEnd ℂ) (character p t) := by
  rw [character, character, character, Fourier.conj_e, ← Fourier.e_add]
  congr 1
  change (p.1 : ℝ) * (y.1 - t.1) + (p.2 : ℝ) * (y.2 - t.2) = _
  ring
private lemma integral_character (p : ℤ × ℤ) :
    (∫ y, character p y ∂haar₂) = if p = (0, 0) then 1 else 0 := by
  rcases p with ⟨k, n⟩
  simp only [character, Fourier.e_add, haar₂, Prod.mk.injEq]
  rw [integral_prod_mul (fun t : ℝ => e ((k : ℝ) * t)) (fun t : ℝ => e ((n : ℝ) * t)),
    integral_e_haar, integral_e_haar]
  by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn]
private lemma character_orthogonal (p q : ℤ × ℤ) :
    (∫ y, character p y * (starRingEnd ℂ) (character q y) ∂haar₂) =
      if p = q then 1 else 0 := by
  have h (y : ℝ × ℝ) : character p y * (starRingEnd ℂ) (character q y) =
      character (p.1 - q.1, p.2 - q.2) y := by
    simp only [character, Fourier.conj_e, ← Fourier.e_add, Int.cast_sub]
    congr 1
    ring
  simp [h, integral_character, sub_eq_zero, Prod.ext_iff]
private def kernelWeight (i j : ℕ) (p : ℤ × ℤ) : ℝ :=
  fejerW (2^i) p.1 * fejerW (2^j) p.2
private lemma kernelProduct_fourier (i j : ℕ) (t : ℝ × ℝ) :
    (kernelProduct i j t : ℂ) =
      ∑ p ∈ band i ×ˢ band j, (kernelWeight i j p : ℂ) * character p t := by
  rw [kernelProduct, Complex.ofReal_mul, fejer_fourier, fejer_fourier, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
  simp only [kernelWeight, character, Fourier.e_add, Complex.ofReal_mul]
  ring
private def indicatorCoeff (B : Set (ℝ × ℝ)) (p : ℤ × ℤ) : ℂ :=
  ∫ t, (ind B t : ℂ) * (starRingEnd ℂ) (character p t) ∂haar₂
private lemma indicatorCoeff_integrable {B : Set (ℝ × ℝ)} (hB : TSet B) (p : ℤ × ℤ) :
    Integrable (fun t => (ind B t : ℂ) * (starRingEnd ℂ) (character p t)) haar₂ := by
  have hm : Measurable (fun t => (ind B t : ℂ) * (starRingEnd ℂ) (character p t)) :=
    (Complex.continuous_ofReal.measurable.comp (ind_measurable hB)).mul
      (Complex.continuous_conj.comp (continuous_character p)).measurable
  apply integrable_bounded hm.aestronglyMeasurable (C := 1)
  intro t
  simpa [norm_mul, norm_character, Real.norm_of_nonneg (ind_bounds B t).1]
    using (ind_bounds B t).2
private def weightedCoeff (B : Set (ℝ × ℝ)) (i j : ℕ) (p : ℤ × ℤ) : ℂ :=
  ((convolutionWeight * kernelWeight i j p : ℝ) : ℂ) * indicatorCoeff B p
private lemma smooth_eq_weighted_sum {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) = ∑ p ∈ band i ×ˢ band j, weightedCoeff B i j p * character p y := by
  rw [smooth_reflect hB, Complex.ofReal_mul, ← integral_complex_ofReal]
  let c (p : ℤ × ℤ) : ℂ := (kernelWeight i j p : ℂ) * character p y
  have h (t : ℝ × ℝ) : ((ind B t * kernelProduct i j (y - t) : ℝ) : ℂ) =
      ∑ p ∈ band i ×ˢ band j, c p * ((ind B t : ℂ) * (starRingEnd ℂ) (character p t)) := by
    rw [Complex.ofReal_mul, kernelProduct_fourier, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [character_sub]
    unfold c
    ring
  simp only [h, integral_finsetSum (band i ×ˢ band j)
    (fun p _ => (indicatorCoeff_integrable hB p).const_mul (c p)), integral_const_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [c, weightedCoeff, indicatorCoeff, Complex.ofReal_mul]
  ring
private lemma smoothCoeff_character (B : Set (ℝ × ℝ)) (i j : ℕ) (p : ℤ × ℤ) :
    smoothCoeff B i j p.1 p.2 =
      ∫ y, (smooth B i j y : ℂ) * (starRingEnd ℂ) (character p y) ∂haar₂ := by
  unfold smoothCoeff
  apply integral_congr_ae
  filter_upwards [] with y
  rw [character, Fourier.conj_e]
  congr 2
  ring
private lemma smoothCoeff_eq_weighted {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ band i ×ˢ band j) :
    smoothCoeff B i j p.1 p.2 = weightedCoeff B i j p := by
  rw [smoothCoeff_character]
  simp only [smooth_eq_weighted_sum hB, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, character_orthogonal]
    rw [sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hqp
      simp [hqp]
  · intro q _
    have hc : Continuous (fun y => weightedCoeff B i j q *
        (character q y * (starRingEnd ℂ) (character p y))) :=
      continuous_const.mul ((continuous_character q).mul
        (Complex.continuous_conj.comp (continuous_character p)))
    apply integrable_bounded hc.aestronglyMeasurable (C := ‖weightedCoeff B i j q‖)
    intro y
    simp [norm_character]
private lemma smooth_fourier_product {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) =
      ∑ p ∈ band i ×ˢ band j, smoothCoeff B i j p.1 p.2 * character p y := by
  rw [smooth_eq_weighted_sum hB]
  exact sum_congr rfl fun p hp => by rw [smoothCoeff_eq_weighted hB i j p hp]
theorem smooth_fourier {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      smoothCoeff B i j k n * e ((k : ℝ)*y.1 + (n : ℝ)*y.2) := by
  simpa only [sum_product, character] using smooth_fourier_product hB i j y
theorem smooth_integral (B : Set (ℝ × ℝ)) (i j : ℕ) :
    (∫ y, smooth B i j y ∂haar₂) = (smoothCoeff B i j 0 0).re := by
  simp [smoothCoeff, e_zero, integral_complex_ofReal]
theorem smoothCoeff_zero {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (smoothCoeff B i j 0 0).re = convolutionWeight * haar₂.real B := by
  have hp : ((0, 0) : ℤ × ℤ) ∈ band i ×ˢ band j := mem_product.mpr ⟨band_zero i, band_zero j⟩
  have h := smoothCoeff_eq_weighted hB i j (0, 0) hp
  change smoothCoeff B i j 0 0 = weightedCoeff B i j (0, 0) at h
  have hI : (∫ t, ind B t ∂haar₂) = haar₂.real B :=
    integral_indicator_one hB.meas
  rw [h]
  simp [weightedCoeff, kernelWeight, fejerW, indicatorCoeff, character, e_zero,
    integral_complex_ofReal, hI, ← Complex.ofReal_mul]
theorem continuous_smooth {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    Continuous (smooth B i j) := by
  have h (t : ℝ × ℝ) : smooth B i j t =
      (∑ p ∈ band i ×ˢ band j, smoothCoeff B i j p.1 p.2 * character p t).re := by
    rw [← smooth_fourier_product hB, Complex.ofReal_re]
  rw [funext h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_character p))
theorem smooth_parseval {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (∫ y, smooth B i j y ^ 2 ∂haar₂) = ∑ p ∈ band i ×ˢ band j, ‖smoothCoeff B i j p.1 p.2‖ ^ 2 := by
  let a (p : ℤ × ℤ) := smoothCoeff B i j p.1 p.2
  let f (y : ℝ × ℝ) : ℂ := smooth B i j y
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_smooth hB i j)
  have hcoeff (p : ℤ × ℤ) :
      (∫ y, f y * character p y ∂haar₂) = (starRingEnd ℂ) (a p) := by
    change _ = (starRingEnd ℂ) (smoothCoeff B i j p.1 p.2)
    rw [smoothCoeff_character]
    simpa [f, map_mul] using
      (integral_conj (f := fun y => f y * (starRingEnd ℂ) (character p y)))
  have hf (y : ℝ × ℝ) : f y * f y =
      ∑ p ∈ band i ×ˢ band j, a p * (f y * character p y) := by
    have hy : f y = ∑ p ∈ band i ×ˢ band j, a p * character p y := smooth_fourier_product hB i j y
    conv_lhs => arg 2; rw [hy]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [a]; ring
  have hint (p : ℤ × ℤ) : Integrable (fun y => a p * (f y * character p y)) haar₂ := by
    have hp : Continuous (fun y => a p * (f y * character p y)) :=
      continuous_const.mul (hc.mul (continuous_character p))
    apply integrable_bounded hp.aestronglyMeasurable (C := ‖a p‖ * convolutionWeight)
    intro y
    simp only [norm_mul, norm_character, mul_one, f, Complex.norm_real,
      Real.norm_of_nonneg (smooth_bounds hB i j y).1]
    exact mul_le_mul_of_nonneg_left (smooth_bounds hB i j y).2 (norm_nonneg _)
  have hsq (y : ℝ × ℝ) : ((smooth B i j y ^ 2 : ℝ) : ℂ) = f y * f y := by
    simp [f, pow_two]
  calc
    (∫ y, smooth B i j y ^ 2 ∂haar₂) = (∫ y, f y * f y ∂haar₂).re := by
      simp_rw [← hsq, integral_complex_ofReal, Complex.ofReal_re]
    _ = (∑ p ∈ band i ×ˢ band j, a p * (starRingEnd ℂ) (a p)).re := by
      simp_rw [hf, integral_finsetSum (band i ×ˢ band j) (fun p _ => hint p), integral_const_mul,
        hcoeff]
    _ = _ := by simp [a, Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow]
private lemma cint_periodic_fst {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => cint B i j y (t, z)) 1 := by
  intro t
  have hB' : ind B ((y.1 - t) - 1, y.2 - z) = ind B (y.1 - t, y.2 - z) :=
    (ind_periodic_fst hB (y.2 - z)).sub_eq (y.1 - t)
  have hK : fejerKernel (2^i) (t + 1) = fejerKernel (2^i) t := fejer_periodic _ t
  change ind B (y.1 - (t + 1), y.2 - z) *
    (fejerKernel (2^i) (t + 1) * fejerKernel (2^j) z) =
      ind B (y.1 - t, y.2 - z) * (fejerKernel (2^i) t * fejerKernel (2^j) z)
  rw [show y.1 - (t + 1) = (y.1 - t) - 1 by ring, hB', hK]
private lemma cint_periodic_snd {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => cint B i j y (z, t)) 1 := by
  intro t
  have hB' : ind B (y.1 - z, (y.2 - t) - 1) = ind B (y.1 - z, y.2 - t) :=
    (ind_periodic_snd hB (y.1 - z)).sub_eq (y.2 - t)
  have hK : fejerKernel (2^j) (t + 1) = fejerKernel (2^j) t := fejer_periodic _ t
  change ind B (y.1 - z, y.2 - (t + 1)) *
    (fejerKernel (2^i) z * fejerKernel (2^j) (t + 1)) =
      ind B (y.1 - z, y.2 - t) * (fejerKernel (2^i) z * fejerKernel (2^j) t)
  rw [show y.2 - (t + 1) = (y.2 - t) - 1 by ring, hB', hK]
private lemma central_integral (i : ℕ) :
    (∫ t in centralInterval (2^i), fejerKernel (2^i) t ∂centeredHaar) =
      ∫ t in centralInterval (2^i), fejerKernel (2^i) t := by
  unfold centeredHaar
  rw [Measure.restrict_restrict_of_subset (centralInterval_subset (2^i) (by positivity))]
theorem smooth_ge_one_of_central {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ)
    (hbad : ∀ t : ℝ × ℝ, t.1 ∈ centralInterval (2^i) → t.2 ∈ centralInterval (2^j) →
      y - t ∈ B) : 1 ≤ smooth B i j y := by
  let rect := centralInterval (2^i) ×ˢ centralInterval (2^j)
  have hrect : MeasurableSet rect := measurableSet_Ico.prod measurableSet_Ico
  have hf := cint_integrable hB i j y centeredHaar₂
  have hcenter := integral_haar₂_center (cint_periodic_fst hB i j y) (cint_periodic_snd hB i j y)
    (cint_integrable hB i j y haar₂) hf
  have hK : (∫ t in rect, kernelProduct i j t ∂centeredHaar₂) =
      (∫ t in centralInterval (2^i), fejerKernel (2^i) t) *
        ∫ t in centralInterval (2^j), fejerKernel (2^j) t := by
    unfold rect kernelProduct centeredHaar₂
    rw [setIntegral_prod_mul (fejerKernel (2^i)) (fejerKernel (2^j)), central_integral,
      central_integral]
  have hbound : (4 / Real.pi^2)^2 ≤ ∫ t, cint B i j y t ∂centeredHaar₂ := by
    calc
      _ ≤ ∫ t in rect, kernelProduct i j t ∂centeredHaar₂ := by
        rw [hK, pow_two]
        exact mul_le_mul (central_fejer_mass _ (by positivity)) (central_fejer_mass _ (by positivity))
          (by positivity) (integral_nonneg fun _ => fejerKernel_nonneg _ _)
      _ = ∫ t in rect, cint B i j y t ∂centeredHaar₂ := by
        apply setIntegral_congr_fun hrect
        intro t ht
        have hb := hbad t ht.1 ht.2
        simp [cint, ind, hb]
      _ ≤ _ := setIntegral_le_integral hf (Filter.Eventually.of_forall fun t =>
        (cint_bounds B i j y t).1)
  unfold smooth
  rw [hcenter]
  calc
    1 = convolutionWeight * (4 / Real.pi^2)^2 := by
      unfold convolutionWeight
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound convolutionWeight_pos.le
private lemma band_card_le (m : ℕ) : ((band m).card : ℝ) ≤ 2 * (2 : ℝ)^m := by
  have hp : 0 < (2 : ℤ)^m := by positivity
  have h : ((band m).card : ℤ) ≤ 2 * (2 : ℤ)^m := by
    rw [band, Int.card_Ioo_of_lt _ _ (by omega : -((2 : ℤ)^m) < (2 : ℤ)^m)]
    omega
  exact_mod_cast h
private lemma smooth_l2_le {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (∫ y, smooth B i j y ^ 2 ∂haar₂) ≤ convolutionWeight * (smoothCoeff B i j 0 0).re := by
  rw [← smooth_integral, ← integral_const_mul]
  have hInt : Integrable (smooth B i j) haar₂ := by
    apply integrable_bounded (continuous_smooth hB i j).aestronglyMeasurable
    intro t
    simpa only [Real.norm_of_nonneg (smooth_bounds hB i j t).1] using (smooth_bounds hB i j t).2
  have hSq : Integrable (fun y => smooth B i j y ^ 2) haar₂ := by
    apply integrable_bounded ((continuous_smooth hB i j).pow 2).aestronglyMeasurable
      (C := convolutionWeight^2)
    intro y
    change ‖smooth B i j y ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (smooth_bounds hB i j y).1 (smooth_bounds hB i j y).2 2
  apply integral_mono hSq (hInt.const_mul convolutionWeight)
  intro y
  simpa [pow_two] using mul_le_mul_of_nonneg_right (smooth_bounds hB i j y).2
    (smooth_bounds hB i j y).1
theorem smooth_wiener_le {B : Set (ℝ × ℝ)} (hB : TSet B) (C : ℝ) (hC : 0 ≤ C) (i j : ℕ)
    (hdev : haar₂.real B ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))) :
    (∑ k ∈ band i, ∑ n ∈ band j, ‖smoothCoeff B i j k n‖) ≤
      2 * Real.sqrt (convolutionWeight^2 * C) * (2 : ℝ)^((1-rate)*(i+j : ℕ)/2) := by
  let S := band i ×ˢ band j
  let v (p : ℤ × ℤ) := ‖smoothCoeff B i j p.1 p.2‖
  let R : ℝ := (2 : ℝ)^(-rate*(i+j : ℕ))
  let T : ℝ := (2 : ℝ)^((1-rate)*(i+j : ℕ)/2)
  let W : ℝ := convolutionWeight^2 * C
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) hC
  have hCard : (S.card : ℝ) ≤ 4 * (2 : ℝ)^(i+j) := by
    dsimp only [S]
    rw [card_product, Nat.cast_mul, pow_add]
    calc
      _ ≤ (2 * (2 : ℝ)^i) * (2 * (2 : ℝ)^j) :=
        mul_le_mul (band_card_le i) (band_card_le j) (by positivity) (by positivity)
      _ = _ := by ring
  have hL2 : ∑ p ∈ S, v p ^ 2 ≤ W * R := by
    change (∑ p ∈ band i ×ˢ band j, ‖smoothCoeff B i j p.1 p.2‖ ^ 2) ≤ W * R
    rw [← smooth_parseval hB]
    refine (smooth_l2_le hB i j).trans ?_
    rw [smoothCoeff_zero hB]
    unfold W R
    calc
      _ ≤ convolutionWeight * (convolutionWeight * (C * (2 : ℝ)^(-rate*(i+j : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdev convolutionWeight_pos.le) convolutionWeight_pos.le
      _ = _ := by ring
  have hCS : (∑ p ∈ S, v p)^2 ≤ (4 * (2 : ℝ)^(i+j)) * (W * R) :=
    (sq_sum_le_card_mul_sum_sq (s := S) (f := v)).trans
      (mul_le_mul hCard hL2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hT : T^2 = (2 : ℝ)^(i+j) * R := by
    unfold T R
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) _ 2, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    push_cast
    congr 1
    ring
  change (∑ k ∈ band i, ∑ n ∈ band j, v (k, n)) ≤ _
  rw [← sum_product]
  change (∑ p ∈ S, v p) ≤ 2 * Real.sqrt W * T
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity [Real.sqrt_nonneg W])).mp
  calc
    _ ≤ _ := hCS
    _ = (2 * Real.sqrt W * T)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hW, hT]
      ring
end
end Goldbach.Linnik4.Win
end

section
namespace Goldbach.Linnik4.Win
open Finset MeasureTheory Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical
noncomputable section
private lemma continuous_block2 (par n : ℕ) : Continuous (block2 par n) := by
  unfold block2
  exact (continuous_finsetSum _ fun k _ =>
    continuous_e.comp (continuous_const.mul continuous_id)).prodMk
    (continuous_finsetSum _ fun k _ =>
      continuous_e.comp (continuous_const.mul continuous_id))
private lemma block2_periodic (par n : ℕ) (t : ℝ) : block2 par n (t + 1) = block2 par n t := by
  unfold block2
  have h (k : ℕ) : e ((2 : ℝ)^k * (t + 1)) = e ((2 : ℝ)^k * t) := by
    have h' : e ((((2 : ℤ)^k : ℤ) : ℝ) * (t + 1)) = e ((((2 : ℤ)^k : ℤ) : ℝ) * t) :=
      e_int_mul_periodic ((2 : ℤ)^k) t
    exact_mod_cast h'
  simp only [h]
private lemma continuous_blocks2 (i j par : ℕ) : Continuous (blocks2 i j par) := by
  have h1 : Continuous fun y : ℝ × ℝ => block2 1 i y.1 :=
    (continuous_block2 1 i).comp continuous_fst
  have h2 : Continuous fun y : ℝ × ℝ => block2 par j y.2 :=
    (continuous_block2 par j).comp continuous_snd
  unfold blocks2
  exact ((h1.fst.add h2.fst).div_const _).prodMk ((h1.snd.add h2.snd).div_const _)
private lemma continuous_eval (h : HalfSpace) : Continuous h.eval := by
  unfold HalfSpace.eval
  fun_prop
theorem isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) := by
  have h : region2 F c = ⋂ h ∈ F, {p : ℂ × ℂ | h.eval p ≤ c * h.b} := by
    ext p
    simp [region2]
  rw [h]
  exact isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le (continuous_eval h) continuous_const
theorem tset_productBad2 (F : List HalfSpace) (c : ℝ) (i j par : ℕ) :
    TSet (productBad2 (region2 F c) i j par) where
  meas := ((isClosed_region2 F c).preimage (continuous_blocks2 i j par)).measurableSet.compl
  perFst z t := by
    simp only [productBad2, Set.mem_ofPred_eq, blocks2, block2_periodic]
  perSnd z t := by
    simp only [productBad2, Set.mem_ofPred_eq, blocks2, block2_periodic]
private lemma sum_shift_le (m : ℕ) (y t : ℝ) (ht : t ∈ centralInterval (2^m)) (S : Finset ℕ)
    (hS : S ⊆ range m) :
    ‖∑ k ∈ S, (e ((2 : ℝ)^k * y) - e ((2 : ℝ)^k * (y - t)))‖ ≤ Real.pi := by
  have hgeom : ∑ k ∈ range m, (2 : ℝ)^k ≤ (2 : ℝ)^m := by
    clear ht hS
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  have hwidth : |t| ≤ 1 / (2 * (2 : ℝ)^m) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using abs_le_of_mem_central (2^m) ht
  have hmul : (2 : ℝ)^m * |t| ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ)^m)).mp hwidth
    linarith only [show 2 * ((2 : ℝ)^m * |t|) ≤ 1 by simpa [mul_assoc, mul_comm, mul_left_comm] using h]
  calc
    _ ≤ ∑ k ∈ S, 2 * Real.pi * ((2 : ℝ)^k * |t|) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      have h := norm_e_sub_le ((2 : ℝ)^k * y) ((2 : ℝ)^k * (y - t))
      rwa [show (2 : ℝ)^k * y - (2 : ℝ)^k * (y - t) = (2 : ℝ)^k * t by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^k)] at h
    _ ≤ ∑ k ∈ range m, 2 * Real.pi * ((2 : ℝ)^k * |t|) :=
      sum_le_sum_of_subset_of_nonneg hS fun k _ _ => by positivity
    _ = 2 * Real.pi * ((∑ k ∈ range m, (2 : ℝ)^k) * |t|) := by rw [sum_mul, mul_sum]
    _ ≤ 2 * Real.pi * ((2 : ℝ)^m * |t|) := by gcongr
    _ ≤ Real.pi := by
      linarith only [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Real.pi)]
private lemma block2_shift_le (par m : ℕ) (y t : ℝ) (ht : t ∈ centralInterval (2^m)) :
    ‖(block2 par m y).1 - (block2 par m (y - t)).1‖ ≤ Real.pi ∧
    ‖(block2 par m y).2 - (block2 par m (y - t)).2‖ ≤ Real.pi := by
  constructor
  · unfold block2
    simp only
    rw [← sum_sub_distrib]
    exact sum_shift_le m y t ht _ (filter_subset _ _)
  · unfold block2
    simp only
    rw [← sum_sub_distrib]
    exact sum_shift_le m y t ht _ (filter_subset _ _)
private lemma blocks2_shift_le (i j par : ℕ) (y t : ℝ × ℝ)
    (hi : t.1 ∈ centralInterval (2^i)) (hj : t.2 ∈ centralInterval (2^j)) :
    ‖(blocks2 i j par y).1 - (blocks2 i j par (y - t)).1‖ ≤ 2 * Real.pi / ((i + j : ℕ) : ℝ) ∧
    ‖(blocks2 i j par y).2 - (blocks2 i j par (y - t)).2‖ ≤ 2 * Real.pi / ((i + j : ℕ) : ℝ) := by
  have h1 := block2_shift_le 1 i y.1 t.1 hi
  have h2 := block2_shift_le par j y.2 t.2 hj
  constructor
  · simp only [blocks2, ← sub_div, norm_div, Complex.norm_natCast, Prod.fst_sub, Prod.snd_sub]
    rw [show (block2 1 i y.1).1 + (block2 par j y.2).1 -
        ((block2 1 i (y.1 - t.1)).1 + (block2 par j (y.2 - t.2)).1) =
      ((block2 1 i y.1).1 - (block2 1 i (y.1 - t.1)).1) +
        ((block2 par j y.2).1 - (block2 par j (y.2 - t.2)).1) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ‖(block2 1 i y.1).1 - (block2 1 i (y.1 - t.1)).1‖ +
          ‖(block2 par j y.2).1 - (block2 par j (y.2 - t.2)).1‖ := norm_add_le _ _
      _ ≤ Real.pi + Real.pi := add_le_add h1.1 h2.1
      _ = 2 * Real.pi := by ring
  · simp only [blocks2, ← sub_div, norm_div, Complex.norm_natCast, Prod.fst_sub, Prod.snd_sub]
    rw [show (block2 1 i y.1).2 + (block2 par j y.2).2 -
        ((block2 1 i (y.1 - t.1)).2 + (block2 par j (y.2 - t.2)).2) =
      ((block2 1 i y.1).2 - (block2 1 i (y.1 - t.1)).2) +
        ((block2 par j y.2).2 - (block2 par j (y.2 - t.2)).2) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ‖(block2 1 i y.1).2 - (block2 1 i (y.1 - t.1)).2‖ +
          ‖(block2 par j y.2).2 - (block2 par j (y.2 - t.2)).2‖ := norm_add_le _ _
      _ ≤ Real.pi + Real.pi := add_le_add h1.2 h2.2
      _ = 2 * Real.pi := by ring
private lemma eval_sub_le (h : HalfSpace) (p q : ℂ × ℂ) (r : ℝ) (h1 : ‖p.1 - q.1‖ ≤ r)
    (h2 : ‖p.2 - q.2‖ ≤ r) :
    |h.eval p - h.eval q| ≤ (|h.a1| + |h.a2| + |h.a3| + |h.a4|) * r := by
  have e1 : |p.1.re - q.1.re| ≤ r := by
    have := Complex.abs_re_le_norm (p.1 - q.1)
    simp only [Complex.sub_re] at this
    linarith
  have e2 : |p.1.im - q.1.im| ≤ r := by
    have := Complex.abs_im_le_norm (p.1 - q.1)
    simp only [Complex.sub_im] at this
    linarith
  have e3 : |p.2.re - q.2.re| ≤ r := by
    have := Complex.abs_re_le_norm (p.2 - q.2)
    simp only [Complex.sub_re] at this
    linarith
  have e4 : |p.2.im - q.2.im| ≤ r := by
    have := Complex.abs_im_le_norm (p.2 - q.2)
    simp only [Complex.sub_im] at this
    linarith
  have t1 : |h.a1 * (p.1.re - q.1.re)| ≤ |h.a1| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have t2 : |h.a2 * (p.1.im - q.1.im)| ≤ |h.a2| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have t3 : |h.a3 * (p.2.re - q.2.re)| ≤ |h.a3| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have t4 : |h.a4 * (p.2.im - q.2.im)| ≤ |h.a4| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  have hsplit : h.eval p - h.eval q = h.a1 * (p.1.re - q.1.re) + h.a2 * (p.1.im - q.1.im) +
      h.a3 * (p.2.re - q.2.re) + h.a4 * (p.2.im - q.2.im) := by
    unfold HalfSpace.eval
    ring
  rw [hsplit]
  calc
    _ ≤ |h.a1 * (p.1.re - q.1.re)| + |h.a2 * (p.1.im - q.1.im)| +
        |h.a3 * (p.2.re - q.2.re)| + |h.a4 * (p.2.im - q.2.im)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith only [t1, t2, t3, t4]
private lemma exists_bound (F : List HalfSpace) (f : HalfSpace → ℝ) :
    ∃ M : ℝ, ∀ h ∈ F, f h ≤ M := by
  induction F with
  | nil => exact ⟨0, by simp⟩
  | cons a F ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (f a), fun h hh => ?_⟩
    rcases List.mem_cons.mp hh with rfl | hh
    · exact le_max_right _ _
    · exact (hM h hh).trans (le_max_left _ _)
theorem majorization {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ i j par : ℕ, m₀ ≤ i + j →
      ∀ y ∈ productBad2 (region2 F (1 + dil)) i j par,
        1 ≤ smooth (productBad2 (region2 F 1) i j par) i j y := by
  obtain ⟨M, hM⟩ := exists_bound F
    (fun h => 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) / (dil * h.b))
  have hdil : 0 < dil := by norm_num [dil]
  refine ⟨⌈M⌉₊ + 1, Nat.succ_pos _, fun i j par hm y hy => ?_⟩
  apply smooth_ge_one_of_central (tset_productBad2 F 1 i j par) i j y
  intro t hi hj
  change blocks2 i j par (y - t) ∉ region2 F 1
  have hex : ∃ h ∈ F, (1 + dil) * h.b < h.eval (blocks2 i j par y) := by
    by_contra hcon
    exact hy fun h hh => not_lt.mp fun hlt => hcon ⟨h, hh, hlt⟩
  obtain ⟨h, hhF, hlt⟩ := hex
  intro hin
  have hle : h.eval (blocks2 i j par (y - t)) ≤ 1 * h.b := hin h hhF
  have hbpos := hpos h hhF
  have hDpos : (0 : ℝ) < ((i + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMD : M < ((i + j : ℕ) : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) + 1 ≤ ((i + j : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  have hsh := blocks2_shift_le i j par y t hi hj
  have hdiff := eval_sub_le h (blocks2 i j par y) (blocks2 i j par (y - t))
    (2 * Real.pi / ((i + j : ℕ) : ℝ)) hsh.1 hsh.2
  have hMh := hM h hhF
  have hdb : 0 < dil * h.b := mul_pos hdil hbpos
  have hΛ : 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) ≤ M * (dil * h.b) :=
    (div_le_iff₀ hdb).mp hMh
  have hΛ' : 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) <
      ((i + j : ℕ) : ℝ) * (dil * h.b) :=
    hΛ.trans_lt (mul_lt_mul_of_pos_right hMD hdb)
  have h3 : (|h.a1| + |h.a2| + |h.a3| + |h.a4|) * (2 * Real.pi / ((i + j : ℕ) : ℝ)) <
      dil * h.b := by
    rw [← mul_div_assoc, div_lt_iff₀ hDpos]
    nlinarith only [hΛ']
  have h2 := (le_abs_self _).trans hdiff
  linarith only [hlt, hle, h2, h3]
end
end Goldbach.Linnik4.Win
end

section
namespace Goldbach.Linnik4.Win
open Finset Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical
noncomputable section
private lemma poly_single (k : ℤ) (z : ℂ) (α : ℝ) :
    poly (Finsupp.single k z) α = z * e ((k : ℝ) * α) := by
  change (Finsupp.single k z).sum (fun k c => c * e ((k : ℝ) * α)) = _
  rw [Finsupp.sum_single_index (zero_mul _)]
private lemma wiener_single (k : ℤ) (z : ℂ) : wiener (Finsupp.single k z) = ‖z‖ :=
  Finsupp.sum_single_index (h := fun _ z => ‖z‖) norm_zero
private lemma band_natAbs {m : ℕ} {k : ℤ} (hk : k ∈ band m) : k.natAbs < 2^m := by
  rw [band, mem_Ioo] at hk
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs, Int.natCast_pow]
  exact abs_lt.mpr hk
private def lf (s : ℕ) (p : ℤ × ℤ) : ℤ :=
  2 * p.1 + (2 : ℤ)^(s+1) * p.2
private lemma lf_zero {i s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hp : p.1 ∈ band i)
    (hz : lf s p = 0) : p = (0, 0) := by
  have h : p.1 = -((2 : ℤ)^s * p.2) := by
    unfold lf at hz
    rw [pow_succ] at hz
    linarith only [hz]
  have hd : (2 : ℤ)^s ∣ p.1 := ⟨-p.2, by rw [h, mul_neg]⟩
  have ha := (band_natAbs hp).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have hk : p.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    simpa [Int.natAbs_pow] using ha)
  have hn : (2 : ℤ)^(s+1) * p.2 = 0 := by simpa [lf, hk] using hz
  exact Prod.ext hk ((mul_eq_zero.mp hn).resolve_left (by positivity))
private lemma lf_size {l i j s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hs : s < l)
    (hj : s + j ≤ l) (hp : p ∈ band i ×ˢ band j) : (lf s p).natAbs ≤ 4*2^l := by
  obtain ⟨hk, hn⟩ := mem_product.mp hp
  have hk' := (band_natAbs hk).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hi.trans hs.le))
  have hn' := (band_natAbs hn).le
  have hpow : 2^(s+1) * 2^j ≤ 2 * 2^l := calc
    2^(s+1) * 2^j = 2 * 2^(s+j) := by rw [← pow_add, show s+1+j = s+j+1 by omega, pow_succ, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
  calc
    _ ≤ 2 * p.1.natAbs + 2^(s+1) * p.2.natAbs := by
      simpa [lf, Int.natAbs_mul, Int.natAbs_pow] using
        Int.natAbs_add_le (2 * p.1) ((2 : ℤ)^(s+1) * p.2)
    _ ≤ 2 * 2^l + 2^(s+1) * 2^j := Nat.add_le_add (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_left _ hn')
    _ ≤ 4 * 2^l := by omega
theorem lift_poly {i j l s : ℕ} (hi : i ≤ s) (hs : s < l) (hj : s + j ≤ l) (θ : ℝ)
    (a : ℤ → ℤ → ℂ) (P : ℝ × ℝ → ℝ)
    (hP : ∀ y : ℝ × ℝ, (P y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      a k n * e ((k : ℝ) * y.1 + (n : ℝ) * y.2)) :
    ∃ ρ : Coeff, (∀ α, poly ρ α = (P (liftPoint s (α + θ)) : ℂ)) ∧ ρ 0 = a 0 0 ∧
      supported ρ (4*2^l) ∧ wiener ρ ≤ ∑ k ∈ band i, ∑ n ∈ band j, ‖a k n‖ := by
  let S := band i ×ˢ band j
  let c (p : ℤ × ℤ) : Coeff :=
    Finsupp.single (lf s p) (a p.1 p.2 * e ((lf s p : ℝ) * θ))
  refine ⟨∑ p ∈ S, c p, ?_, ?_, ?_, ?_⟩
  · intro α
    let v (p : ℤ × ℤ) : ℂ := a p.1 p.2 *
      e ((p.1 : ℝ)*(liftPoint s (α + θ)).1 + (p.2 : ℝ)*(liftPoint s (α + θ)).2)
    have h : (P (liftPoint s (α + θ)) : ℂ) = ∑ p ∈ S, v p := by
      dsimp only [S]
      rw [sum_product]
      exact hP (liftPoint s (α + θ))
    rw [poly_sum, h]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [c, v]
    rw [poly_single, mul_assoc, ← Fourier.e_add]
    congr 2
    simp only [lf, liftPoint, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem (0, 0)
        (mem_product.mpr ⟨band_zero i, band_zero j⟩ : ((0, 0) : ℤ × ℤ) ∈ S)]
    · simp [c, lf, e_zero]
    · intro p hp hne
      exact Finsupp.single_eq_of_ne' (fun hz => hne (lf_zero hi (mem_product.mp hp).1 hz))
  · refine supported_sum S c _ fun p hp k hk => ?_
    have heq : k = lf s p := mem_singleton.mp (Finsupp.support_single_subset hk)
    rw [heq]
    exact lf_size hi hs hj hp
  · apply (wiener_sum_le S c).trans_eq
    simp only [c, wiener_single, S, sum_product, norm_mul, Exc.norm_e, mul_one]
end
end Goldbach.Linnik4.Win
end

section
namespace Goldbach.Linnik4.Win
open Finset Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical
noncomputable section
private lemma sum_rotate {E : Type*} [AddCommMonoid E] (f : ℕ → E) {l k : ℕ} (hk : k ≤ l) :
    (∑ s ∈ range l, f ((s + k) % l)) = ∑ s ∈ range l, f s := by
  let b := l - k
  have hb : b + k = l := Nat.sub_add_cancel hk
  calc
    _ = ∑ s ∈ range (b+k), f ((s+k) % l) := congrArg (fun a => ∑ s ∈ range a, f ((s+k) % l)) hb.symm
    _ = (∑ s ∈ range b, f ((s+k) % l)) + ∑ t ∈ range k, f ((b+t+k) % l) :=
      sum_range_add (fun s => f ((s+k) % l)) b k
    _ = (∑ s ∈ range b, f (k+s)) + ∑ t ∈ range k, f t := by
      congr 1
      · refine sum_congr rfl fun s hs => ?_
        have hs' := mem_range.mp hs
        rw [Nat.mod_eq_of_lt (by omega : s+k < l), Nat.add_comm]
      · refine sum_congr rfl fun t ht => ?_
        have ht' := (mem_range.mp ht).trans_le hk
        rw [show b+t+k = l+t by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht']
    _ = ∑ s ∈ range (k+b), f s := by rw [sum_range_add, add_comm]
    _ = _ := congrArg (fun a => ∑ s ∈ range a, f s) ((Nat.add_comm k b).trans hb)
private lemma split_sum {E : Type*} [AddCommMonoid E] (f : ℕ → E) {l m s : ℕ}
    (hm : m ≤ l) (hs : s < l) :
    (∑ k ∈ range m, f ((s+k) % l)) =
      (∑ k ∈ range (lowLen l m s), f k) + ∑ k ∈ range (highLen l m s), f (s+k) := by
  let i := lowLen l m s
  let j := highLen l m s
  obtain ⟨hsum, hi, hj⟩ := split_lengths hm hs
  have hij : j+i = m := by simpa only [Nat.add_comm] using hsum
  change _ = (∑ k ∈ range i, f k) + ∑ k ∈ range j, f (s+k)
  calc
    _ = ∑ k ∈ range (j+i), f ((s+k) % l) := congrArg (fun a => ∑ k ∈ range a, f ((s+k) % l)) hij.symm
    _ = (∑ k ∈ range j, f ((s+k) % l)) + ∑ k ∈ range i, f ((s+(j+k)) % l) :=
      sum_range_add (fun k => f ((s+k) % l)) j i
    _ = (∑ k ∈ range j, f (s+k)) + ∑ k ∈ range i, f k := by
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hk' : k < j := mem_range.mp hk
        have hj' : s+j ≤ l := hj
        rw [Nat.mod_eq_of_lt (by omega : s+k < l)]
      · refine sum_congr rfl fun k hk => ?_
        have hk' : k < i := mem_range.mp hk
        have hi' : i ≤ s := hi
        have heq : s+j = l := by
          have hnot : ¬m ≤ l-s := by
            intro h
            have hz : i = 0 := by simp [i, lowLen, highLen, min_eq_left h]
            omega
          dsimp [j, highLen]
          rw [min_eq_right (by omega : l-s ≤ m)]
          omega
        rw [show s+(j+k) = l+k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k < l)]
    _ = _ := add_comm _ _
private def ephase (α : ℝ) (k : ℕ) : ℂ := e ((2 : ℝ)^(k+1) * α)
private def pairAt (α : ℝ) (k : ℕ) : ℂ × ℂ :=
  (if Even (k+1) then ephase α k else 0, if Odd (k+1) then ephase α k else 0)
private lemma Ge_eq_range (l : ℕ) (α : ℝ) : Ge l α = ∑ k ∈ range l, (pairAt α k).1 := by
  have h : Icc 1 l = Ico 1 (l+1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  unfold Ge evens
  rw [Finset.sum_filter, h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pairAt, ephase]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
private lemma Go_eq_range (l : ℕ) (α : ℝ) : Go l α = ∑ k ∈ range l, (pairAt α k).2 := by
  have h : Icc 1 l = Ico 1 (l+1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  unfold Go odds
  rw [Finset.sum_filter, h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pairAt, ephase]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
private lemma block2_eq_sum (par n : ℕ) (y : ℝ) (f : ℕ → ℂ × ℂ)
    (hf : ∀ k < n, f k = (if Even (k + par) then e ((2 : ℝ)^k * y) else 0,
      if Odd (k + par) then e ((2 : ℝ)^k * y) else 0)) :
    block2 par n y = ∑ k ∈ range n, f k := by
  rw [sum_congr rfl (fun k hk => hf k (mem_range.mp hk))]
  refine Prod.ext ?_ ?_
  · simp [block2, Finset.sum_filter, Prod.fst_sum]
  · simp [block2, Finset.sum_filter, Prod.snd_sum]
private lemma low_block (i : ℕ) (α : ℝ) :
    block2 1 i (2 * α) = ∑ k ∈ range i, pairAt α k := by
  apply block2_eq_sum
  intro k _
  have h : (2 : ℝ)^(k+1) * α = (2 : ℝ)^k * (2 * α) := by rw [pow_succ]; ring
  simp only [pairAt, ephase, h]
private lemma high_block (s j : ℕ) (α : ℝ) :
    block2 (s+1) j ((2 : ℝ)^(s+1) * α) = ∑ k ∈ range j, pairAt α (s + k) := by
  apply block2_eq_sum
  intro k _
  have h : (2 : ℝ)^(k+(s+1)) * α = (2 : ℝ)^k * ((2 : ℝ)^(s+1) * α) := by
    rw [pow_add]
    ring
  have hp : s + k + 1 = k + (s+1) := by omega
  simp only [pairAt, ephase, hp, h]
private lemma blocks2_eq_cyclic (l m s : ℕ) (hm : m ≤ l) (hs : s < l) (α : ℝ) :
    blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) =
      ((m : ℝ)⁻¹) • ∑ k ∈ range m, pairAt α ((s+k) % l) := by
  have hLen : lowLen l m s + highLen l m s = m := (split_lengths hm hs).1
  rw [split_sum (pairAt α) hm hs, ← low_block, ← high_block]
  have hl : liftPoint s α = (2 * α, (2 : ℝ)^(s+1) * α) := rfl
  unfold blocks2
  rw [hl, hLen]
  refine Prod.ext ?_ ?_
  · simp [Complex.real_smul, div_eq_inv_mul, mul_add]
  · simp [Complex.real_smul, div_eq_inv_mul, mul_add]
private lemma sum_cyclic_blocks2 {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (α : ℝ) :
    (∑ s ∈ range l, blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α)) =
      ∑ k ∈ range l, pairAt α k := by
  calc
    _ = ∑ s ∈ range l, ((m : ℝ)⁻¹) • ∑ k ∈ range m, pairAt α ((s+k) % l) :=
      sum_congr rfl fun s hs => blocks2_eq_cyclic l m s hml (mem_range.mp hs) α
    _ = ((m : ℝ)⁻¹) • ∑ k ∈ range m, ∑ s ∈ range l, pairAt α ((s+k) % l) := by
      rw [← smul_sum, sum_comm]
    _ = ((m : ℝ)⁻¹) • ∑ k ∈ range m, ∑ s ∈ range l, pairAt α s := by
      congr 1
      refine sum_congr rfl fun k hk => ?_
      exact sum_rotate (pairAt α) ((mem_range.mp hk).le.trans hml)
    _ = _ := by
      rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
theorem uv_eq_cyclic {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (α : ℝ) :
    uv l α = ∑ s ∈ range l, (l : ℝ)⁻¹ •
      blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) := by
  rw [← smul_sum, sum_cyclic_blocks2 hm hml α]
  refine Prod.ext ?_ ?_
  · simp [uv, Ge_eq_range, Complex.real_smul, div_eq_inv_mul, Prod.fst_sum]
  · simp [uv, Go_eq_range, Complex.real_smul, div_eq_inv_mul, Prod.snd_sum]
theorem region2_convex (F : List HalfSpace) (c : ℝ) : Convex ℝ (region2 F c) := by
  intro p hp q hq a b ha hb hab h hh
  have hp' := hp h hh
  have hq' := hq h hh
  have hev : h.eval (a • p + b • q) = a * h.eval p + b * h.eval q := by
    simp only [HalfSpace.eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hev]
  calc
    a * h.eval p + b * h.eval q ≤ a * (c * h.b) + b * (c * h.b) := add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
    _ = (a + b) * (c * h.b) := by ring
    _ = c * h.b := by rw [hab, one_mul]
theorem exists_bad_window2 {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (F : List HalfSpace) (c : ℝ)
    {α : ℝ} (hα : uv l α ∉ region2 F c) :
    ∃ s < l, liftPoint s α ∈ productBad2 (region2 F c) (lowLen l m s) (highLen l m s) (s+1) := by
  by_contra h
  have hAll : ∀ s ∈ range l,
      blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) ∈ region2 F c := by
    intro s hs
    by_contra hh
    exact h ⟨s, mem_range.mp hs, hh⟩
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply hα
  rw [uv_eq_cyclic hm hml α]
  exact (region2_convex F c).sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg l))
    (by simp [hl]) hAll
end
end Goldbach.Linnik4.Win
end

section
namespace Goldbach.Linnik4.Win
open Goldbach.Linnik
noncomputable section
def win (F : List HalfSpace) (l m s : ℕ) (α : ℝ) : ℝ :=
  smooth (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
    (lowLen l m s) (highLen l m s) (liftPoint s α)
end
end Goldbach.Linnik4.Win
namespace Goldbach
open Finset Filter Linnik Linnik.Windows Linnik4 Linnik4.Win
open scoped Classical Topology
noncomputable section
private lemma eventually_large_blockLength (m₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z → 0 < Z ∧ m₀ ≤ blockLength Z := by
  have hT : Tendsto (fun X : ℕ => x X ^ shortMin) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [shortMin, shortMax])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hT.eventually_ge_atTop ((2^m₀ : ℕ) : ℝ)] with X hX
  intro Z hside
  have hZ : 2^m₀ ≤ Z := by exact_mod_cast hX.trans hside.1
  exact ⟨(by positivity : 0 < 2^m₀).trans_le hZ,
    Nat.le_log_of_pow_le (by decide) (hZ.trans (Nat.le_self_pow (by decide : 3 ≠ 0) Z))⟩
private lemma row_scales (Z : ℕ) (hZ : 0 < Z) :
    let m := blockLength Z
    (Z : ℝ) * (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*(Z : ℝ)^(-(3*rate-1)) ∧
    (2 : ℝ)^((1-rate)*(m : ℝ)/2) / (Z : ℝ) ≤ (Z : ℝ)^(-(3*rate-1)/2) := by
  let m := blockLength Z
  let z : ℝ := Z
  have hz : 0 < z := Nat.cast_pos.mpr hZ
  have ha : 0 ≤ rate := by norm_num [rate]
  have ha' : rate ≤ 1 := by norm_num [rate]
  have hF₁ : (2 : ℝ)^m ≤ z^3 := by
    have h : 2^m ≤ Z^3 := Nat.pow_log_le_self 2 (pow_ne_zero _ hZ.ne')
    change (2 : ℝ)^m ≤ (Z : ℝ)^3
    exact_mod_cast h
  have hF₂ : z^3 / 2 ≤ (2 : ℝ)^m := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← pow_succ]
    have h : Z^3 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    change (Z : ℝ)^3 ≤ (2 : ℝ)^(m+1)
    exact_mod_cast h.le
  have hDiag : (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*z^(-3*rate) := by
    calc
      _ = ((2 : ℝ)^m)^(-rate) := by
        rw [mul_comm (-rate) (m : ℝ)]
        exact Real.rpow_natCast_mul (by norm_num) m (-rate)
      _ ≤ (z^3 / 2)^(-rate) := Real.rpow_le_rpow_of_nonpos (by positivity) hF₂ (neg_nonpos.mpr ha)
      _ = (2 : ℝ)^rate * z^(-3*rate) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
          div_inv_eq_mul, ← Real.rpow_natCast_mul hz.le]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha') (by positivity)
  constructor
  · change z * (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*z^(-(3*rate-1))
    calc
      _ ≤ z * (2*z^(-3*rate)) := mul_le_mul_of_nonneg_left hDiag hz.le
      _ = 2 * (z^(1 : ℝ) * z^(-3*rate)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hz]; congr 2; ring
  · let b := (1-rate)/2
    have hb : 0 ≤ b := by dsimp [b]; linarith
    change (2 : ℝ)^((1-rate)*(m : ℝ)/2) / z ≤ z^(-(3*rate-1)/2)
    calc
      _ = ((2 : ℝ)^m)^b / z := by
        rw [← Real.rpow_natCast_mul (by norm_num)]
        congr 2
        dsimp [b]
        ring
      _ ≤ (z^3)^b / z := div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hF₁ hb) hz.le
      _ = z^(3*b)/z^(1 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_natCast_mul hz.le]
        norm_num
      _ = _ := by rw [← Real.rpow_sub hz]; congr 1; dsimp [b]; ring
theorem lk4_row_majorant_of_cutoff {F : List HalfSpace} (hCutoff : lk_cutoff)
    (hpos : ∀ h ∈ F, 0 < h.b) (hdev : lk4_block_deviation F) : lk4_row_majorant F := by
  intro θ
  obtain ⟨C, hC, hdev'⟩ := hdev
  obtain ⟨m₀, hm₀pos, hmajor⟩ := majorization hpos
  let A : ℝ := convolutionWeight + convolutionWeight * C +
    2 * Real.sqrt (convolutionWeight^2 * C)
  have h₁ : convolutionWeight ≤ A := by
    dsimp [A]
    linarith [mul_nonneg convolutionWeight_pos.le hC.le, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₂ : convolutionWeight * C ≤ A := by
    dsimp [A]
    linarith [convolutionWeight_pos, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₃ : 2 * Real.sqrt (convolutionWeight^2 * C) ≤ A := by
    dsimp [A]
    linarith [convolutionWeight_pos, mul_nonneg convolutionWeight_pos.le hC.le]
  have hApos : 0 < A := convolutionWeight_pos.trans_le h₁
  refine ⟨2*A, by positivity, ?_⟩
  filter_upwards [eventually_large_blockLength (max 1 m₀), hCutoff.2.2.2] with X hLarge hFits
  intro Z hSide
  let l := ell (Y X)
  let m := blockLength Z
  let D : ℝ := (2 : ℝ)^(-rate*(m : ℝ))
  let W : ℝ := (2 : ℝ)^((1-rate)*(m : ℝ)/2)
  obtain ⟨hZ, hm⟩ := hLarge Z hSide
  have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hm₀ : m₀ ≤ m := (le_max_right 1 m₀).trans hm
  have hmpos : 0 < m := (le_max_left 1 m₀).trans hm
  have hml : m ≤ l := hFits Z hSide
  have hDpos : 0 ≤ D := by positivity
  have hLifts (s : ℕ) : ∃ c : Coeff, s < l →
      (∀ α, poly c α = (win F l m s (α + θ) : ℂ)) ∧ supported c (4*2^l) ∧
        (c 0).re ≤ A*D ∧ wiener c ≤ A*W := by
    by_cases hs : s < l
    · obtain ⟨hLen, hi, hj⟩ := split_lengths hml hs
      have hB := tset_productBad2 F 1 (lowLen l m s) (highLen l m s) (s+1)
      obtain ⟨c, hp, hzero, hsupport, hw⟩ := lift_poly hi hs hj θ
        (smoothCoeff (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
          (lowLen l m s) (highLen l m s))
        (smooth (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
          (lowLen l m s) (highLen l m s))
        (smooth_fourier hB _ _)
      have hdv := hdev' (lowLen l m s) (highLen l m s) (s+1) (by omega)
      have hwien := smooth_wiener_le hB C hC.le (lowLen l m s) (highLen l m s) hdv
      rw [hLen] at hdv hwien
      refine ⟨c, fun _ => ⟨hp, hsupport, ?_, hw.trans (hwien.trans ?_)⟩⟩
      · rw [hzero, smoothCoeff_zero hB]
        calc
          _ ≤ convolutionWeight * (C * D) :=
            mul_le_mul_of_nonneg_left hdv convolutionWeight_pos.le
          _ = (convolutionWeight * C) * D := by ring
          _ ≤ A * D := mul_le_mul_of_nonneg_right h₂ hDpos
      · exact mul_le_mul_of_nonneg_right h₃ (by positivity)
    · exact ⟨0, fun h => (hs h).elim⟩
  choose c hc using hLifts
  let ρ : Coeff := ∑ s ∈ range l, c s
  have hpoly (α : ℝ) :
      poly ρ α = ((∑ s ∈ range l, win F l m s (α + θ) : ℝ) : ℂ) := by
    change poly (∑ s ∈ range l, c s) α = _
    rw [poly_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun s hs => (hc s (mem_range.mp hs)).1 α
  have hNonneg (s : ℕ) (α : ℝ) : 0 ≤ win F l m s α :=
    (smooth_bounds (tset_productBad2 F 1 _ _ _) _ _ _).1
  refine ⟨ρ, ?_, ?_, ?_, supported_sum (range l) c _ (fun s hs => (hc s (mem_range.mp hs)).2.1),
    ?_, ?_⟩
  · intro α
    rw [hpoly α]
    exact Complex.ofReal_im _
  · intro α
    rw [hpoly α, Complex.ofReal_re]
    exact sum_nonneg fun s _ => hNonneg s _
  · intro α hα
    obtain ⟨s, hs, hbad⟩ := exists_bad_window2 hmpos hml F (1 + dil) hα.2
    have hwin : 1 ≤ win F l m s (α + θ) :=
      hmajor _ _ _ (by rw [(split_lengths hml hs).1]; exact hm₀) _ hbad
    rw [hpoly α, Complex.ofReal_re]
    calc
      1 ≤ win F l m s (α + θ) := hwin
      _ ≤ ∑ t ∈ range l, win F l m t (α + θ) :=
        single_le_sum (fun t _ => hNonneg t _) (mem_range.mpr hs)
  · have hρ : (ρ 0).re ≤ A*l*D := by
      change ((∑ s ∈ range l, c s) 0).re ≤ A*l*D
      rw [Finsupp.finsetSum_apply, Complex.re_sum]
      calc
        _ ≤ ∑ s ∈ range l, A*D := sum_le_sum fun s hs => (hc s (mem_range.mp hs)).2.2.1
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc
      _ ≤ (Z : ℝ)*(A*l*D) := mul_le_mul_of_nonneg_left hρ hZr.le
      _ = (A*l)*((Z : ℝ)*D) := by ring
      _ ≤ (A*l)*(2*(Z : ℝ)^(-(3*rate-1))) :=
        mul_le_mul_of_nonneg_left (row_scales Z hZ).1 (by positivity)
      _ = _ := by ring
  · have hρ : wiener ρ ≤ A*l*W := calc
      _ ≤ ∑ s ∈ range l, wiener (c s) := wiener_sum_le _ _
      _ ≤ ∑ s ∈ range l, A*W := sum_le_sum fun s hs => (hc s (mem_range.mp hs)).2.2.2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc
      _ ≤ (A*l*W)/(Z : ℝ) := div_le_div_of_nonneg_right hρ hZr.le
      _ = (A*l)*(W/Z) := mul_div_assoc _ _ _
      _ ≤ A*l*(Z : ℝ)^(-(3*rate-1)/2) := mul_le_mul_of_nonneg_left (row_scales Z hZ).2 (by positivity)
      _ ≤ _ := by gcongr; linarith
theorem lk4_row_majorant_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hdev : lk4_block_deviation F) : lk4_row_majorant F :=
  lk4_row_majorant_of_cutoff lk_cutoff_of hpos hdev
end
end Goldbach
end
