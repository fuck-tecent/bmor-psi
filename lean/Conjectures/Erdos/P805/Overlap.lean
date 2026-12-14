import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Conjectures.Erdos.P805.Retention

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Lower.RetentionConcentration
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {I Ω : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
theorem event_eligible_group_average_gt_le (μ : FiniteLaw Ω) {q h : ℕ}
    (hh : 0 < h) (hsize : Fintype.card I = q * h)
    (eligible : Finset I → Prop) [DecidablePred eligible]
    (X : (Fin q → Ω) → ℝ) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z)
    (hMean : (FiniteLaw.product (fun _ : Fin q => μ)).mean X ≤ z / 4) :
    let groups := (Finset.univ : Finset I).powersetCard q
    let Y (J : Finset I) (ω : I → Ω) :=
      if h : eligible J ∧ J.card = q then
        X (fun i => ω ((Finset.equivFinOfCardEq h.2).symm i).val) else 0
    (FiniteLaw.product (fun _ : I => μ)).event
      (fun ω => z < (∑ J ∈ groups, Y J ω) / groups.card) ≤ Real.exp (-(h * z) / 2) := by
  classical
  intro groups Y
  refine event_average_groups_gt_le μ hh hsize Y ?_ ?_ hz ?_
  · intro J u v huv
    dsimp [Y]
    split
    · rename_i hJ
      congr 1
      funext i
      exact huv _ ((Finset.equivFinOfCardEq hJ.2).symm i).property
    · rfl
  · intro J ω _
    dsimp [Y]
    split
    · exact hX _
    · norm_num
  · intro J _
    by_cases hJ : eligible J ∧ J.card = q
    · simp only [Y, dite_eq_left hJ]
      let f (i : Fin q) := ((Finset.equivFinOfCardEq hJ.2).symm i).val
      have hf : Function.Injective f :=
        Subtype.val_injective.comp (Finset.equivFinOfCardEq hJ.2).symm.injective
      change (FiniteLaw.product (fun _ : I => μ)).mean (fun ω => X (ω ∘ f)) ≤ _
      rwa [FiniteLaw.mean_injective_projection μ f hf X]
    · simp only [Y, dite_eq_right hJ, FiniteLaw.mean_const]
      positivity
open Classical in
theorem event_many_draws_from_rare_groups {J : Type*} [Fintype J] (μ : FiniteLaw Ω)
    (ν : FiniteLaw J) (bad : Ω → J → Prop) [∀ x, DecidablePred (bad x)] (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (μ.staged (fun _ => FiniteLaw.product (fun _ : Fin N => ν))).event
      (fun z => 2 * N * γ < ∑ j, if bad z.1 (z.2 j) then (1 : ℝ) else 0) ≤
      μ.event (fun x => γ < ν.event (bad x)) +
        Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ)) := by
  classical
  rw [μ.staged_event, ← μ.mean_indicator,
    ← μ.mean_const (Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ))), ← μ.mean_add]
  apply μ.mean_mono
  intro x
  let τ := FiniteLaw.product (fun _ : Fin N => ν)
  let X (_ : Fin N) (j : J) := if bad x j then (1 : ℝ) else 0
  by_cases hx : γ < ν.event (bad x)
  · rw [ite_eq_left hx]
    have he := τ.event_nonneg (fun w => ¬(2 * (N : ℝ) * γ < ∑ j, X j (w j)))
    rw [τ.event_not] at he
    exact (sub_nonneg.mp he).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [ite_eq_right hx, zero_add]
    refine (τ.event_mono (fun w hw => (lt_of_lt_of_le hw le_rfl).le)).trans ?_
    refine (FiniteLaw.prob_sum_ge_le (fun _ : Fin N => ν) X (fun j s => by
      dsimp [X]; split <;> norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (2 * N * γ)).trans ?_
    rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
    have hmean : ∑ j : Fin N, ν.mean (X j) ≤ (N : ℝ) * γ := by
      simp only [X, ν.mean_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hx) (Nat.cast_nonneg _)
    exact hmean
theorem event_many_fresh_draws_from_rare_groups {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (μ : FiniteLaw Ω) (ν : FiniteLaw J) (bad : Ω → J → Prop) [∀ x, DecidablePred (bad x)]
    {N : ℕ} (hN : Fintype.card K ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) :
    (μ.staged (fun _ => FiniteLaw.product (fun _ : K => ν))).event
      (fun z => 2 * N * γ < ∑ j, if bad z.1 (z.2 j) then (1 : ℝ) else 0) ≤
      μ.event (fun x => γ < ν.event (bad x)) +
        Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ)) := by
  classical
  rw [μ.staged_event]
  let Y (x : Ω) := (FiniteLaw.product (fun _ : Fin N => ν)).event
    (fun w => 2 * N * γ < ∑ j, if bad x (w j) then (1 : ℝ) else 0)
  refine (μ.mean_mono (Y := Y) (fun x => ?_)).trans ?_
  · let e := ((Fintype.equivFin K).trans (Fin.castLEEmb hN).toEquivRange).trans
      (Equiv.refl _)
    let f (j : K) := Fin.castLE hN (Fintype.equivFin K j)
    have hf : Function.Injective f := (Fin.castLE_injective hN).comp (Fintype.equivFin K).injective
    rw [← FiniteLaw.event_injective_projection ν f hf
      (fun w => 2 * N * γ < ∑ j, if bad x (w j) then (1 : ℝ) else 0)]
    apply FiniteLaw.event_mono
    intro w hw
    refine hw.trans_le ?_
    rw [show (∑ j : K, if bad x ((w ∘ f) j) then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.univ.map (⟨f, hf⟩ : K ↪ Fin N), if bad x (w i) then (1 : ℝ) else 0 by
      rw [Finset.sum_map]
      rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split <;> norm_num)
  · have h := event_many_draws_from_rare_groups μ ν bad N hγ
    rw [FiniteLaw.staged_event] at h
    exact h
theorem event_average_retention_loss_gt_le (μ : FiniteLaw Ω) {q h : ℕ}
    (hh : 0 < h) (hsize : Fintype.card I = q * h)
    (eligible : Finset I → Prop) [DecidablePred eligible]
    (loss : (Fin q → Ω) → ℝ) (hLoss : ∀ ω, loss ω ∈ Set.Icc (0 : ℝ) 8)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hMean : (FiniteLaw.product (fun _ : Fin q => μ)).mean loss ≤ γ / 32) :
    let groups := (Finset.univ : Finset I).powersetCard q
    let Y (J : Finset I) (ω : I → Ω) :=
      if h : eligible J ∧ J.card = q then
        loss (fun i => ω ((Finset.equivFinOfCardEq h.2).symm i).val) else 0
    (FiniteLaw.product (fun _ : I => μ)).event
      (fun ω => γ < (∑ J ∈ groups, Y J ω) / groups.card) ≤ Real.exp (-(h * γ) / 16) := by
  classical
  intro groups Y
  let Z (w : Fin q → Ω) := loss w / 8
  have hZ (w : Fin q → Ω) : Z w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hLoss w).1 (by norm_num), (div_le_one (by norm_num : (0 : ℝ) < 8)).mpr (hLoss w).2⟩
  have hZm : (FiniteLaw.product (fun _ : Fin q => μ)).mean Z ≤ (γ / 8) / 4 := by
    have he : (FiniteLaw.product (fun _ : Fin q => μ)).mean Z =
        ((FiniteLaw.product (fun _ : Fin q => μ)).mean loss) / 8 := by
      simp only [Z, div_eq_inv_mul, FiniteLaw.mean_mul_const]
    rw [he]
    linarith only [hMean, hγ]
  have h := event_eligible_group_average_gt_le μ hh hsize eligible Z (I := I) hZ
    (div_nonneg hγ (by norm_num)) hZm
  refine ((FiniteLaw.product (fun _ : I => μ)).event_mono (Q := _) ?_).trans (h.trans_eq ?_)
  · intro ω ωh
    have hY (J : Finset I) :
        (if h : eligible J ∧ J.card = q then Z
            (fun i => ω ((Finset.equivFinOfCardEq h.2).symm i).val) else 0) = Y J ω / 8 := by
      dsimp [Y, Z]
      split <;> simp_all
    simp_rw [hY]
    rw [← Finset.sum_div, div_right_comm]
    exact div_lt_div_of_pos_right ωh (by norm_num)
  · congr 1
    ring
theorem event_reject_group_le (μ : FiniteLaw Ω) (a b : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω) (hmean : μ.mean a = 1)
    (good : Ω → Prop) [DecidablePred good] (hg : ∀ ω, good ω → b ω ≤ 2)
    {ε : ℝ} (hClose : rootDistance μ a b ≤ 2 * ε) :
    μ.event (fun ω => good ω ∧ 8 < a ω) ≤ ε := by
  classical
  let E (ω : Ω) := good ω ∧ 8 < a ω
  have hE (ω : Ω) (hw : E ω) : 4 * b ω < a ω := by
    have hb := hg ω hw.1
    have ha := hw.2
    linarith only [hb, ha]
  have h := mean_density_restriction_le μ a b ha hb hmean E hE
  have hMass : 8 * μ.event E ≤ μ.mean (fun ω => if E ω then a ω else 0) := by
    rw [← μ.mean_indicator, ← μ.mean_mul_const]
    apply μ.mean_mono
    intro ω
    by_cases hw : E ω
    · simpa [hw] using hw.2.le
    · simp [hw]
  linarith only [h, hMass, hClose]
theorem event_many_rejected_groups_le (μ : FiniteLaw Ω) {q h : ℕ}
    (hh : 0 < h) (hsize : Fintype.card I = q * h)
    (eligible : Finset I → Prop) [DecidablePred eligible]
    (test : (Fin q → Ω) → Prop) [DecidablePred test]
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hMean : (FiniteLaw.product (fun _ : Fin q => μ)).event test ≤ γ / 4)
    (N : ℕ)
    [Nonempty ↥((Finset.univ : Finset I).powersetCard q)] :
    let groups := (Finset.univ : Finset I).powersetCard q
    let Q (ω : I → Ω) (J : ↥groups) := eligible J.val ∧
      test (fun i => ω ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).val)
    let ξ := FiniteLaw.product (fun _ : I => μ)
    let σ := FiniteLaw.uniform ↥groups
    (ξ.staged (fun _ => FiniteLaw.product (fun _ : Fin N => σ))).event
      (fun w => 2 * N * γ < ∑ i, if Q w.1 (w.2 i) then (1 : ℝ) else 0) ≤
      Real.exp (-(h * γ) / 2) + Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ)) := by
  classical
  intro groups Q ξ σ
  refine (event_many_draws_from_rare_groups ξ σ Q N hγ).trans ?_
  apply add_le_add_left
  let X (ω : Fin q → Ω) := if test ω then (1 : ℝ) else 0
  have hX (ω : Fin q → Ω) : X ω ∈ Set.Icc (0 : ℝ) 1 := by dsimp [X]; split <;> norm_num
  have hX' : (FiniteLaw.product (fun _ : Fin q => μ)).mean X ≤ γ / 4 := by
    rwa [FiniteLaw.mean_indicator]
  let Y (J : Finset I) (ω : I → Ω) :=
    if h : eligible J ∧ J.card = q then
      X (fun i => ω ((Finset.equivFinOfCardEq h.2).symm i).val) else 0
  have hEq (ω : I → Ω) : σ.event (Q ω) = (∑ J ∈ groups, Y J ω) / groups.card := by
    rw [← σ.mean_indicator]
    change ∑ J : ↥groups, (Fintype.card ↥groups : ℝ)⁻¹ *
      (if Q ω J then (1 : ℝ) else 0) = _
    rw [← Finset.mul_sum, inv_mul_eq_div, Fintype.card_coe]
    congr 1
    rw [← Finset.sum_coe_sort groups (fun J => Y J ω)]
    apply Finset.sum_congr rfl
    intro J _
    have hj := (Finset.mem_powersetCard.mp J.property).2
    by_cases hJ : eligible J.val
    · simp [Y, X, Q, hJ, hj]
    · simp [Y, Q, hJ]
  simp_rw [hEq]
  exact event_eligible_group_average_gt_le μ hh hsize eligible X hX hγ hX'
end LocallyRamsey
end

-- LocallyRamsey.Lower.SamplingExperiment
noncomputable section
open scoped BigOperators
namespace LocallyRamsey.FiniteLaw
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Ω]
theorem mean_product_of_staged (μ : I → FiniteLaw J) (ν : I → J → FiniteLaw Ω)
    (X : (I → (J × Ω)) → ℝ) :
    (product (fun i => (μ i).staged (ν i))).mean X =
      (product μ).mean (fun g =>
        (product (fun i => ν i (g i))).mean (fun ω => X (fun i => (g i, ω i)))) := by
  classical
  let e : (I → (J × Ω)) ≃ (I → J) × (I → Ω) :=
    { toFun := fun u => (fun i => (u i).1, fun i => (u i).2)
      invFun := fun x i => (x.1 i, x.2 i)
      left_inv := fun u => funext (fun i => by simp)
      right_inv := fun x => by cases x; rfl }
  simp only [mean, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun x : (I → J) × (I → Ω) =>
    (product μ).prob x.1 * ((product (fun i => ν i (x.1 i))).prob x.2 * X (fun i => (x.1 i, x.2 i))))]
  apply Fintype.sum_equiv e
  intro u
  change (∏ i, (μ i).prob (u i).1 * (ν i (u i).1).prob (u i).2) * X u =
    (∏ i, (μ i).prob (u i).1) * ((∏ i, (ν i (u i).1).prob (u i).2) * X (fun i => ((u i).1, (u i).2)))
  rw [Finset.prod_mul_distrib]
  simp only [Prod.eta, mul_assoc]
theorem event_product_of_staged (μ : I → FiniteLaw J) (ν : I → J → FiniteLaw Ω)
    (P : (I → (J × Ω)) → Prop) :
    (product (fun i => (μ i).staged (ν i))).event P =
      (product μ).mean (fun g =>
        (product (fun i => ν i (g i))).event (fun ω => P (fun i => (g i, ω i)))) := by
  classical
  rw [← mean_indicator, mean_product_of_staged]
  simp_rw [mean_indicator]
open Classical in
theorem event_many_failures_in_staged_draws {A : Type*} [Fintype A]
    (η : FiniteLaw A) (μ : A → I → FiniteLaw Ω)
    (fails : A → I → Ω → Prop) [∀ a i, DecidablePred (fails a i)]
    {p : ℝ} (h : ∀ i, (η.staged (fun a => μ a i)).event (fun a => fails a.1 i a.2) ≤ p)
    {T : ℝ} (hT : 0 < T) :
    let law := η.staged (fun a => product (μ a))
    law.event (fun x => T ≤ ∑ i, if fails x.1 i (x.2 i) then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) * p / T := by
  classical
  intro law
  let count (x : A × (I → Ω)) := ∑ i, if fails x.1 i (x.2 i) then (1 : ℝ) else 0
  refine (law.event_ge_le (X := count) (fun x => Finset.sum_nonneg (fun i _ => by
    split <;> norm_num)) hT).trans ?_
  apply div_le_div_of_nonneg_right _ hT.le
  change law.mean (fun x => ∑ i, if fails x.1 i (x.2 i) then (1 : ℝ) else 0) ≤ _
  rw [law.mean_sum]
  have he (i : I) : law.mean (fun x => if fails x.1 i (x.2 i) then (1 : ℝ) else 0) =
      (η.staged (fun a => μ a i)).event (fun a => fails a.1 i a.2) := by
    rw [← mean_indicator, staged_mean, staged_mean]
    congr 1
    funext a
    exact mean_coordinate (μ a) i (fun w => if fails a i w then 1 else 0)
  simp_rw [he]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)
def fillPositions (A : Finset I)
    (e : {i // i ∈ A} → Ω) (fresh : {i // i ∉ A} → Ω) (i : I) : Ω :=
  if hi : i ∈ A then e ⟨i, hi⟩ else fresh ⟨i, hi⟩
theorem event_split_exposed_positions {T : Type*} [Fintype T] (σ : FiniteLaw J)
    (μ : I → FiniteLaw Ω) (active : J → Finset I)
    (ν : (g : J) → ({i // i ∈ active g} → Ω) → FiniteLaw T)
    (P : J → (I → Ω) → T → Prop) :
    (σ.staged (fun g => (product μ).staged
      (fun ω => ν g (fun i => ω i.val)))).event (fun z => P z.1 z.2.1 z.2.2) =
    σ.mean (fun g => (product (fun i : {i // i ∈ active g} => μ i.val)).mean (fun e =>
      (ν g e).mean (fun t => (product (fun i : {i // i ∉ active g} => μ i.val)).event
        (fun fresh => P g (fillPositions (active g) e fresh) t)))) := by
  classical
  rw [σ.staged_event]
  congr 1
  funext g
  rw [staged_event]
  let reveal (e : {i // i ∈ active g} → Ω) (fresh : {i // i ∉ active g} → Ω) :=
    (ν g e).event (fun t => P g (fillPositions (active g) e fresh) t)
  have he (ω : I → Ω) : fillPositions (active g) (fun i => ω i.val) (fun i => ω i.val) = ω := by
    funext i
    by_cases hi : i ∈ active g <;> simp [fillPositions, hi]
  have hmean := mean_split_revealed μ (active g) (fun y => reveal y.1 y.2)
  simp only [reveal, he, staged_mean] at hmean
  rw [hmean]
  congr 1
  funext e
  simp_rw [← (ν g e).mean_indicator, ← (product (fun i : {i // i ∉ active g} => μ i.val)).mean_indicator]
  exact mean_mean_comm _ _ _
theorem event_exposed_positions_le {T : Type*} [Fintype T] (σ : FiniteLaw J)
    (μ : I → FiniteLaw Ω) (active : J → Finset I)
    (ν : (g : J) → ({i // i ∈ active g} → Ω) → FiniteLaw T)
    (P : J → (I → Ω) → T → Prop) {c : ℝ}
    (h : ∀ g e t, (product (fun i : {i // i ∉ active g} => μ i.val)).event
        (fun fresh => P g (fillPositions (active g) e fresh) t) ≤ c) :
    (σ.staged (fun g => (product μ).staged
      (fun ω => ν g (fun i => ω i.val)))).event (fun z => P z.1 z.2.1 z.2.2) ≤ c := by
  rw [event_split_exposed_positions]
  refine (σ.mean_mono (Y := fun _ => c) (fun g => ?_)).trans_eq (σ.mean_const c)
  let law := product (fun i : {i // i ∈ active g} => μ i.val)
  refine (law.mean_mono (Y := fun _ => c) (fun e => ?_)).trans_eq (law.mean_const c)
  exact ((ν g e).mean_mono (h g e)).trans_eq ((ν g e).mean_const c)
theorem event_list_after_groups {A T : Type*} [Fintype A] [Fintype T]
    (η : FiniteLaw A) (ξ : FiniteLaw T) (σ : FiniteLaw J)
    (μ : A → T → J → FiniteLaw Ω) (P : A → T → (I → J × Ω) → Prop) :
    (η.staged (fun x => ξ.staged (fun L =>
      product (fun _ : I => σ.staged (μ x L))))).event (fun z => P z.1 z.2.1 z.2.2) =
      η.mean (fun x => (product (fun _ : I => σ)).mean (fun g =>
        (ξ.staged (fun L => product (fun i => μ x L (g i)))).event
          (fun z => P x z.1 (fun i => (g i, z.2 i))))) := by
  classical
  rw [η.staged_event]
  congr 1
  funext x
  rw [ξ.staged_event]
  simp_rw [event_product_of_staged (fun _ : I => σ), ξ.staged_event]
  exact mean_mean_comm _ _ _
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.PreparedPositions
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prepared_position_retention (G : SimpleGraph V) [DecidableRel G.Adj]
    (W B : Finset V) (hW : W.Nonempty) (hBW : B ⊆ W)
    (μ : FiniteLaw (Finset V)) {p γ ε δ D θ bound : ℝ}
    (hp : 0 < p) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hB : δ ≤ B.card)
    (hD : 0 < D) (hθ : 0 ≤ θ) (htheta : 2 * θ ≤ γ) (htest : 36 * ε ≤ γ / 2)
    (hu : ∀ x ∈ W, μ.event (fun S => x ∈ S) = p)
    (ν : Finset V → FiniteLaw (Finset V))
    (hν : ∀ S F, 0 < (ν S).prob F → F ⊆ B ∧ F ⊆ S ∧
      ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤ (F.card + θ * (S ∩ B).card) / D)
    (hMarg : ∀ x ∈ B, (μ.staged ν).event (fun z => x ∈ z.2) ≤ γ * p)
    (hE : ((B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)).card : ℝ) ≤
      bound * B.card)
    (hClose : let contains (S : Finset V) x := x ∈ S
      let π := biasedLaw W hW μ contains p hp hu
      let L := sampleWeight W contains
      ∀ A : Finset V, A ⊆ B → δ ≤ A.card →
        rootDistance (FiniteLaw.product (fun _ : Fin 1 => π))
          (intersectionDensity L A) (intersectionDensity L W) ≤ 2 * ε)
    (q : ℕ) :
    let contains (S : Finset V) x := x ∈ S
    let π := biasedLaw W hW μ contains p hp hu
    let α := π.staged ν
    let L (s : Finset V × Finset V) := sampleWeight W contains s.1
    let c (s : Finset V × Finset V) := (sampleDensity W contains s.1)⁻¹
    ∃ F : Finset V × Finset V → Finset V,
      (∀ s, F s ⊆ B ∧ F s ⊆ s.1) ∧
      (∀ s, (F s).card * c s / B.card ∈ Set.Icc (0 : ℝ) 2) ∧
      α.mean (fun s => (F s).card * c s / B.card) ≤ γ ∧
      (∀ s x, x ∈ F s → mass (fun _ => c s / B.card) (neighborsIn G (F s) x) ≤
        ((F s).card * c s / B.card + γ) / D) ∧
      (FiniteLaw.product (fun _ : Fin q => α)).mean (fun ω =>
        (∑ x ∈ B, (∏ i, L (ω i) x) *
          (if ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * q / 4
            then 1 else 0)) / B.card) ≤ bound + δ / B.card + Real.exp (-(γ * q) / 16) := by
  classical
  intro contains π α L c
  let Y (A : Finset V) (s : Finset V) := (∑ x ∈ A, sampleWeight W contains s x) / A.card
  let raw (s : Finset V × Finset V) := if 0 < (ν s.1).prob s.2 then s.2 else ∅
  let bad (s : Finset V × Finset V) := 2 < Y B s.1
  let F (s : Finset V × Finset V) := if bad s then ∅ else raw s
  let E := B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)
  have hB0 : (0 : ℝ) < B.card := hδ.trans_le hB
  have hraw (s : Finset V × Finset V) : raw s ⊆ B ∧ raw s ⊆ s.1 ∧
      ∀ x ∈ raw s, ((neighborsIn G (raw s) x).card : ℝ) ≤
        ((raw s).card + θ * (s.1 ∩ B).card) / D := by
    by_cases hs : 0 < (ν s.1).prob s.2
    · simpa only [raw, hs, ite_true] using hν s.1 s.2 hs
    · simp [raw, hs]
  have hF (s : Finset V × Finset V) : F s ⊆ B ∧ F s ⊆ s.1 := by
    by_cases hs : bad s
    · simp [F, hs]
    · simp only [F, hs, ite_false]
      exact ⟨(hraw s).1, (hraw s).2.1⟩
  have hc (s : Finset V × Finset V) : 0 ≤ c s :=
    inv_nonneg.mpr (sampleDensity_nonneg _ _ _)
  have hL (s : Finset V × Finset V) (x : V) :
      L s x = if x ∈ s.1 then c s else 0 := by
    by_cases hx : x ∈ s.1 <;> simp [L, c, sampleWeight, contains, hx, one_div]
  have hL0 (s : Finset V × Finset V) (x : V) : 0 ≤ L s x := by
    rw [hL]
    split <;> simp [hc s]
  have hY (s : Finset V × Finset V) : Y B s.1 = ((s.1 ∩ B).card : ℝ) * c s / B.card := by
    simp only [Y, ← show ∀ x, L s x = sampleWeight W contains s.1 x from fun _ => rfl,
      hL, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.inter_comm B s.1]
  have hMass (s : Finset V × Finset V) (A : Finset V) (hA : A ⊆ s.1) :
      mass (fun x => L s x / B.card) A = (A.card : ℝ) * c s / B.card := by
    rw [mass, ← Finset.sum_div]
    simp only [hL, Finset.sum_congr rfl (fun x hx => if_pos (hA hx)),
      Finset.sum_const, nsmul_eq_mul]
  have hRawEvent (x : V) : (μ.staged ν).event (fun s => x ∈ raw s) =
      (μ.staged ν).event (fun s => x ∈ s.2) := by
    simp only [FiniteLaw.staged_event]
    congr 1
    funext s
    simp only [← FiniteLaw.mean_indicator, FiniteLaw.mean]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    by_cases h : 0 < (ν s).prob A
    · simp [raw, h]
    · simp [le_antisymm (le_of_not_gt h) ((ν s).nonneg A)]
  have hMean (x : V) (hx : x ∈ B) :
      α.mean (fun s => L s x * (if x ∈ raw s then 1 else 0)) =
        (μ.staged ν).event (fun s => x ∈ s.2) / p := by
    rw [← hRawEvent]
    exact biased_staged_mean_retaining W hW μ contains hp hu ν (hBW hx)
      (fun s => x ∈ raw s) (fun s hs => (hraw s).2.1 hs)
  have hBtest : rootDistance π (Y B) (Y W) ≤ 2 * ε := by
    rw [← rootDistance_single_intersection π (sampleWeight W contains)]
    exact hClose B (by rfl) hB
  have hStable (A : Finset V) (hAB : A ⊆ B) (hAc : δ ≤ A.card) :
      (∑ x ∈ A, α.mean (fun s => L s x * (if bad s then 1 else 0))) / A.card ≤ γ / 2 := by
    have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hδ.trans_le hAc)
    have hABtest : rootDistance π (Y A) (Y W) ≤ 2 * ε := by
      rw [← rootDistance_single_intersection π (sampleWeight W contains)]
      exact hClose A hAB hAc
    have hv (x : V) : α.mean (fun s => L s x * (if bad s then 1 else 0)) =
        π.mean (fun s => sampleWeight W contains s x * (if 2 < Y B s then 1 else 0)) := by
      rw [show α = π.staged ν from rfl, FiniteLaw.staged_mean]
      congr 1
      funext s
      by_cases hs : 2 < Y B s <;> simp [L, bad, hs, FiniteLaw.mean_const]
    simp_rw [hv]
    exact (mean_weight_of_large_density_le π (sampleWeight W contains) W A B hAne
      (fun s x => hL0 (s, ∅) x)
      (fun x hx => biasedLaw_mean_weight W hW μ contains p hp hu (hBW (hAB hx)))
      (biasedLaw_avg_weight_eq_one W hW μ contains hp hu)
      hABtest hBtest).trans htest
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc s)) hB0.le, ?_⟩
    by_cases hs : bad s
    · simp [F, hs]
    · calc
        _ ≤ ((s.1 ∩ B).card : ℝ) * c s / B.card := by
          apply div_le_div_of_nonneg_right _ hB0.le
          apply mul_le_mul_of_nonneg_right _ (hc s)
          exact_mod_cast Finset.card_le_card (Finset.subset_inter (hF s).2 (hF s).1)
        _ = Y B s.1 := (hY s).symm
        _ ≤ 2 := le_of_not_gt hs
  · have h := mean_retained_position_weight_le W B hW hBW μ contains hp hγ hu ν raw
      (fun s x hx => (hraw s).2.1 hx) (fun x hx => by rw [hRawEvent]; exact hMarg x hx)
      (fun s => ¬ bad s)
    refine Eq.trans_le ?_ h
    congr 1
    funext s
    rw [← hMass s (F s) (hF s).2]
    by_cases hb : bad s
    · simp [F, hb, mass]
    · simp only [hb, not_false_eq_true, ite_true, F, ite_false]
      rw [Finset.inter_eq_right.mpr (hraw s).1]
  · intro s x hx
    have hb : ¬ bad s := fun h => by simpa [F, h] using hx
    have he : F s = raw s := by simp [F, hb]
    have hd : c s / B.card * ((s.1 ∩ B).card : ℝ) ≤ 2 := by
      rw [show c s / B.card * ((s.1 ∩ B).card : ℝ) = Y B s.1 by rw [hY]; ring]
      exact le_of_not_gt hb
    have h := weighted_retention_degree G s.1 B (F s)
      (Finset.subset_inter (hF s).2 (hF s).1) (div_nonneg (hc s) hB0.le) hD hθ htheta hd
      (by rw [he]; exact (hraw s).2.2) x hx
    convert h using 1
    simp only [mass, Finset.sum_const, nsmul_eq_mul]
    ring
  · have h := trimmed_selection_repeated_le α L hL0 B E (Finset.filter_subset _ _) raw bad
      hγ hδ (fun x hx => by
        simp only [α, FiniteLaw.staged_mean, L, FiniteLaw.mean_const]
        exact biasedLaw_mean_weight W hW μ contains p hp hu (hBW hx))
      (fun x hx hne => by
        rw [hMean x hx, le_div_iff₀ hp]
        exact le_of_not_gt (fun hh => hne (Finset.mem_filter.mpr ⟨hx, hh⟩)))
      hStable q
    refine h.trans (add_le_add_left ?_ _)
    rw [add_div]
    exact add_le_add_left ((div_le_iff₀ hB0).mpr hE) _
end LocallyRamsey
end

-- LocallyRamsey.Lower.CountedRetention
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem mean_rejected_first_position (μ : FiniteLaw Ω) (W B : Finset V)
    (hBW : B ⊆ W) (L : Ω → V → ℝ) (hL0 : ∀ s x, 0 ≤ L s x)
    (hL1 : ∀ x ∈ W, μ.mean (fun s => L s x) = 1)
    (F T : Ω → Finset V) (c : Ω → ℝ)
    (hFB : ∀ s, F s ⊆ B) (hFT : ∀ s, F s ⊆ T s)
    (hrow : ∀ s x, x ∈ W → L s x = if x ∈ T s then c s else 0)
    (hT : ∀ s, T s ⊆ W) (hc : ∀ s, 0 ≤ c s)
    {q : ℕ} (good : (Fin (q + 1) → Ω) → Prop) [DecidablePred good]
    (enabled : Ω → Prop) [DecidablePred enabled]
    (hEnable : ∀ s ω, good (Fin.cons (α := fun _ => Ω) s ω) → enabled s)
    (hGood : ∀ s ω, good (Fin.cons (α := fun _ => Ω) s ω) → intersectionDensity L (T s) ω ≤ 2)
    {τ ε γ : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hmean : μ.mean (fun s => (F s).card * c s / B.card) ≤ γ)
    (hClose : ∀ s, enabled s → (F s).card * c s / B.card ≤ τ ∨
      rootDistance (FiniteLaw.product (fun _ : Fin q => μ))
        (intersectionDensity L (F s)) (intersectionDensity L (T s)) ≤ 2 * ε) :
    let z (s : Ω) := (F s).card * c s / B.card
    let weight (ω : Fin (q + 1) → Ω) := fun x => (∏ i, L (ω i) x) / B.card
    (FiniteLaw.product (fun _ : Fin (q + 1) => μ)).mean (fun ω =>
      if good ω ∧ 16 * z (ω 0) < mass (weight ω) (F (ω 0))
      then mass (weight ω) (F (ω 0)) else 0) ≤ τ + 8 * ε * γ := by
  classical
  intro z weight
  rw [FiniteLaw.mean_split_first]
  let ν := FiniteLaw.product (fun _ : Fin q => μ)
  have hMass (s : Ω) (ω : Fin q → Ω) :
      mass (weight (Fin.cons (α := fun _ => Ω) s ω)) (F s) = z s * intersectionDensity L (F s) ω := by
    have he (x : V) (hx : x ∈ F s) :
        (∏ i : Fin (q + 1), L ((Fin.cons (α := fun _ => Ω) s ω) i) x) = c s * ∏ i, L (ω i) x := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hrow s x (hBW (hFB s hx)), hFT s hx, ite_true]
    simp only [mass, weight, ← Finset.sum_div, Finset.sum_congr rfl he, ← Finset.mul_sum,
      intersectionDensity, z]
    by_cases hF : F s = ∅
    · simp [hF]
    · have hn : ((F s).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
      by_cases hB : (B.card : ℝ) = 0
      · simp [hB]
      · field_simp
  have hBound (s : Ω) : ν.mean (fun ω =>
      if good (Fin.cons (α := fun _ => Ω) s ω) ∧ 16 * z s < z s * intersectionDensity L (F s) ω
      then z s * intersectionDensity L (F s) ω else 0) ≤ τ + 8 * ε * z s := by
    have hz : 0 ≤ z s := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc s)) (Nat.cast_nonneg _)
    by_cases hs : enabled s
    · by_cases hf : (F s).Nonempty
      · exact mean_discarded_position_le ν (intersectionDensity L (F s)) (intersectionDensity L (T s))
          (intersectionDensity_nonneg L hL0 _) (intersectionDensity_nonneg L hL0 _)
          (mean_intersectionDensity μ L (F s) hf (fun x hx => hL1 x (hBW (hFB s hx))) q)
          (fun ω => good (Fin.cons (α := fun _ => Ω) s ω)) (hGood s) hz hτ hε (hClose s hs)
      · have he := Finset.not_nonempty_iff_eq_empty.mp hf
        have hz' : z s = 0 := by simp [z, he]
        simp [hz', ν.mean_const, hτ]
    · have hno (ω : Fin q → Ω) : ¬ good (Fin.cons (α := fun _ => Ω) s ω) := fun hg => hs (hEnable s ω hg)
      simpa [hno, ν.mean_const] using add_nonneg hτ (mul_nonneg (by positivity) hz)
  simp only [Fin.cons_zero, hMass]
  refine (μ.mean_mono hBound).trans ?_
  rw [μ.mean_add, μ.mean_const, μ.mean_mul_const]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ 8 * ε)) τ
theorem mean_counted_group_loss (μ : FiniteLaw Ω) (W B : Finset V)
    (hBW : B ⊆ W) (L : Ω → V → ℝ) (hL0 : ∀ s x, 0 ≤ L s x)
    (hL1 : ∀ x ∈ W, μ.mean (fun s => L s x) = 1)
    (F T : Ω → Finset V) (c : Ω → ℝ)
    (hFB : ∀ s, F s ⊆ B) (hFT : ∀ s, F s ⊆ T s)
    (hrow : ∀ s x, x ∈ W → L s x = if x ∈ T s then c s else 0)
    (hT : ∀ s, T s ⊆ W) (hc : ∀ s, 0 ≤ c s)
    {q : ℕ} (good : (Fin (q + 1) → Ω) → Prop) [DecidablePred good]
    (hSymm : ∀ (π : Equiv.Perm (Fin (q + 1))) (ω : Fin (q + 1) → Ω), good (ω ∘ π) ↔ good ω)
    (enabled : Ω → Prop) [DecidablePred enabled]
    (hEnable : ∀ s ω, good (Fin.cons (α := fun _ => Ω) s ω) → enabled s)
    (hGood : ∀ s ω, good (Fin.cons (α := fun _ => Ω) s ω) → intersectionDensity L (T s) ω ≤ 2)
    {τ ε γ initial : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hmean : μ.mean (fun s => (F s).card * c s / B.card) ≤ γ)
    (hClose : ∀ s, enabled s → (F s).card * c s / B.card ≤ τ ∨
      rootDistance (FiniteLaw.product (fun _ : Fin q => μ))
        (intersectionDensity L (F s)) (intersectionDensity L (T s)) ≤ 2 * ε)
    (hInit : (FiniteLaw.product (fun _ : Fin (q + 1) => μ)).mean (fun ω =>
      (∑ x ∈ B, (∏ i, L (ω i) x) *
        (if ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * (q + 1) / 4
          then 1 else 0)) / B.card) ≤ initial) :
    let z (s : Ω) := (F s).card * c s / B.card
    let weight (ω : Fin (q + 1) → Ω) := fun x => (∏ i, L (ω i) x) / B.card
    let counted (ω : Fin (q + 1) → Ω) :=
      Finset.univ.filter (fun i => mass (weight ω) (F (ω i)) ≤ 16 * z (ω i))
    (FiniteLaw.product (fun _ : Fin (q + 1) => μ)).mean (fun ω =>
      if good ω then mass (weight ω) (B.filter fun x =>
        (((counted ω).filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * (q + 1) / 8) else 0) ≤
      initial + (q + 1) * (τ + 8 * ε * γ) / (γ * (q + 1) / 8) := by
  classical
  intro z weight counted
  let ν := FiniteLaw.product (fun _ : Fin (q + 1) => μ)
  let loss (i : Fin (q + 1)) (ω : Fin (q + 1) → Ω) :=
    if good ω ∧ 16 * z (ω i) < mass (weight ω) (F (ω i)) then mass (weight ω) (F (ω i)) else 0
  have hw (ω : Fin (q + 1) → Ω) (x : V) : 0 ≤ weight ω x :=
    div_nonneg (Finset.prod_nonneg fun i _ => hL0 (ω i) x) (Nat.cast_nonneg _)
  have h0 : ν.mean (loss 0) ≤ τ + 8 * ε * γ :=
    mean_rejected_first_position μ W B hBW L hL0 hL1 F T c hFB hFT hrow hT hc
      good enabled hEnable hGood hτ hε hmean hClose
  have hswap (i : Fin (q + 1)) : ν.mean (loss i) = ν.mean (loss 0) := by
    let π := Equiv.swap (0 : Fin (q + 1)) i
    have hp : π 0 = i := Equiv.swap_apply_left _ _
    have he (ω : Fin (q + 1) → Ω) : weight (ω ∘ π) = weight ω := by
      funext x
      dsimp [weight, Function.comp_apply]
      congr 1
      exact Fintype.prod_equiv π (fun j => L (ω (π j)) x)
        (fun j => L (ω j) x) (fun _ => rfl)
    have htest (ω : Fin (q + 1) → Ω) : loss i ω = loss 0 (ω ∘ π) := by
      simp only [loss, hSymm, Function.comp_apply, hp, he]
    rw [show loss i = fun ω => loss 0 (ω ∘ π) from funext htest]
    exact FiniteLaw.mean_injective_projection μ π π.injective (loss 0)
  have hCount (ω : Fin (q + 1) → Ω) (i : Fin (q + 1)) :
      i ∉ counted ω ↔ 16 * z (ω i) < mass (weight ω) (F (ω i)) := by
    simp [counted, not_le]
  have hLoss (i : Fin (q + 1)) : ν.mean (fun ω =>
      if good ω ∧ i ∉ counted ω then mass (weight ω) (B ∩ F (ω i)) else 0) ≤ τ + 8 * ε * γ := by
    simp only [hCount, fun (ω : Fin (q + 1) → Ω) => Finset.inter_eq_right.mpr (hFB (ω i))]
    exact (hswap i).trans_le h0
  have hI : ν.mean (fun ω => mass (weight ω) (B.filter (fun x =>
      ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < 2 * (γ * (q + 1) / 8)))) ≤ initial := by
    have hEq (ω : Fin (q + 1) → Ω) :
        mass (weight ω) (B.filter (fun x => ((Finset.univ.filter (fun i =>
          x ∈ F (ω i))).card : ℝ) < 2 * (γ * (q + 1) / 8))) =
        (∑ x ∈ B, (∏ i, L (ω i) x) *
          (if ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * (q + 1) / 4
            then 1 else 0)) / B.card := by
      rw [show 2 * (γ * (q + 1) / 8) = γ * (q + 1) / 4 by ring]
      unfold mass
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [weight]
      split <;> simp_all
    simp_rw [hEq]
    exact hInit
  simpa only [Nat.cast_succ] using mean_weight_after_position_tests_le ν B weight hw
    (fun ω i => F (ω i)) good counted (show 0 < γ * (q + 1) / 8 by positivity) hI hLoss
end LocallyRamsey
end

-- LocallyRamsey.Lower.GoodIntersections
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem intersectionDensity_cons_sample
    (W : Finset V) (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    (s : Ω) {q : ℕ} (ω : Fin q → Ω) :
    let T := W.filter (contains s)
    intersectionDensity (sampleWeight W contains) W (Fin.cons s ω) =
      intersectionDensity (sampleWeight W contains) T ω := by
  classical
  intro T
  let L := sampleWeight W contains
  let ρ := sampleDensity W contains s
  have hc : ρ = (T.card : ℝ) / W.card := by
    change sampleDensity W contains s = _
    unfold sampleDensity
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, T]
  have hw (x : V) (hx : x ∈ W) :
      L s x = if x ∈ T then 1 / ρ else 0 := by
    by_cases h : contains s x <;> simp [L, sampleWeight, T, ρ, h, hx]
  rw [show intersectionDensity L W (Fin.cons s ω) =
    ((T.card : ℝ) * (1 / ρ) / W.card) * intersectionDensity L T ω from
    intersectionDensity_cons_of_constant L W T (Finset.filter_subset _ _) s hw ω]
  by_cases hT : T.Nonempty
  · have hW : W.Nonempty := hT.mono (Finset.filter_subset _ _)
    have hT0 : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_ne_zero
    have hW0 : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_ne_zero
    rw [hc, show (T.card : ℝ) * (1 / ((T.card : ℝ) / W.card)) / W.card = 1 by field_simp, one_mul]
  · have hnil : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hnil, intersectionDensity]
private theorem card_positions_away_from (k : ℕ) (i : Fin (k + 1)) :
    Fintype.card {j : Fin (k + 1) // j ≠ i} = k := by
  classical
  have he : {j : Fin (k + 1) | j ≠ i} = ({i} : Set (Fin (k + 1)))ᶜ := by ext; simp
  change Fintype.card ↥{j : Fin (k + 1) | j ≠ i} = k
  simp only [he, Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel]
theorem event_bad_biased_group_le
    (W : Finset V) (hW : W.Nonempty) (μ : FiniteLaw Ω)
    (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    {p τ ε : ℝ} (hp : 0 < p) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ W, μ.event (fun s => contains s x) = p) (k : ℕ)
    (hClose : let π := biasedLaw W hW μ contains p hp hu
      let L := sampleWeight W contains
      ∀ s, τ ≤ sampleDensity W contains s →
        rootDistance (FiniteLaw.product (fun _ : Fin k => π))
          (intersectionDensity L (W.filter (contains s))) (intersectionDensity L W) ≤ 2 * ε) :
    let π := biasedLaw W hW μ contains p hp hu
    let L := sampleWeight W contains
    let Y := intersectionDensity L W
    (FiniteLaw.product (fun _ : Fin (k + 1) => π)).event (fun z =>
      Y z < 1 / 2 ∨ 2 < Y z ∨ ∃ i, sampleDensity W contains (z i) < τ) ≤
      ((k + 1 : ℕ) : ℝ) * (32 * (2 * ε + 2 * (τ / p)) + τ / p) := by
  classical
  intro π L Y
  let e (i : Fin (k + 1)) := Fintype.equivOfCardEq
    (show Fintype.card (Fin k) = Fintype.card {j : Fin (k + 1) // j ≠ i} by
      rw [Fintype.card_fin, card_positions_away_from])
  let omitted (i : Fin (k + 1)) (z : Fin (k + 1) → Ω) :=
    intersectionDensity L W (fun j => z (e i j).val)
  have hY0 (z : Fin (k + 1) → Ω) : 0 ≤ Y z :=
    intersectionDensity_nonneg L (fun s x => by
      change 0 ≤ (if contains s x then 1 else 0) / sampleDensity W contains s
      apply div_nonneg _ (sampleDensity_nonneg W contains s)
      split <;> norm_num) W z
  have hL0 (s : Ω) (x : V) : 0 ≤ L s x := by
    change 0 ≤ (if contains s x then 1 else 0) / sampleDensity W contains s
    apply div_nonneg _ (sampleDensity_nonneg W contains s)
    split <;> norm_num
  have hL1 (x : V) (hx : x ∈ W) : π.mean (fun s => L s x) = 1 :=
    biasedLaw_mean_weight W hW μ contains p hp hu hx
  refine FiniteLaw.event_bad_intersection_group_le π (k + 1) Y omitted ?_ hY0
    (mean_intersectionDensity π L W hW hL1 (k + 1)) _ (biasedLaw_event_small_density_le W hW μ contains hp hτ.le hu) ?_
  · intro i z z' hz
    dsimp [omitted]
    congr 1
    funext j
    exact hz _ (e i j).property
  · intro i
    let extra (s : Ω) (w : Fin k → Ω) :=
      (Real.sqrt (intersectionDensity L (W.filter (contains s)) w) -
        Real.sqrt (intersectionDensity L W w)) ^ 2
    let Q (s : Ω × ({j : Fin (k + 1) // j ≠ i} → Ω)) := extra s.1 (s.2 ∘ e i)
    have hFull (z : Fin (k + 1) → Ω) :
        Y z = intersectionDensity L W (Fin.cons (z i) (fun j => z (e i j).val)) := by
      unfold Y intersectionDensity
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      calc
        _ = L (z i) x * ∏ j ∈ Finset.univ.erase i, L (z j) x :=
          (Finset.mul_prod_erase _ (fun j => L (z j) x) (Finset.mem_univ i)).symm
        _ = L (z i) x * ∏ j : Fin k, L (z (e i j).val) x := by
          congr 1
          have hE := Fintype.prod_equiv (e i) (fun j => L (z (e i j).val) x)
            (fun j : {j : Fin (k + 1) // j ≠ i} => L (z j.val) x) (fun _ => rfl)
          rw [hE]
          exact Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (by simp) (fun j => L (z j) x)
        _ = _ := by rw [Fin.prod_univ_succ]; rfl
    have he (z : Fin (k + 1) → Ω) :
        (Real.sqrt (Y z) - Real.sqrt (omitted i z)) ^ 2 = Q (z i, fun j => z j.val) := by
      have ht : intersectionDensity L W (Fin.cons (z i) (fun j => z (e i j).val)) =
          intersectionDensity L (W.filter (contains (z i))) (fun j => z (e i j).val) :=
        intersectionDensity_cons_sample W contains (z i) (fun j => z (e i j).val)
      rw [hFull z, ht]
      rfl
    simp_rw [he]
    rw [FiniteLaw.mean_split_at (fun _ => π) i Q, FiniteLaw.staged_mean]
    have hProj (s : Ω) :
        (FiniteLaw.product (fun _ : {j : Fin (k + 1) // j ≠ i} => π)).mean
          (fun w => Q (s, w)) =
        (FiniteLaw.product (fun _ : Fin k => π)).mean (extra s) :=
      FiniteLaw.mean_injective_projection π (e i) (e i).injective (extra s)
    simp_rw [hProj]
    let ν := FiniteLaw.product (fun _ : Fin k => π)
    have hcond (s : Ω) : ν.mean (extra s) ≤
        2 * ε + 2 * (if sampleDensity W contains s < τ then 1 else 0) := by
      by_cases hs : sampleDensity W contains s < τ
      · let T := W.filter (contains s)
        have hW1 := mean_intersectionDensity π L W hW hL1 k
        have hT1 : ν.mean (intersectionDensity L T) ≤ 1 := by
          by_cases hT : T.Nonempty
          · exact (mean_intersectionDensity π L T hT
              (fun x hx => hL1 x (Finset.filter_subset _ _ hx)) k).le
          · have hn : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
            have hf : intersectionDensity L (∅ : Finset V) = (fun _ : Fin k → Ω => 0) := by
              funext w
              simp [intersectionDensity]
            rw [hn, hf, ν.mean_const]
            norm_num
        have hY (B : Finset V) (w : Fin k → Ω) :
            (Real.sqrt (intersectionDensity L B w)) ^ 2 = intersectionDensity L B w :=
          Real.sq_sqrt (intersectionDensity_nonneg L hL0 B w)
        have ht (w : Fin k → Ω) : extra s w ≤ intersectionDensity L T w + intersectionDensity L W w := by
          change (Real.sqrt (intersectionDensity L T w) - Real.sqrt (intersectionDensity L W w)) ^ 2 ≤ _
          nlinarith only [hY T w, hY W w,
            mul_nonneg (Real.sqrt_nonneg (intersectionDensity L T w)) (Real.sqrt_nonneg (intersectionDensity L W w))]
        have hb := ν.mean_mono ht
        rw [ν.mean_add, hW1] at hb
        simp only [hs, ite_true, mul_one]
        linarith only [hb, hT1, hε]
      · simp only [hs, ite_false, mul_zero, add_zero]
        exact hClose s (le_of_not_gt hs)
    refine (π.mean_mono hcond).trans ?_
    rw [π.mean_add, π.mean_const, π.mean_mul_const, π.mean_indicator]
    have hp' := biasedLaw_event_small_density_le W hW μ contains hp hτ.le hu
    linarith only [hp']
theorem intersectionDensity_eq_card (W B : Finset V)
    (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)] {q : ℕ} (z : Fin q → Ω) :
    let C := B.filter (fun x => ∀ i, contains (z i) x)
    intersectionDensity (sampleWeight W contains) B z =
      (C.card : ℝ) / ((B.card : ℝ) * ∏ i, sampleDensity W contains (z i)) := by
  classical
  intro C
  have hprod (x : V) : (∏ i, sampleWeight W contains (z i) x) =
      (if ∀ i, contains (z i) x then 1 else 0) / ∏ i, sampleDensity W contains (z i) := by
    rw [show (∏ i, sampleWeight W contains (z i) x) =
      (∏ i, (if contains (z i) x then (1 : ℝ) else 0)) / ∏ i, sampleDensity W contains (z i) from
      Finset.prod_div_distrib _ _]
    congr 1
    by_cases h : ∀ i, contains (z i) x
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  unfold intersectionDensity
  simp_rw [hprod, ← Finset.sum_div]
  rw [div_div, mul_comm (∏ i, sampleDensity W contains (z i))]
  congr 1
  simp [C]
theorem good_intersection_support (W : Finset V) (hW : W.Nonempty)
    (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)] {q : ℕ} (z : Fin q → Ω)
    {τ : ℝ} (hτ : 0 < τ) (hρ : ∀ i, τ ≤ sampleDensity W contains (z i))
    (hY : (1 : ℝ) / 2 ≤ intersectionDensity (sampleWeight W contains) W z) :
    let C := W.filter (fun x => ∀ i, contains (z i) x)
    (W.card : ℝ) * τ ^ q / 2 ≤ C.card ∧
      ∀ x ∈ C, (1 : ℝ) / C.card ≤ 2 * (∏ i, sampleWeight W contains (z i) x) / W.card := by
  classical
  intro C
  let ρ (s : Ω) := sampleDensity W contains s
  let f := ∏ i, ρ (z i)
  have hf : 0 < f := Finset.prod_pos (fun i _ => hτ.trans_le (hρ i))
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hfac : τ ^ q ≤ f := by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin q)))
      (fun _ _ => hτ.le) (fun i _ => hρ i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hY' : (1 : ℝ) / 2 ≤ (C.card : ℝ) / ((W.card : ℝ) * f) :=
    hY.trans_eq (intersectionDensity_eq_card W W contains z)
  have h := (le_div_iff₀ (mul_pos hWpos hf)).mp hY'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hfac hWpos.le
    linarith only [h, hh]
  · intro x hx
    have hxC : ∀ i, contains (z i) x := (Finset.mem_filter.mp hx).2
    have he : (∏ i, sampleWeight W contains (z i) x) = 1 / f := by
      simp only [sampleWeight, hxC, ite_true, Finset.prod_div_distrib, Finset.prod_const_one, f, ρ]
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
    rw [he, mul_div_assoc, div_div, mul_comm f, mul_one_div,
      div_le_div_iff₀ hCpos (mul_pos hWpos hf), one_mul]
    linarith only [h]
end LocallyRamsey
end

-- LocallyRamsey.Lower.PreparedGroupRetention
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem rootDistance_product_staged (π : FiniteLaw (Finset V))
    (ν : Finset V → FiniteLaw (Finset V)) (L : Finset V → V → ℝ)
    (A B : Finset V) (q : ℕ) :
    rootDistance (FiniteLaw.product (fun _ : Fin q => π.staged ν))
      (intersectionDensity (fun s : Finset V × Finset V => L s.1) A)
      (intersectionDensity (fun s : Finset V × Finset V => L s.1) B) =
    rootDistance (FiniteLaw.product (fun _ : Fin q => π))
      (intersectionDensity L A) (intersectionDensity L B) := by
  rw [rootDistance, rootDistance, FiniteLaw.mean_product_of_staged]
  congr 1
  funext ω
  exact (FiniteLaw.product (fun i : Fin q => ν (ω i))).mean_const
    ((√(intersectionDensity L A ω) - √(intersectionDensity L B ω)) ^ 2)
def goodPositionGroup {Ω : Type*} [Fintype Ω]
    (W : Finset V) (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    {q : ℕ} (ρ : ℝ) (ω : Fin q → Ω) : Prop :=
  1 / 2 ≤ intersectionDensity (sampleWeight W contains) W ω ∧
  intersectionDensity (sampleWeight W contains) W ω ≤ 2 ∧
  ∀ i, ρ ≤ sampleDensity W contains (ω i)
def keptPositionGroup {Ω : Type*} [Fintype Ω]
    (W B : Finset V) (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    {q : ℕ} (ρ : ℝ) (ω : Fin q → Ω) : Prop :=
  goodPositionGroup W contains ρ ω ∧ intersectionDensity (sampleWeight W contains) B ω ≤ 8
noncomputable def poorlyRetainedMass {Ω : Type*} [Fintype Ω]
    (B : Finset V) (L : Ω → V → ℝ) (F : Ω → Finset V) (c : Ω → ℝ)
    {q : ℕ} (γ : ℝ) (kept : (Fin q → Ω) → Prop) (ω : Fin q → Ω) : ℝ := by
  classical
  let w (x : V) := (∏ i, L (ω i) x) / B.card
  let counted := Finset.univ.filter (fun i => mass w (F (ω i)) ≤ 16 * ((F (ω i)).card * c (ω i) / B.card))
  exact if kept ω then mass w (B.filter fun x =>
    ((counted.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * q / 8) else 0
set_option maxHeartbeats 1000000 in
theorem prepared_group_retention (W B : Finset V) (hW : W.Nonempty) (hBW : B ⊆ W)
    (π : FiniteLaw (Finset V)) (ν : Finset V → FiniteLaw (Finset V))
    (F : Finset V × Finset V → Finset V) (hF : ∀ s, F s ⊆ B ∧ F s ⊆ s.1)
    {k : ℕ} {ρ γ ε δ small initial : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hB : δ ≤ B.card) (hδW : δ ≤ ρ * W.card)
    (hsmall : δ / (ρ * B.card) ≤ small)
    (hεγ : ε ≤ γ / 4)
    (hBudget : initial + (8 * small / γ + 64 * ε) ≤ γ / 32)
    (hWeight : ∀ x ∈ W, π.mean (fun S => sampleWeight W (fun S x => x ∈ S) S x) = 1)
    (hClose : let L := sampleWeight W (fun (S : Finset V) x => x ∈ S)
      ∀ j ≤ k + 1, ∀ U T : Finset V, U ⊆ W → T ⊆ W → δ ≤ U.card → δ ≤ T.card →
      rootDistance (FiniteLaw.product (fun _ : Fin j => π))
        (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε)
    (hMean : let c (s : Finset V × Finset V) := (sampleDensity W (fun S x => x ∈ S) s.1)⁻¹
      (π.staged ν).mean (fun s => (F s).card * c s / B.card) ≤ γ)
    (hInit : let L (s : Finset V × Finset V) := sampleWeight W (fun S x => x ∈ S) s.1
      (FiniteLaw.product (fun _ : Fin (k + 1) => π.staged ν)).mean (fun ω =>
        (∑ x ∈ B, (∏ i, L (ω i) x) *
          (if ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * (k + 1) / 4
            then 1 else 0)) / B.card) ≤ initial) :
    let contains (S : Finset V) x := x ∈ S
    let L (s : Finset V × Finset V) := sampleWeight W contains s.1
    let c (s : Finset V × Finset V) := (sampleDensity W contains s.1)⁻¹
    let good (ω : Fin (k + 1) → Finset V × Finset V) := goodPositionGroup W contains ρ (Prod.fst ∘ ω)
    let kept (ω : Fin (k + 1) → Finset V × Finset V) := keptPositionGroup W B contains ρ (Prod.fst ∘ ω)
    let loss := poorlyRetainedMass B L F c γ kept
    ((FiniteLaw.product (fun _ : Fin (k + 1) => π.staged ν)).event
      (fun ω => good ω ∧ 8 < intersectionDensity L B ω) ≤ γ / 4) ∧
    (∀ ω, loss ω ∈ Set.Icc (0 : ℝ) 8) ∧
    (FiniteLaw.product (fun _ : Fin (k + 1) => π.staged ν)).mean loss ≤ γ / 32 := by
  classical
  intro contains L c good kept loss
  let μ := π.staged ν
  let T (s : Finset V × Finset V) := W.filter (fun x => x ∈ s.1)
  let enabled (s : Finset V × Finset V) := ρ ≤ sampleDensity W contains s.1
  have hB0 : (0 : ℝ) < B.card := hδ.trans_le hB
  have hBne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB0)
  have hδW' : δ ≤ (W.card : ℝ) := hB.trans (by exact_mod_cast Finset.card_le_card hBW)
  have hc (s : Finset V × Finset V) : 0 ≤ c s :=
    inv_nonneg.mpr (sampleDensity_nonneg _ _ _)
  have hrow (s : Finset V × Finset V) (x : V) (hx : x ∈ W) :
      L s x = if x ∈ T s then c s else 0 := by
    by_cases h : x ∈ s.1 <;> simp [L, T, c, contains, sampleWeight, hx, h, one_div]
  have hL0 (s : Finset V × Finset V) (x : V) : 0 ≤ L s x := by
    by_cases h : x ∈ s.1 <;> simp [L, c, sampleWeight, contains, h, one_div, hc s]
  have hL1 (x : V) (hx : x ∈ W) : μ.mean (fun s => L s x) = 1 := by
    rw [show μ = π.staged ν from rfl, FiniteLaw.staged_mean]
    have he (S : Finset V) : (ν S).mean (fun _ => L (S, ∅) x) = L (S, ∅) x :=
      (ν S).mean_const _
    change (π.mean fun S => (ν S).mean (fun _ => L (S, ∅) x)) = 1
    simp_rw [he]
    exact hWeight x hx
  have hT (s : Finset V × Finset V) : T s ⊆ W := Finset.filter_subset _ _
  have hFT (s : Finset V × Finset V) : F s ⊆ T s := fun x hx =>
    Finset.mem_filter.mpr ⟨hBW ((hF s).1 hx), (hF s).2 hx⟩
  have hDist (j : ℕ) (hj : j ≤ k + 1) (U T' : Finset V) (hU : U ⊆ W) (hT' : T' ⊆ W)
      (hUc : δ ≤ U.card) (hTc : δ ≤ T'.card) :
      rootDistance (FiniteLaw.product (fun _ : Fin j => μ))
        (intersectionDensity L U) (intersectionDensity L T') ≤ 2 * ε := by
    rw [rootDistance_product_staged]
    exact hClose j hj U T' hU hT' hUc hTc
  have hClose' (s : Finset V × Finset V) (hs : enabled s) :
      (F s).card * c s / B.card ≤ small ∨
      rootDistance (FiniteLaw.product (fun _ : Fin k => μ))
        (intersectionDensity L (F s)) (intersectionDensity L (T s)) ≤ 2 * ε := by
    by_cases hlarge : δ ≤ ((F s).card : ℝ)
    · right
      refine hDist k (Nat.le_succ _) _ _ ((hF s).1.trans hBW) (hT s) hlarge ?_
      have he : sampleDensity W contains s.1 * W.card = (T s).card := by
        unfold sampleDensity
        rw [div_mul_cancel₀ _ (by exact_mod_cast hW.card_ne_zero)]
        simp only [contains, T, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← he]
      exact hδW.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
    · left
      have hcs : c s ≤ ρ⁻¹ := inv_anti₀ hρ hs
      refine le_trans ?_ hsmall
      rw [← div_div, div_eq_mul_inv δ ρ]
      apply div_le_div_of_nonneg_right _ hB0.le
      exact mul_le_mul (le_of_not_ge hlarge) hcs (hc s) hδ.le
  have hSymm (e : Equiv.Perm (Fin (k + 1))) (ω : Fin (k + 1) → Finset V × Finset V) :
      kept (ω ∘ e) ↔ kept ω := by
    have he (A : Finset V) : intersectionDensity L A (ω ∘ e) = intersectionDensity L A ω := by
      unfold intersectionDensity
      congr 1
      exact Finset.sum_congr rfl (fun x _ =>
        Fintype.prod_equiv e (fun i => L (ω (e i)) x) (fun i => L (ω i) x) (fun _ => rfl))
    have hr : (∀ i, ρ ≤ sampleDensity W contains ((ω ∘ e) i).1) ↔
        ∀ i, ρ ≤ sampleDensity W contains (ω i).1 :=
      (e.surjective.forall (p := fun i => ρ ≤ sampleDensity W contains (ω i).1)).symm
    change (1 / 2 ≤ intersectionDensity L W (ω ∘ e) ∧
      intersectionDensity L W (ω ∘ e) ≤ 2 ∧ (∀ i, ρ ≤ sampleDensity W contains ((ω ∘ e) i).1)) ∧
      intersectionDensity L B (ω ∘ e) ≤ 8 ↔ _
    rw [he W, he B, hr]
    rfl
  have hEnable (s : Finset V × Finset V) (ω : Fin k → Finset V × Finset V)
      (hg : kept (Fin.cons s ω)) : enabled s := hg.1.2.2 0
  have hGood (s : Finset V × Finset V) (ω : Fin k → Finset V × Finset V)
      (hg : kept (Fin.cons s ω)) : intersectionDensity L (T s) ω ≤ 2 := by
    have he : Prod.fst ∘ Fin.cons s ω = Fin.cons s.1 (Prod.fst ∘ ω) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have htest' := hg.1.2.1
    change intersectionDensity (sampleWeight W contains) W (Prod.fst ∘ Fin.cons s ω) ≤ 2 at htest'
    rw [he, intersectionDensity_cons_sample] at htest'
    exact htest'
  have hsmall0 : 0 ≤ small := (by positivity : 0 ≤ δ / (ρ * B.card)).trans hsmall
  refine ⟨?_, ?_, ?_⟩
  · exact (event_reject_group_le (FiniteLaw.product (fun _ : Fin (k + 1) => μ))
      (intersectionDensity L B) (intersectionDensity L W)
      (intersectionDensity_nonneg L hL0 _) (intersectionDensity_nonneg L hL0 _)
      (mean_intersectionDensity μ L B hBne (fun x hx => hL1 x (hBW hx)) _)
      good (fun ω h => h.2.1) (hDist _ le_rfl B W hBW (by rfl) hB hδW')).trans hεγ
  · intro ω
    by_cases h : kept ω
    · simp only [loss, poorlyRetainedMass, h, ite_true]
      have hw (x : V) : 0 ≤ (∏ i, L (ω i) x) / B.card :=
        div_nonneg (Finset.prod_nonneg fun i _ => hL0 (ω i) x) hB0.le
      refine ⟨Finset.sum_nonneg (fun x _ => hw x), ?_⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => hw x)).trans ?_
      rw [← Finset.sum_div]
      exact h.2
    · simp [loss, poorlyRetainedMass, h, Set.mem_Icc]
  · have h := mean_counted_group_loss μ W B hBW L hL0 hL1 F T c
      (fun s => (hF s).1) hFT hrow hT hc kept hSymm enabled hEnable hGood
      hsmall0 hε hγ hMean hClose' hInit
    have he : ((k : ℝ) + 1) * (small + 8 * ε * γ) / (γ * ((k : ℝ) + 1) / 8) =
        8 * small / γ + 64 * ε := by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      <;> ring
    rw [he] at h
    apply le_trans _ hBudget
    convert h using 1
    apply congrArg (FiniteLaw.mean _)
    funext ω
    by_cases hg : kept ω <;> simp [loss, poorlyRetainedMass, hg]
end LocallyRamsey
end

-- LocallyRamsey.Lower.RetainedGroups
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V I Ω T : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {q : ℕ}
abbrev PositionGroup (I : Type*) [Fintype I] [DecidableEq I] (q : ℕ) :=
  ↥((Finset.univ : Finset I).powersetCard q)
noncomputable def groupPosition (J : PositionGroup I q) (i : Fin q) : I :=
  ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).val
theorem groupPosition_mem (J : PositionGroup I q) (i : Fin q) : groupPosition J i ∈ J.val :=
  ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).property
theorem groupPosition_prod (J : PositionGroup I q) (L : I → ℝ) :
    (∏ i : Fin q, L (groupPosition J i)) = ∏ i ∈ J.val, L i := by
  let e := (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm
  simpa only [groupPosition] using
    (Fintype.prod_equiv e (fun i => L (e i).val) (fun i => L i.val) (fun _ => rfl)).trans
      (Finset.prod_coe_sort J.val L)
variable [Fintype Ω]
structure RetainedGroups (V I Ω : Type*) where
  region : Finset V
  revealed : Finset I
  outcome : I → Ω
  factor : Ω → V → ℝ
  retained : Ω → Finset V
  singleFactor : Ω → ℝ
  good : Finset I → Prop
  quota : ℝ
namespace RetainedGroups
variable (u : RetainedGroups V I Ω)
noncomputable def positionMass (i : I) : ℝ :=
  ((u.retained (u.outcome i)).card : ℝ) * u.singleFactor (u.outcome i) / u.region.card
noncomputable def rawWeight (J : Finset I) (x : V) : ℝ :=
  (∏ i ∈ J, u.factor (u.outcome i) x) / u.region.card
def kept (J : Finset I) : Prop :=
  Disjoint u.revealed J ∧ u.good J ∧ mass (u.rawWeight J) u.region ≤ 8
noncomputable def weight (J : Finset I) (x : V) : ℝ :=
  if u.kept J then u.rawWeight J x else 0
noncomputable def survivors (J : PositionGroup I q) (i : Fin q) : Finset V := by
  classical
  let p := groupPosition J i
  exact if mass (u.rawWeight J.val) (u.retained (u.outcome p)) ≤ 16 * u.positionMass p
    then u.retained (u.outcome p) else ∅
noncomputable def bad (J : PositionGroup I q) : Finset V := by
  classical
  exact u.region.filter (fun x =>
    ((Finset.univ.filter (fun i => x ∈ u.survivors J i)).card : ℝ) < u.quota / 8 * q)
theorem weight_nonneg (hL : ∀ s x, 0 ≤ u.factor s x) (J : Finset I) (x : V) :
    0 ≤ u.weight J x := by
  unfold weight rawWeight
  split
  · exact div_nonneg (Finset.prod_nonneg fun i _ => hL _ _) (Nat.cast_nonneg _)
  · exact le_rfl
theorem mass_weight_le (J : Finset I) : mass (u.weight J) u.region ≤ 8 := by
  by_cases h : u.kept J
  · have he : u.weight J = u.rawWeight J := funext (fun x => by simp [weight, h])
    rw [he]
    exact h.2.2
  · simp [weight, h, mass]
theorem kept_mass_bad_eq (J : PositionGroup I q) :
    mass (u.weight J.val) (u.bad J) =
      if Disjoint u.revealed J.val then
        poorlyRetainedMass u.region u.factor u.retained u.singleFactor u.quota
          (fun _ => u.good J.val ∧ mass (u.rawWeight J.val) u.region ≤ 8)
          (u.outcome ∘ groupPosition J)
      else 0 := by
  classical
  let w := u.rawWeight J.val
  have he (x : V) :
      (∏ i, u.factor ((u.outcome ∘ groupPosition J) i) x) / u.region.card = w x := by
    rw [show (∏ i, u.factor ((u.outcome ∘ groupPosition J) i) x) =
      ∏ i ∈ J.val, u.factor (u.outcome i) x from groupPosition_prod J (fun i => u.factor (u.outcome i) x)]
    rfl
  have hcard (x : V) :
      (Finset.univ.filter (fun i => x ∈ u.survivors J i)) =
      ((Finset.univ.filter (fun i : Fin q =>
          mass w (u.retained ((u.outcome ∘ groupPosition J) i)) ≤
          16 * (↑(u.retained ((u.outcome ∘ groupPosition J) i)).card *
            u.singleFactor ((u.outcome ∘ groupPosition J) i) / ↑u.region.card))).filter
        (fun i => x ∈ u.retained ((u.outcome ∘ groupPosition J) i))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    change (x ∈ (if mass w _ ≤ _ then _ else ∅)) ↔ _
    dsimp only [positionMass]
    by_cases hi : mass w (u.retained (u.outcome (groupPosition J i))) ≤
        16 * (↑(u.retained (u.outcome (groupPosition J i))).card *
          u.singleFactor (u.outcome (groupPosition J i)) / ↑u.region.card)
    · simp [hi]
    · simp [hi]
  by_cases hJ : Disjoint u.revealed J.val
  · by_cases hgood : u.good J.val ∧ mass (u.rawWeight J.val) u.region ≤ 8
    · have hk : u.kept J.val := ⟨hJ, hgood⟩
      have hw' : u.weight J.val = w := funext (fun x => by simp [w, weight, hk])
      simp only [hJ, ite_true, poorlyRetainedMass, he, hgood, hw', bad, hcard,
        true_and, show u.quota / 8 * (q : ℝ) = u.quota * q / 8 by ring]
    · have hk : ¬ u.kept J.val := fun h => hgood h.2
      simp only [hJ, ite_true, poorlyRetainedMass, he, w, hgood, ite_false]
      simp [weight, hk, mass]
  · have hk : ¬ u.kept J.val := fun h => hJ h.1
    simp [weight, hk, mass, hJ]
noncomputable def overlapData (g : T → PositionGroup I q) (draw : T → Finset V) :
    CliqueOverlapData V (PositionGroup I q) T q where
  region := u.region
  groupWeight J := u.weight J.val
  badVertices := u.bad
  retained := u.survivors
  keptDraw ω := if u.kept (g ω).val then draw ω else ∅
theorem kept_draw_hit_le [Fintype T] [Nonempty (PositionGroup I q)]
    (ν : PositionGroup I q → FiniteLaw T) (draw : PositionGroup I q × T → Finset V)
    {K : ℝ} (hK : 0 ≤ K) (C : Finset V)
    (hMarg : ∀ J x, u.kept J.val →
      (ν J).event (fun ω => x ∈ draw (J, ω)) ≤ K * u.rawWeight J.val x) :
    ((FiniteLaw.uniform (PositionGroup I q)).staged ν).event
      (fun ω => ¬ Disjoint C ((u.overlapData Prod.fst draw).keptDraw ω)) ≤
      K * (FiniteLaw.uniform (PositionGroup I q)).mean (fun J => mass (u.weight J.val) C) := by
  let σ := FiniteLaw.uniform (PositionGroup I q)
  rw [FiniteLaw.staged_event, ← σ.mean_mul_const]
  apply σ.mean_mono
  intro J
  by_cases h : u.kept J.val
  · have he : u.weight J.val = u.rawWeight J.val := funext (fun x => by simp [weight, h])
    simp only [overlapData, h, ite_true, he]
    rw [mass, Finset.mul_sum]
    refine ((ν J).event_mono (Q := fun ω => ∃ x : ↥C, x.val ∈ draw (J, ω)) ?_).trans ?_
    · intro ω hw
      obtain ⟨x, hxc, hxω⟩ := Finset.not_disjoint_iff.mp hw
      exact ⟨⟨x, hxc⟩, hxω⟩
    · refine ((ν J).event_exists_le_sum (fun x : ↥C => fun ω => x.val ∈ draw (J, ω))).trans ?_
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_le_sum (fun x _ => hMarg J x h)
  · simp [overlapData, weight, h, mass, ← FiniteLaw.mean_indicator, FiniteLaw.mean_const]
end RetainedGroups
end LocallyRamsey
end

-- LocallyRamsey.Lower.AnchoredGroups
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {I : Type*} [DecidableEq I]
def restoreAnchor (U : Finset I) (i : I) (A : Finset ↥(U.erase i)) : Finset I :=
  insert i (A.map ⟨Subtype.val, Subtype.val_injective⟩)
theorem card_restoreAnchor (U : Finset I) (i : I) (A : Finset ↥(U.erase i)) :
    (restoreAnchor U i A).card = A.card + 1 := by
  have hn : i ∉ A.map (⟨Subtype.val, Subtype.val_injective⟩ : ↥(U.erase i) ↪ I) := by
    intro h
    obtain ⟨x, _, he⟩ := Finset.mem_map.mp h
    exact (Finset.mem_erase.mp x.property).1 he
  rw [restoreAnchor, Finset.card_insert_of_notMem hn, Finset.card_map]
theorem restoreAnchor_injective (U : Finset I) (i : I) : Function.Injective (restoreAnchor U i) := by
  intro A B h
  let e : ↥(U.erase i) ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hnone (S : Finset ↥(U.erase i)) : i ∉ S.map e := by
    intro hi
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_erase.mp x.property).1 hx
  have heq := congrArg (fun J : Finset I => J.erase i) h
  have heq' : A.map e = B.map e := by simpa [restoreAnchor, e, hnone A, hnone B] using heq
  exact (Finset.map_injective e) heq'
theorem restored_companions_image (U : Finset I) {i : I} (hi : i ∈ U) {q : ℕ} (hq : 0 < q)
    (A : Finset ↥(U.erase i)) :
    let e : ↥(U.erase i) ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
    let F := A.map e
    let all := U.powersetCard q
    let good := ((Finset.univ : Finset ↥(U.erase i)).powersetCard (q - 1)).filter (fun T => Disjoint A T)
    (all.filter (fun J => i ∈ J ∧ Disjoint J F)) = good.image (restoreAnchor U i) := by
  classical
  intro e F all good
  have hF : F ⊆ U.erase i := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  have hFi : i ∉ F := fun h => (Finset.mem_erase.mp (hF h)).1 rfl
  ext T
  constructor
  · intro hT
    obtain ⟨hTq, hiT, hTF⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hTq
    let B := (T.erase i).preimage e e.injective.injOn
    have hBEq : B.map e = T.erase i := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hy
      · intro hx
        have hxU := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hTU (Finset.mem_erase.mp hx).2⟩
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_preimage.mpr hx, rfl⟩
    have hBcard : B.card = q - 1 := by
      rw [← Finset.card_map e, hBEq, Finset.card_erase_of_mem hiT, hTcard]
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
      Finset.disjoint_left.mp hTF (Finset.erase_subset _ _ (Finset.mem_preimage.mp hxB))
        (Finset.mem_map.mpr ⟨x, hxA, rfl⟩)
    refine Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩, hd⟩, ?_⟩
    change insert i (B.map e) = T
    rw [hBEq, Finset.insert_erase hiT]
  · intro hT
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hBq, hAB⟩ := Finset.mem_filter.mp hB
    have hBcard := (Finset.mem_powersetCard.mp hBq).2
    have hSub : B.map e ⊆ U := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.erase_subset _ _ y.property
    have hdisj : Disjoint (B.map e) F := by
      apply Finset.disjoint_left.mpr
      intro x hx hxF
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hxF
      obtain ⟨b, hb, heb⟩ := Finset.mem_map.mp hx
      have hEq : a = b := e.injective (hea.trans heb.symm)
      exact Finset.disjoint_left.mp hAB ha (hEq.symm ▸ hb)
    have hcard : (restoreAnchor U i B).card = q := by
      rw [card_restoreAnchor, hBcard]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hi, hSub⟩, hcard⟩, Finset.mem_insert_self _ _,
      Finset.disjoint_insert_left.mpr ⟨hFi, hdisj⟩⟩
theorem mean_restored_companions_le (U : Finset I) {i : I} (hi : i ∈ U)
    (q : ℕ) (hq : 2 ≤ q) (hqU : q ≤ U.card)
    (A : Finset ↥(U.erase i)) (hA : A.card = q - 1)
    (hsize : 2 * (q - 1) * (q - 1) ≤ (U.erase i).card)
    (f : Finset I → ℝ) (hf : ∀ T, 0 ≤ f T) :
    let all := U.powersetCard q
    let good := ((Finset.univ : Finset ↥(U.erase i)).powersetCard (q - 1)).filter (fun B => Disjoint A B)
    (∑ B ∈ good, f (restoreAnchor U i B)) / good.card ≤
      (2 * (U.card : ℝ) / q) * ((∑ J ∈ all, f J) / all.card) := by
  classical
  intro all good
  let e : ↥(U.erase i) ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let F := A.map e
  have hF : F ⊆ U.erase i := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  have hFi : i ∉ F := fun h => (Finset.mem_erase.mp (hF h)).1 rfl
  let allowed := all.filter (fun J => i ∈ J ∧ Disjoint J F)
  have hEquals : allowed = good.image (restoreAnchor U i) :=
    restored_companions_image U hi (by omega) A
  have hn : 2 * F.card * (q - 1) ≤ (U.erase i).card := by simpa [F, hA] using hsize
  have hBound := mean_groups_through_avoiding_le U F hi hF hq hqU hn f hf
  change (∑ J ∈ allowed, f J) / allowed.card ≤ _ at hBound
  rw [hEquals, Finset.card_image_of_injective _ (restoreAnchor_injective U i),
    Finset.sum_image (fun _ _ _ _ hh => restoreAnchor_injective U i hh)] at hBound
  exact hBound
theorem exists_disjoint_blocks_of_mul_le (U : Finset I) {h k : ℕ} (hle : h * k ≤ U.card) :
    ∃ block : Fin h → Finset I, (∀ j, block j ⊆ U) ∧
      (∀ j, (block j).card = k) ∧ Pairwise (fun j l => Disjoint (block j) (block l)) := by
  classical
  obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq hle
  let f : Fin h × Fin k ≃ ↥A := Fintype.equivOfCardEq (by simp [hA])
  let idx (j : Fin h) : Fin k ↪ I :=
    ⟨fun x => (f (j, x)).val,
      fun _ _ h => congrArg Prod.snd (f.injective (Subtype.ext h))⟩
  let block (j : Fin h) := Finset.univ.map (idx j)
  refine ⟨block, fun j x hx => ?_, fun j => by simp [block], ?_⟩
  · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
    exact hAU (f (j, t)).property
  · intro j l hneq
    apply Finset.disjoint_left.mpr
    intro x hxj hxl
    obtain ⟨a, _, hae⟩ := Finset.mem_map.mp hxj
    obtain ⟨b, _, hbe⟩ := Finset.mem_map.mp hxl
    exact hneq (congrArg Prod.fst (f.injective (Subtype.ext (hae.trans hbe.symm))))
theorem exists_anchored_blocks (U : Finset I) (i : I) (hi : i ∈ U)
    {h q : ℕ} (hh : 0 < h) (hq : 0 < q) (hU : U.card = q * h) :
    ∃ block : Fin h → Finset ↥(U.erase i), (∀ j, (block j).card = q - 1) ∧
      Pairwise (fun j l => Disjoint (block j) (block l)) := by
  have hP : h * (q - 1) ≤ (U.erase i).card := by
    rw [Finset.card_erase_of_mem hi, hU, Nat.mul_sub_left_distrib, Nat.mul_one, mul_comm h q]
    omega
  obtain ⟨blocks, _, hcard, hdisj⟩ :=
    exists_disjoint_blocks_of_mul_le (Finset.univ : Finset ↥(U.erase i))
      (show h * (q - 1) ≤ (Finset.univ : Finset ↥(U.erase i)).card by simpa using hP)
  exact ⟨blocks, hcard, hdisj⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.GroupOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {S : J → Type*} [∀ j, Fintype (S j)]
noncomputable def avgGroupWeight (w : (j : J) → S j → V → ℝ) (ω : (j : J) → S j) (x : V) : ℝ :=
  (Fintype.card J : ℝ)⁻¹ * ∑ j, w j (ω j) x
omit [DecidableEq V] [DecidableEq J] [∀ j, Fintype (S j)] in
theorem mass_avgGroupWeight (w : (j : J) → S j → V → ℝ)
    (ω : (j : J) → S j) (A : Finset V) :
    mass (avgGroupWeight w ω) A = (Fintype.card J : ℝ)⁻¹ * ∑ j, mass (w j (ω j)) A := by
  simp only [mass, avgGroupWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm]
theorem mean_marked_group_average_le (hJ : 0 < Fintype.card J) (μ : (j : J) → FiniteLaw (S j))
    (w : (j : J) → S j → V → ℝ) (B : Finset V)
    (hw : ∀ j s x, 0 ≤ w j s x)
    (hB : ∀ j s, mass (w j s) B ≤ 1)
    {D : ℝ} (hD : 0 < D) (hsize : (Fintype.card J : ℝ) - 1 ≤ D)
    (hmean : ∀ j x, x ∈ B → (∃ k a, 0 < w k a x) →
      (μ j).mean (fun s => mass (w j s) (closedNeighbors G B x)) ≤
        1 / (8 * D))
    (γ : ℝ) :
    (FiniteLaw.product μ).mean (fun ω =>
      mass (avgGroupWeight w ω) (marked G (avgGroupWeight w ω) B γ)) ≤
      Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1)) := by
  classical
  let n : ℝ := Fintype.card J
  let bound := Real.exp (1 / 8 - Real.log 2 * (n * γ - 1))
  have hn : 0 < n := by
    change (0 : ℝ) < Fintype.card J
    exact_mod_cast hJ
  let H := fun ω => marked G (avgGroupWeight w ω) B γ
  have hmark (k : J) :
      (FiniteLaw.product μ).mean (fun ω => mass (w k (ω k)) (H ω)) ≤ bound := by
    let Others := {j : J // j ≠ k}
    let e := Equiv.piSplitAt k S
    let μ' := fun (j : Others) => μ j.val
    let A := fun (a : S k) (τ : (j : Others) → S j.val) => e.symm (a, τ)
    let X := fun x (j : Others) s => mass (w j.val s) (closedNeighbors G B x)
    have hsplit (ω : (j : J) → S j) : A (ω k) (fun j => ω j.val) = ω :=
      e.symm_apply_apply ω
    have heq (a : S k) (τ : (j : Others) → S j.val) :
        e (A a τ) = (a, τ) := e.apply_symm_apply _
    have hnow (a : S k) (τ : (j : Others) → S j.val) : A a τ k = a :=
      congrArg Prod.fst (heq a τ)
    have hfresh (a : S k) (τ : (j : Others) → S j.val) (j : Others) :
        A a τ j.val = τ j := congrArg (fun v => v.2 j) (heq a τ)
    have hcard : (Fintype.card Others : ℝ) ≤ D := by
      have hcard' : Fintype.card Others = Fintype.card J - 1 := by
        dsimp only [Others]
        rw [Fintype.card_subtype_compl (fun j => j = k), Fintype.card_subtype_eq]
      rw [hcard', Nat.cast_sub hJ]
      simpa using hsize
    have htail (a : S k) : (FiniteLaw.product μ').mean (fun τ =>
        mass (w k a) (H (A a τ))) ≤ bound := by
      refine mean_marked_endpoint_le μ' B (w k a) (hw k a) (hB k a) X
        (fun x _ j s => ⟨?_, ?_⟩) ?_ (fun τ => H (A a τ)) ?_ (n * γ) ?_
      · exact Finset.sum_nonneg fun y _ => hw j.val s y
      · exact (mass_mono (hw j.val s) (Finset.filter_subset _ _)).trans (hB j.val s)
      · intro x hx hpos
        calc
          _ ≤ ∑ _j : Others, 1 / (8 * D) :=
            Finset.sum_le_sum (fun j _ => hmean j.val x hx ⟨k, a, hpos⟩)
          _ ≤ 1 / 8 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            calc
              (Fintype.card Others : ℝ) * (1 / (8 * D)) ≤ D * (1 / (8 * D)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = _ := by field_simp
      · intro τ x hx
        exact ((mem_marked G).mp hx).1
      · intro τ x hx
        have hm : γ < mass (avgGroupWeight w (A a τ)) (closedNeighbors G B x) :=
          ((mem_marked G).mp hx).2
        rw [mass_avgGroupWeight, inv_mul_eq_div, lt_div_iff₀ hn] at hm
        have hterms : (∑ j, mass (w j (A a τ j)) (closedNeighbors G B x)) =
            mass (w k a) (closedNeighbors G B x) + ∑ j : Others, X x j (τ j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hnow]
          congr 1
          rw [Finset.sum_subtype (p := fun j => j ≠ k) (Finset.univ.erase k) (by simp) (fun j =>
            mass (w j (A a τ j)) (closedNeighbors G B x))]
          exact Finset.sum_congr rfl (fun j _ => by simp only [X, hfresh])
        rw [hterms] at hm
        have hsub : closedNeighbors G B x ⊆ B := by
          change B.filter (fun y => x = y ∨ G.Adj x y) ⊆ B
          exact Finset.filter_subset _ _
        have hk := (mass_mono (hw k a) hsub).trans (hB k a)
        linarith only [hm, hk]
    calc
      _ = (FiniteLaw.product μ).mean (fun ω =>
        mass (w k (ω k)) (H (A (ω k) (fun j => ω j.val)))) := by simp only [hsplit]
      _ = ((μ k).staged (fun _ => FiniteLaw.product μ')).mean
          (fun s => mass (w k s.1) (H (A s.1 s.2))) :=
        FiniteLaw.mean_split_at μ k (fun s => mass (w k s.1) (H (A s.1 s.2)))
      _ ≤ bound := by
        rw [FiniteLaw.staged_mean, ← (μ k).mean_const bound]
        exact (μ k).mean_mono htail
  calc
    _ = n⁻¹ * ∑ k, (FiniteLaw.product μ).mean (fun ω => mass (w k (ω k)) (H ω)) := by
      change (FiniteLaw.product μ).mean (fun ω => mass (avgGroupWeight w ω) (H ω)) = _
      simp_rw [mass_avgGroupWeight]
      rw [FiniteLaw.mean_mul_const, FiniteLaw.mean_sum]
    _ ≤ n⁻¹ * ∑ _k : J, bound := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => hmark k) (by positivity)
    _ = bound := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n⁻¹ * (n * bound) = bound
      field_simp
section RandomPartition
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable {U : I → Type*} [∀ i, Fintype (U i)]
theorem event_bad_marked_of_product_partition_le
    (hJ : 0 < Fintype.card J) (μ : (i : I) → FiniteLaw (U i)) (π : FiniteLaw P)
    (label : P → I → J) (B : Finset V)
    (w : (p : P) → (j : J) → FiniteLaw.Block (label p) j U → V → ℝ)
    (hw : ∀ p j ξ x, 0 ≤ w p j ξ x) (hB : ∀ p j ξ, mass (w p j ξ) B ≤ 1)
    (base : V → ℝ) (F : P → V → (i : I) → U i → ℝ)
    (hF : ∀ p x, x ∈ B → ∀ i, (μ i).mean (F p x i) = 1)
    (htest : ∀ p j ξ x, w p j ξ x ≤ base x *
      ∏ i : {i // label p i = j}, F p x i.val (ξ i))
    {D : ℝ} (hD : 0 < D) (hsize : (Fintype.card J : ℝ) - 1 ≤ D)
    (hbase : ∀ x ∈ B, (∃ p j ξ, 0 < w p j ξ x) →
      mass base (closedNeighbors G B x) ≤ 1 / (8 * D))
    {γ limit : ℝ} (hlimit : 0 < limit) :
    let avg (ω : (i : I) → U i) (p : P) := avgGroupWeight (w p) (fun _ i => ω i.val)
    (FiniteLaw.product μ).event (fun ω =>
      limit < π.mean (fun p => mass (avg ω p) (marked G (avg ω p) B γ))) ≤
    Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1)) / limit := by
  classical
  intro avg
  let ν := FiniteLaw.product μ
  let Z := fun ω p => mass (avg ω p) (marked G (avg ω p) B γ)
  let bound := Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1))
  have havg (ω : (i : I) → U i) (p : P) (x : V) : 0 ≤ avg ω p x := by
    dsimp [avg, avgGroupWeight]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hw _ _ _ _)
  have hZ (p : P) : ν.mean (fun ω => Z ω p) ≤ bound := by
    have hblocks := FiniteLaw.mean_on_blocks μ (label p) (fun ξ =>
      mass (avgGroupWeight (w p) ξ) (marked G (avgGroupWeight (w p) ξ) B γ))
    change ν.mean (fun ω => Z ω p) = _ at hblocks
    rw [hblocks]
    refine mean_marked_group_average_le G hJ _ (w p) B (hw p) (hB p) hD hsize ?_ γ
    intro j x hx hpos
    have hsub : closedNeighbors G B x ⊆ B := Finset.filter_subset _ _
    refine (mean_companion_mass_le (fun i : {i // label p i = j} => μ i.val) base
      (fun y i s => F p y i.val s) (closedNeighbors G B x) (fun y hy i => hF p y (hsub hy) i.val)
      (w p j) (htest p j)).trans ?_
    obtain ⟨k, ξ, hξ⟩ := hpos
    exact hbase x hx ⟨p, k, ξ, hξ⟩
  have hmean : ν.mean (fun ω => π.mean (Z ω)) ≤ bound := by
    have hcomm : ν.mean (fun ω => π.mean (Z ω)) = π.mean (fun p => ν.mean (fun ω => Z ω p)) := by
      simp only [FiniteLaw.mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun ω _ => by ring))
    rw [hcomm, ← π.mean_const bound]
    exact π.mean_mono hZ
  have hnonneg (ω : (i : I) → U i) : 0 ≤ π.mean (Z ω) :=
    π.mean_nonneg fun p => Finset.sum_nonneg fun x _ => havg ω p x
  exact (ν.event_mono (fun _ h => h.le)).trans
    ((ν.event_ge_le hnonneg hlimit).trans (div_le_div_of_nonneg_right hmean hlimit.le))
theorem event_bad_adjacent_of_product_partition_le
    (hJ : 0 < Fintype.card J) (μ : (i : I) → FiniteLaw (U i)) (π : FiniteLaw P)
    (label : P → I → J) (B : Finset V)
    (w : (p : P) → (j : J) → FiniteLaw.Block (label p) j U → V → ℝ)
    (hw : ∀ p j ξ x, 0 ≤ w p j ξ x) (hB : ∀ p j ξ, mass (w p j ξ) B ≤ 1)
    (base : V → ℝ) (F : V → (i : I) → U i → ℝ)
    (hF : ∀ x ∈ B, ∀ i, (μ i).mean (F x i) = 1)
    (htest : ∀ p j ξ x, w p j ξ x ≤ base x *
      ∏ i : {i // label p i = j}, F x i.val (ξ i))
    {D : ℝ} (hD : 0 < D) (hsize : (Fintype.card J : ℝ) - 1 ≤ D)
    (hbase : ∀ x ∈ B, (∃ p j ξ, 0 < w p j ξ x) →
      mass base (closedNeighbors G B x) ≤ 1 / (8 * D))
    {γ limit : ℝ} (hγ : 0 ≤ γ) (hlimit : 0 < limit) :
    let avg (ω : (i : I) → U i) (p : P) := avgGroupWeight (w p) (fun _ i => ω i.val)
    (FiniteLaw.product μ).event (fun ω => ∃ C, C ⊆ B ∧
      γ * π.mean (fun p => mass (avg ω p) C) + limit <
        π.mean (fun p => adjacentPairMass G (avg ω p) C)) ≤
    Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1)) / limit := by
  classical
  intro avg
  refine ((FiniteLaw.product μ).event_mono ?_).trans
    (event_bad_marked_of_product_partition_le G hJ μ π label B w hw hB base (fun _ => F) (fun _ => hF) htest hD hsize hbase hlimit)
  rintro ω ⟨C, hCB, hbad⟩
  have havg (p : P) (x : V) : 0 ≤ avg ω p x := by
    dsimp [avg, avgGroupWeight]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hw _ _ _ _)
  have havgB (p : P) : mass (avg ω p) B ≤ 1 := by
    change mass (avgGroupWeight (w p) (fun _ i => ω i.val)) B ≤ 1
    rw [mass_avgGroupWeight]
    have hh : (∑ j, mass (w p j (fun i => ω i.val)) B) ≤ Fintype.card J := by
      simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset J)) =>
        hB p j (fun i => ω i.val))
    rw [inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hJ), one_mul]
    exact hh
  exact lt_of_not_ge (fun hMark =>
    not_lt_of_ge (mean_adjacentPairMass_le G π (avg ω) B havg havgB hγ hMark C hCB) hbad)
end RandomPartition
end LocallyRamsey
end

-- LocallyRamsey.Lower.SampleOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
def sharedWeight (F : Finset V) (c : ℝ) (x : V) : ℝ :=
  if x ∈ F then c else 0
noncomputable def normalizedOverlap (B : Finset V) (z ell : ℝ)
    (kept : Prop) (raw : V → ℝ) (x : V) : ℝ := by
  classical
  exact if kept ∧ mass raw B ≤ 16 * z then raw x / ell else 0
theorem mass_sharedWeight (F A : Finset V) (c : ℝ) :
    mass (sharedWeight F c) A = ((A ∩ F).card : ℝ) * c := by
  simp only [mass, sharedWeight, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.sum_const, nsmul_eq_mul]
theorem mass_shared_closed_neighbors_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (F B : Finset V) {x : V} {c : ℝ} (hc : 0 ≤ c) :
    mass (sharedWeight F c) (closedNeighbors G B x) ≤
      ((neighborsIn G F x).card : ℝ) * c + c := by
  classical
  have hsub : closedNeighbors G B x ∩ F ⊆ insert x (neighborsIn G F x) := by
    intro y hy
    obtain ⟨hyB, hyF⟩ := Finset.mem_inter.mp hy
    change y ∈ B.filter (fun y => x = y ∨ G.Adj x y) at hyB
    rcases (Finset.mem_filter.mp hyB).2 with heq | hadj
    · exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyF, hadj⟩))
  have hcard : ((closedNeighbors G B x ∩ F).card : ℝ) ≤
      (neighborsIn G F x).card + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [mass_sharedWeight]
  linarith only [mul_le_mul_of_nonneg_right hcard hc]
theorem mass_normalized_closed_neighbors_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (F B : Finset V) {c γ D : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hD : 0 < D)
    (hatom : c ≤ γ / D)
    (hdeg : ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) * c ≤
      (mass (sharedWeight F c) B + γ) / D) {x : V} (hx : x ∈ F) :
    mass (fun y => sharedWeight F c y / (16 * (mass (sharedWeight F c) B + γ)))
      (closedNeighbors G B x) ≤ 1 / (8 * D) := by
  have hz0 : 0 ≤ mass (sharedWeight F c) B := by
    rw [mass_sharedWeight]
    positivity
  let z := mass (sharedWeight F c) B
  let ell := 16 * (z + γ)
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hclosed := mass_shared_closed_neighbors_le G F B (x := x) hc
  change mass (fun y => sharedWeight F c y / ell) (closedNeighbors G B x) ≤ _
  simp only [mass, ← Finset.sum_div]
  change mass (sharedWeight F c) (closedNeighbors G B x) / ell ≤ _
  have hraw : mass (sharedWeight F c) (closedNeighbors G B x) ≤ (z + γ) / D + (z + γ) / D := by
    have ha := div_le_div_of_nonneg_right (show γ ≤ z + γ by linarith) hD.le
    have hd := hdeg x hx
    change ((neighborsIn G F x).card : ℝ) * c ≤ (z + γ) / D at hd
    exact hclosed.trans (add_le_add hd (hatom.trans ha))
  refine (div_le_div_of_nonneg_right hraw hell.le).trans_eq ?_
  dsimp [ell]
  field_simp [hD.ne', (show z + γ ≠ 0 by linarith)]
  ring
theorem event_sample_overlap_bad_marked_le {I J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype P]
    {U : I → Type*} [∀ i, Fintype (U i)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hJ : 0 < Fintype.card J) (μ : (i : I) → FiniteLaw (U i)) (π : FiniteLaw P)
    (label : P → I → J)
    (B F : Finset V)
    (kept : (p : P) → (j : J) → FiniteLaw.Block (label p) j U → Prop)
    (L : P → V → (i : I) → U i → ℝ) (hL : ∀ p x i s, 0 ≤ L p x i s)
    (hmean : ∀ p x, x ∈ B → ∀ i, (μ i).mean (L p x i) = 1)
    {c γ D limit : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hD : 0 < D)
    (hsize : (Fintype.card J : ℝ) - 1 ≤ D) (hatom : c ≤ γ / D)
    (hdeg : ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) * c ≤
      (mass (sharedWeight F c) B + γ) / D)
    (hlimit : 0 < limit) :
    let z := mass (sharedWeight F c) B
    let w (p : P) (j : J) (b : FiniteLaw.Block (label p) j U) :=
      normalizedOverlap B z (16 * (z + γ)) (kept p j b) (fun x =>
        sharedWeight F c x * ∏ i : {i // label p i = j}, L p x i.val (b i))
    let avg (ω : (i : I) → U i) (p : P) := avgGroupWeight (w p) (fun _ i => ω i.val)
    (FiniteLaw.product μ).event (fun ω =>
      limit < π.mean (fun p => mass (avg ω p) (marked G (avg ω p) B γ))) ≤
      Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1)) / limit := by
  classical
  intro z w avg
  let ell := 16 * (z + γ)
  let base (x : V) := sharedWeight F c x / ell
  have hz : 0 ≤ z := by dsimp [z]; rw [mass_sharedWeight]; positivity
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hraw (p : P) (j : J) (b : FiniteLaw.Block (label p) j U) (x : V) :
      0 ≤ sharedWeight F c x * ∏ i : {i // label p i = j}, L p x i.val (b i) :=
    mul_nonneg (by simp only [sharedWeight]; split <;> positivity)
      (Finset.prod_nonneg (fun _ _ => hL _ _ _ _))
  refine event_bad_marked_of_product_partition_le G hJ μ π label B w ?_ ?_
    base L hmean ?_ hD hsize ?_ hlimit
  · intro p j b x
    dsimp [w, normalizedOverlap]
    split
    · exact div_nonneg (hraw p j b x) hell.le
    · exact le_rfl
  · intro p j b
    let raw (x : V) := sharedWeight F c x * ∏ i : {i // label p i = j}, L p x i.val (b i)
    have hwEq : w p j b = normalizedOverlap B z ell (kept p j b) raw := rfl
    rw [hwEq]
    by_cases hk : kept p j b ∧ mass raw B ≤ 16 * z
    · have heq : normalizedOverlap B z ell (kept p j b) raw = fun x => raw x / ell := by
        ext x
        simp only [normalizedOverlap, ite_eq_left hk]
      rw [heq]
      simp only [mass, ← Finset.sum_div]
      exact (div_le_one hell).mpr (hk.2.trans (by dsimp [ell]; linarith))
    · have heq : normalizedOverlap B z ell (kept p j b) raw = fun _ => 0 := by
        ext x
        simp only [normalizedOverlap, ite_eq_right hk]
      rw [heq]
      simp [mass]
  · intro p j b x
    dsimp [w, normalizedOverlap, base]
    split
    · dsimp only [ell]
      rw [div_mul_eq_mul_div]
    · exact mul_nonneg (by apply div_nonneg _ hell.le; simp only [sharedWeight]; split <;> positivity)
        (Finset.prod_nonneg fun _ _ => hL _ _ _ _)
  · rintro x _ ⟨p, j, b, hx⟩
    have hxF : x ∈ F := by
      by_contra h
      simp [w, normalizedOverlap, sharedWeight, h] at hx
    exact mass_normalized_closed_neighbors_le G F B hc hγ hD hatom hdeg hxF
end LocallyRamsey
end

-- LocallyRamsey.Lower.NonadjacentOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
theorem mean_nonadjacent_pairs_perm_le {h : ℕ} (hh : 0 < h)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (blocks : Fin h → Finset I) (hdisj : Pairwise (fun a b => Disjoint (blocks a) (blocks b)))
    (k : ℕ) (hblock : ∀ j, (blocks j).card = k)
    (B C : Finset V) (hCB : C ⊆ B) (w : Finset I → V → ℝ)
    (hw : ∀ A x, 0 ≤ w A x)
    (htotal : ∀ A, A.card = k → mass (w A) B ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcomp : ∀ A, A.card = k → ∀ x ∈ C,
      let companion := ((Finset.univ : Finset I).powersetCard k).filter (fun T => Disjoint A T)
      (∑ T ∈ companion, mass (w T) (nonNeighbors G C x)) ≤ β * companion.card) :
    let π := FiniteLaw.uniform (Equiv.Perm I)
    let avg (p : Equiv.Perm I) (x : V) :=
      (h : ℝ)⁻¹ * ∑ j, w ((blocks j).map p.toEmbedding) x
    π.mean (fun p => ∑ x ∈ C, avg p x * mass (avg p) (nonNeighbors G C x)) ≤
      ((h : ℝ)⁻¹ + β) * π.mean (fun p => mass (avg p) C) := by
  classical
  intro π avg
  let n : ℝ := h
  have hn : 0 < n := by
    change (0 : ℝ) < (h : ℝ)
    exact_mod_cast hh
  let W (p : Equiv.Perm I) (j : Fin h) := w ((blocks j).map p.toEmbedding)
  have hmass (p : Equiv.Perm I) (A : Finset V) :
      mass (avg p) A = n⁻¹ * ∑ j, mass (W p j) A := by
    simp only [mass, avg, ← Finset.mul_sum, W]
    rw [Finset.sum_comm]
  have hone (p : Equiv.Perm I) (j : Fin h) (x : V) :
      mass (W p j) (nonNeighbors G C x) ≤ 1 := by
    have hsubset : nonNeighbors G C x ⊆ B := (Finset.filter_subset _ _).trans hCB
    exact (mass_mono (hw _) hsubset).trans (htotal _ (by simp [hblock]))
  have hrow (x : V) (hx : x ∈ C) (j : Fin h) :
      (∑ l, π.mean (fun p => W p j x * mass (W p l) (nonNeighbors G C x))) ≤
        (1 + n * β) * π.mean (fun p => W p j x) := by
    have hdiag : π.mean (fun p => W p j x * mass (W p j) (nonNeighbors G C x)) ≤
        π.mean (fun p => W p j x) := by
      apply π.mean_mono
      intro p
      have hp := mul_le_mul_of_nonneg_left (hone p j x) (hw ((blocks j).map p.toEmbedding) x)
      simpa only [mul_one, W] using hp
    have hcompanion (l : Fin h) (hl : l ≠ j) :
        π.mean (fun p => W p j x * mass (W p l) (nonNeighbors G C x)) ≤
          β * π.mean (fun p => W p j x) := by
      refine mean_perm_disjoint_companion_le (blocks j) (blocks l) (hdisj hl.symm)
        (fun A => w A x) (fun T => mass (w T) (nonNeighbors G C x)) (fun A _ => hw A x) ?_
      intro A hA
      simpa only [hblock] using hcomp A (hA.trans (hblock j)) x hx
    have hsum :
        (∑ l ∈ (Finset.univ.erase j), π.mean (fun p => W p j x * mass (W p l) (nonNeighbors G C x))) ≤
          n * (β * π.mean (fun p => W p j x)) := by
      refine (Finset.sum_le_sum (fun l hl => hcompanion l (Finset.mem_erase.mp hl).1)).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.erase j).card : ℝ) ≤ n := by
        change ((Finset.univ.erase j).card : ℝ) ≤ (h : ℝ)
        have hc' : (Finset.univ.erase j).card ≤ h :=
          (Finset.card_le_card (Finset.erase_subset j (Finset.univ : Finset (Fin h)))).trans_eq (by simp)
        exact_mod_cast hc'
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hβ (π.mean_nonneg (fun _ => hw _ _)))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    nlinarith only [hdiag, hsum]
  have hterms (x : V) (p : Equiv.Perm I) :
      avg p x * mass (avg p) (nonNeighbors G C x) =
      n⁻¹ * n⁻¹ * ∑ j, ∑ l, W p j x * mass (W p l) (nonNeighbors G C x) := by
    rw [hmass]
    change (n⁻¹ * ∑ j, W p j x) * (n⁻¹ * ∑ l, mass (W p l) (nonNeighbors G C x)) = _
    calc
      _ = n⁻¹ * n⁻¹ * ((∑ j, W p j x) * (∑ l, mass (W p l) (nonNeighbors G C x))) := by ring
      _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have rhs : ((h : ℝ)⁻¹ + β) * π.mean (fun p => mass (avg p) C) =
      ∑ x ∈ C, ((h : ℝ)⁻¹ + β) * π.mean (fun p => avg p x) := by
    unfold mass
    rw [π.mean_sum, Finset.mul_sum]
  rw [π.mean_sum, rhs]
  refine Finset.sum_le_sum (fun x hx => ?_)
  simp_rw [hterms, π.mean_mul_const, π.mean_sum]
  have hbound : ∑ j, ∑ l, π.mean (fun p => W p j x * mass (W p l) (nonNeighbors G C x)) ≤
      (1 + n * β) * ∑ j, π.mean (fun p => W p j x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hrow x hx j)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  have havg : π.mean (fun p => avg p x) = n⁻¹ * ∑ j, π.mean (fun p => W p j x) := by
    change π.mean (fun p => n⁻¹ * (∑ j, W p j x)) = _
    rw [π.mean_mul_const, π.mean_sum]
  rw [havg]
  field_simp
  <;> ring
end LocallyRamsey
end

-- LocallyRamsey.Lower.UpperOverlapEstimate
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
theorem upper_overlap_at_anchor (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset I) {i : I} (hi : i ∈ U) {q h : ℕ} (hq : 2 ≤ q) (hh : 0 < h)
    (hU : U.card = q * h) (hsize : 2 * (q - 1) * (q - 1) ≤ (U.erase i).card)
    (blocks : Fin h → Finset ↥(U.erase i))
    (hdisj : Pairwise (fun j l => Disjoint (blocks j) (blocks l)))
    (hblock : ∀ j, (blocks j).card = q - 1)
    (B C : Finset V) (hCB : C ⊆ B)
    (raw normalized : Finset I → V → ℝ)
    (hraw : ∀ J x, 0 ≤ raw J x) (hnorm : ∀ J x, 0 ≤ normalized J x)
    {ell γ v D : ℝ} (hell : 0 < ell) (hγ : 0 ≤ γ) (hv : 0 ≤ v) (hD : 0 < D)
    (hpt : ∀ J x, normalized J x ≤ raw J x / ell)
    (htotal : ∀ J, J.card = q → mass (normalized J) B ≤ 1)
    (hNon : ∀ x ∈ C,
      (∑ J ∈ U.powersetCard q, mass (raw J) (nonNeighbors G C x)) / (U.powersetCard q).card ≤
        2 * v / ((h : ℝ) * D)) :
    let π := FiniteLaw.uniform (Equiv.Perm ↥(U.erase i))
    let avg (p : Equiv.Perm ↥(U.erase i)) (x : V) :=
      (h : ℝ)⁻¹ * ∑ j, normalized (restoreAnchor U i ((blocks j).map p.toEmbedding)) x
    π.mean (fun p => mass (avg p) (marked G (avg p) B γ)) ≤ ((h : ℝ)⁻¹) ^ 2 →
      ell * π.mean (fun p => mass (avg p) C) ≤ 4 * v / D + (γ + 2 * (h : ℝ)⁻¹) * ell := by
  classical
  intro π avg hmarked
  let w (A : Finset ↥(U.erase i)) := normalized (restoreAnchor U i A)
  let β := 4 * v / (D * ell)
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqU : q ≤ U.card := by rw [hU]; exact Nat.le_mul_of_pos_right _ hh
  have hw (A : Finset ↥(U.erase i)) (x : V) : 0 ≤ w A x := hnorm _ _
  have hmass (A : Finset ↥(U.erase i)) (hA : A.card = q - 1) : mass (w A) B ≤ 1 := by
    apply htotal
    rw [card_restoreAnchor, hA]
    omega
  have hcomp (A : Finset ↥(U.erase i)) (hA : A.card = q - 1) (x : V) (hx : x ∈ C) :
      let candidates := ((Finset.univ : Finset ↥(U.erase i)).powersetCard (q - 1)).filter
        (fun T => Disjoint A T)
      (∑ T ∈ candidates, mass (w T) (nonNeighbors G C x)) ≤ β * candidates.card := by
    intro candidates
    let F := nonNeighbors G C x
    by_cases hzero : candidates.card = 0
    · have he : candidates = ∅ := Finset.card_eq_zero.mp hzero
      simp [he]
    have hpos : (0 : ℝ) < candidates.card := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
    apply (div_le_iff₀ hpos).mp
    let f (J : Finset I) := mass (normalized J) F
    have hf (J : Finset I) : 0 ≤ f J := Finset.sum_nonneg (fun x _ => hnorm J x)
    have hcomp := mean_restored_companions_le U hi q hq hqU A hA hsize f hf
    have hglobal :
        (∑ J ∈ U.powersetCard q, f J) / (U.powersetCard q).card ≤
          (2 * v / ((h : ℝ) * D)) / ell := by
      have hsum : (∑ J ∈ U.powersetCard q, f J) ≤
          (∑ J ∈ U.powersetCard q, mass (raw J) F) / ell := by
        refine (Finset.sum_le_sum (fun J _ => ?_)).trans_eq (Finset.sum_div _ _ _).symm
        simp only [f, mass, Finset.sum_div]
        exact Finset.sum_le_sum (fun y _ => hpt J y)
      refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans ?_
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (hNon x hx) hell.le
    have hFactor : 2 * (U.card : ℝ) / q = 2 * (h : ℝ) := by
      rw [hU, Nat.cast_mul]
      field_simp
    change (∑ T ∈ candidates, mass (w T) F) / candidates.card ≤ β
    refine hcomp.trans ?_
    rw [hFactor]
    refine (mul_le_mul_of_nonneg_left hglobal (by positivity)).trans_eq ?_
    dsimp only [β]
    field_simp
    ring
  have hpair := mean_nonadjacent_pairs_perm_le hh G blocks hdisj (q - 1) hblock B C hCB w hw
    hmass (β := β) (by positivity) hcomp
  have havg (p : Equiv.Perm ↥(U.erase i)) (x : V) : 0 ≤ avg p x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hnorm _ _))
  have havgB (p : Equiv.Perm ↥(U.erase i)) : mass (avg p) B ≤ 1 := by
    have heq : mass (avg p) B = (h : ℝ)⁻¹ *
        ∑ j, mass (w ((blocks j).map p.toEmbedding)) B := by
      simp only [mass, avg, ← Finset.mul_sum, w]
      rw [Finset.sum_comm]
    rw [heq, inv_mul_eq_div]
    apply (div_le_one hhr).mpr
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
        (fun j _ => hmass ((blocks j).map p.toEmbedding) (by simp [hblock]))
  exact mean_position_mass_le G π avg B C hCB havg havgB hγ (by positivity)
    hv hD hell hmarked hpair
end LocallyRamsey
end

-- LocallyRamsey.Lower.OverlapIncidence
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
theorem mean_uniform_through_anchor (U : Finset I) {i : I} (hi : i ∈ U)
    {q : ℕ} (hq : 0 < q) (block : Finset ↥(U.erase i)) (hblock : block.card = q - 1)
    (f : Finset I → ℝ) :
    let through := (U.powersetCard q).filter (fun J => i ∈ J)
    (FiniteLaw.uniform (Equiv.Perm ↥(U.erase i))).mean
      (fun p => f (restoreAnchor U i (block.map p.toEmbedding))) =
        (∑ J ∈ through, f J) / through.card := by
  classical
  intro through
  have h := mean_uniform_perm_block block (fun F => f (restoreAnchor U i F))
  rw [hblock] at h
  have hEq : through = ((Finset.univ : Finset ↥(U.erase i)).powersetCard (q - 1)).image
      (restoreAnchor U i) := by
    simpa [through] using
      restored_companions_image U hi hq (∅ : Finset ↥(U.erase i))
  rw [hEq, Finset.sum_image (fun _ _ _ _ h => restoreAnchor_injective U i h),
    Finset.card_image_of_injective _ (restoreAnchor_injective U i)]
  exact h
theorem retained_overlap_group_position (U : Finset I) {q h : ℕ}
    (hq : 0 < q) (hh : 0 < h) (hqU : q ≤ U.card)
    (blocks : (i : ↥U) → Fin h → Finset ↥(U.erase i.val))
    (hblock : ∀ i j, (blocks i j).card = q - 1) (f : I → Finset I → ℝ) :
    let groups := U.powersetCard q
    (∑ J ∈ groups, (∑ i ∈ J, f i J) / q) / groups.card =
      (∑ i : ↥U, (FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))).mean
        (fun p => (h : ℝ)⁻¹ * ∑ j, f i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding))))
      / U.card := by
  classical
  intro groups
  let through (i : I) := groups.filter (fun J => i ∈ J)
  have h (i : ↥U) :
      (FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))).mean
        (fun p => (h : ℝ)⁻¹ * ∑ j, f i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding))) =
      (∑ J ∈ through i.val, f i.val J) / (through i.val).card := by
    rw [FiniteLaw.mean_mul_const, FiniteLaw.mean_sum]
    simp_rw [fun j => mean_uniform_through_anchor U i.property hq (blocks i j) (hblock i j) (f i.val)]
    have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
    change (h : ℝ)⁻¹ * ∑ _j : Fin h, ((∑ J ∈ through i.val, f i.val J) / (through i.val).card) = _
    simp [← mul_assoc, hh']
  simp_rw [h]
  rw [Finset.sum_coe_sort U (fun i : I => (∑ J ∈ through i, f i J) / (through i).card)]
  exact mean_group_position_eq_mean_position_group U q hq hqU f
theorem mean_overlap_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset I) {q h : ℕ} (hq : 2 ≤ q) (hh : 0 < h)
    (hU : U.card = q * h) (hsize : ∀ i : ↥U, 2 * (q - 1) * (q - 1) ≤ (U.erase i.val).card)
    (blocks : (i : ↥U) → Fin h → Finset ↥(U.erase i.val))
    (hblock : ∀ i j, (blocks i j).card = q - 1)
    (hdisj : ∀ i, Pairwise (fun j l => Disjoint (blocks i j) (blocks i l)))
    (B C : Finset V) (hCB : C ⊆ B)
    (raw : Finset I → V → ℝ) (w : I → Finset I → V → ℝ)
    (hraw : ∀ J x, 0 ≤ raw J x) (hw : ∀ i J x, 0 ≤ w i J x)
    (ell : I → ℝ) (hell : ∀ i ∈ U, 0 < ell i)
    {γ D v A : ℝ} (hγ : 0 ≤ γ) (hD : 0 < D) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (hhγ : (h : ℝ)⁻¹ ≤ γ)
    (hMean : (∑ i ∈ U, ell i) / U.card ≤ A * γ)
    (hpt : ∀ i ∈ U, ∀ J x, w i J x ≤ raw J x / ell i)
    (htotal : ∀ i ∈ U, ∀ J, J.card = q → mass (w i J) B ≤ 1)
    (hNon : ∀ x ∈ C,
      (∑ J ∈ U.powersetCard q, mass (raw J) (nonNeighbors G C x)) / (U.powersetCard q).card ≤
        2 * v / ((h : ℝ) * D))
    (hmarked : ∀ i : ↥U,
      let π := FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))
      let avg (p : Equiv.Perm ↥(U.erase i.val)) (x : V) :=
        (h : ℝ)⁻¹ * ∑ j, w i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding)) x
      π.mean (fun p => mass (avg p) (marked G (avg p) B γ)) ≤ ((h : ℝ)⁻¹) ^ 2) :
    let groups := U.powersetCard q
    (∑ J ∈ groups, (∑ i ∈ J, ell i * mass (w i J) C) / q) / groups.card ≤
      4 * v / D + 3 * A * γ ^ 2 := by
  classical
  intro groups
  have hqU : q ≤ U.card := by rw [hU]; exact Nat.le_mul_of_pos_right _ hh
  have hpos (i : ↥U) :=
    upper_overlap_at_anchor G U i.property hq hh hU (hsize i) (blocks i) (hdisj i)
      (hblock i) B C hCB raw (w i.val) hraw (hw i.val) (hell i.val i.property)
      hγ hv hD (hpt i.val i.property) (htotal i.val i.property) hNon (hmarked i)
  have hEq := retained_overlap_group_position U (by omega : 0 < q) hh hqU blocks hblock
    (fun i J => ell i * mass (w i J) C)
  rw [hEq]
  have hterm (i : ↥U) :
      (FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))).mean (fun p =>
        (h : ℝ)⁻¹ * ∑ j, ell i.val * mass (w i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding))) C) ≤
      4 * v / D + (γ + 2 * (h : ℝ)⁻¹) * ell i.val := by
    let avg (p : Equiv.Perm ↥(U.erase i.val)) (x : V) :=
      (h : ℝ)⁻¹ * ∑ j, w i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding)) x
    let π := FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))
    have he (p : Equiv.Perm ↥(U.erase i.val)) :
        (h : ℝ)⁻¹ * (∑ j, ell i.val * mass (w i.val (restoreAnchor U i.val ((blocks i j).map p.toEmbedding))) C) =
          ell i.val * mass (avg p) C := by
      simp only [mass, avg, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      ring
    simp_rw [he, FiniteLaw.mean_mul_const]
    exact hpos i
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hterm i)) (Nat.cast_nonneg _)).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_coe_sort U ell, add_div, mul_div_assoc]
  have hU0 : (U.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((show 0 < q by omega).trans_le hqU))
  have hcancel : (U.card : ℝ) * (4 * (v / D / U.card)) = 4 * (v / D) := by field_simp
  rw [hcancel]
  have hmul : (γ + 2 * (h : ℝ)⁻¹) * ((∑ i ∈ U, ell i) / U.card) ≤ 3 * A * γ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hMean (by positivity)).trans ?_
    have hp := mul_le_mul_of_nonneg_right (show γ + 2 * (h : ℝ)⁻¹ ≤ 3 * γ by linarith)
      (mul_nonneg hA hγ)
    nlinarith only [hp]
  linarith only [hmul]
open Classical in
theorem normalized_counted_mass (B C F : Finset V) (kept : Prop) (raw : V → ℝ)
    (z ell : ℝ) (hell : ell ≠ 0) :
    let restricted := fun x => if x ∈ F then raw x else 0
    ell * mass (normalizedOverlap B z ell kept restricted) C =
      (if kept ∧ mass raw (B ∩ F) ≤ 16 * z then mass raw (C ∩ F) else 0) := by
  classical
  intro restricted
  have hrestrict (A : Finset V) : mass restricted A = mass raw (A ∩ F) := by
    simp only [mass, restricted, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  by_cases h : kept ∧ mass raw (B ∩ F) ≤ 16 * z
  · have hw : normalizedOverlap B z ell kept restricted = fun x => restricted x / ell := by
      funext x
      unfold normalizedOverlap
      rw [hrestrict B, if_pos h]
    rw [hw, if_pos h, ← hrestrict C]
    simp only [mass, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    field_simp
  · have hw : normalizedOverlap B z ell kept restricted = fun _ => 0 := by
      funext x
      unfold normalizedOverlap
      rw [hrestrict B, if_neg h]
    rw [hw, if_neg h]
    simp [mass]
open Classical in
theorem counted_overlap_impossible (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset I) {q h : ℕ} (hq : 2 ≤ q) (hh : 0 < h)
    (hU : U.card = q * h) (hsize : ∀ i : ↥U, 2 * (q - 1) * (q - 1) ≤ (U.erase i.val).card)
    (blocks : (i : ↥U) → Fin h → Finset ↥(U.erase i.val))
    (hblock : ∀ i j, (blocks i j).card = q - 1)
    (hdisj : ∀ i, Pairwise (fun j l => Disjoint (blocks i j) (blocks i l)))
    (B C : Finset V) (hCB : C ⊆ B) (kept : Finset I → Prop)
    (raw : Finset I → V → ℝ) (F : I → Finset V)
    (hraw : ∀ J x, 0 ≤ raw J x)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    {γ D v g A : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hg : 0 < g) (hgv : g ≤ v) (hA : 0 ≤ A)
    (hhγ : (h : ℝ)⁻¹ ≤ γ)
    (hMean : (∑ i ∈ U, 16 * (z i + γ)) / U.card ≤ A * γ)
    (hNon : ∀ x ∈ C,
      (∑ J ∈ U.powersetCard q, mass (raw J) (nonNeighbors G C x)) / (U.powersetCard q).card ≤
        2 * v / ((h : ℝ) * D))
    (hmarked : ∀ i : ↥U,
      let π := FiniteLaw.uniform (Equiv.Perm ↥(U.erase i.val))
      let avg (p : Equiv.Perm ↥(U.erase i.val)) (x : V) :=
        (h : ℝ)⁻¹ * ∑ j, let J := restoreAnchor U i.val ((blocks i j).map p.toEmbedding)
        normalizedOverlap B (z i.val) (16 * (z i.val + γ)) (kept J)
          (fun y => if y ∈ F i.val then raw J y else 0) x
      π.mean (fun p => mass (avg p) (marked G (avg p) B γ)) ≤ ((h : ℝ)⁻¹) ^ 2)
    (hsmall : 4 / (D * γ) + (3 * A) * γ / g < 1 / 9)
    (hLower : let groups := U.powersetCard q
      γ * v / 9 ≤ (∑ J ∈ groups, (∑ i ∈ J,
        if kept J ∧ mass (raw J) (B ∩ F i) ≤ 16 * z i then mass (raw J) (C ∩ F i) else 0) / q) /
        groups.card) : False := by
  let ell (i : I) := 16 * (z i + γ)
  let restricted (i : I) (J : Finset I) (x : V) := if x ∈ F i then raw J x else 0
  let w (i : I) (J : Finset I) := normalizedOverlap B (z i) (ell i) (kept J) (restricted i J)
  have hell (i : I) : 0 < ell i := by
    dsimp [ell]
    linarith only [hz i, hγ]
  have hle (i : I) (J : Finset I) (x : V) : w i J x ≤ raw J x / ell i := by
    dsimp [w, normalizedOverlap]
    split
    · apply div_le_div_of_nonneg_right _ (hell i).le
      dsimp [restricted]
      split <;> simp only [le_refl, hraw]
    · exact div_nonneg (hraw J x) (hell i).le
  have hW (i : I) (J : Finset I) (x : V) : 0 ≤ w i J x := by
    dsimp [w, normalizedOverlap]
    split
    · apply div_nonneg _ (hell i).le
      dsimp [restricted]
      split <;> simp only [le_refl, hraw]
    · rfl
  have hTotal (i : I) (J : Finset I) : mass (w i J) B ≤ 1 := by
    have he := normalized_counted_mass B B (F i) (kept J) (raw J) (z i) (ell i) (hell i).ne'
    change ell i * mass (w i J) B = _ at he
    rw [← mul_le_mul_iff_of_pos_left (hell i), mul_one, he]
    split
    · dsimp [ell]
      linarith only [‹kept J ∧ mass (raw J) (B ∩ F i) ≤ 16 * z i›.2, hγ]
    · exact (hell i).le
  have hUpper := mean_overlap_upper G U hq hh hU hsize blocks hblock hdisj
    B C hCB raw w hraw hW ell (fun i _ => hell i) hγ.le hD (hg.trans_le hgv).le hA hhγ
    hMean (fun i _ J x => hle i J x) (fun i _ J _ => hTotal i J)
    (fun x hx => hNon x hx) (fun i => hmarked i)
  have he (i : I) (J : Finset I) : ell i * mass (w i J) C =
      if kept J ∧ mass (raw J) (B ∩ F i) ≤ 16 * z i then mass (raw J) (C ∩ F i) else 0 :=
    normalized_counted_mass B C (F i) (kept J) (raw J) (z i) (ell i) (hell i).ne'
  simp_rw [he] at hUpper
  exact overlap_bounds_incompatible hg hgv hγ hD (by positivity) hsmall hLower hUpper
end LocallyRamsey
end

-- LocallyRamsey.Lower.DisjointSampleOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V I J P Ω : Type*} [DecidableEq V] [DecidableEq I] [Fintype I] [Fintype J]
  [DecidableEq J] [Fintype P] [Fintype Ω]
theorem event_bad_marked_of_disjoint_blocks_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hJ : 0 < Fintype.card J) (μ : I → FiniteLaw Ω) (π : FiniteLaw P)
    (block : P → J → Finset I) (hdisj : ∀ p, Pairwise (fun j k => Disjoint (block p j) (block p k)))
    (B F : Finset V)
    (keep : (p : P) → (j : J) → (↥(block p j) → Ω) → Prop)
    (L : V → I → Ω → ℝ) (hL : ∀ x i s, 0 ≤ L x i s)
    (hmean : ∀ x ∈ B, ∀ i, (μ i).mean (L x i) = 1)
    {c γ D limit : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hD : 0 < D)
    (hsize : (Fintype.card J : ℝ) - 1 ≤ D) (hatom : c ≤ γ / D)
    (hdeg : ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) * c ≤
      (mass (sharedWeight F c) B + γ) / D)
    (hlimit : 0 < limit) :
    let z := mass (sharedWeight F c) B
    let w (ω : I → Ω) (p : P) (j : J) :=
      normalizedOverlap B z (16 * (z + γ)) (keep p j (fun i => ω i.val)) (fun x =>
        sharedWeight F c x * ∏ i ∈ block p j, L x i (ω i))
    let avg (ω : I → Ω) (p : P) (x : V) :=
      (Fintype.card J : ℝ)⁻¹ * ∑ j, w ω p j x
    (FiniteLaw.product μ).event (fun ω =>
      limit < π.mean (fun p => mass (avg ω p) (marked G (avg ω p) B γ))) ≤
      Real.exp (1 / 8 - Real.log 2 * ((Fintype.card J : ℝ) * γ - 1)) / limit := by
  classical
  intro z w avg
  let first := Classical.choice (Fintype.card_pos_iff.mp hJ)
  let label (p : P) (i : I) := if hi : ∃ j, i ∈ block p j then Classical.choose hi else first
  have hlabel (p : P) (j : J) (i : I) (hi : i ∈ block p j) : label p i = j := by
    have h : ∃ j, i ∈ block p j := ⟨j, hi⟩
    simp only [label, dite_eq_left h]
    by_contra hn
    exact (Finset.disjoint_left.mp (hdisj p hn)) (Classical.choose_spec h) hi
  let isUsed (p : P) (i : I) := ∃ j, i ∈ block p j
  let L' (p : P) (x : V) (i : I) (s : Ω) := if isUsed p i then L x i s else 1
  let keep' (p : P) (j : J) (s : FiniteLaw.Block (label p) j (fun _ => Ω)) :=
    keep p j (fun i => s ⟨i.val, hlabel p j i.val i.property⟩)
  have hL' (p : P) (x : V) (i : I) (s : Ω) : 0 ≤ L' p x i s := by
    dsimp [L']
    split
    · exact hL _ _ _
    · norm_num
  have hmean' (p : P) (x : V) (hx : x ∈ B) (i : I) : (μ i).mean (L' p x i) = 1 := by
    by_cases hi : isUsed p i
    · simpa only [L', ite_eq_left hi] using hmean x hx i
    · simp only [L', ite_eq_right hi, FiniteLaw.mean_const]
  have hprod (ω : I → Ω) (p : P) (j : J) (x : V) :
      (∏ i : {i // label p i = j}, L' p x i.val (ω i.val)) = ∏ i ∈ block p j, L x i (ω i) := by
    have hfib (i : I) : i ∈ (Finset.univ.filter (fun y => label p y = j)) ↔ label p i = j := by simp
    rw [← Finset.prod_subtype _ hfib (fun i => L' p x i (ω i))]
    have hsub : block p j ⊆ Finset.univ.filter (fun y => label p y = j) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlabel p j i hi⟩
    rw [← Finset.prod_subset hsub (fun i hf hn => ?_)]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [L', ite_eq_left (show isUsed p i from ⟨j, hi⟩)]
    · have hnUsed : ¬ isUsed p i := by
        rintro ⟨k, hk⟩
        have heq := hlabel p k i hk
        rw [(Finset.mem_filter.mp hf).2] at heq
        exact hn (heq.symm ▸ hk)
      simp only [L', ite_eq_right hnUsed]
  have h' := event_sample_overlap_bad_marked_le G hJ μ π label B F keep' L'
    hL' hmean' hc hγ hD hsize hatom hdeg hlimit
  have heq (ω : I → Ω) (p : P) :
      avgGroupWeight (fun j s =>
        normalizedOverlap B z (16 * (z + γ)) (keep' p j s) (fun x =>
          sharedWeight F c x * ∏ i : {i // label p i = j}, L' p x i.val (s i)))
        (fun _ i => ω i.val) = avg ω p := by
    funext x
    dsimp only [avgGroupWeight, avg, w, keep']
    simp_rw [hprod]
  refine ((FiniteLaw.product μ).event_mono ?_).trans h'
  intro ω hω
  change limit < π.mean (fun p => mass (avgGroupWeight (fun j s =>
    normalizedOverlap B z (16 * (z + γ)) (keep' p j s) (fun x =>
      sharedWeight F c x * ∏ i : {i // label p i = j}, L' p x i.val (s i)))
    (fun _ i => ω i.val)) (marked G (avgGroupWeight (fun j s =>
    normalizedOverlap B z (16 * (z + γ)) (keep' p j s) (fun x =>
      sharedWeight F c x * ∏ i : {i // label p i = j}, L' p x i.val (s i)))
    (fun _ i => ω i.val)) B γ))
  simp only [heq]
  exact hω
end LocallyRamsey
end

-- LocallyRamsey.Lower.RetainedOverlap
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey.RetainedGroups
variable {V I Ω : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype Ω]
variable (u : RetainedGroups V I Ω) {q h : ℕ}
noncomputable def normalized (i : I) (J : Finset I) : V → ℝ :=
  normalizedOverlap u.region (u.positionMass i) (16 * (u.positionMass i + u.quota))
    (u.kept J) (fun x => if x ∈ u.retained (u.outcome i) then u.weight J x else 0)
noncomputable def meanAt (i : I)
    (blocks : Fin h → Finset ↥((Finset.univ : Finset I).erase i))
    (p : Equiv.Perm ↥((Finset.univ : Finset I).erase i)) (x : V) : ℝ :=
  (h : ℝ)⁻¹ * ∑ j, u.normalized i (restoreAnchor Finset.univ i ((blocks j).map p.toEmbedding)) x
theorem sum_survivors_eq (J : PositionGroup I q) (C : Finset V)
    (hF : ∀ ω, u.retained ω ⊆ u.region) :
    (∑ i, mass (u.weight J.val) (C ∩ u.survivors J i)) =
      ∑ i ∈ J.val, if u.kept J.val ∧
          mass (u.weight J.val) (u.region ∩ u.retained (u.outcome i)) ≤ 16 * u.positionMass i
        then mass (u.weight J.val) (C ∩ u.retained (u.outcome i)) else 0 := by
  classical
  let X (i : I) := if u.kept J.val ∧
          mass (u.weight J.val) (u.region ∩ u.retained (u.outcome i)) ≤ 16 * u.positionMass i
        then mass (u.weight J.val) (C ∩ u.retained (u.outcome i)) else 0
  calc
    _ = ∑ i : Fin q, X (groupPosition J i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : u.kept J.val
      · have hw : u.weight J.val = u.rawWeight J.val := by funext x; simp [weight, h]
        have he := Finset.inter_eq_right.mpr (hF (u.outcome (groupPosition J i)))
        simp only [X, survivors, h, true_and, hw, he]
        split <;> simp_all [mass]
      · have hw : u.weight J.val = fun _ => 0 := by funext x; simp [weight, h]
        simp [X, h, hw, mass]
    _ = ∑ i ∈ J.val, X i := by
      let e := (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm
      exact (Fintype.sum_equiv e (fun i => X (e i).val) (fun i => X i.val) (fun _ => rfl)).trans
        (Finset.sum_coe_sort J.val X)
    _ = _ := rfl
theorem overlap_contradiction (G : SimpleGraph V) [DecidableRel G.Adj]
    (hq : 2 ≤ q) (hh : 0 < h) (hI : Fintype.card I = q * h)
    (hsize : ∀ i : I, 2 * (q - 1) * (q - 1) ≤ ((Finset.univ : Finset I).erase i).card)
    [Nonempty (PositionGroup I q)]
    (blocks : (i : I) → Fin h → Finset ↥((Finset.univ : Finset I).erase i))
    (hblock : ∀ i j, (blocks i j).card = q - 1)
    (hdisj : ∀ i, Pairwise (fun j l => Disjoint (blocks i j) (blocks i l)))
    (hF : ∀ ω, u.retained ω ⊆ u.region)
    (hL : ∀ ω x, 0 ≤ u.factor ω x) (hc : ∀ ω, 0 ≤ u.singleFactor ω)
    {D g A : ℝ} (hγ : 0 < u.quota) (hD : 0 < D) (hg : 0 < g) (hA : 0 ≤ A)
    (hhγ : (h : ℝ)⁻¹ ≤ u.quota) (hsmall : 4 / (D * u.quota) + (3 * A) * u.quota / g < 1 / 9)
    (hMean : (∑ i : I, 16 * (u.positionMass i + u.quota)) / Fintype.card I ≤ A * u.quota)
    (hMark : ∀ i, (FiniteLaw.uniform (Equiv.Perm ↥((Finset.univ : Finset I).erase i))).mean
      (fun p => mass (u.meanAt i (blocks i) p) (marked G (u.meanAt i (blocks i) p) u.region u.quota)) ≤
        ((h : ℝ)⁻¹) ^ 2)
    (C : Finset V) (hCB : C ⊆ u.region)
    {v : ℝ} (hv : g ≤ v)
    (hNon : ∀ x ∈ C, (FiniteLaw.uniform (PositionGroup I q)).mean
      (fun j => mass (u.weight j.val) (nonNeighbors G C x)) ≤ 2 * v / ((h : ℝ) * D))
    (hLower : u.quota * v / 9 ≤ (FiniteLaw.uniform (PositionGroup I q)).mean
      (fun j => (∑ i, mass (u.weight j.val) (C ∩ u.survivors j i)) / q)) : False := by
  classical
  let U := (Finset.univ : Finset I)
  have avg_eq (X : Finset I → ℝ) :
      (FiniteLaw.uniform (PositionGroup I q)).mean (fun j => X j.val) =
        (∑ J ∈ U.powersetCard q, X J) / (U.powersetCard q).card := by
    change ∑ j : PositionGroup I q, (Fintype.card (PositionGroup I q) : ℝ)⁻¹ * X j.val = _
    rw [← Finset.mul_sum, inv_mul_eq_div, Fintype.card_coe, Finset.sum_coe_sort]
  refine counted_overlap_impossible G U hq hh (by simpa [U]) (fun i => hsize i.val)
    (fun i => blocks i.val) (fun i j => hblock i.val j) (fun i => hdisj i.val)
    u.region C hCB u.kept u.weight (fun i => u.retained (u.outcome i)) (u.weight_nonneg hL)
    u.positionMass (fun i => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) (Nat.cast_nonneg _))
    hγ hD hg hv hA hhγ (by simpa [U] using hMean)
    (fun x hx => by rw [← avg_eq]; exact hNon x hx) (fun i => hMark i.val) hsmall ?_
  simp_rw [u.sum_survivors_eq _ _ hF] at hLower
  let X (J : Finset I) := (∑ i ∈ J, if u.kept J ∧
        mass (u.weight J) (u.region ∩ u.retained (u.outcome i)) ≤ 16 * u.positionMass i
      then mass (u.weight J) (C ∩ u.retained (u.outcome i)) else 0) / q
  change _ ≤ (FiniteLaw.uniform (PositionGroup I q)).mean (fun j => X j.val) at hLower
  rw [avg_eq X] at hLower
  exact hLower
end LocallyRamsey.RetainedGroups
end
