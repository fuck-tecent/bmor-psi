import Mathlib
import Conjectures.Erdos.P1011.Nodes
import Conjectures.Erdos.P1011.FinalPart1

section
private abbrev proofMeshRootFrozenContract : Prop :=
  (
    (
    letI := Classical.propDecidable;
    ∃ c : ℝ, 1 / 2 < c ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ¬ G.Colorable (r - 1) →
          ∀ S : Finset (Fin n),
            (S.card : ℝ) < (c - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) →
            ¬ ∃ col : Fin n → Fin 2,
                ∀ u v : Fin n, u ∉ S → v ∉ S → G.Adj u v → col u ≠ col v
    )
  )
end


section
namespace ProofMesh.Node_p1011_critical_min_degree_fin_above_half_open
private abbrev proofMeshFrozenType : Prop :=
  (
    ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
          2 * k ≤ m →
          G.CliqueFree 3 →
          ¬ G.Colorable k →
          (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
          ((q : ℝ) - ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (m : ℝ)
  )
section ProofMeshHelpers
private theorem p1011_card_filter_indicator {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxf : x ∉ s.filter p := fun hx' => hx (Finset.mem_filter.mp hx').1
    rw [Finset.filter_insert, Finset.sum_insert hx]
    by_cases hp : p x
    · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem hxf, ih]
      omega
    · rw [if_neg hp, if_neg hp, zero_add, ih]
private theorem p1011_sum_codeg_swap {α : Type*} (U W : Finset α)
    (R : α → α → Prop) [DecidableRel R] :
    (∑ w ∈ W, (U.filter (fun u => R u w)).card) =
    ∑ u ∈ U, (W.filter (fun w => R u w)).card := by
  simp_rw [p1011_card_filter_indicator]
  exact Finset.sum_comm
private theorem p1011_collision_budget {α : Type*} (W : Finset α) (t : α → ℕ) :
    2 * (∑ w ∈ W, t w) ≤ 2 * W.card + ∑ w ∈ W, t w * (t w - 1) := by
  have he (a : ℕ) : 2*a ≤ 2+a*(a-1) := by
    cases a with
    | zero => simp
    | succ b => cases b with
      | zero => simp
      | succ c => simp only [Nat.succ_sub_one]; nlinarith
  calc
    _ = ∑ w ∈ W, 2 * t w := by rw [Finset.mul_sum]
    _ ≤ ∑ w ∈ W, (2 + t w * (t w - 1)) := Finset.sum_le_sum fun w _ => he (t w)
    _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
theorem p1011_two_walk_bound (m k : ℕ) (G : SimpleGraph (Fin m))
    (v : Fin m) (hG : G.CliqueFree 3) [DecidableRel G.Adj]
    (hdeg : ∀ u, k ≤ (G.neighborSet u).ncard) :
    let U := Finset.univ.filter (fun u => G.Adj v u)
    let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
    let t := fun w => (U.filter (fun u => G.Adj u w)).card
    2 * (k * U.card) ≤ 2 * m + ∑ w ∈ W, t w * (t w - 1) := by
  classical
  dsimp only
  let U := Finset.univ.filter (fun u => G.Adj v u)
  let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
  let t := fun w => (U.filter (fun u => G.Adj u w)).card
  change 2 * (k * U.card) ≤ 2 * m + ∑ w ∈ W, t w * (t w - 1)
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro u hu hw
    have hu' : G.Adj v u := (Finset.mem_filter.mp hu).2
    have hw' : u ≠ v ∧ ¬ G.Adj v u := (Finset.mem_filter.mp hw).2
    exact hw'.2 hu'
  have hsize : U.card + W.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (s := U ∪ W)
  have hrow (u : Fin m) (hu : u ∈ U) :
      k ≤ (W.filter (fun w => G.Adj u w)).card + 1 := by
    let V := Finset.univ.filter (fun w => G.Adj u w)
    have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have hv : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm⟩
    have hV : (↑V : Set (Fin m)) = G.neighborSet u := by
      ext w
      simp [V, SimpleGraph.neighborSet]
    have hcard : k ≤ V.card := by
      rw [← Set.ncard_coe_finset, hV]
      exact hdeg u
    have heq : W.filter (fun w => G.Adj u w) = V.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, W, V, Finset.mem_univ, true_and]
      constructor
      · intro hw
        exact ⟨hw.1.1, hw.2⟩
      · rintro ⟨hw, huw⟩
        exact ⟨⟨hw, fun hvw => hG {v, u, w}
          (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩)⟩, huw⟩
    rw [heq, Finset.card_erase_add_one hv]
    exact hcard
  have hwalk : k * U.card ≤ (∑ w ∈ W, t w) + U.card := by
    rw [show (∑ w ∈ W, t w) = ∑ u ∈ U, (W.filter (fun w => G.Adj u w)).card from
      p1011_sum_codeg_swap U W G.Adj]
    calc
      _ = ∑ _u ∈ U, k := by simp [mul_comm]
      _ ≤ ∑ u ∈ U, ((W.filter (fun w => G.Adj u w)).card + 1) :=
        Finset.sum_le_sum hrow
      _ = _ := by simp [Finset.sum_add_distrib]
  have hcol := p1011_collision_budget W t
  omega
theorem p1011_nine_sixteenths_of_collision_budget (m k : ℕ) (G : SimpleGraph (Fin m))
    (v : Fin m) (hG : G.CliqueFree 3) [DecidableRel G.Adj]
    (hdeg : ∀ u, k ≤ (G.neighborSet u).ncard) :
    let U := Finset.univ.filter (fun u => G.Adj v u)
    let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
    let t := fun w => (U.filter (fun u => G.Adj u w)).card
    (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ (U.card : ℝ) →
    ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ)) →
    (9 / 16 : ℝ) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ) := by
  classical
  dsimp only
  let U := Finset.univ.filter (fun u => G.Adj v u)
  let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
  let t := fun w => (U.filter (fun u => G.Adj u w)).card
  change ((9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ (U.card : ℝ)) →
    (((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) →
    (9 / 16 : ℝ) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)
  intro hbig hbudget
  have hN : 2 * (k * U.card) ≤ 2 * m + ∑ w ∈ W, t w * (t w - 1) :=
    p1011_two_walk_bound m k G v hG hdeg
  have hR : (2 : ℝ) * ((k : ℝ) * (U.card : ℝ)) ≤
      2 * (m : ℝ) + ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hscale := mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith only [hR, hbudget, hscale]

set_option maxHeartbeats 100000 in
theorem p1011_refinement_glue_precheck
    (p1011_pm_high_degree09_20261209_v1 : ∀ᶠ k : ℕ in Filter.atTop,
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.CliqueFree 3 → ¬ G.Colorable k → ∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v)
    (p1011_pm_high_rich_walk_slack_20261209_v1 : ∃ r : ℚ, (1 / 2 : ℚ) < r ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
        2 * k ≤ m → G.CliqueFree 3 → ¬ G.Colorable k →
        (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
        (∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v) →
        (∀ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v → ¬ (fun v : Fin m =>
        let U := Finset.univ.filter (fun u => G.Adj v u)
        let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
        let t := fun w => (U.filter (fun u => G.Adj u w)).card
        ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
          (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) v) →
        ((r : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)) (p1011_nine_sixteenths_of_collision_budget : ∀ (m k : ℕ) (G : SimpleGraph (Fin m))
    (v : Fin m) (_ : G.CliqueFree 3) [DecidableRel G.Adj]
    (_ : ∀ u, k ≤ (G.neighborSet u).ncard),
    let U := Finset.univ.filter (fun u => G.Adj v u)
    let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
    let t := fun w => (U.filter (fun u => G.Adj u w)).card
    (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ (U.card : ℝ) →
    ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ)) →
    (9 / 16 : ℝ) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)) : ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      2 * k ≤ m → G.CliqueFree 3 → ¬ G.Colorable k →
      (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
      ((q : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ) := by
  classical
  obtain ⟨r, hr, hR⟩ := p1011_pm_high_rich_walk_slack_20261209_v1
  let q : ℚ := min r (9 / 16)
  refine ⟨q, lt_min hr (by norm_num), ?_⟩
  intro ε hε
  filter_upwards [p1011_pm_high_degree09_20261209_v1, hR ε hε, Filter.eventually_ge_atTop (1 : ℕ)]
    with k hA hB hk
  intro m G hm hg hc hdeg
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hHigh := hA m G hg hc
  have hF : 0 ≤ (k : ℝ)^2 * Real.log (k : ℝ) := by
    apply mul_nonneg (sq_nonneg _)
    exact Real.log_nonneg (Nat.one_le_cast.mpr hk)
  have q1 : (q : ℝ) ≤ 9 / 16 := by
    have h : (q : ℝ) ≤ ((9 / 16 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (min_le_right r (9 / 16 : ℚ))
    have heq : ((9 / 16 : ℚ) : ℝ) = (9 / 16 : ℝ) := by norm_num
    exact h.trans_eq heq
  have q2 : (q : ℝ) ≤ (r : ℝ) := by
    exact Rat.cast_le.mpr (min_le_left r (9 / 16 : ℚ))
  by_cases hs : ∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v ∧ (fun v : Fin m =>
        let U := Finset.univ.filter (fun u => G.Adj v u)
        let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
        let t := fun w => (U.filter (fun u => G.Adj u w)).card
        ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
          (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) v
  · obtain ⟨v, hv, hw⟩ := hs
    have hSparse := p1011_nine_sixteenths_of_collision_budget m k G v hg hdeg hv hw
    calc
      _ ≤ (9 / 16 : ℝ) * (k : ℝ)^2 * Real.log (k : ℝ) := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right ((sub_le_self _ hε.le).trans q1) hF)
      _ ≤ _ := hSparse
  · have hRich := hB m G hm hg hc hdeg hHigh (fun v hv hw => hs ⟨v, hv, hw⟩)
    calc
      _ ≤ ((r : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right (sub_le_sub_right q2 ε) hF)
      _ ≤ _ := hRich

theorem p1011_high_degree_from_ncard (h : ∀ᶠ k : ℕ in Filter.atTop,
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable k →
      ∃ v : Fin m, (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ ((G.neighborSet v).ncard : ℝ)) :
    ∀ᶠ k : ℕ in Filter.atTop,
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.CliqueFree 3 → ¬ G.Colorable k → ∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
        ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v := by
  classical
  filter_upwards [h] with k hk
  intro m G inst hg hc
  obtain ⟨v, hv⟩ := hk m G hg hc
  refine ⟨v, ?_⟩
  have hset : (↑(Finset.univ.filter (fun u => G.Adj v u)) : Set (Fin m)) = G.neighborSet v := by
    ext u
    simp [SimpleGraph.neighborSet]
  rw [← Set.ncard_coe_finset, hset]
  exact hv
theorem goal : (
  ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        2 * k ≤ m →
        G.CliqueFree 3 →
        ¬ G.Colorable k →
        (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
        ((q : ℝ) - ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (m : ℝ)
) :=
  by
    have p1011_pm_high_degree09_20261209_v1 : (
      ∀ᶠ k : ℕ in Filter.atTop,
          ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable k →
            ∃ v : Fin m, (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ ((G.neighborSet v).ncard : ℝ)
    ) := ProofMesh.Node_p1011_pm_high_degree09_20261209_v1.goal
    have p1011_pm_high_rich_walk_slack_20261209_v1 : (
      ∃ r : ℚ, (1 / 2 : ℚ) < r ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
            ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
              2 * k ≤ m → G.CliqueFree 3 → ¬ G.Colorable k →
              (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
              (∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
              ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v) →
              (∀ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
              ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v → ¬ (fun v : Fin m =>
              let U := Finset.univ.filter (fun u => G.Adj v u)
              let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
              let t := fun w => (U.filter (fun u => G.Adj u w)).card
              ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
                (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) v) →
              ((r : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)
    ) := ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1.goal
    exact
      by
        exact p1011_refinement_glue_precheck (p1011_high_degree_from_ncard p1011_pm_high_degree09_20261209_v1)
          p1011_pm_high_rich_walk_slack_20261209_v1 p1011_nine_sixteenths_of_collision_budget
end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p1011_critical_min_degree_fin_above_half_open
end

section
namespace ProofMesh.Node_p1011_trianglefree_minimum_order_above_half
theorem goal : (
  ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
        H.CliqueFree 3 → ¬ H.Colorable (r - 3) →
        ((q : ℝ) - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤ (Fintype.card V : ℝ)
) :=
  by
    have p1011_critical_min_degree_fin_reduction : (
      ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (k : ℕ),
        H.CliqueFree 3 → ¬ H.Colorable k →
        ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
          m ≤ Fintype.card V ∧
          G.CliqueFree 3 ∧
          ¬ G.Colorable k ∧
          ∀ v : Fin m, k ≤ (G.neighborSet v).ncard
    ) := ProofMesh.Node_p1011_critical_min_degree_fin_reduction.goal
    have p1011_shift_asymptotics_and_order_bound : (
      (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
        ∀ᶠ r : ℕ in Filter.atTop,
          c₁ * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤
            c₂ * ((r - 3 : ℕ) : ℝ) ^ 2 * Real.log ((r - 3 : ℕ) : ℝ)) ∧
      (∀ (m k : ℕ) (G : SimpleGraph (Fin m)),
        1 ≤ k → G.CliqueFree 3 → ¬ G.Colorable k →
        (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) → 2 * k ≤ m)
    ) := ProofMesh.Node_p1011_shift_asymptotics_and_order_bound.goal
    have p1011_critical_min_degree_fin_above_half_open : (
      ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
          ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
            2 * k ≤ m →
            G.CliqueFree 3 →
            ¬ G.Colorable k →
            (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
            ((q : ℝ) - ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (m : ℝ)
    ) := ProofMesh.Node_p1011_critical_min_degree_fin_above_half_open.goal
    exact
      by
        obtain ⟨q, hq, hmain⟩ := p1011_critical_min_degree_fin_above_half_open
        refine ⟨q, hq, ?_⟩
        intro ε hε
        by_cases hqe : (q : ℝ) - ε ≤ 0
        · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
          intro V _ H _ _
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1
          have hnonpos : ((q : ℝ) - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤ 0 := by
            have h1 : ((q : ℝ) - ε) * (r : ℝ) ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hqe (sq_nonneg _)
            exact mul_nonpos_of_nonpos_of_nonneg h1 hlog
          exact le_trans hnonpos (Nat.cast_nonneg _)
        · have hc1 : 0 < (q : ℝ) - ε := lt_of_not_ge hqe
          have hc12 : (q : ℝ) - ε < (q : ℝ) - ε / 2 := by linarith
          have hshift := p1011_shift_asymptotics_and_order_bound.1 ((q : ℝ) - ε) ((q : ℝ) - ε / 2) hc1 hc12
          have hmain_ev := hmain (ε / 2) (by linarith)
          rw [Filter.eventually_atTop] at hmain_ev
          obtain ⟨K₀, hK₀⟩ := hmain_ev
          filter_upwards [hshift, Filter.eventually_ge_atTop (max (K₀ + 3) 4)] with r hr_shift hr_big
          intro V _ H htf hncol
          have hrK : K₀ ≤ r - 3 := by omega
          have hr1 : 1 ≤ r - 3 := by omega
          obtain ⟨m, G, hm_le, hGtf, hGncol, hGdeg⟩ :=
            p1011_critical_min_degree_fin_reduction V H (r - 3) htf hncol
          have h2k : 2 * (r - 3) ≤ m :=
            p1011_shift_asymptotics_and_order_bound.2 m (r - 3) G hr1 hGtf hGncol hGdeg
          have hm_lb : ((q : ℝ) - ε / 2) * ((r - 3 : ℕ) : ℝ) ^ 2 * Real.log ((r - 3 : ℕ) : ℝ) ≤ (m : ℝ) :=
            hK₀ (r - 3) hrK m G h2k hGtf hGncol hGdeg
          have hm_le_R : (m : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm_le
          exact le_trans hr_shift (le_trans hm_lb hm_le_R)

end ProofMesh.Node_p1011_trianglefree_minimum_order_above_half
end

section
namespace ProofMesh.Node_p1011_rational_constant_above_half
theorem goal : (
  (
  letI := Classical.propDecidable;
  ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ¬ G.Colorable (r - 1) →
        ∀ S : Finset (Fin n),
          (S.card : ℝ) < ((q : ℝ) - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) →
          ¬ ∃ col : Fin n → Fin 2,
              ∀ u v : Fin n, u ∉ S → v ∉ S → G.Adj u v → col u ≠ col v
  )
) :=
  by
    have p1011_colorable_induce_add_two : (
      ∀ {V : Type} (G : SimpleGraph V) (S : Set V) (k : ℕ),
        (G.induce S).Colorable k →
        (∃ c : V → Fin 2, ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → c u ≠ c v) →
        G.Colorable (k + 2)
    ) := ProofMesh.Node_p1011_colorable_induce_add_two.goal
    have p1011_trianglefree_minimum_order_above_half : (
      ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
          ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
            H.CliqueFree 3 → ¬ H.Colorable (r - 3) →
            ((q : ℝ) - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤ (Fintype.card V : ℝ)
    ) := ProofMesh.Node_p1011_trianglefree_minimum_order_above_half.goal
    exact
      by
        classical
        have hCut :
          ∀ {V : Type} (G : SimpleGraph V) (S : Set V) (k : ℕ),
            (G.induce S).Colorable k →
            (∃ c : V → Fin 2, ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → c u ≠ c v) →
            G.Colorable (k + 2) :=
          p1011_colorable_induce_add_two
        have hOrder := p1011_trianglefree_minimum_order_above_half
        obtain ⟨q, hq, hBound⟩ := hOrder
        refine ⟨q, hq, ?_⟩
        intro ε hε
        filter_upwards [hBound ε hε, Filter.eventually_ge_atTop (3 : ℕ)] with r hr hLarge
        intro n G hG hNotCol S hSmall hCol
        let T : Set (Fin n) := (S : Set (Fin n))
        have hTriangle : (G.induce T).CliqueFree 3 :=
          SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.induce (G := G) T).isContained hG
        have hSCol : ¬ (G.induce T).Colorable (r - 3) := by
          intro h
          apply hNotCol
          have hk : (r - 3) + 2 = r - 1 := by omega
          rw [← hk]
          exact hCut G T (r - 3) h (by simpa only [T, Finset.mem_coe] using hCol)
        have hCard : Fintype.card T = S.card := Fintype.card_coe S
        have h := hr T (G.induce T) hTriangle hSCol
        rw [hCard] at h
        exact (not_lt_of_ge h) hSmall
end ProofMesh.Node_p1011_rational_constant_above_half
end

section
theorem Conjectures.Erdos.P1011 : (
  (
  letI := Classical.propDecidable;
  ∃ c : ℝ, 1 / 2 < c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ¬ G.Colorable (r - 1) →
        ∀ S : Finset (Fin n),
          (S.card : ℝ) < (c - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) →
          ¬ ∃ col : Fin n → Fin 2,
              ∀ u v : Fin n, u ∉ S → v ∉ S → G.Adj u v → col u ≠ col v
  )
) :=
  by
    have p1011_rat_above_half_to_real : ((∀ (P : ℝ → Prop), (∃ q : ℚ, (1 / 2 : ℚ) < q ∧ P (q : ℝ)) → (∃ c : ℝ, 1 / 2 < c ∧ P c))) := ProofMesh.Node_p1011_rat_above_half_to_real.goal
    have p1011_rational_constant_above_half : (
      (
      letI := Classical.propDecidable;
      ∃ q : ℚ, (1 / 2 : ℚ) < q ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in Filter.atTop,
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ¬ G.Colorable (r - 1) →
            ∀ S : Finset (Fin n),
              (S.card : ℝ) < ((q : ℝ) - ε) * (r : ℝ) ^ 2 * Real.log (r : ℝ) →
              ¬ ∃ col : Fin n → Fin 2,
                  ∀ u v : Fin n, u ∉ S → v ∉ S → G.Adj u v → col u ≠ col v
      )
    ) := ProofMesh.Node_p1011_rational_constant_above_half.goal
    exact
      by exact p1011_rat_above_half_to_real _ p1011_rational_constant_above_half
end

example : proofMeshRootFrozenContract := @Conjectures.Erdos.P1011
