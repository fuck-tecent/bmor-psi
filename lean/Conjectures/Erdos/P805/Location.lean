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
import Conjectures.Erdos.P805.Overlap

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Lower.AnchorProbability
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey.RetainedGroups
variable {V I Ω : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1400000 in
theorem event_anchor_marked_gt_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : FiniteLaw Ω) (B : Finset V) (revealed : Finset I) (i : I)
    (L : Ω → V → ℝ) (F : Ω → Finset V) (c : Ω → ℝ)
    (good : (I → Ω) → Finset I → Prop)
    (hlocal : ∀ z z' J, (∀ j ∈ J, z j = z' j) → (good z J ↔ good z' J))
    (hF : ∀ s, F s ⊆ B)
    (hrow : ∀ s x, x ∈ F s → L s x = c s)
    (hL : ∀ s x, 0 ≤ L s x)
    (hMean : ∀ x ∈ B, μ.mean (fun s => L s x) = 1)
    (hc : ∀ s, 0 ≤ c s) {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D)
    (hdeg : ∀ s x, x ∈ F s → ((neighborsIn G (F s) x).card : ℝ) * (c s / B.card) ≤
      ((F s).card * c s / B.card + γ) / D)
    (hatom : ∀ z J, i ∈ J → good z J → c (z i) / B.card ≤ γ / D)
    {h : ℕ} (hh : 0 < h) (hsize : (h : ℝ) - 1 ≤ D)
    (blocks : Fin h → Finset ↥((Finset.univ : Finset I).erase i))
    (hdisj : Pairwise (fun j k => Disjoint (blocks j) (blocks k))) :
    let u (z : I → Ω) : RetainedGroups V I Ω := ⟨B, revealed, z, L, F, c, good z, γ⟩
    let σ := FiniteLaw.uniform (Equiv.Perm ↥((Finset.univ : Finset I).erase i))
    (FiniteLaw.product (fun _ : I => μ)).event (fun z =>
      ((h : ℝ)⁻¹) ^ 2 < σ.mean (fun p =>
        mass ((u z).meanAt i blocks p) (marked G ((u z).meanAt i blocks p) B γ))) ≤
      Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1)) / ((h : ℝ)⁻¹) ^ 2 := by
  classical
  intro u σ
  let U := (Finset.univ : Finset I)
  let limit := ((h : ℝ)⁻¹) ^ 2
  have hlimit : 0 < limit := by dsimp [limit]; positivity
  let extend (s : Ω) (w : {j // j ≠ i} → Ω) (j : I) := if hj : j = i then s else w ⟨j, hj⟩
  have hext (ω : I → Ω) : extend (ω i) (fun j => ω j.val) = ω := by
    funext j
    by_cases hj : j = i <;> simp [extend, hj]
  let P (ω : I → Ω) := limit < σ.mean (fun p =>
    mass ((u ω).meanAt i blocks p) (marked G ((u ω).meanAt i blocks p) B γ))
  rw [← FiniteLaw.mean_indicator, show (fun w => if P w then (1 : ℝ) else 0) =
    (fun w => if P (extend (w i) (fun j => w j.val)) then (1 : ℝ) else 0) by simp_rw [hext],
    FiniteLaw.mean_split_at (fun _ : I => μ) i
      (fun pair => if P (extend pair.1 pair.2) then 1 else 0), FiniteLaw.staged_mean]
  simp_rw [FiniteLaw.mean_indicator]
  let error := Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1)) / limit
  refine (μ.mean_mono (Y := fun _ => error) (fun s => ?_)).trans_eq (μ.mean_const error)
  let μ' := FiniteLaw.product (fun _ : {j // j ≠ i} => μ)
  by_cases ha : c s / B.card ≤ γ / D
  · let expand (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) := (blocks j).map p.toEmbedding
    let e : ↥(U.erase i) ↪ {j : I // j ≠ i} :=
      ⟨fun j => ⟨j.val, (Finset.mem_erase.mp j.property).1⟩,
        fun a b he => Subtype.ext (congrArg (fun a : {j : I // j ≠ i} => a.val) he)⟩
    let block (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) := (expand p j).map e
    let withinBlock (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) (w : ↥(block p j) → Ω) :
        {k // k ≠ i} → Ω := fun k => if hk : k ∈ block p j then w ⟨k, hk⟩ else s
    let keep (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) (w : ↥(block p j) → Ω) :=
      (u (extend s (withinBlock p j w))).kept (restoreAnchor U i (expand p j))
    have hBlock (p : Equiv.Perm ↥(U.erase i)) :
        Pairwise (fun j k => Disjoint (block p j) (block p k)) := by
      intro j k hne
      exact (Finset.disjoint_map e).mpr ((Finset.disjoint_map p.toEmbedding).mpr (hdisj hne))
    have hKeep (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) (w : {k // k ≠ i} → Ω) :
        keep p j (fun k => w k.val) ↔ (u (extend s w)).kept (restoreAnchor U i (expand p j)) := by
      unfold keep kept
      have hag (k : I) (hk : k ∈ restoreAnchor U i (expand p j)) :
          extend s (withinBlock p j (fun k => w k.val)) k = extend s w k := by
        change k ∈ insert i ((expand p j).map _) at hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [extend]
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
          have hne := (Finset.mem_erase.mp a.property).1
          have hm : e a ∈ block p j := Finset.mem_map.mpr ⟨a, ha, rfl⟩
          simp [extend, hne, withinBlock, show (⟨a.val, hne⟩ : {k // k ≠ i}) = e a from rfl, hm]
      have hw (x : V) : (u (extend s (withinBlock p j (fun k => w k.val)))).rawWeight
          (restoreAnchor U i (expand p j)) x =
          (u (extend s w)).rawWeight (restoreAnchor U i (expand p j)) x := by
        simp only [u, rawWeight]
        congr 1
        exact Finset.prod_congr rfl (fun k hk => congrArg (fun a => L a x) (hag k hk))
      have hm : mass ((u (extend s (withinBlock p j (fun k => w k.val)))).rawWeight
          (restoreAnchor U i (expand p j))) B =
          mass ((u (extend s w)).rawWeight (restoreAnchor U i (expand p j))) B :=
        congrArg (fun f => mass f B) (funext hw)
      exact and_congr Iff.rfl (and_congr (hlocal _ _ _ hag) (by rw [hm]))
    have hZ : mass (sharedWeight (F s) (c s / B.card)) B = ((F s).card : ℝ) * c s / B.card := by
      rw [mass_sharedWeight, Finset.inter_eq_right.mpr (hF s)]
      ring
    have hP (p : Equiv.Perm ↥(U.erase i)) (j : Fin h) (w : {k // k ≠ i} → Ω) :
        (u (extend s w)).normalized i (restoreAnchor U i (expand p j)) =
        normalizedOverlap B (mass (sharedWeight (F s) (c s / B.card)) B)
          (16 * (mass (sharedWeight (F s) (c s / B.card)) B + γ))
          (keep p j (fun k => w k.val)) (fun x => sharedWeight (F s) (c s / B.card) x *
            ∏ k ∈ block p j, L (w k) x) := by
      let J := restoreAnchor U i (expand p j)
      have hiJ : i ∈ J := Finset.mem_insert_self _ _
      have he (x : V) (hx : x ∈ F s) : (u (extend s w)).rawWeight J x =
          (c s / B.card) * ∏ k ∈ block p j, L (w k) x := by
        have hai : i ∉ (expand p j).map (⟨Subtype.val, Subtype.val_injective⟩ : ↥(U.erase i) ↪ I) := by
          rintro hmem
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
          exact (Finset.mem_erase.mp a.property).1 ha
        have his : extend s w i = s := by simp [extend]
        simp only [u, rawWeight, J, restoreAnchor, Finset.prod_insert hai, block, Finset.prod_map, his, hrow s x hx]
        have hpart (a : ↥(U.erase i)) : extend s w a.val = w (e a) := by
          unfold extend
          rw [dite_eq_right (Finset.mem_erase.mp a.property).1]
          rfl
        have hEq : (∏ a ∈ expand p j, L (extend s w a.val) x) = ∏ a ∈ expand p j, L (w (e a)) x :=
          Finset.prod_congr rfl (fun a _ => congrArg (fun y => L y x) (hpart a))
        change (c s * ∏ a ∈ expand p j, L (extend s w a.val) x) / B.card = _
        rw [hEq]
        ring
      have hpos : (u (extend s w)).positionMass i = ((F s).card : ℝ) * c s / B.card := by
        simp only [u, positionMass, extend, dite_eq_left rfl]
      have hob : (u (extend s w)).outcome i = s := by simp [u, extend]
      by_cases hke : (u (extend s w)).kept J
      · have hk := (hKeep p j w).mpr hke
        have hr : (fun x => if x ∈ (u (extend s w)).retained ((u (extend s w)).outcome i)
            then (u (extend s w)).weight J x else 0) = fun x =>
              sharedWeight (F s) (c s / B.card) x * ∏ k ∈ block p j, L (w k) x := by
          funext x
          rw [hob]
          change (if x ∈ F s then (u (extend s w)).weight J x else 0) = _
          by_cases hx : x ∈ F s
          · simpa only [hx, ite_true, weight, hke, sharedWeight] using he x hx
          · simp [hx, sharedWeight]
        unfold normalized
        rw [hpos, hZ, hr]
        change normalizedOverlap B _ _ ((u (extend s w)).kept J) _ = _
        funext x
        simp only [show (u (extend s w)).quota = γ from rfl, normalizedOverlap, hke, hk, true_and]
      · have hk : ¬ keep p j (fun k => w k.val) := fun h => hke ((hKeep p j w).mp h)
        funext x
        change normalizedOverlap _ _ _ ((u (extend s w)).kept J) _ x = _
        simp only [normalizedOverlap, hke, hk, false_and, ite_false]
    have hBound := event_bad_marked_of_disjoint_blocks_le G
      (by simpa using hh) (fun _ : {k : I // k ≠ i} => μ) σ block hBlock B (F s) keep
      (fun x _ a => L a x) (fun x _ a => hL a x) (fun x hx _ => hMean x hx)
      (div_nonneg (hc s) (Nat.cast_nonneg _)) hγ hD (by simpa using hsize) ha
      (fun x hx => by rw [hZ]; exact hdeg s x hx) hlimit
    simp only [Fintype.card_fin] at hBound
    refine le_trans ?_ hBound
    apply FiniteLaw.event_mono
    intro w hw
    have he (p : Equiv.Perm ↥(U.erase i)) :
        (u (extend s w)).meanAt i blocks p = fun x =>
          (h : ℝ)⁻¹ * ∑ j, normalizedOverlap B (mass (sharedWeight (F s) (c s / B.card)) B)
            (16 * (mass (sharedWeight (F s) (c s / B.card)) B + γ))
            (keep p j (fun k => w k.val)) (fun x => sharedWeight (F s) (c s / B.card) x *
              ∏ k ∈ block p j, L (w k) x) x := by
      funext x
      unfold meanAt
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrFun (hP p j w) x)
    change P (extend s w) at hw
    dsimp only [P] at hw
    simp_rw [he] at hw
    exact hw
  · have hZero (w : {j // j ≠ i} → Ω) (p : Equiv.Perm ↥(U.erase i)) :
        (u (extend s w)).meanAt i blocks p = fun _ => 0 := by
      funext x
      have hn (j : Fin h) : ¬ (u (extend s w)).kept
          (restoreAnchor U i ((blocks j).map p.toEmbedding)) := fun hk => ha (by
            have hz := hatom (extend s w) (restoreAnchor U i ((blocks j).map p.toEmbedding))
              (by simp [restoreAnchor]) hk.2.1
            simpa [extend] using hz)
      have hz (j : Fin h) : (u (extend s w)).normalized i
          (restoreAnchor U i ((blocks j).map p.toEmbedding)) x = 0 := by
        simp [normalized, normalizedOverlap, hn j]
      change (h : ℝ)⁻¹ * ∑ j, (u (extend s w)).normalized i
        (restoreAnchor U i ((blocks j).map p.toEmbedding)) x = 0
      simp_rw [hz, Finset.sum_const_zero, mul_zero]
    have hf (w : {j // j ≠ i} → Ω) : ¬ P (extend s w) := by
      simp only [P, hZero, mass, Finset.sum_const_zero, FiniteLaw.mean_const, not_lt]
      exact hlimit.le
    simp only [hf, ← FiniteLaw.mean_indicator, ite_false, FiniteLaw.mean_const]
    exact div_nonneg (Real.exp_pos _).le hlimit.le
end LocallyRamsey.RetainedGroups
end

-- LocallyRamsey.Lower.DescriptionExperiment
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey.FiniteLaw
variable {I J Ω T F R X : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype Ω] [Fintype T] [Fintype F] [Fintype R] [DecidableEq R] [Fintype X]
noncomputable def regionTable (ν : R → Ω → FiniteLaw F)
    (z : I → Ω) : FiniteLaw (R → I → F) :=
  product (fun r => product (fun i => ν r (z i)))
theorem event_fillPositions_bound (A : Finset I) (μ : FiniteLaw Ω)
    (P : (I → Ω) → Prop) (hP : ∀ u v, (∀ i, i ∉ A → u i = v i) → (P u ↔ P v))
    (e : {i // i ∈ A} → Ω) :
    (product (fun _ : {i // i ∉ A} => μ)).event
        (fun fr => P (fillPositions A e fr)) =
      (product (fun _ : I => μ)).event P := by
  have he (ω : I → Ω) : P ω ↔ P (fillPositions A e (fun i => ω i.val)) :=
    hP _ _ (fun i hi => by simp [fillPositions, hi])
  let f (i : {i // i ∉ A}) := i.val
  exact (event_injective_projection μ f Subtype.val_injective (fun fr =>
    P (fillPositions A e fr))).symm.trans (le_antisymm
      (event_mono _ (fun ω h => (he ω).mpr h))
      (event_mono _ (fun ω h => (he ω).mp h)))
theorem event_regionTable_row (baseLaw : FiniteLaw X) (sample : X → I → Ω)
    (ν : R → Ω → FiniteLaw F) (r : X → R) (P : X → (I → F) → Prop) :
    (baseLaw.staged (fun x => regionTable ν (sample x))).event
      (fun y => P y.1 (y.2 (r y.1))) =
    (baseLaw.staged (fun x => product (fun i => ν (r x) (sample x i)))).event
      (fun y => P y.1 y.2) := by
  simp only [staged_event]
  congr 1
  funext x
  simp only [← mean_indicator]
  exact mean_coordinate (fun b => product (fun i => ν b (sample x i))) (r x)
    (fun a => if P x a then 1 else 0)
theorem event_fixed_description {N : ℕ} (π : FiniteLaw Ω) (ξ : FiniteLaw X) (σ : FiniteLaw J)
    (draw : (I → Ω) → X → J → FiniteLaw T)
    (positions : J → Finset I)
    (hdraw : ∀ u v x j, (∀ i ∈ positions j, u i = v i) → draw u x j = draw v x j)
    (A : Finset (Fin N))
    (active : ({j // j ∈ A} → J) → Finset I)
    (hactive : ∀ g j, positions (g j) ⊆ active g)
    (decode : X → (g : {j // j ∈ A} → J) → ({i // i ∈ active g} → Ω) → ({j // j ∈ A} → T) → R)
    (ν : R → Ω → FiniteLaw F)
    (P : X → (I → Ω) → ({j // j ∈ A} → J) → ({j // j ∈ A} → T) →
      ({j // j ∉ A} → J) → (I → F) → Prop)
    (default : Ω) :
    let base := (product (fun _ : I => π)).staged (fun u => ξ.staged (fun x =>
      product (fun _ : Fin N => σ.staged (draw u x))))
    (base.staged (fun z => regionTable ν z.1)).event (fun w =>
      let x := w.1.2.1
      let g (j : {j // j ∈ A}) := (w.1.2.2 j.val).1
      let t (j : {j // j ∈ A}) := (w.1.2.2 j.val).2
      P x w.1.1 g t (fun j => (w.1.2.2 j.val).1) (w.2 (decode x g (fun i => w.1.1 i.val) t))) =
    ξ.mean (fun x =>
      (product (fun _ : {j // j ∈ A} => σ)).mean (fun g =>
        (product (fun _ : {i // i ∈ active g} => π)).mean (fun e =>
          (product (fun j => draw (fillPositions (active g) e (fun _ => default)) x (g j))).mean (fun t =>
            (product (fun _ : {i // i ∉ active g} => π)).mean (fun fr =>
              let u := fillPositions (active g) e fr
              ((product (fun _ : {j // j ∉ A} => σ)).staged (fun _ =>
                product (fun i : I => ν (decode x g e t) (u i)))).event
                  (fun z => P x u g t z.1 z.2)))))) := by
  classical
  intro base
  rw [event_regionTable_row base (fun z => z.1) ν (fun z =>
    decode z.2.1 (fun j => (z.2.2 j.val).1) (fun i => z.1 i.val) (fun j => (z.2.2 j.val).2))
      (fun z y => P z.2.1 z.1 (fun j => (z.2.2 j.val).1) (fun j => (z.2.2 j.val).2)
        (fun j => (z.2.2 j.val).1) y)]
  simp only [staged_event, base, staged_mean]
  let μ := product (fun _ : I => π)
  let σA := product (fun _ : {j // j ∈ A} => σ)
  let σB := product (fun _ : {j // j ∉ A} => σ)
  let Q (x : X) (u : I → Ω) (g : {j // j ∈ A} → J) (t : {j // j ∈ A} → T)
      (v : {j // j ∉ A} → J) :=
    (product (fun i : I => ν (decode x g (fun i => u i.val) t) (u i))).event (fun y => P x u g t v y)
  let H (x : X) (u : I → Ω) :=
    (product (fun _ : Fin N => σ.staged (draw u x))).mean
      (fun w => Q x u (fun j => (w j.val).1) (fun j => (w j.val).2) (fun j => (w j.val).1))
  change μ.mean (fun u => ξ.mean (fun x => H x u)) = _
  rw [mean_mean_comm]
  congr 1
  funext x
  have hH (u : I → Ω) : H x u = σA.mean (fun g => σB.mean (fun v =>
      (product (fun j => draw u x (g j))).mean (fun t => Q x u g t v))) := by
    dsimp only [H]
    rw [mean_split_revealed (fun _ : Fin N => σ.staged (draw u x)) A
      (fun y => Q x u (fun j => (y.1 j).1) (fun j => (y.1 j).2) (fun j => (y.2 j).1))]
    rw [staged_mean]
    simp_rw [mean_product_of_staged]
    change σA.mean (fun g =>
      (product (fun j => draw u x (g j))).mean (fun t => σB.mean (fun v =>
        (product (fun j => draw u x (v j))).mean (fun _ => Q x u g t v)))) = _
    have he (g : {j // j ∈ A} → J) (t : {j // j ∈ A} → T) (v : {j // j ∉ A} → J) :
        (product (fun j => draw u x (v j))).mean (fun _ => Q x u g t v) = Q x u g t v :=
      (product (fun j => draw u x (v j))).mean_const _
    simp_rw [he]
    congr 1
    funext g
    exact mean_mean_comm _ _ _
  simp_rw [hH]
  rw [mean_mean_comm]
  congr 1
  funext g
  let Z (u : I → Ω) := σB.mean (fun v =>
    (product (fun j => draw u x (g j))).mean (fun t => Q x u g t v))
  change μ.mean Z = _
  have hFill (u : I → Ω) : fillPositions (active g) (fun i => u i.val) (fun i => u i.val) = u := by
    funext i
    by_cases hi : i ∈ active g <;> simp [fillPositions, hi]
  have hsplit := mean_split_revealed (fun _ : I => π) (active g)
    (fun y => Z (fillPositions (active g) y.1 y.2))
  simp only [hFill, staged_mean] at hsplit
  rw [hsplit]
  congr 1
  funext e
  let νt := product (fun j => draw (fillPositions (active g) e (fun _ => default)) x (g j))
  have he (fr : {i // i ∉ active g} → Ω) :
      (product (fun j => draw (fillPositions (active g) e fr) x (g j))) = νt := by
    congr 1
    funext j
    apply hdraw
    intro i hi
    simp [fillPositions, hactive g j hi]
  simp only [Z, he]
  simp_rw [σB.mean_mean_comm νt]
  rw [mean_mean_comm]
  congr 1
  funext t
  congr 1
  funext fr
  have he' : (fun i : {i // i ∈ active g} => fillPositions (active g) e fr i.val) = e := by
    funext i
    simp [fillPositions, i.property]
  simp only [Q, he']
  rfl
theorem event_fixed_description_le {N : ℕ} (π : FiniteLaw Ω) (ξ : FiniteLaw X) (σ : FiniteLaw J)
    (draw : (I → Ω) → X → J → FiniteLaw T)
    (positions : J → Finset I)
    (hdraw : ∀ u v x j, (∀ i ∈ positions j, u i = v i) → draw u x j = draw v x j)
    (A : Finset (Fin N))
    (active : ({j // j ∈ A} → J) → Finset I)
    (hactive : ∀ g j, positions (g j) ⊆ active g)
    (decode : X → (g : {j // j ∈ A} → J) → ({i // i ∈ active g} → Ω) → ({j // j ∈ A} → T) → R)
    (ν : R → Ω → FiniteLaw F)
    (P : X → (I → Ω) → ({j // j ∈ A} → J) → ({j // j ∈ A} → T) →
      ({j // j ∉ A} → J) → (I → F) → Prop)
    (default : Ω) {err : ℝ}
    (hP : ∀ x g e t,
      (product (fun _ : {i // i ∉ active g} => π)).mean (fun fr =>
        let u := fillPositions (active g) e fr
        ((product (fun _ : {j // j ∉ A} => σ)).staged (fun _ =>
          product (fun i : I => ν (decode x g e t) (u i)))).event
            (fun z => P x u g t z.1 z.2)) ≤ err) :
    let base := (product (fun _ : I => π)).staged (fun u => ξ.staged (fun x =>
      product (fun _ : Fin N => σ.staged (draw u x))))
    (base.staged (fun z => regionTable ν z.1)).event (fun w =>
      let x := w.1.2.1
      let g (j : {j // j ∈ A}) := (w.1.2.2 j.val).1
      let t (j : {j // j ∈ A}) := (w.1.2.2 j.val).2
      P x w.1.1 g t (fun j => (w.1.2.2 j.val).1) (w.2 (decode x g (fun i => w.1.1 i.val) t))) ≤ err := by
  intro base
  rw [event_fixed_description π ξ σ draw positions hdraw A active hactive decode ν P default]
  refine (ξ.mean_mono (Y := fun _ => err) (fun x => ?_)).trans_eq (ξ.mean_const err)
  let Jlaw := product (fun _ : {j // j ∈ A} => σ)
  refine (Jlaw.mean_mono (Y := fun _ => err) (fun g => ?_)).trans_eq (Jlaw.mean_const err)
  let Elaw := product (fun _ : {i // i ∈ active g} => π)
  refine (Elaw.mean_mono (Y := fun _ => err) (fun e => ?_)).trans_eq (Elaw.mean_const err)
  let Tlaw := product (fun j => draw (fillPositions (active g) e (fun _ => default)) x (g j))
  exact (Tlaw.mean_mono (hP x g e)).trans_eq (Tlaw.mean_const err)
theorem event_replacing_exposed_with_fresh (A : Finset I)
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw F) (σ : FiniteLaw J)
    (P : J → (I → Ω × F) → Prop)
    (hP : ∀ j u v, (∀ i, i ∉ A → u i = v i) → (P j u ↔ P j v)) (default : F)
    (e : {i // i ∈ A} → Ω) :
    (product (fun _ : {i // i ∉ A} => μ)).mean (fun fr =>
      let u := fillPositions A e fr
      (σ.staged (fun _ => product (fun i : I => ν (u i)))).event
        (fun z => P z.1 (fun i => (u i, z.2 i)))) =
    (σ.staged (fun _ => product (fun _ : I => μ.staged ν))).event (fun z => P z.1 z.2) := by
  classical
  rw [staged_event]
  simp_rw [staged_event]
  rw [mean_mean_comm]
  congr 1
  funext j
  let g (i : {i // i ∉ A}) := i.val
  let X (w : {i // i ∉ A} → Ω × F) :=
    P j (fillPositions A (fun i => (e i, default)) w)
  have hX (w : I → Ω × F) : P j w ↔ X (w ∘ g) :=
    hP j _ _ (fun i hi => by simp [X, g, fillPositions, hi])
  rw [show (product (fun _ : I => μ.staged ν)).event (P j) =
      (product (fun _ : I => μ.staged ν)).event (fun w => X (w ∘ g)) by
    exact le_antisymm (event_mono _ (fun w h => (hX w).mp h))
      (event_mono _ (fun w h => (hX w).mpr h))]
  rw [event_injective_projection (μ.staged ν) g Subtype.val_injective X,
    event_product_of_staged]
  congr 1
  funext fr
  let u := fillPositions A e fr
  have hEq (w : I → F) : P j (fun i => (u i, w i)) ↔
      X (fun i => (fr i, w (g i))) := by
    apply hP j
    intro i hi
    simp [X, u, g, fillPositions, hi]
  have hc : (product (fun i : I => ν (u i))).event (fun w => P j (fun i => (u i, w i))) =
      (product (fun i : I => ν (u i))).event (fun w => X (fun i => (fr i, w (g i)))) :=
    le_antisymm (event_mono _ (fun w h => (hEq w).mp h)) (event_mono _ (fun w h => (hEq w).mpr h))
  rw [hc]
  let Z (w : {i // i ∉ A} → F) := X (fun i => (fr i, w i))
  have hp : (product (fun i : I => ν (u i))).event (fun w => Z (w ∘ g)) =
      (product (fun i : {i // i ∉ A} => ν (u (g i)))).event Z := by
    rw [← mean_indicator, ← mean_indicator]
    have hs := mean_split_revealed (fun i : I => ν (u i)) A
      (fun y => if Z y.2 then 1 else 0)
    change (product (fun i : I => ν (u i))).mean
      (fun w => if Z (fun i : {i // i ∉ A} => w i.val) then 1 else 0) = _
    rw [hs, staged_mean]
    exact (product (fun i : {i // i ∈ A} => ν (u i.val))).mean_const
      ((product (fun i : {i // i ∉ A} => ν (u (g i)))).mean (fun w => if Z w then 1 else 0))
  refine hp.trans ?_
  have he (i : {i // i ∉ A}) : u (g i) = fr i := by simp [u, g, fillPositions, i.property]
  simp_rw [he]
  rfl
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.RetentionEvents
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey.RetainedGroups
variable {V I Ω T : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype Ω]
variable {q h N : ℕ}
def isGood (good : (Fin q → Ω) → Prop) (ω : I → Ω) (J : Finset I) : Prop :=
  ∃ hc : J.card = q, good (fun j => ω ((Finset.equivFinOfCardEq hc).symm j).val)
theorem isGood_local (good : (Fin q → Ω) → Prop) (ω ω' : I → Ω) (J : Finset I)
    (he : ∀ i ∈ J, ω i = ω' i) : isGood good ω J ↔ isGood good ω' J := by
  unfold isGood
  apply exists_congr
  intro hJ
  have hh : (fun j => ω ((Finset.equivFinOfCardEq hJ).symm j).val) =
      (fun j => ω' ((Finset.equivFinOfCardEq hJ).symm j).val) :=
    funext (fun j => he _ ((Finset.equivFinOfCardEq hJ).symm j).property)
  rw [hh]
theorem isGood_group (good : (Fin q → Ω) → Prop) (ω : I → Ω) (J : PositionGroup I q) :
    isGood good ω J.val ↔ good (ω ∘ groupPosition J) := by
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_powersetCard.mp J.property).2, h⟩⟩
structure Tests (V I Ω : Type*) (q h : ℕ) [Fintype I] [DecidableEq I] where
  graph : SimpleGraph V
  region : Finset V
  exposed : Finset I
  factor : Ω → V → ℝ
  retained : Ω → Finset V
  singleFactor : Ω → ℝ
  good : (Fin q → Ω) → Prop
  γ : ℝ
  blocks : (i : I) → Fin h → Finset ↥((Finset.univ : Finset I).erase i)
namespace Tests
variable (t : Tests V I Ω q h)
noncomputable def experiment (ω : I → Ω) : RetainedGroups V I Ω :=
  ⟨t.region, t.exposed, ω, t.factor, t.retained, t.singleFactor, isGood t.good ω, t.γ⟩
def reject (ω : I → Ω) (J : PositionGroup I q) : Prop :=
  Disjoint t.exposed J.val ∧ (t.experiment ω).good J.val ∧
    8 < mass ((t.experiment ω).rawWeight J.val) t.region
noncomputable def loss (ω : I → Ω) (J : PositionGroup I q) : ℝ :=
  mass ((t.experiment ω).weight J.val) ((t.experiment ω).bad J)
noncomputable def markedMass [DecidableRel t.graph.Adj] (ω : I → Ω) (i : I) : ℝ :=
  (FiniteLaw.uniform (Equiv.Perm ↥((Finset.univ : Finset I).erase i))).mean (fun p =>
    let w := (t.experiment ω).meanAt i (t.blocks i) p
    mass w (marked t.graph w t.region t.γ))
noncomputable def unrevealedMass (ω : I → Ω) : ℝ :=
  ∑ i ∈ Finset.univ \ t.exposed, (t.experiment ω).positionMass i
def badEvent [Fintype T] [DecidableRel t.graph.Adj] [Nonempty (PositionGroup I q)]
    (N : ℕ) (ω : I → Ω) (draws : T → PositionGroup I q) : Prop :=
  (2 * (N : ℝ) * t.γ < ∑ j, if t.reject ω (draws j) then (1 : ℝ) else 0) ∨
    t.γ < (FiniteLaw.uniform (PositionGroup I q)).mean (t.loss ω) ∨
    (∃ i, ((h : ℝ)⁻¹) ^ 2 < t.markedMass ω i) ∨
    (4 * (Fintype.card I : ℝ) * t.γ < t.unrevealedMass ω)
theorem rawWeight_local (ω ω' : I → Ω) (J : Finset I)
    (he : ∀ i ∈ J, ω i = ω' i) :
    (t.experiment ω).rawWeight J = (t.experiment ω').rawWeight J := by
  funext x
  unfold experiment rawWeight
  congr 1
  exact Finset.prod_congr rfl (fun i hi => congrArg (fun s => t.factor s x) (he i hi))
theorem kept_local (ω ω' : I → Ω) (J : Finset I) (he : ∀ i ∈ J, ω i = ω' i) :
    (t.experiment ω).kept J ↔ (t.experiment ω').kept J := by
  unfold kept
  rw [t.rawWeight_local ω ω' J he]
  exact and_congr Iff.rfl (and_congr (isGood_local t.good ω ω' J he) Iff.rfl)
theorem badEvent_local [Fintype T] [DecidableRel t.graph.Adj] [Nonempty (PositionGroup I q)]
    (N : ℕ) (ω ω' : I → Ω) (draws : T → PositionGroup I q)
    (he : ∀ i, i ∉ t.exposed → ω i = ω' i) : t.badEvent N ω draws ↔ t.badEvent N ω' draws := by
  classical
  have hlocal (J : Finset I) (hJ : Disjoint t.exposed J) (i : I) (hi : i ∈ J) : ω i = ω' i :=
    he i (fun h => Finset.disjoint_left.mp hJ h hi)
  have hr (J : PositionGroup I q) : t.reject ω J ↔ t.reject ω' J := by
    unfold reject
    apply and_congr_right
    intro hJ
    rw [t.rawWeight_local ω ω' _ (hlocal _ hJ)]
    exact and_congr (isGood_local t.good ω ω' _ (hlocal _ hJ)) Iff.rfl
  have hl (J : PositionGroup I q) : t.loss ω J = t.loss ω' J := by
    simp only [loss, kept_mass_bad_eq]
    by_cases hJ : Disjoint t.exposed J.val
    · have hProj : ω ∘ groupPosition J = ω' ∘ groupPosition J :=
        funext (fun i => hlocal _ hJ _ (groupPosition_mem J i))
      have hw := t.rawWeight_local ω ω' _ (hlocal _ hJ)
      have hg := isGood_local t.good ω ω' _ (hlocal _ hJ)
      rw [show (t.experiment ω).revealed = t.exposed from rfl, if_pos hJ]
      rw [show (t.experiment ω').revealed = t.exposed from rfl, if_pos hJ]
      have hp : (fun _ : Fin q → Ω => (t.experiment ω).good J.val ∧
          mass ((t.experiment ω).rawWeight J.val) (t.experiment ω).region ≤ 8) =
          (fun _ : Fin q → Ω => (t.experiment ω').good J.val ∧
            mass ((t.experiment ω').rawWeight J.val) (t.experiment ω').region ≤ 8) := by
        funext w
        apply propext
        rw [hw]
        exact and_congr hg Iff.rfl
      rw [hp]
      exact congrArg _ hProj
    · simp [experiment, hJ]
  have hm (i : I) : t.markedMass ω i = t.markedMass ω' i := by
    have hn (J : Finset I) (hi : i ∈ J) :
        (t.experiment ω).normalized i J = (t.experiment ω').normalized i J := by
      by_cases hJ : Disjoint t.exposed J
      · have hiEq := hlocal J hJ i hi
        have hk := t.kept_local ω ω' J (hlocal J hJ)
        have hw := t.rawWeight_local ω ω' J (hlocal J hJ)
        have hg : (t.experiment ω).kept J = (t.experiment ω').kept J := propext hk
        have hz : (t.experiment ω).positionMass i = (t.experiment ω').positionMass i := by
          simp only [positionMass, experiment, hiEq]
        have hW : (t.experiment ω).weight J = (t.experiment ω').weight J := by
          funext x
          unfold weight
          rw [hg, hw]
        unfold normalized
        rw [hz, hg, hW]
        simp only [experiment, hiEq]
        rfl
      · have h0 : ¬ (t.experiment ω).kept J := fun hk => hJ hk.1
        have h0' : ¬ (t.experiment ω').kept J := fun hk => hJ hk.1
        funext x
        simp [normalized, normalizedOverlap, h0, h0']
    have hc (p : Equiv.Perm ↥((Finset.univ : Finset I).erase i)) :
        (t.experiment ω).meanAt i (t.blocks i) p = (t.experiment ω').meanAt i (t.blocks i) p := by
      funext x
      unfold meanAt
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrFun (hn _ (by simp [restoreAnchor])) x)
    simp only [markedMass, hc]
  have hm' : t.unrevealedMass ω = t.unrevealedMass ω' := by
    unfold unrevealedMass
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [positionMass, positionMass]
    simp only [experiment, he i (Finset.mem_sdiff.mp hi).2]
  have heLoss : t.loss ω = t.loss ω' := funext hl
  simp only [badEvent, heLoss, hm, hm']
  have hs : (∑ j, if t.reject ω (draws j) then (1 : ℝ) else 0) =
      ∑ j, if t.reject ω' (draws j) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hr]
  rw [hs]
theorem event_bad_le [Fintype T] [DecidableEq T] [DecidableRel t.graph.Adj]
    [Nonempty (PositionGroup I q)] (μ : FiniteLaw Ω)
    (hN : Fintype.card T ≤ N) (hh : 0 < h) (hI : Fintype.card I = q * h)
    {D : ℝ} (hγ : 0 < t.γ) (hD : 0 < D) (hsize : (h : ℝ) - 1 ≤ D)
    (hdisj : ∀ i, Pairwise fun j k => Disjoint (t.blocks i j) (t.blocks i k))
    (hF : ∀ s, t.retained s ⊆ t.region)
    (hrow : ∀ s x, x ∈ t.retained s → t.factor s x = t.singleFactor s)
    (hL : ∀ s x, 0 ≤ t.factor s x) (hL1 : ∀ x ∈ t.region, μ.mean (fun s => t.factor s x) = 1)
    (hc : ∀ s, 0 ≤ t.singleFactor s)
    (hz : ∀ s, ((t.retained s).card * t.singleFactor s / t.region.card : ℝ) ∈ Set.Icc 0 2)
    (hmean : μ.mean (fun s => (t.retained s).card * t.singleFactor s / t.region.card) ≤ t.γ)
    (hdeg : ∀ s x, x ∈ t.retained s →
      ((neighborsIn t.graph (t.retained s) x).card : ℝ) * (t.singleFactor s / t.region.card) ≤
        ((t.retained s).card * t.singleFactor s / t.region.card + t.γ) / D)
    (hatom : ∀ (i : I) z J, i ∈ J → isGood t.good z J →
      t.singleFactor (z i) / t.region.card ≤ t.γ / D)
    (hReject : (FiniteLaw.product (fun _ : Fin q => μ)).event (fun w =>
      t.good w ∧ 8 < intersectionDensity t.factor t.region w) ≤ t.γ / 4)
    (hLoss : ∀ w, (poorlyRetainedMass t.region t.factor t.retained t.singleFactor t.γ
      (fun w => t.good w ∧ intersectionDensity t.factor t.region w ≤ 8) w) ∈ Set.Icc 0 8)
    (hLossMean : (FiniteLaw.product (fun _ : Fin q => μ)).mean
      (poorlyRetainedMass t.region t.factor t.retained t.singleFactor t.γ
        (fun w => t.good w ∧ intersectionDensity t.factor t.region w ≤ 8)) ≤ t.γ / 32) :
    let α := FiniteLaw.product (fun _ : I => μ)
    let σ := FiniteLaw.uniform (PositionGroup I q)
    let law := α.staged (fun _ => FiniteLaw.product (fun _ : T => σ))
    law.event (fun z => t.badEvent N z.1 z.2) ≤
      (Real.exp (-(h * t.γ) / 2) +
        Real.exp ((N : ℝ) * t.γ - Real.log 2 * (2 * N * t.γ))) +
      Real.exp (-(h * t.γ) / 16) +
      Fintype.card I * (Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * t.γ - 1)) / ((h : ℝ)⁻¹) ^ 2) +
      Real.exp (-(Fintype.card I : ℝ) * t.γ / 2) := by
  classical
  intro α σ law
  let R (ω : I → Ω) (w : T → PositionGroup I q) :=
    2 * (N : ℝ) * t.γ < ∑ j, if t.reject ω (w j) then (1 : ℝ) else 0
  let Ls (ω : I → Ω) := t.γ < σ.mean (t.loss ω)
  let M (ω : I → Ω) := ∃ i, ((h : ℝ)⁻¹) ^ 2 < t.markedMass ω i
  let Z (ω : I → Ω) := 4 * (Fintype.card I : ℝ) * t.γ < t.unrevealedMass ω
  have hAvg (X : PositionGroup I q → ℝ) : σ.mean X =
      (∑ j : PositionGroup I q, X j) / Fintype.card (PositionGroup I q) := by
    change ∑ j : PositionGroup I q, (Fintype.card (PositionGroup I q) : ℝ)⁻¹ * X j = _
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hraw (ω : I → Ω) (J : PositionGroup I q) :
      mass ((t.experiment ω).rawWeight J.val) t.region =
        intersectionDensity t.factor t.region (ω ∘ groupPosition J) := by
    unfold intersectionDensity mass
    simp only [rawWeight, experiment]
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl (fun x _ =>
      (groupPosition_prod J (fun i => t.factor (ω i) x)).symm)
  have hLossBound : α.event Ls ≤ Real.exp (-(h * t.γ) / 16) := by
    let f := poorlyRetainedMass t.region t.factor t.retained t.singleFactor t.γ
        (fun w => t.good w ∧ intersectionDensity t.factor t.region w ≤ 8)
    have h := event_average_retention_loss_gt_le μ hh hI (fun J => Disjoint t.exposed J)
      f hLoss hγ.le hLossMean
    refine le_trans ?_ h
    apply FiniteLaw.event_mono
    intro ω hω
    have he (J : PositionGroup I q) : t.loss ω J =
        if hJ : Disjoint t.exposed J.val ∧ J.val.card = q then
          f (fun i => ω ((Finset.equivFinOfCardEq hJ.2).symm i).val) else 0 := by
      rw [loss, kept_mass_bad_eq]
      by_cases hd : Disjoint t.exposed J.val
      · have hJ : Disjoint t.exposed J.val ∧ J.val.card = q :=
          ⟨hd, (Finset.mem_powersetCard.mp J.property).2⟩
        rw [dite_eq_left hJ]
        rw [show (t.experiment ω).revealed = t.exposed from rfl, if_pos hd]
        change poorlyRetainedMass t.region t.factor t.retained t.singleFactor t.γ
          (fun _ => isGood t.good ω J.val ∧ mass ((t.experiment ω).rawWeight J.val) t.region ≤ 8)
          (ω ∘ groupPosition J) = f (ω ∘ groupPosition J)
        rw [hraw, isGood_group]
        unfold f poorlyRetainedMass
        rfl
      · have hJ : ¬ (Disjoint t.exposed J.val ∧ J.val.card = q) := fun h => hd h.1
        rw [dite_eq_right hJ]
        simp [experiment, hd]
    change t.γ < σ.mean (t.loss ω) at hω
    rw [hAvg, Fintype.card_coe] at hω
    let X (J : Finset I) := if hJ : Disjoint t.exposed J ∧ J.card = q then
      f (fun i => ω ((Finset.equivFinOfCardEq hJ.2).symm i).val) else 0
    have he' (j : PositionGroup I q) := he j
    change _ < (∑ j : PositionGroup I q, _) / _ at hω
    rw [Finset.sum_congr rfl (fun j _ => show _ = X j.val from he' j),
      Finset.sum_coe_sort _ X] at hω
    exact hω
  have hRejBound : law.event (fun z => R z.1 z.2) ≤
      Real.exp (-(h * t.γ) / 2) + Real.exp ((N : ℝ) * t.γ - Real.log 2 * (2 * N * t.γ)) := by
    refine (event_many_fresh_draws_from_rare_groups α σ t.reject hN hγ.le).trans ?_
    apply add_le_add_left
    let test (w : Fin q → Ω) := t.good w ∧ 8 < intersectionDensity t.factor t.region w
    let f (w : Fin q → Ω) := if test w then (1 : ℝ) else 0
    have hf (w : Fin q → Ω) : f w ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> norm_num
    have hfMean : (FiniteLaw.product (fun _ : Fin q => μ)).mean f ≤ t.γ / 4 := by
      unfold f
      rwa [FiniteLaw.mean_indicator]
    have h := event_eligible_group_average_gt_le μ hh hI (fun J => Disjoint t.exposed J) f hf hγ.le hfMean
    refine le_trans ?_ h
    apply FiniteLaw.event_mono
    intro ω hω
    have he (J : PositionGroup I q) :
        (if t.reject ω J then (1 : ℝ) else 0) =
        if hJ : Disjoint t.exposed J.val ∧ J.val.card = q then
          f (fun i => ω ((Finset.equivFinOfCardEq hJ.2).symm i).val) else 0 := by
      by_cases hd : Disjoint t.exposed J.val
      · have hJ : Disjoint t.exposed J.val ∧ J.val.card = q :=
          ⟨hd, (Finset.mem_powersetCard.mp J.property).2⟩
        rw [dite_eq_left hJ]
        have hr : t.reject ω J ↔ t.good (ω ∘ groupPosition J) ∧
            8 < intersectionDensity t.factor t.region (ω ∘ groupPosition J) := by
          unfold reject
          rw [hraw]
          simp only [hd, true_and]
          exact and_congr (isGood_group t.good ω J) Iff.rfl
        change (if t.reject ω J then (1 : ℝ) else 0) = f (ω ∘ groupPosition J)
        by_cases h : test (ω ∘ groupPosition J)
        · have hr' := hr.mpr h
          simp [f, h, hr']
        · have hr' : ¬ t.reject ω J := fun h' => h (hr.mp h')
          simp [f, h, hr']
      · have hJ : ¬ (Disjoint t.exposed J.val ∧ J.val.card = q) := fun h => hd h.1
        simp [reject, hd, hJ]
    rw [← FiniteLaw.mean_indicator, hAvg, Fintype.card_coe] at hω
    let X (J : Finset I) := if hJ : Disjoint t.exposed J ∧ J.card = q then
      f (fun i => ω ((Finset.equivFinOfCardEq hJ.2).symm i).val) else 0
    have he' (j : PositionGroup I q) := he j
    change _ < (∑ j : PositionGroup I q, _) / _ at hω
    rw [Finset.sum_congr rfl (fun j _ => show _ = X j.val from he' j),
      Finset.sum_coe_sort _ X] at hω
    exact hω
  have hMarks : α.event M ≤
      Fintype.card I * (Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * t.γ - 1)) / ((h : ℝ)⁻¹) ^ 2) := by
    refine (α.event_exists_le_sum (fun i ω => ((h : ℝ)⁻¹) ^ 2 < t.markedMass ω i)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => event_anchor_marked_gt_le t.graph μ t.region t.exposed i
      t.factor t.retained t.singleFactor (isGood t.good) (isGood_local t.good) hF hrow hL hL1
      hc hγ hD hdeg (hatom i) hh hsize (t.blocks i) (hdisj i))
  have hZ : α.event Z ≤ Real.exp (-(Fintype.card I : ℝ) * t.γ / 2) := by
    let X (_ : I) (s : Ω) := ((t.retained s).card * t.singleFactor s / t.region.card : ℝ) / 2
    have hX (i : I) (s : Ω) : X i s ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := hz s
      exact ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
    have hZ' := FiniteLaw.prob_sum_ge_le (fun _ : I => μ) X hX
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (2 * (Fintype.card I : ℝ) * t.γ)
    refine (α.event_mono (Q := fun ω => 2 * (Fintype.card I : ℝ) * t.γ ≤ ∑ i, X i (ω i))
      (fun ω hω => ?_)).trans (hZ'.trans ?_)
    · have hs : t.unrevealedMass ω ≤ ∑ i : I, (t.experiment ω).positionMass i :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => (hz (ω i)).1)
      change 2 * (Fintype.card I : ℝ) * t.γ ≤ ∑ i, (t.experiment ω).positionMass i / 2
      rw [← Finset.sum_div]
      change _ < t.unrevealedMass ω at hω
      linarith only [hω, hs]
    · rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hx (i : I) : μ.mean (X i) ≤ t.γ / 2 := by
        have he : X i = fun s => (2 : ℝ)⁻¹ * ((t.retained s).card * t.singleFactor s / t.region.card) :=
          funext (fun s => by dsimp [X]; ring)
        rw [he, FiniteLaw.mean_mul_const, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmean (by norm_num)
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hx i)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      have hlog := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ Real.log 2 by
        linarith [Real.log_two_gt_d9]) (show 0 ≤ 2 * (Fintype.card I : ℝ) * t.γ by positivity)
      nlinarith only [hs, hlog]
  have hp (P : (I → Ω) → Prop) : law.event (fun w => P w.1) = α.event P := by
    rw [FiniteLaw.staged_event, ← FiniteLaw.mean_indicator]
    congr 1
    funext w
    simp only [← FiniteLaw.mean_indicator, FiniteLaw.mean_const]
  refine (law.event_mono (Q := fun z => ((R z.1 z.2 ∨ Ls z.1) ∨ M z.1) ∨ Z z.1)
    (fun w hw => by dsimp [badEvent, R, Ls, M, Z] at *; tauto)).trans ?_
  refine (law.event_union_le (fun z => (R z.1 z.2 ∨ Ls z.1) ∨ M z.1) (fun z => Z z.1)).trans ?_
  refine add_le_add ?_ (by rw [hp]; exact hZ)
  refine (law.event_union_le (fun z => R z.1 z.2 ∨ Ls z.1) (fun z => M z.1)).trans ?_
  refine add_le_add ?_ (by rw [hp]; exact hMarks)
  exact (law.event_union_le (fun z => R z.1 z.2) (fun z => Ls z.1)).trans
    (add_le_add hRejBound (by rw [hp]; exact hLossBound))
end Tests
end LocallyRamsey.RetainedGroups
end

-- LocallyRamsey.Lower.StabilityScales
noncomputable section
namespace LocallyRamsey
structure StabilityScales (r n : ℝ) (q : ℕ) (p : ℝ) where
  repetitions : ℕ
  steps : ℕ
  stops :
    ((p⁻¹) ^ q) ^ repetitions * (1 / 2 : ℝ) ^ steps <
      1 - (steps : ℝ) * (1 - (1 / (100000 * (q : ℝ))) / 2) ^ repetitions
  size_factor :
    n ^ (-1 / 12 : ℝ) ≤ ((1 / (100000 * (q : ℝ))) / 2 * r⁻¹ ^ 100) ^ steps
noncomputable def stability_scales_of_bounds {r N p : ℝ} {q : ℕ}
    (hr : 200000 ≤ r) (hN : 0 < N) (hq : 0 < q) (hqR : (q : ℝ) ≤ r)
    (hp : 1 / r ^ 3 ≤ p) (hlog : r / 4 ≤ Real.log N)
    (hu : 10000 ≤ Real.log r) (hq2 : (q : ℝ) ^ 2 ≤ 4 * r / (Real.log r) ^ 21) :
    StabilityScales r N q p := by
  let u := Real.log r
  let ε := 1 / (100000 * (q : ℝ))
  let k := ⌈200 * u / ε⌉₊
  let s := ⌈10 * (q : ℝ) * k * u⌉₊
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 100000 * (q : ℝ))).2
    linarith only [hq1]
  have hp0 : 0 < p := (by positivity : 0 < 1 / r ^ 3).trans_le hp
  have hklo : 200 * u / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hk0 : (0 : ℝ) < k := (by positivity : 0 < 200 * u / ε).trans_le hklo
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by exact_mod_cast hk0)
  have hsk : 10 * (q : ℝ) * (k : ℝ) * u ≤ (s : ℝ) := Nat.le_ceil _
  have hqU : 1 ≤ (q : ℝ) * u := one_le_mul_of_one_le_of_one_le hq1 hu1
  have hKhi : (k : ℝ) ≤ 21000000 * (q : ℝ) * u := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 200 * u / ε by positivity)
    change (k : ℝ) < 200 * u / ε + 1 at h
    rw [show 200 * u / ε = 20000000 * q * u by dsimp [ε]; field_simp; ring] at h
    nlinarith only [h, hqU]
  have hSbound : (s : ℝ) ≤ 220000000 * (q : ℝ) ^ 2 * u ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * (q : ℝ) * (k : ℝ) * u by positivity)
    change (s : ℝ) < 10 * q * k * u + 1 at h
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKhi (by positivity : 0 ≤ 10 * (q : ℝ))) hu0.le
    have h1 : 1 ≤ (q : ℝ) ^ 2 * u ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ hqU
    nlinarith only [h, hc, h1]
  have hSsmall : (s : ℝ) ≤ r / (10000 * u) := by
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2
      (show 0 ≤ (220000000 : ℝ) by norm_num)) (show 0 ≤ u ^ 2 by positivity)
    change 220000000 * (q : ℝ) ^ 2 * u ^ 2 ≤ 220000000 * (4 * r / u ^ 21) * u ^ 2 at hb
    rw [show 220000000 * (4 * r / u ^ 21) * u ^ 2 = 880000000 * r / u ^ 19 by field_simp; norm_num] at hb
    refine hSbound.trans (hb.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu18 : (8800000000000 : ℝ) ≤ u ^ 18 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000) (show (10000 : ℝ) ≤ u from hu) 4
      have h18 := pow_le_pow_right₀ hu1 (show 4 ≤ 18 by decide)
      norm_num at h4
      linarith only [h4, h18]
    have hh := mul_le_mul_of_nonneg_right hu18 (show 0 ≤ r * u by positivity)
    nlinarith only [hh]
  have hSr : (s : ℝ) ≤ r := hSsmall.trans (div_le_self hr0.le (by linarith only [hu1]))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hSizePow : ((p⁻¹) ^ q) ^ k * (1 / 2 : ℝ) ^ s ≤ Real.exp (-(2 * (q : ℝ) * k * u)) := by
    have hpinv : p⁻¹ ≤ r ^ 3 := by
      rw [← one_div, div_le_iff₀ hp0]
      have hh := (div_le_iff₀ (show 0 < r ^ 3 by positivity)).1 hp
      simpa only [mul_comm] using hh
    have h1 : ((p⁻¹) ^ q) ^ k ≤ ((r ^ 3) ^ q) ^ k := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) hpinv q) k
    have h2 : (1 / 2 : ℝ) ^ s = Real.exp (-(s : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
    have h3 : ((r ^ 3) ^ q) ^ k = Real.exp (3 * (q : ℝ) * k * u) := by
      rw [show r ^ 3 = Real.exp (3 * u) from by
        change r ^ 3 = Real.exp ((3 : ℕ) * Real.log r)
        rw [Real.exp_nat_mul, Real.exp_log hr0]]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / 2 : ℝ) ^ s by positivity)).trans ?_
    rw [h2, h3, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hsk, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg s)]
  have hv1 : Real.exp (-(2 * (q : ℝ) * k * u)) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)]
    have hs : (1 : ℝ) ≤ (q : ℝ) * k * u :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hk1) hu1
    linarith only [hs, Real.add_one_le_exp (2 * (q : ℝ) * k * u)]
  have hFail : (s : ℝ) * (1 - ε / 2) ^ k < 1 / 2 := by
    have h1 : (1 - ε / 2) ^ k ≤ Real.exp (-100 * u) := by
      have hbase : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by linarith only [Real.add_one_le_exp (-(ε / 2))]
      refine (pow_le_pow_left₀ (by linarith only [hε1]) hbase k).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hk := (div_le_iff₀ hε).1 hklo
      nlinarith only [hk]
    have he : Real.exp (-100 * u) = 1 / r ^ 100 := by
      rw [show -100 * u = -((100 : ℕ) * Real.log r) by dsimp [u]; norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr0, one_div]
    have hR2 : r ^ 2 ≤ r ^ 100 := pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide)
    calc
      _ ≤ r * Real.exp (-100 * u) :=
        mul_le_mul hSr h1 (pow_nonneg (by linarith only [hε1]) _) hr0.le
      _ ≤ r * (1 / r ^ 2) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) hR2) hr0.le
      _ < _ := by
        rw [show r * (1 / r ^ 2) = 1 / r by field_simp, div_lt_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 2)]
        linarith
  refine ⟨k, s, (by linarith only [hSizePow, hv1, hFail]), ?_⟩
  have hbase : r⁻¹ ^ 102 ≤ ε / 2 * r⁻¹ ^ 100 := by
    have he : r⁻¹ ^ 102 = (1 / r ^ 2) * r⁻¹ ^ 100 := by
      rw [show (102 : ℕ) = 2 + 100 by decide, pow_add, inv_pow, ← one_div]
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [ε]
    rw [div_div, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ r by positivity)
    nlinarith only [h, hqR]
  have hPow := pow_le_pow_left₀ (show 0 ≤ r⁻¹ ^ 102 by positivity) hbase s
  refine (?_ : N ^ (-1 / 12 : ℝ) ≤ (r⁻¹ ^ 102) ^ s).trans hPow
  have he : (r⁻¹ ^ 102) ^ s = Real.exp (-(102 * u * (s : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_inv]
    change _ = Real.exp (-(102 * Real.log r * (s : ℝ)))
    congr 1
    ring
  rw [he, Real.rpow_def_of_pos hN, Real.exp_le_exp]
  have hs := (le_div_iff₀ (show 0 < 10000 * u by positivity)).1 hSsmall
  have h0 : 102 * u * (s : ℝ) ≤ r / 48 := by
    have h := mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 1 / 98)
    nlinarith only [h, hr]
  linarith only [h0, hlog]
end LocallyRamsey
end

-- LocallyRamsey.Lower.PreparedSampling
noncomputable section
open Filter
open scoped BigOperators Classical
namespace LocallyRamsey
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem prepared_intersections :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      let r := target n
      let q := overlapGroupSize r
      let ε := 1 / (100000 * (q : ℝ))
      let τ := (r : ℝ)⁻¹ ^ 10
      IsLocallyRamsey G (lowerTestSize r) r →
      ∀ (V₀ : Finset (Fin n)) (μ : FiniteLaw (Finset (Fin n))) (p : ℝ),
        (n : ℝ) ^ (1 / 3 : ℝ) ≤ V₀.card →
        1 / (r : ℝ) ^ 3 ≤ p →
        (∀ x ∈ V₀, μ.event (fun S => x ∈ S) = p) →
        ∃ (W : Finset (Fin n)) (hW : W.Nonempty) (hp : 0 < p)
          (hu : ∀ x ∈ W, μ.event (fun S => x ∈ S) = p),
          let contains (S : Finset (Fin n)) x := x ∈ S
          let π := biasedLaw W hW μ contains p hp hu
          let L := sampleWeight W contains
          W ⊆ V₀ ∧ (n : ℝ) ^ (1 / 6 : ℝ) ≤ W.card ∧
          (∀ x ∈ W, ((W.filter (G.Adj x)).card : ℝ) ≤
            (100 * Real.log (r : ℝ) / r) * W.card) ∧
          (∀ (j : ℕ), j ≤ q → ∀ U T : Finset (Fin n), U ⊆ W → T ⊆ W →
            (r : ℝ)⁻¹ ^ 40 * (W.card : ℝ) ≤ U.card →
            (r : ℝ)⁻¹ ^ 40 * (W.card : ℝ) ≤ T.card →
            rootDistance (FiniteLaw.product (fun _ : Fin j => π))
              (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε) ∧
          (FiniteLaw.product (fun _ : Fin q => π)).event (fun S =>
            intersectionDensity L W S < 1 / 2 ∨ 2 < intersectionDensity L W S ∨
            ∃ i, sampleDensity W contains (S i) < τ) ≤ 1 / 100 := by
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), target_tendsto_atTop.eventually_ge_atTop 200000,
    (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop 10000, sampling_ratio_bounds,
    overlap_sampling_parameter_bounds, lower_degree_supply,
    eventually_target_pow_le_graph_rpow 50 (by norm_num : (0 : ℝ) < 1 / 12)]
    with n hn hr hu hratio hPar hSupply hn50
  intro G r q ε τ hG V₀ μ p hVsize hpMin hMarg
  let N : ℝ := n
  let R : ℝ := r
  let u := Real.log R
  let a := samplingRatio r
  have hn0 : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hn1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.one_le_of_lt hn
  have hr' : (200000 : ℝ) ≤ R := by dsimp [R, r]; exact_mod_cast hr
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have haP : 0 < a := zero_lt_one.trans_le hratio.1
  have hV₀ : V₀.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < V₀.card := (by positivity : 0 < N ^ (1 / 3 : ℝ)).trans_le hVsize
    exact_mod_cast h)
  have hp : 0 < p := (by positivity : 0 < 1 / R ^ 3).trans_le hpMin
  have hlog : R / 4 ≤ Real.log N := by
    have h1 := target_log_relation hn
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ R - 1 by linarith)
    change (R - 1) * Real.log 2 ≤ Real.log N at h1
    linarith only [h1, h2, hr']
  obtain ⟨_, _, hq2, _, _, _, _, _, _, _⟩ := hPar
  have hqP : 0 < q := by change 2 ≤ q at hq2; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP
  have hqSquare : (q : ℝ) ^ 2 ≤ 4 * R / u ^ 21 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a * u ^ 12 by positivity)
    change (q : ℝ) < a * u ^ 12 + 1 at h
    have haU : 1 ≤ a * u ^ 12 := one_le_mul_of_one_le_of_one_le hratio.1 (one_le_pow₀ hu1)
    have hqHi : (q : ℝ) ≤ 2 * a * u ^ 12 := by linarith only [h, haU]
    have h2 := pow_le_pow_left₀ hq0.le hqHi 2
    have ha2 : a ^ 2 ≤ R / u ^ 45 := hratio.2
    have k := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ 4 * u ^ 24 by positivity)
    rw [show R / u ^ 45 * (4 * u ^ 24) = 4 * R / u ^ 21 by field_simp] at k
    nlinarith only [h2, k]
  have hqR : (q : ℝ) ≤ R := by
    have huu : (4 : ℝ) ≤ u ^ 21 := by
      have h := pow_le_pow_right₀ hu1 (show 1 ≤ 21 by decide)
      simp only [pow_one] at h
      change 10000 ≤ u at hu
      linarith only [hu, h]
    have h : 4 * R / u ^ 21 ≤ R := by
      rw [div_le_iff₀ (by positivity : 0 < u ^ 21)]
      nlinarith only [mul_le_mul_of_nonneg_right huu hr0.le]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqP
    nlinarith only [hqSquare.trans h, hq1, sq_nonneg ((q : ℝ) - 1)]
  let sc := stability_scales_of_bounds hr' hn0 hqP hqR hpMin hlog hu hqSquare
  let α := R⁻¹ ^ 100
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr1)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqP
    apply (div_le_one (by positivity : 0 < 100000 * (q : ℝ))).mpr
    linarith only [hq1]
  let contains (S : Finset (Fin n)) (x : Fin n) := x ∈ S
  let Rlaw (x : Fin n) := if hx : x ∈ V₀ then lawContaining μ (fun S => contains S x) hp (hMarg x hx) else μ
  obtain ⟨Z, hZV, hZ, hStable⟩ :=
    exists_stable_vertex_domain V₀ hV₀ μ contains hp hMarg hε0 hε1 hα0 hα1 q
      sc.repetitions sc.steps sc.stops
  have hZlarge : N ^ (1 / 4 : ℝ) ≤ Z.card := by
    have h := mul_le_mul sc.size_factor hVsize (by positivity : 0 ≤ N ^ (1 / 3 : ℝ))
      (by positivity : 0 ≤ (ε / 2 * α) ^ sc.steps)
    have he : N ^ (-1 / 12 : ℝ) * N ^ (1 / 3 : ℝ) = N ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    rw [he] at h
    exact h.trans hZ
  have hG' : IsLocallyRamsey Gᶜ (lowerTestSize r) r := by
    intro A hA
    obtain ⟨hi, hc⟩ := hG A hA
    exact ⟨hc, by simpa using hi⟩
  have hZsmall : N ^ (1 / 8 : ℝ) ≤ Z.card :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hZlarge
  obtain ⟨W, hWZ, hWsize, hDeg⟩ := hSupply Gᶜ hG' Z hZsmall
  have hWlarge : N ^ (1 / 6 : ℝ) ≤ W.card := by
    calc
      _ = N ^ (1 / 4 : ℝ) / N ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_sub hn0]
        norm_num
      _ ≤ (Z.card : ℝ) / R ^ 50 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) hn50 |>.trans (div_le_div_of_nonneg_right hZlarge (by positivity))
      _ ≤ _ := hWsize
  have hW : W.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < W.card := (by positivity : 0 < N ^ (1 / 6 : ℝ)).trans_le hWlarge
    exact_mod_cast h)
  have hWV : W ⊆ V₀ := hWZ.trans hZV
  have hm (x : Fin n) (hx : x ∈ W) : μ.event (fun S => contains S x) = p :=
    hMarg x (hWV hx)
  let π := biasedLaw W hW μ contains p hp hm
  let L := sampleWeight W contains
  have hZcomp : α * (Z.card : ℝ) ≤ R⁻¹ ^ 40 * (W.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hWsize (show 0 ≤ R⁻¹ ^ 40 by positivity)
    have hEq : R⁻¹ ^ 40 * ((Z.card : ℝ) / R ^ 50) = R⁻¹ ^ 90 * Z.card := by
      rw [inv_pow, inv_pow]
      field_simp
    rw [hEq] at h
    have hpow := pow_le_pow_of_le_one (by positivity : 0 ≤ R⁻¹) (inv_le_one_of_one_le₀ hr1)
      (show 90 ≤ 100 by decide)
    exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans h
  have hCompare (j : ℕ) (hjq : j ≤ q) (U T : Finset (Fin n)) (hUW : U ⊆ W) (hTW : T ⊆ W)
      (hU : R⁻¹ ^ 40 * (W.card : ℝ) ≤ U.card) (hT : R⁻¹ ^ 40 * (W.card : ℝ) ≤ T.card) :
      rootDistance (FiniteLaw.product (fun _ : Fin j => π))
        (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε := by
    have hW0 : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    have hposSize : 0 < R⁻¹ ^ 40 * (W.card : ℝ) := by positivity
    have hUne := Finset.card_pos.mp (show 0 < U.card by exact_mod_cast hposSize.trans_le hU)
    have hTne := Finset.card_pos.mp (show 0 < T.card by exact_mod_cast hposSize.trans_le hT)
    have hAff := hStable U T (hUW.trans hWZ) (hTW.trans hWZ) (hZcomp.trans hU)
      (hZcomp.trans hT) hUne hTne
    exact rootDistance_intersections_of_affinity V₀ W U T hWV hUW hTW hW hUne hTne
      μ contains hp hMarg j (hAff.trans (affinity_vertex_product_mono Rlaw U T hUne hTne hjq))
  refine ⟨W, hW, hp, hm, hWV, hWlarge, ?_, hCompare, ?_⟩
  · intro x hx
    simpa only [neighborsIn, compl_compl] using hDeg x hx
  · have hqEq : q - 1 + 1 = q := Nat.sub_add_cancel hqP
    let k := q - 1
    have hClose (S : Finset (Fin n)) (hτ : τ ≤ sampleDensity W contains S) :
        rootDistance (FiniteLaw.product (fun _ : Fin k => π))
          (intersectionDensity L (W.filter (contains S))) (intersectionDensity L W) ≤ 2 * ε := by
      have hW0 : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
      have hρ : sampleDensity W contains S = ((W.filter (contains S)).card : ℝ) / W.card := by
        rw [sampleDensity, ← Finset.sum_filter]
        simp
      have hj : R⁻¹ ^ 40 ≤ τ := pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hr1) (show (10 : ℕ) ≤ 40 by decide)
      refine hCompare k (Nat.sub_le _ _) _ W (Finset.filter_subset _ _) (Finset.Subset.refl _) ?_ ?_
      · rw [hρ] at hτ
        exact (mul_le_mul_of_nonneg_right hj hW0.le).trans ((le_div_iff₀ hW0).mp hτ)
      · exact mul_le_of_le_one_left hW0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr1))
    have hτ0 : 0 < τ := by change 0 < R⁻¹ ^ 10; positivity
    have h := event_bad_biased_group_le W hW μ contains hp hτ0 hε0.le hm k hClose
    dsimp only [k] at h
    rw [hqEq] at h
    refine h.trans ?_
    have hδ : τ / p ≤ 1 / R ^ 7 := by
      refine (div_le_div_of_nonneg_left hτ0.le (by positivity : 0 < 1 / R ^ 3) hpMin).trans_eq ?_
      change R⁻¹ ^ 10 / (1 / R ^ 3) = _
      rw [inv_pow]
      field_simp
    have hQδ : (q : ℝ) * (τ / p) ≤ 1 / R ^ 6 :=
      (mul_le_mul hqR hδ (by positivity) hr0.le).trans_eq (by field_simp)
    have hQE : (q : ℝ) * ε = 1 / 100000 := by dsimp [ε]; field_simp
    have hR6 : (200000 : ℝ) ≤ R ^ 6 := by
      have hR1 := pow_le_pow_right₀ hr1 (show (1 : ℕ) ≤ 6 by decide)
      rw [pow_one] at hR1
      exact hr'.trans hR1
    have h6 : 1 / R ^ 6 ≤ (1 : ℝ) / 200000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hR6
    nlinarith only [hQE, hQδ.trans h6]
end LocallyRamsey
end

-- LocallyRamsey.Lower.PreparedRegions
noncomputable section
open Filter
open scoped BigOperators Classical
namespace LocallyRamsey
theorem prepared_region_tests :
    ∀ᶠ n : ℕ in atTop,
      let r := target n
      let R : ℝ := r
      let D := overlapDegree r
      let γ := overlapQuota r
      let q := overlapGroupSize r
      let ε := 1 / (100000 * (q : ℝ))
      let ρ := R⁻¹ ^ 10
      ∀ (G : SimpleGraph (Fin n)) (W B : Finset (Fin n)) (hW : W.Nonempty) (hBW : B ⊆ W)
        (μ : FiniteLaw (Finset (Fin n))) (p : ℝ) (hp : 0 < p)
        (hu : ∀ x ∈ W, μ.event (fun S => x ∈ S) = p)
        (ν : Finset (Fin n) → FiniteLaw (Finset (Fin n))),
        let contains (S : Finset (Fin n)) x := x ∈ S
        let π := biasedLaw W hW μ contains p hp hu
        let L := sampleWeight W contains
        let l (s : Finset (Fin n) × Finset (Fin n)) := L s.1
        let c (s : Finset (Fin n) × Finset (Fin n)) := (sampleDensity W contains s.1)⁻¹
        let good (w : Fin q → Finset (Fin n) × Finset (Fin n)) :=
          goodPositionGroup W contains ρ (Prod.fst ∘ w)
        let kept (w : Fin q → Finset (Fin n) × Finset (Fin n)) :=
          good w ∧ intersectionDensity l B w ≤ 8
        (n : ℝ) ^ (1 / 7 : ℝ) ≤ B.card → (W.card : ℝ) / R ^ 2 ≤ B.card →
        (∀ j ≤ q, ∀ U T : Finset (Fin n), U ⊆ W → T ⊆ W →
          R⁻¹ ^ 40 * (W.card : ℝ) ≤ U.card → R⁻¹ ^ 40 * (W.card : ℝ) ≤ T.card →
          rootDistance (FiniteLaw.product (fun _ : Fin j => π))
            (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε) →
        (∀ S F, 0 < (ν S).prob F → F ⊆ B ∧ F ⊆ S ∧
          ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤ (F.card + R⁻¹ ^ 3 * (S ∩ B).card) / D) →
        (∀ x ∈ B, (μ.staged ν).event (fun z => x ∈ z.2) ≤ γ * p) →
        (B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)).card ≤
          ⌊(B.card : ℝ) * R⁻¹ ^ 4⌋₊ →
        ∃ F : Finset (Fin n) × Finset (Fin n) → Finset (Fin n),
          (∀ s, F s ⊆ B ∧ F s ⊆ s.1) ∧
          (∀ s, (F s).card * c s / B.card ∈ Set.Icc (0 : ℝ) 2) ∧
          (π.staged ν).mean (fun s => (F s).card * c s / B.card) ≤ γ ∧
          (∀ s x, x ∈ F s → mass (fun _ => c s / B.card) (neighborsIn G (F s) x) ≤
            ((F s).card * c s / B.card + γ) / D) ∧
          (∀ w i, good w → c (w i) / B.card ≤ γ / D) ∧
          ((FiniteLaw.product (fun _ : Fin q => π.staged ν)).event
            (fun ω => good ω ∧ 8 < intersectionDensity l B ω) ≤ γ / 4) ∧
          (∀ ω, poorlyRetainedMass B l F c γ kept ω ∈ Set.Icc (0 : ℝ) 8) ∧
          (FiniteLaw.product (fun _ : Fin q => π.staged ν)).mean
            (poorlyRetainedMass B l F c γ kept) ≤ γ / 32 := by
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [hrT.eventually_ge_atTop 200000, (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop 10000,
    overlap_sampling_parameter_bounds, eventually_target_pow_le_graph_rpow 11
    (by norm_num : (0 : ℝ) < 1 / 7)] with n hr hu hPar h11
  intro r R D γ q ε ρ G W B hW hBW μ p hp hu' ν contains π L l c good kept hB hBWsize hClose hν hMarg hException
  let u := Real.log R
  let δ := R⁻¹ ^ 40 * (W.card : ℝ)
  have hR0 : 0 < R := by change (200000 : ℝ) ≤ R at hr; linarith
  have hR1 : 1 ≤ R := by linarith
  have hri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  obtain ⟨hD, hγ, hq, _, _, _, hqγ, _, hDγ, _⟩ := hPar
  change 2 ≤ q at hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 < δ := by dsimp [δ]; exact mul_pos (by positivity) (by exact_mod_cast hW.card_pos)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hBW0 : 0 < (B.card : ℝ) := (by positivity : 0 < (W.card : ℝ) / R ^ 2).trans_le hBWsize
  have hγR : R⁻¹ ≤ γ := by
    have hk := (div_le_iff₀ hγ).mp hDγ
    rw [inv_eq_one_div, div_le_iff₀ hR0]
    nlinarith only [hD, hk]
  have hεγ : 100000 * ε ≤ γ := by
    have hf : (q : ℝ)⁻¹ ≤ γ := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < (q : ℝ))]
      exact (one_le_pow₀ hu1).trans (by simpa only [mul_comm] using hqγ)
    change 100000 * (1 / (100000 * (q : ℝ))) ≤ γ
    rw [show 100000 * (1 / (100000 * (q : ℝ))) = (q : ℝ)⁻¹ by field_simp]
    exact hf
  have hδW : δ ≤ ρ * W.card := by
    dsimp [δ, ρ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hri (by decide)) (Nat.cast_nonneg _)
  have hδB : δ / B.card ≤ R⁻¹ ^ 38 := by
    rw [div_le_iff₀ hBW0]
    calc
      δ = R⁻¹ ^ 38 * ((W.card : ℝ) / R ^ 2) := by dsimp [δ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hBWsize (by positivity)
  have hδB' : δ ≤ B.card := (div_le_one hBW0).mp
    (hδB.trans (pow_le_one₀ (by positivity) hri))
  have hsmall : δ / (ρ * B.card) ≤ R⁻¹ ^ 28 := by
    rw [mul_comm ρ, ← div_div, div_le_iff₀ hρ]
    refine hδB.trans_eq ?_
    dsimp [ρ]
    rw [← pow_add]
  have hθ : 2 * R⁻¹ ^ 3 ≤ γ := by
    refine le_trans ?_ hγR
    have h1 : 2 ≤ R ^ 2 := by nlinarith only [hr, sq_nonneg (R - 200000)]
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hR0]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hR0.le]
  let initial := R⁻¹ ^ 4 + δ / B.card + Real.exp (-(γ * q) / 16)
  have hRinv : R⁻¹ ≤ 1 / 10000 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hfirst : R⁻¹ ^ 4 ≤ γ / 10000 := by
    calc
      _ ≤ R⁻¹ * R⁻¹ := by simpa [pow_two] using
        (pow_le_pow_of_le_one (by positivity : 0 ≤ R⁻¹) hri (show 2 ≤ 4 by decide))
      _ ≤ _ := by simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul hRinv hγR (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 10000)
  have hsecond : δ / B.card ≤ γ / 10000 := hδB.trans <|
    (pow_le_pow_of_le_one (by positivity) hri (show 4 ≤ 38 by decide)).trans hfirst
  have hthird : Real.exp (-(γ * q) / 16) ≤ γ / 10000 := by
    have hx : 32 * u ≤ u ^ 4 := by
      have : (32 : ℝ) ≤ u ^ 3 := (by change (10000 : ℝ) ≤ u at hu; linarith : 32 ≤ u).trans
        (by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 3 by decide))
      nlinarith only [mul_le_mul_of_nonneg_right this (show 0 ≤ u by linarith)]
    have hExp : Real.exp (-(γ * q) / 16) ≤ Real.exp (-2 * u) :=
      Real.exp_le_exp.mpr (by nlinarith only [hqγ, hx])
    rw [show -2 * u = -((2 : ℕ) * u) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, show Real.exp u = R from Real.exp_log hR0,
      ← inv_pow] at hExp
    have hprod := mul_le_mul hRinv hγR (by positivity : 0 ≤ R⁻¹)
      (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    exact hExp.trans (by simpa only [pow_two, div_eq_mul_inv, one_div, one_mul, mul_comm] using hprod)
  have hTiny : 8 * R⁻¹ ^ 28 / γ ≤ γ / 10000 := by
    rw [div_le_iff₀ hγ]
    have hη : 8 * R⁻¹ ≤ 1 / 1000 := by linarith only [hRinv]
    have hinv2 : 8 * R⁻¹ ^ 2 ≤ 1 / 10000 := by
      nlinarith only [mul_le_mul hη hRinv (by positivity : 0 ≤ R⁻¹) (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    have he : R⁻¹ ^ 28 ≤ R⁻¹ ^ 4 :=
      pow_le_pow_of_le_one (by positivity) hri (show 4 ≤ 28 by decide)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ R⁻¹) hγR 2
    nlinarith only [he, mul_le_mul hinv2 hsq (by positivity : 0 ≤ R⁻¹ ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
  have hBudget : initial + (8 * R⁻¹ ^ 28 / γ + 64 * ε) ≤ γ / 32 := by
    dsimp [initial]
    linarith only [hfirst, hsecond, hthird, hTiny, hεγ, hε, hγ]
  have hExc : ((B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)).card : ℝ) ≤
      R⁻¹ ^ 4 * B.card := by
    have hh : ((B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)).card : ℝ) ≤
        (⌊(B.card : ℝ) * R⁻¹ ^ 4⌋₊ : ℝ) := by exact_mod_cast hException
    have hFloor := Nat.floor_le (show 0 ≤ (B.card : ℝ) * R⁻¹ ^ 4 by positivity)
    exact hh.trans (by simpa only [mul_comm] using hFloor)
  obtain ⟨F, hF, hz, hm, hdeg, hi⟩ := prepared_position_retention G W B hW hBW μ hp hγ.le
    hδ hδB' (zero_lt_one.trans hD) (by positivity : 0 ≤ R⁻¹ ^ 3) hθ
    (show 36 * ε ≤ γ / 2 by linarith only [hεγ, hε, hγ]) hu' ν hν hMarg
    (bound := R⁻¹ ^ 4) hExc
    (fun A hA ha => hClose 1 (by omega) A W (hA.trans hBW) (by rfl) ha
      (hδB'.trans (by exact_mod_cast Finset.card_le_card hBW))) q
  have hAtom (ω : Fin q → Finset (Fin n) × Finset (Fin n)) (i : Fin q)
      (hg : good ω) : c (ω i) / B.card ≤ γ / D := by
    have hs : ρ ≤ sampleDensity W contains (ω i).1 := hg.2.2 i
    have hci : c (ω i) ≤ R ^ 10 := by
      calc
        _ ≤ ρ⁻¹ := inv_anti₀ hρ hs
        _ = _ := by simp [ρ, inv_pow]
    have hb : R ^ 11 ≤ (B.card : ℝ) := h11.trans hB
    have hd : R⁻¹ ≤ γ / D := by
      rw [inv_eq_one_div, div_le_div_iff₀ hR0 (zero_lt_one.trans hD), one_mul]
      simpa only [mul_comm] using (div_le_iff₀ hγ).mp hDγ
    apply le_trans _ hd
    rw [inv_eq_one_div, div_le_div_iff₀ hBW0 hR0, one_mul]
    exact (mul_le_mul_of_nonneg_right hci hR0.le).trans (by simpa only [pow_succ] using hb)
  refine ⟨F, hF, hz, hm, hdeg, hAtom, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  dsimp only [good, kept]
  rw [hk] at hClose ⊢
  exact prepared_group_retention W B hW hBW π ν F hF hρ hγ hε hδ hδB' hδW hsmall
    (by linarith only [hεγ, hε, hγ]) hBudget
    (fun x hx => biasedLaw_mean_weight W hW μ contains p hp hu' hx) hClose hm (by
      have hcq : (k : ℝ) + 1 = q := by exact_mod_cast hk.symm
      rw [← hk, hcq]
      exact hi)
end LocallyRamsey
end

-- LocallyRamsey.Lower.CliqueLocation
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
def touchingGroups (Q : Finset V) (groups : V → Finset I) (x : V) : Finset V := by
  classical
  exact (Q.erase x).filter (fun y => ¬ Disjoint (groups x) (groups y))
theorem card_light_group_vertices_ge (Q : Finset V) (groups : V → Finset I) (d m : ℕ)
    (hcount : ∑ x ∈ Q, (touchingGroups Q groups x).card ≤ m * (d + 1)) :
    let good := Q.filter (fun x => (touchingGroups Q groups x).card ≤ d)
    Q.card ≤ good.card + m := by
  classical
  intro good
  let bad := Q.filter (fun x => d < (touchingGroups Q groups x).card)
  have hb : bad.card * (d + 1) ≤ m * (d + 1) := by
    calc
      _ = ∑ _x ∈ bad, (d + 1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, (touchingGroups Q groups x).card := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hx' : x ∈ Q.filter (fun y => d < (touchingGroups Q groups y).card) := hx
        exact (Finset.mem_filter.mp hx').2
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans hcount
  have hb' := Nat.le_of_mul_le_mul_right hb (Nat.succ_pos d)
  have he : good.card + bad.card = Q.card := by
    have hbEq : bad = Q.filter (fun x => ¬(touchingGroups Q groups x).card ≤ d) := by
      ext x
      simp [bad]
    rw [hbEq]
    exact Finset.card_filter_add_card_filter_not _
  omega
theorem clique_after_exposing_light_groups {G : SimpleGraph V}
    (W Q R : Finset V) (hQW : Q ⊆ W) (hQR : R ⊆ Q) (hcl : G.IsClique (Q : Set V))
    (group : V → Finset I) (d : ℕ)
    (hlight : ∀ x ∈ R, (touchingGroups Q group x).card ≤ d) :
    ∃ Q' : Finset V, Q' ⊆ Q ∧ Q' ⊆ commonNeighborsIn G W R ∧
      G.IsClique (Q' : Set V) ∧ Q.card ≤ Q'.card + R.card * (d + 1) ∧
      (∀ y ∈ Q', ∀ x ∈ R, Disjoint (group x) (group y)) := by
  classical
  let remove := R.biUnion (fun x => insert x (touchingGroups Q group x))
  let Q' := Q \ remove
  have hsubset : Q' ⊆ Q := Finset.sdiff_subset
  have hnb (y : V) (hy : y ∈ Q') (x : V) (hx : x ∈ R) :
      x ≠ y ∧ y ∉ touchingGroups Q group x := by
    have hno := (Finset.mem_sdiff.mp hy).2
    have hno' : y ∉ insert x (touchingGroups Q group x) := fun h => hno (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
    exact ⟨fun heq => hno' (Finset.mem_insert.mpr (Or.inl heq.symm)),
      fun h => hno' (Finset.mem_insert.mpr (Or.inr h))⟩
  refine ⟨Q', hsubset, ?_, fun x hx y hy hxy => hcl (hsubset hx) (hsubset hy) hxy, ?_, ?_⟩
  · intro y hy
    exact mem_commonNeighborsIn.mpr ⟨hQW (hsubset hy), fun x hx =>
      hcl (hQR hx) (hsubset hy) (hnb y hy x hx).1⟩
  · have hcount : remove.card ≤ R.card * (d + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _x ∈ R, (d + 1) := Finset.sum_le_sum (fun x hx =>
          (Finset.card_insert_le x _).trans (Nat.add_le_add_right (hlight x hx) 1))
        _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hcut := Finset.card_sdiff_add_card_inter Q remove
    have hi : (Q ∩ remove).card ≤ remove.card := Finset.card_le_card Finset.inter_subset_right
    dsimp [Q']
    omega
  · intro y hy x hx
    by_contra h
    apply (hnb y hy x hx).2
    change y ∈ (Q.erase x).filter (fun y => ¬Disjoint (group x) (group y))
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hnb y hy x hx).1.symm, hsubset hy⟩, h⟩
theorem exists_region_enlarging_common {G : SimpleGraph V} (W R : Finset V)
    {m : ℕ} (hmin : (commonNeighborsIn G W R).card ≤ m) (hmax : m ≤ W.card) :
    ∃ B : Finset V, B ⊆ W ∧ B.card = m ∧ commonNeighborsIn G W R ⊆ B := by
  let A := commonNeighborsIn G W R
  change A.card ≤ m at hmin
  have hsub : A ⊆ W := fun x hx => (mem_commonNeighborsIn.mp hx).1
  have hsize : m - A.card ≤ (W \ A).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_subset_card_eq hsize
  have hdis : Disjoint A F := Finset.disjoint_left.mpr fun x hx hxf =>
    (Finset.mem_sdiff.mp (hF hxf)).2 hx
  refine ⟨A ∪ F, Finset.union_subset hsub (hF.trans Finset.sdiff_subset), ?_,
    Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdis, hFcard]
  omega
noncomputable def commonRegion (G : SimpleGraph V) (W R : Finset V) (b : ℕ) :
    Finset V := by
  classical
  exact if h : (commonNeighborsIn G W R).card ≤ b ∧ b ≤ W.card then
    Classical.choose (exists_region_enlarging_common W R h.1 h.2)
    else ∅
theorem commonRegion_spec (G : SimpleGraph V) (W R : Finset V) (b : ℕ)
    (hmin : (commonNeighborsIn G W R).card ≤ b) (hmax : b ≤ W.card) :
    commonRegion G W R b ⊆ W ∧ (commonRegion G W R b).card = b ∧
      commonNeighborsIn G W R ⊆ commonRegion G W R b := by
  classical
  simpa only [commonRegion, dite_eq_left (And.intro hmin hmax)] using
    Classical.choose_spec (exists_region_enlarging_common W R hmin hmax)
theorem touchingGroups_le_groupCollisionCount (Q : Finset V) {r : ℕ}
    (e : Fin r ≃ ↥Q) (group : V → Finset I) :
    ((∑ x ∈ Q, (touchingGroups Q group x).card : ℕ) : ℝ) ≤
      groupCollisionCount group (fun j => (e j).val) := by
  classical
  have heq (x : V) : ((touchingGroups Q group x).card : ℝ) =
      ∑ y ∈ Q, if y ≠ x ∧ ¬Disjoint (group x) (group y) then (1 : ℝ) else 0 := by
    have hf : (Q.erase x).filter (fun y => ¬Disjoint (group x) (group y)) =
        Q.filter (fun y => y ≠ x ∧ ¬Disjoint (group x) (group y)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [touchingGroups, hf, ← Finset.sum_filter]
    simp
  rw [Nat.cast_sum]
  simp_rw [heq, ← Finset.sum_coe_sort Q]
  rw [← Fintype.sum_equiv e (fun i => ∑ y : ↥Q,
    if y.val ≠ (e i).val ∧ ¬Disjoint (group (e i).val) (group y.val) then (1 : ℝ) else 0)
    (fun x => ∑ y : ↥Q, if y.val ≠ x.val ∧ ¬Disjoint (group x.val) (group y.val) then (1 : ℝ) else 0)
    (fun _ => rfl)]
  apply Finset.sum_le_sum
  intro i _
  rw [← Fintype.sum_equiv e (fun j =>
    if (e j).val ≠ (e i).val ∧ ¬Disjoint (group (e i).val) (group (e j).val) then (1 : ℝ) else 0)
    (fun y => if y.val ≠ (e i).val ∧ ¬Disjoint (group (e i).val) (group y.val) then (1 : ℝ) else 0)
    (fun _ => rfl)]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h]
    split
    · obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp ‹_ ∧ _›.2
      have hpos := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
      exact_mod_cast hpos
    · positivity
open Classical in
theorem record_light_clique {G : SimpleGraph V} (W Q : Finset V) (hW : W.Nonempty)
    (hQW : Q ⊆ W) (hcl : G.IsClique (Q : Set V))
    {s m d lost cap limit : ℕ} (L : Fin m → ↥W)
    {J : Type*} (draw : J → Finset V) (group : J → Finset I)
    (assign : ↥Q → J) (hinj : Function.Injective assign)
    (hAssign : ∀ x, x.val ∈ draw (assign x))
    (hTouch : let g (x : V) := if hx : x ∈ Q then group (assign ⟨x, hx⟩) else ∅
      ∑ x ∈ Q, (touchingGroups Q g x).card ≤ lost * (d + 1))
    (hsize : lost < Q.card)
    (hDeg : ∀ j, (Q.filter (G.Adj (L j).val)).card ≤ cap)
    (hCollision : (s : ℝ) ^ 2 / (Q.card - (lost : ℝ)) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / (Q.card - (lost : ℝ))) ^ s <
      ((limit : ℝ) / W.card) * m / 4)
    (hList : letI : Nonempty ↥W := hW.to_subtype
      letI : DecidableRel (fun (y : ↥W) x => G.Adj y.val x) := fun _ _ => Classical.propDecidable _
      ∀ (f : Fin s → J) (v : Fin s → V), Function.Injective f →
        (∀ k, v k ∈ draw (f k)) →
        ((limit : ℝ) / W.card) ≤ (FiniteLaw.uniform ↥W).event
          (fun y => ∀ k, G.Adj y.val (v k)) →
        ((limit : ℝ) / W.card) * m / 2 ≤
          listCommonCount (fun (y : ↥W) x => G.Adj y.val x) L v)
    (hlimit : limit ≤ W.card) :
    ∃ (q : Fin s → ↥Q) (B Q' : Finset V),
      B = commonRegion G W (Finset.univ.image (fun j => (q j).val)) limit ∧
      B ⊆ W ∧ B.card = limit ∧ Function.Injective (assign ∘ q) ∧
      commonNeighborsIn G W (Finset.univ.image (fun j => (q j).val)) ⊆ B ∧
      Q' ⊆ Q ∧ Q' ⊆ B ∧ G.IsClique (Q' : Set V) ∧ Q.card ≤ Q'.card + s * (d + 1) ∧
      ∀ y : ↥Q, y.val ∈ Q' → ∀ j, Disjoint (group (assign (q j))) (group (assign y)) := by
  classical
  let _ : Nonempty ↥W := hW.to_subtype
  let g (x : V) := if hx : x ∈ Q then group (assign ⟨x, hx⟩) else ∅
  let A := Q.filter (fun x => (touchingGroups Q g x).card ≤ d)
  have hA : A ⊆ Q := Finset.filter_subset _ _
  have hAcard : Q.card ≤ A.card + lost := card_light_group_vertices_ge Q g d lost hTouch
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥A := hAne.to_subtype
  let assignA (x : ↥A) := assign ⟨x.val, hA x.property⟩
  have hinjA : Function.Injective assignA := fun x y h => Subtype.ext (congrArg (fun z : ↥Q => z.val) (hinj h))
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hBase : 0 < (Q.card : ℝ) - lost := by exact_mod_cast (Int.sub_pos.mpr (show (lost : ℤ) < Q.card by exact_mod_cast hsize))
  have hAlo : (Q.card : ℝ) - lost ≤ A.card := by
    have hcast : (Q.card : ℝ) ≤ A.card + lost := by exact_mod_cast hAcard
    linarith
  let H (y : ↥W) (x : V) := G.Adj y.val x
  let _ : DecidableRel H := fun _ _ => Classical.propDecidable _
  have hAssignCap (x : ↥A) : (FiniteLaw.uniform ↥A).event (fun y => assignA x = assignA y) ≤
      (1 : ℝ) / ((Q.card : ℝ) - lost) := by
    have he : (fun y : ↥A => assignA x = assignA y) = fun y => y = x := by
      funext y
      exact propext ⟨fun h => (hinjA h).symm, fun h => by rw [h]⟩
    rw [he, FiniteLaw.uniform_event]
    simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton,
      Fintype.card_coe, Nat.cast_one]
    exact div_le_div_of_nonneg_left zero_le_one hBase hAlo
  have hDegA (j : Fin m) : (FiniteLaw.uniform ↥A).event (fun x => H (L j) x.val) ≤
      (cap : ℝ) / ((Q.card : ℝ) - lost) := by
    rw [uniform_vertex_event A hAne (H (L j))]
    have hs : (A.filter (H (L j))) ⊆ Q.filter (G.Adj (L j).val) :=
      fun x hx => Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hb := (Finset.card_le_card hs).trans (hDeg j)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hb) hApos.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hBase hAlo)
  obtain ⟨a, ha, hsmall⟩ := exists_small_common_with_distinct_draws
    (FiniteLaw.uniform ↥W) (FiniteLaw.uniform ↥A) Subtype.val assignA H L
    (fun j x => x ∈ draw j) (fun x => hAssign ⟨x.val, hA x.property⟩)
    (by positivity) (by positivity) (by positivity) hAssignCap
    (by simpa only [div_eq_mul_inv, one_mul] using hCollision)
    hDegA hSmall hList
  let q (j : Fin s) : ↥Q := ⟨(a j).val, hA (a j).property⟩
  let R : Finset V := Finset.univ.image (fun j => (q j).val)
  have hRQ : R ⊆ Q := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (q j).property
  have hlight (x : V) (hx : x ∈ R) : (touchingGroups Q g x).card ≤ d := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (a j).property).2
  have hCommon : (commonNeighborsIn G W R).card ≤ limit := by
    change (FiniteLaw.uniform ↥W).event (fun y => ∀ k, G.Adj y.val (q k).val) < _ at hsmall
    rw [uniform_vertex_event W hW (fun y : V => ∀ k, G.Adj y (q k).val)] at hsmall
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    have hlt := (div_lt_div_iff_of_pos_right hWpos).mp hsmall
    have hs : commonNeighborsIn G W R ⊆ W.filter (fun y => ∀ k, G.Adj y (q k).val) := by
      intro y hy
      obtain ⟨hyW, hyadj⟩ := mem_commonNeighborsIn.mp hy
      exact Finset.mem_filter.mpr ⟨hyW, fun k => (hyadj _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)).symm⟩
    exact (Finset.card_le_card hs).trans (by exact_mod_cast hlt.le)
  let B := commonRegion G W R limit
  obtain ⟨hBW, hBsize, hB⟩ := commonRegion_spec G W R limit hCommon hlimit
  obtain ⟨Q', hQ', hQ'common, hQ'cl, hQ'card, hQ'avoid⟩ :=
    clique_after_exposing_light_groups W Q R hQW hRQ hcl g d hlight
  refine ⟨q, B, Q', rfl, hBW, hBsize, ha, hB, hQ', hQ'common.trans hB, hQ'cl, ?_, ?_⟩
  · exact hQ'card.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Finset.card_image_le.trans_eq (by simp))) _)
  · intro y hy j
    have h := hQ'avoid y.val hy (q j).val (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simpa only [g, dite_eq_left (q j).property, dite_eq_left y.property] using h
open Classical in
theorem locate_clique_from_good_draws {G : SimpleGraph V} (W : Finset V) (hW : W.Nonempty)
    {r N s m d lost cap limit M : ℕ} (L : Fin m → ↥W)
    (P : Fin N → Finset V) (group : Fin N → Finset I)
    (hPW : ∀ i, P i ⊆ W) (hPind : ∀ i, Gᶜ.IsClique (P i : Set V))
    (hDisjoint : Pairwise fun i j => Disjoint (P i) (P j))
    (hLarge : M ≤ (Finset.univ.biUnion P).card)
    (hRamsey : ∀ A : Finset V, A ⊆ W → M ≤ A.card →
      ∃ Q : Finset V, Q ⊆ A ∧ Q.card = r ∧ G.IsClique (Q : Set V))
    (hShared : ∀ f : Fin r → Fin N, Function.Injective f →
      groupCollisionCount group f ≤ (lost * (d + 1) : ℕ))
    (hsize : lost < r)
    (hDeg : ∀ j, ((Finset.univ : Finset (Fin N)).filter
      (fun i => ∃ x ∈ P i, G.Adj (L j).val x)).card ≤ cap)
    (hCollision : (s : ℝ) ^ 2 / (r - (lost : ℝ)) ≤ 1 / 2)
    (hSmall : (m : ℝ) * ((cap : ℝ) / (r - (lost : ℝ))) ^ s <
      ((limit : ℝ) / W.card) * m / 4)
    (hList : letI : Nonempty ↥W := hW.to_subtype
      ∀ (f : Fin s → Fin N) (v : Fin s → V), Function.Injective f →
        (∀ k, v k ∈ P (f k)) →
        ((limit : ℝ) / W.card) ≤ (FiniteLaw.uniform ↥W).event
          (fun y => ∀ k, G.Adj y.val (v k)) →
        ((limit : ℝ) / W.card) * m / 2 ≤
          listCommonCount (fun (y : ↥W) x => G.Adj y.val x) L v)
    (hlimit : limit ≤ W.card) :
    ∃ (f : Fin s → Fin N) (v : Fin s → V) (Q' : Finset V),
      Function.Injective f ∧ (∀ j, v j ∈ P (f j)) ∧
      let B := commonRegion G W (Finset.univ.image v) limit
      B ⊆ W ∧ B.card = limit ∧ Q' ⊆ B ∧ G.IsClique (Q' : Set V) ∧
      r ≤ Q'.card + s * (d + 1) ∧
      ∀ x ∈ Q', ∃ i, x ∈ P i ∧ ∀ j, Disjoint (group (f j)) (group i) := by
  let U := Finset.univ.biUnion P
  have hUW : U ⊆ W := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hPW i hxi
  obtain ⟨Q, hQU, hQr, hQcl⟩ := hRamsey U hUW hLarge
  have hin (x : ↥Q) : ∃ i, x.val ∈ P i := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hQU x.property)
    exact ⟨i, hi⟩
  let assign (x : ↥Q) := Classical.choose (hin x)
  have hAssign (x : ↥Q) : x.val ∈ P (assign x) := Classical.choose_spec (hin x)
  have hinj : Function.Injective assign := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hQ := hQcl x.property y.property hn
    have hI := hPind (assign x) (hAssign x) (he ▸ hAssign y) hn
    exact ((SimpleGraph.compl_adj G x.val y.val).mp hI).2 hQ
  let e : Fin r ≃ ↥Q := (Finset.equivFinOfCardEq hQr).symm
  let g (x : V) := if hx : x ∈ Q then group (assign ⟨x, hx⟩) else ∅
  have hTouch : ∑ x ∈ Q, (touchingGroups Q g x).card ≤ lost * (d + 1) := by
    have hb : groupCollisionCount g (fun j => (e j).val) ≤ (lost * (d + 1) : ℕ) := by
      have he : (fun j => g ((e j).val)) = group ∘ (assign ∘ e) := by
        funext j
        simp only [g, dite_eq_left (e j).property, Function.comp_apply]
      change (∑ i, ∑ j, if i = j then 0 else
        ((g (e i).val ∩ g (e j).val).card : ℝ)) ≤ _
      simp_rw [show ∀ i : Fin r, g ((e i).val) = (group ∘ (assign ∘ e)) i from congrFun he]
      exact hShared (assign ∘ e) (hinj.comp e.injective)
    exact_mod_cast (touchingGroups_le_groupCollisionCount Q e g).trans hb
  have hDegQ (j : Fin m) : (Q.filter (G.Adj (L j).val)).card ≤ cap := by
    let A := Q.filter (G.Adj (L j).val)
    let f (x : ↥A) : Fin N := assign ⟨x.val, Finset.filter_subset _ _ x.property⟩
    have hfi : Function.Injective f := fun x y h =>
      Subtype.ext (congrArg (fun z : ↥Q => z.val) (hinj h))
    let F := (Finset.univ : Finset ↥A).image f
    have hs : F ⊆ Finset.univ.filter (fun i => ∃ x ∈ P i, G.Adj (L j).val x) := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val, hAssign _,
        (Finset.mem_filter.mp x.property).2⟩
    have hCard := (Finset.card_le_card hs).trans (hDeg j)
    change F.card ≤ cap at hCard
    rwa [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_coe] at hCard
  obtain ⟨a, B, Q', hB, hBW, hBsize, ha, _, hQ'Q, hQ'B, hQ'cl, hQ'card, hQ'eligible⟩ :=
    record_light_clique W Q hW (hQU.trans hUW) hQcl L P group assign hinj hAssign hTouch
      (hQr ▸ hsize) hDegQ (by simpa only [hQr] using hCollision)
      (by simpa only [hQr] using hSmall) hList hlimit
  refine ⟨assign ∘ a, fun j => (a j).val, Q', ha, fun j => hAssign (a j), ?_⟩
  rw [← hB]
  refine ⟨hBW, hBsize, hQ'B, hQ'cl, hQr ▸ hQ'card, ?_⟩
  intro x hx
  let z : ↥Q := ⟨x, hQ'Q hx⟩
  exact ⟨assign z, hAssign z, hQ'eligible z hx⟩
theorem clique_after_rejecting_draws {G : SimpleGraph V} {J : Type*} [DecidableEq J]
    (Q : Finset V) (hQ : G.IsClique (Q : Set V))
    (P : J → Finset V) (hP : ∀ j, Gᶜ.IsClique (P j : Set V)) (bad : Finset J)
    (assign : ↥Q → J) (hAssign : ∀ x, x.val ∈ P (assign x)) :
    ∃ Q' : Finset V, Q' ⊆ Q ∧ G.IsClique (Q' : Set V) ∧ Q.card ≤ Q'.card + bad.card ∧
      ∀ x : ↥Q, x.val ∈ Q' → assign x ∉ bad := by
  classical
  let good : Finset ↥Q := Finset.univ.filter (fun x => assign x ∉ bad)
  let rejected : Finset ↥Q := Finset.univ.filter (fun x => assign x ∈ bad)
  let Q' : Finset V := good.image Subtype.val
  have hsub : Q' ⊆ Q := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hi : Function.Injective assign := by
    intro x y hxy
    apply Subtype.ext
    by_contra h
    have h1 := hQ x.property y.property h
    have h2 := hP (assign x) (hAssign x) (hxy ▸ hAssign y) h
    exact ((SimpleGraph.compl_adj G x.val y.val).mp h2).2 h1
  have hrej : rejected.card ≤ bad.card := by
    rw [← Finset.card_image_of_injective rejected hi]
    exact Finset.card_le_card (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hx).2)
  have hCard : good.card + rejected.card = Q.card := by
    rw [add_comm, ← Fintype.card_coe Q]
    exact Finset.card_filter_add_card_filter_not _
  refine ⟨Q', hsub, fun x hx y hy h => hQ (hsub hx) (hsub hy) h, ?_, ?_⟩
  · rw [Finset.card_image_of_injective good Subtype.val_injective]
    omega
  · intro x hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    obtain rfl : y = x := Subtype.ext he
    exact (Finset.mem_filter.mp hy).2
open Classical in
theorem retain_located_clique {G : SimpleGraph V} {J : Type*} [Fintype J] [DecidableEq J]
    (Q : Finset V) (hQ : G.IsClique (Q : Set V))
    (P : J → Finset V) (hP : ∀ j, Gᶜ.IsClique (P j : Set V))
    (group : J → Finset I) (recorded : Finset J)
    (hGroup : ∀ j, (group j).Nonempty)
    (keep : J → Prop)
    (assign : ↥Q → J) (hAssign : ∀ x, x.val ∈ P (assign x))
    (hEligible : ∀ x j, j ∈ recorded → Disjoint (group j) (group (assign x)))
    {cost : ℕ} (hCost : ((Finset.univ : Finset J).filter (fun i =>
      (∀ j ∈ recorded, Disjoint (group j) (group i)) ∧
      (P i).Nonempty ∧ ¬keep i)).card ≤ cost) :
    ∃ Q' : Finset V, Q' ⊆ Q ∧ G.IsClique (Q' : Set V) ∧ Q.card ≤ Q'.card + cost ∧
      ∀ x ∈ Q', ∃ j, j ∉ recorded ∧ x ∈ P j ∧ keep j := by
  let rejected := (Finset.univ : Finset J).filter (fun i =>
    (∀ j ∈ recorded, Disjoint (group j) (group i)) ∧ (P i).Nonempty ∧ ¬keep i)
  obtain ⟨Q', hQ'Q, hQ'cl, hSize, hNot⟩ := clique_after_rejecting_draws Q hQ P hP rejected assign hAssign
  refine ⟨Q', hQ'Q, hQ'cl, hSize.trans (Nat.add_le_add_left hCost _), ?_⟩
  intro x hx
  let v : ↥Q := ⟨x, hQ'Q hx⟩
  have hnot : assign v ∉ recorded := by
    intro hmem
    have hdis := hEligible v (assign v) hmem
    obtain ⟨i, hi⟩ := hGroup (assign v)
    exact Finset.disjoint_left.mp hdis hi hi
  refine ⟨assign v, hnot, hAssign v, ?_⟩
  by_contra hn
  exact hNot v hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hEligible v, ⟨x, hAssign v⟩, hn⟩)
end LocallyRamsey
end

-- LocallyRamsey.Lower.ListPacking
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem event_many_long_signatures_le (W C : Finset V) (hW : W.Nonempty)
    (adj : V → V → Prop) [DecidableRel adj] (m d : ℕ)
    {density : ℝ} (hl : 0 ≤ density)
    (hdeg : ∀ x ∈ C, ((W.filter (fun y => adj y x)).card : ℝ) ≤ density * W.card) :
    letI : Nonempty ↥W := hW.to_subtype
    let ν := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
    let lengthy (L : Fin m → ↥W) := C.filter (fun x =>
      d < (listSignature (fun y x => adj y.val x) L x).card)
    ν.event (fun L => (C.card : ℝ) / 4 < (lengthy L).card) ≤
      4 * Real.exp ((m : ℝ) * density - Real.log 2 * d) := by
  letI : Nonempty ↥W := hW.to_subtype
  intro ν lengthy
  let μ := FiniteLaw.uniform ↥W
  let bound := Real.exp ((m : ℝ) * density - Real.log 2 * d)
  have hx (x : V) (hxC : x ∈ C) : ν.event (fun L => x ∈ lengthy L) ≤ bound := by
    let X (_ : Fin m) (y : ↥W) := if adj y.val x then (1 : ℝ) else 0
    have hX (j : Fin m) : μ.mean (X j) ≤ density := by
      dsimp only [X]
      rw [μ.mean_indicator, uniform_vertex_event W hW (fun y => adj y x)]
      exact (div_le_iff₀ (by exact_mod_cast hW.card_pos : (0 : ℝ) < W.card)).mpr (hdeg x hxC)
    refine (ν.event_mono (Q := fun L => (d : ℝ) ≤ ∑ j, X j (L j)) ?_).trans ?_
    · intro L hL
      have hcast : (d : ℝ) ≤ ((listSignature (fun (y : ↥W) x => adj y.val x) L x).card : ℝ) :=
        by exact_mod_cast (Nat.le_of_lt (Finset.mem_filter.mp hL).2)
      simpa [listSignature, X] using hcast
    · refine (FiniteLaw.prob_sum_ge_le (fun _ : Fin m => μ) X (fun j y => by
          dsimp [X]; split <;> norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)) d).trans ?_
      rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
      exact (Finset.sum_le_sum (fun i _ => hX i)).trans_eq (by simp)
  by_cases he : C.Nonempty
  · have hmean : ν.mean (fun L => ((lengthy L).card : ℝ)) ≤ C.card * bound := by
      have hf (L : Fin m → ↥W) :
          ((lengthy L).card : ℝ) = ∑ x ∈ C, if x ∈ lengthy L then 1 else 0 := by
        have h : C.filter (fun x => x ∈ lengthy L) = lengthy L := by
          ext x
          exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.filter_subset _ _ h, h⟩⟩
        rw [← Finset.sum_filter, h]
        simp
      simp_rw [hf, ν.mean_sum, ν.mean_indicator]
      exact (Finset.sum_le_sum hx).trans_eq (by simp)
    have hC : (0 : ℝ) < C.card := by exact_mod_cast he.card_pos
    refine ((ν.event_mono (fun _ h => h.le)).trans
      (ν.event_ge_le (fun _ => Nat.cast_nonneg _) (by positivity : (0 : ℝ) < C.card / 4))).trans ?_
    refine (div_le_div_of_nonneg_right hmean (by positivity)).trans_eq ?_
    dsimp [bound]
    field_simp
  · have hnil : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [← ν.mean_indicator]
    simp [lengthy, hnil, ν.mean_const, (Real.exp_pos _).le]
theorem exists_draw_from_list_packing {Y : Type*} {m : ℕ}
    (adj : Y → V → Prop) [DecidableRel adj] (L : Fin m → Y) (C : Finset V) (hC : C.Nonempty)
    {b d k : ℕ} (hb : 0 < b) (family : Finset V → Prop)
    (hsupply : ∀ A : Finset V, A ⊆ C → k ≤ A.card →
      ∃ F : Finset V, F ⊆ A ∧ F.card = b ∧ family F)
    (hNum : (m + 1) ^ d * k * 4 ≤ C.card) :
    ∃ ν : FiniteLaw (Finset V),
      (∀ x, ν.event (fun P => x ∈ P) ≤
        if x ∈ C then 2 * (b : ℝ) / C.card else 0) ∧
      (∀ j, ν.event (fun P => ∃ x ∈ P, adj (L j) x) ≤
        2 * ((C.filter (adj (L j))).card : ℝ) / C.card) ∧
      ν.event (fun P => P ≠ ∅ ∧
        ¬(P ⊆ C ∧ P.card = b ∧ family P ∧
          ∀ x y, x ∈ P → y ∈ P → listSignature adj L x = listSignature adj L y)) = 0 ∧
      ((C.card : ℝ) * 3 / 4 ≤ ((C.filter (fun x =>
        (listSignature adj L x).card ≤ d)).card : ℝ) → ν.event (fun P => P = ∅) = 0) := by
  let A := C.filter (fun x => (listSignature adj L x).card ≤ d)
  have hA : A ⊆ C := Finset.filter_subset _ _
  obtain ⟨packing, hpack, hdisj, hremain⟩ :=
    pack_within_list_classes adj L A d k b hb family
      (fun x hx => (Finset.mem_filter.mp hx).2) (fun B hB => hsupply B (hB.trans hA))
  let cover := packing.biUnion id
  have hcoverA : cover ⊆ A := by
    intro x hx
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
    exact (hpack P hP).1 hxP
  have hcoverCard : cover.card = packing.card * b := by
    change (packing.biUnion (fun P => P)).card = _
    rw [Finset.card_biUnion hdisj]
    trans ∑ _P ∈ packing, b
    · exact Finset.sum_congr rfl (fun P hP => (hpack P hP).2.1)
    · simp
  have hcover : (C.card : ℝ) * 3 / 4 ≤ A.card → (C.card : ℝ) / 2 ≤ cover.card := by
    intro hAcard
    have hdis : (A \ cover).card + cover.card = A.card := by
      rw [Finset.card_sdiff_of_subset hcoverA]
      exact Nat.sub_add_cancel (Finset.card_le_card hcoverA)
    have h1 : ((A \ cover).card : ℝ) + cover.card = A.card := by exact_mod_cast hdis
    have h2 : ((A \ cover).card : ℝ) ≤ ((m + 1) ^ d * k : ℕ) := by exact_mod_cast hremain
    have h3 : (((m + 1) ^ d * k : ℕ) : ℝ) * 4 ≤ C.card := by exact_mod_cast hNum
    linarith only [hAcard, h1, h2, h3]
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  by_cases hbig : (C.card : ℝ) / 2 ≤ cover.card
  · have hp : packing.Nonempty := by
      apply Finset.card_pos.mp
      have hh : (0 : ℝ) < cover.card := (by positivity : (0 : ℝ) < C.card / 2).trans_le hbig
      rw [hcoverCard, Nat.cast_mul] at hh
      exact_mod_cast (pos_of_mul_pos_left hh (Nat.cast_nonneg _))
    let _ : Nonempty ↥packing := hp.to_subtype
    let μ := FiniteLaw.uniform ↥packing
    let ν := μ.map Subtype.val
    have hmu (x : V) : ν.event (fun P => x ∈ P) ≤
        if x ∈ C then 2 * (b : ℝ) / C.card else 0 := by
      rw [μ.event_map]
      split
      · refine (uniform_packing_marginal_le packing hp hdisj x).trans ?_
        have hp' : (0 : ℝ) < packing.card := by exact_mod_cast hp.card_pos
        have hbig' : (C.card : ℝ) / 2 ≤ (packing.card : ℝ) * b := by
          simpa only [hcoverCard, Nat.cast_mul] using hbig
        rw [div_le_div_iff₀ hp' hCpos, one_mul]
        nlinarith only [hbig']
      · rename_i hno
        have hn (P : ↥packing) : x ∉ P.val :=
          fun hx => hno (hA ((hpack P.val P.property).1 hx))
        simp [Function.comp_def, hn, ← μ.mean_indicator, μ.mean_const]
    refine ⟨ν, hmu, ?_, ?_, ?_⟩
    · intro j
      let B := C.filter (adj (L j))
      have hsum (P : ↥packing) : ((P.val ∩ B).card : ℝ) =
          (b : ℝ) * (if (∃ x ∈ P.val, adj (L j) x) then 1 else 0) := by
        obtain ⟨hPC, hPb, _, hP⟩ := hpack P.val P.property
        by_cases h : ∃ x ∈ P.val, adj (L j) x
        · obtain ⟨x, hx, hxAdj⟩ := h
          have hj (y : V) (hy : y ∈ P.val) : adj (L j) y := by
            have hsig := hP x y hx hy
            have hj' : j ∈ listSignature adj L x := by simp [listSignature, hxAdj]
            rw [hsig] at hj'
            simpa [listSignature] using hj'
          have hsub : P.val ⊆ B := fun y hy => Finset.mem_filter.mpr ⟨hA (hPC hy), hj y hy⟩
          have ht : ∃ x ∈ P.val, adj (L j) x := ⟨x, hx, hxAdj⟩
          simp only [Finset.inter_eq_left.mpr hsub, hPb, ite_eq_left ht, mul_one]
        · have hD : Disjoint P.val B := Finset.disjoint_left.mpr (fun x hx hxB =>
            h ⟨x, hx, (Finset.mem_filter.mp hxB).2⟩)
          simp [Finset.disjoint_iff_inter_eq_empty.mp hD, h]
      have hEq : (b : ℝ) * ν.event (fun P => ∃ x ∈ P, adj (L j) x) =
          ∑ x ∈ B, ν.event (fun P => x ∈ P) := by
        have hL : (b : ℝ) * ν.event (fun P => ∃ x ∈ P, adj (L j) x) =
            μ.mean (fun P => ((P.val ∩ B).card : ℝ)) := by
          rw [μ.event_map, ← μ.mean_indicator, ← μ.mean_mul_const]
          congr 1
          funext P
          exact (hsum P).symm
        have hR (x : V) : ν.event (fun P => x ∈ P) =
            μ.mean (fun P => if x ∈ P.val then 1 else 0) := by
          rw [μ.event_map, ← μ.mean_indicator]
          rfl
        rw [hL]
        simp_rw [hR]
        rw [← μ.mean_sum]
        congr 1
        funext P
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
        simp
      apply (le_of_mul_le_mul_left ?_ (by exact_mod_cast hb : (0 : ℝ) < b))
      rw [hEq]
      calc
        _ ≤ ∑ _x ∈ B, 2 * (b : ℝ) / C.card := Finset.sum_le_sum (fun x hx =>
          by simpa [(Finset.mem_filter.mp hx).1] using hmu x)
        _ = _ := by simp [B]; ring
    · rw [μ.event_map, ← μ.mean_indicator]
      have he (P : ↥packing) : ¬(P.val ≠ ∅ ∧ ¬(P.val ⊆ C ∧ P.val.card = b ∧ family P.val ∧
          ∀ x y, x ∈ P.val → y ∈ P.val → listSignature adj L x = listSignature adj L y)) := by
        obtain ⟨hP, hp, hf, hs⟩ := hpack P.val P.property
        exact fun h => h.2 ⟨hP.trans hA, hp, hf, hs⟩
      simp only [Function.comp_apply, ite_eq_right (he _), μ.mean_const]
    · intro _
      rw [μ.event_map, ← μ.mean_indicator]
      have he (P : ↥packing) : P.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
        (Finset.card_pos.mp ((hpack P.val P.property).2.1 ▸ hb))
      simp [Function.comp_def, he, μ.mean_const]
  · refine ⟨FiniteLaw.single ∅, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [FiniteLaw.single_event]
      simp only [Finset.notMem_empty, ite_false]
      split <;> positivity
    · intro j
      rw [FiniteLaw.single_event]
      simp
      positivity
    · simp [FiniteLaw.single_event]
    · intro h
      exact (hbig (hcover h)).elim
theorem exists_supported_list_draw {Y : Type*} {m : ℕ}
    (adj : Y → V → Prop) [DecidableRel adj] (L : Fin m → Y) (C : Finset V) (hC : C.Nonempty)
    {b d k : ℕ} (hb : 0 < b) (family : Finset V → Prop)
    (hsupply : ∀ A : Finset V, A ⊆ C → k ≤ A.card →
      ∃ F : Finset V, F ⊆ A ∧ F.card = b ∧ family F)
    (hNum : (m + 1) ^ d * k * 4 ≤ C.card) :
    ∃ (ν : FiniteLaw (Finset V)) (draw : Finset V → Finset V),
      (∀ S, draw S = ∅ ∨ (draw S ⊆ C ∧ (draw S).card = b ∧ family (draw S))) ∧
      (∀ x, ν.event (fun S => x ∈ draw S) ≤
        if x ∈ C then 2 * (b : ℝ) / C.card else 0) ∧
      (∀ j, ν.event (fun S => ∃ x ∈ draw S, adj (L j) x) ≤
        2 * ((C.filter (adj (L j))).card : ℝ) / C.card) ∧
      ((C.card : ℝ) * 3 / 4 ≤ ((C.filter (fun x =>
        (listSignature adj L x).card ≤ d)).card : ℝ) → ν.event (fun S => draw S = ∅) = 0) := by
  obtain ⟨ν, hm, hAdj, hInvalid, hEmpty⟩ := exists_draw_from_list_packing adj L C hC hb
    family hsupply hNum
  let valid (S : Finset V) := S ⊆ C ∧ S.card = b ∧ family S
  let draw (S : Finset V) := if valid S then S else ∅
  have he (S : Finset V) (h : 0 < ν.prob S) : draw S = S := by
    by_cases hn : valid S
    · simp [draw, hn]
    · have hz : S = ∅ := by
        by_contra he
        let E (P : Finset V) := P ≠ ∅ ∧
          ¬(P ⊆ C ∧ P.card = b ∧ family P ∧
            ∀ x y, x ∈ P → y ∈ P → listSignature adj L x = listSignature adj L y)
        have hE : E S := ⟨he, fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩⟩
        have hP : ν.prob S ≤ ν.event E := by
          rw [← ν.mean_indicator]
          have h := Finset.single_le_sum (f := fun P => ν.prob P * (if E P then (1 : ℝ) else 0))
            (fun P _ => mul_nonneg (ν.nonneg P) (by split <;> norm_num)) (Finset.mem_univ S)
          simpa only [hE, ite_true, mul_one, FiniteLaw.mean] using h
        change ν.event E = 0 at hInvalid
        linarith only [h, hP, hInvalid]
      simp [draw, hn, hz]
  have hLaw (P : Finset V → Prop) : ν.event (fun S => P (draw S)) = ν.event P := by
    rw [← ν.mean_indicator, ← ν.mean_indicator]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    change ν.prob S * (if P (draw S) then (1 : ℝ) else 0) =
      ν.prob S * (if P S then (1 : ℝ) else 0)
    by_cases h : 0 < ν.prob S
    · rw [he S h]
    · simp only [le_antisymm (le_of_not_gt h) (ν.nonneg S), zero_mul]
  refine ⟨ν, draw, ?_, ?_, ?_, ?_⟩
  · intro S
    by_cases h : valid S
    · exact Or.inr (by simpa only [draw, ite_eq_left h] using h)
    · exact Or.inl (by simp [draw, h])
  · intro x
    exact (hLaw (fun T => x ∈ T)).trans_le (hm x)
  · intro j
    exact (hLaw (fun T => ∃ x ∈ T, adj (L j) x)).trans_le (hAdj j)
  · intro h
    exact (hLaw (fun T => T = ∅)).trans (hEmpty h)
end LocallyRamsey
end

-- LocallyRamsey.Lower.LocationProbability
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V Ω J A : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Fintype J] [Fintype A]
theorem event_bad_location_list (W : Finset V) (hW : W.Nonempty)
    (G : SimpleGraph V) (η : FiniteLaw A) (σ : FiniteLaw J)
    {m s N : ℕ} (ν : A → (Fin m → ↥W) → J → FiniteLaw Ω)
    (draw : A → (Fin m → ↥W) → J → Ω → Finset V)
    (marginal : A → J → V → ℝ)
    (hm : ∀ a j x, 0 ≤ marginal a j x)
    (hDraw : ∀ a L j x, (ν a L j).event (fun ω => x ∈ draw a L j ω) ≤ marginal a j x)
    {t p : ℝ} (ht : 0 ≤ t) (hTotal : ∀ a j, (∑ x, marginal a j x) ≤ t) :
    letI : Nonempty ↥W := hW.to_subtype
    let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
    let law := η.staged (fun a => ξ.staged (fun L =>
      FiniteLaw.product (fun _ : Fin N => σ.staged (ν a L))))
    law.event (fun z =>
      ∃ (f : Fin s → Fin N) (v : Fin s → V), Function.Injective f ∧
        (p ≤ (FiniteLaw.uniform ↥W).event (fun y => ∀ k, G.Adj y.val (v k)) ∧
         listCommonCount (fun (y : ↥W) x => G.Adj y.val x) z.2.1 v < p * m / 2) ∧
        ∀ k, v k ∈ draw z.1 z.2.1 (z.2.2 (f k)).1 (z.2.2 (f k)).2) ≤
      Real.exp (-(p * m) / 8) * ((N : ℝ) * t) ^ s := by
  let _ : Nonempty ↥W := hW.to_subtype
  intro ξ law
  let rel (y : ↥W) (x : V) := G.Adj y.val x
  let bad (a : A) (L : Fin m → ↥W) (ω : Fin N → J × Ω) :=
    ∃ (f : Fin s → Fin N) (v : Fin s → V), Function.Injective f ∧
      (p ≤ (FiniteLaw.uniform ↥W).event (fun y => ∀ k, rel y (v k)) ∧
       listCommonCount rel L v < p * m / 2) ∧
      ∀ k, v k ∈ draw a L (ω (f k)).1 (ω (f k)).2
  change law.event (fun z => bad z.1 z.2.1 z.2.2) ≤ _
  rw [FiniteLaw.event_list_after_groups η ξ σ ν bad]
  refine (η.mean_mono (Y := fun _ => _) (fun a => ?_)).trans_eq (η.mean_const _)
  let σN := FiniteLaw.product (fun _ : Fin N => σ)
  refine (σN.mean_mono (Y := fun _ => _) (fun g => ?_)).trans_eq (σN.mean_const _)
  have h := FiniteLaw.staged_event_exists_injective_inclusions_le ξ
    (fun L (i : Fin N) => ν a L (g i)) (fun L i ω x => x ∈ draw a L (g i) ω)
    (fun i x => marginal a (g i) x) (fun L i x => hDraw a L (g i) x)
    (fun i x => hm a (g i) x) s
    (fun v L => p ≤ (FiniteLaw.uniform ↥W).event (fun y => ∀ k, rel y (v k)) ∧
      listCommonCount rel L v < p * m / 2)
    (Real.exp_pos (-(p * m) / 8)).le (initial_list_tuple_tail (FiniteLaw.uniform ↥W) rel p)
  refine h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hm _ _ _) ?_ s)
    (Real.exp_pos _).le)
  calc
    _ ≤ ∑ _i : Fin N, t := Finset.sum_le_sum (fun i _ => hTotal a (g i))
    _ = _ := by simp
theorem event_group_property_under_draws
    (η : FiniteLaw A) (σ : FiniteLaw J) (ν : A → J → FiniteLaw Ω)
    (N : ℕ) (E : (Fin N → J) → Prop) :
    (η.staged (fun a => FiniteLaw.product (fun _ : Fin N => σ.staged (ν a)))).event
      (fun z => E (fun i => (z.2 i).1)) = (FiniteLaw.product (fun _ : Fin N => σ)).event E := by
  rw [η.staged_event, ← η.mean_const ((FiniteLaw.product (fun _ : Fin N => σ)).event E)]
  congr 1
  funext a
  rw [FiniteLaw.event_product_of_staged (fun _ : Fin N => σ)]
  simp_rw [← FiniteLaw.mean_indicator, FiniteLaw.mean_const]
theorem probability_locate_clique {I : Type*} [DecidableEq I]
    (G : SimpleGraph V) (W : Finset V) (hW : W.Nonempty)
    (positions : Finset I) (hPos : positions.Nonempty) {q : ℕ} (hq : q ≤ positions.card)
    [Nonempty ↥(positions.powersetCard q)]
    {m s N r d b lost cap limit M degreeCap : ℕ} (hN : 0 < N) (hd : 0 < d)
    (η : FiniteLaw A)
    (ν : A → (Fin m → ↥W) → ↥(positions.powersetCard q) → FiniteLaw Ω)
    (draw : A → (Fin m → ↥W) → ↥(positions.powersetCard q) → Ω → Finset V)
    (hDraw : ∀ a L g ω, draw a L g ω ⊆ W ∧ Gᶜ.IsClique (draw a L g ω : Set V) ∧
      (draw a L g ω = ∅ ∨ (draw a L g ω).card = b))
    (hLarge : 2 * M ≤ N * b)
    (hRamsey : ∀ S : Finset V, S ⊆ W → M ≤ S.card →
      ∃ Q : Finset V, Q ⊆ S ∧ Q.card = r ∧ G.IsClique (Q : Set V))
    {p t missing badDegrees : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (marginal : A → ↥(positions.powersetCard q) → V → ℝ)
    (hmarginal : ∀ a g x, 0 ≤ marginal a g x)
    (hMarginal : ∀ a L g x, (ν a L g).event (fun ω => x ∈ draw a L g ω) ≤ marginal a g x)
    (hMargMax : ∀ a g x, marginal a g x ≤ p)
    (hMargTotal : ∀ a g, ∑ x, marginal a g x ≤ t)
    (hCollision : (s : ℝ) ^ 2 / (r - (lost : ℝ)) ≤ 1 / 2) (hlost : lost < r)
    (hSmall : (m : ℝ) * ((degreeCap : ℝ) / (r - (lost : ℝ))) ^ s <
      ((limit : ℝ) / W.card) * m / 4)
    (hLimit : limit ≤ W.card)
    (hEmpty : letI : Nonempty ↥W := hW.to_subtype
      let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
      let σ := FiniteLaw.uniform ↥(positions.powersetCard q)
      (η.staged (fun a => ξ.staged (fun L => σ.staged (ν a L)))).event
        (fun z => draw z.1 z.2.1 z.2.2.1 z.2.2.2 = ∅) ≤ missing)
    (hDegrees : letI : Nonempty ↥W := hW.to_subtype
      let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
      let σ := FiniteLaw.uniform ↥(positions.powersetCard q)
      (η.staged (fun a => ξ.staged (fun L => FiniteLaw.product
        (fun _ : Fin N => σ.staged (ν a L))))).event
        (fun z => ∃ j : Fin m, degreeCap < ((Finset.univ : Finset (Fin N)).filter
          (fun i => ∃ x ∈ draw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2, G.Adj (z.2.1 j).val x)).card) ≤ badDegrees) :
    letI : Nonempty ↥W := hW.to_subtype
    let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
    let σ := FiniteLaw.uniform ↥(positions.powersetCard q)
    let full := η.staged (fun a => ξ.staged (fun L =>
      FiniteLaw.product (fun _ : Fin N => σ.staged (ν a L))))
    let errGroup := positions.card * Real.exp ((N : ℝ) * ((q : ℝ) / positions.card) - Real.log 2 * d) +
      (N : ℝ) ^ r * Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / positions.card) * ((r : ℝ) * q / d) * r -
        ((lost * (cap + 1) : ℕ) : ℝ) / (2 * d))
    1 - (2 * missing + (N : ℝ) ^ 2 * (b * p) + badDegrees + errGroup +
      Real.exp (-(((limit : ℝ) / W.card) * m) / 8) * ((N : ℝ) * t) ^ s) ≤
    full.event (fun z =>
      let P (i : Fin N) := draw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2
      let group (i : Fin N) := (z.2.2 i).1.val
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∃ (f : Fin s → Fin N) (v : Fin s → V) (Q : Finset V),
        Function.Injective f ∧ (∀ j, v j ∈ P (f j)) ∧
        let B := commonRegion G W (Finset.univ.image v) limit
        B ⊆ W ∧ B.card = limit ∧ Q ⊆ B ∧ G.IsClique (Q : Set V) ∧
        r ≤ Q.card + s * (cap + 1) ∧
        ∀ x ∈ Q, ∃ i, x ∈ P i ∧ ∀ j, Disjoint (group (f j)) (group i)) := by
  let _ : Nonempty ↥W := hW.to_subtype
  intro ξ σ full errGroup
  let getP (z : A × ((Fin m → ↥W) × (Fin N → ↥(positions.powersetCard q) × Ω))) (i : Fin N) :=
    draw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2
  let getG (z : A × ((Fin m → ↥W) × (Fin N → ↥(positions.powersetCard q) × Ω))) (i : Fin N) :=
    (z.2.2 i).1.val
  let badEmpty z := (N : ℝ) / 2 ≤ ∑ i : Fin N, if getP z i = ∅ then (1 : ℝ) else 0
  let badDisj z := ∃ i j, i ≠ j ∧ ¬ Disjoint (getP z i) (getP z j)
  let badDeg (z : A × ((Fin m → ↥W) × (Fin N → ↥(positions.powersetCard q) × Ω))) :=
    ∃ j : Fin m, degreeCap < ((Finset.univ : Finset (Fin N)).filter
      (fun i => ∃ x ∈ getP z i, G.Adj (z.2.1 j).val x)).card
  let badGroup z := ∃ f : Fin r → Fin N, Function.Injective f ∧
    (lost * (cap + 1) : ℕ) ≤ groupCollisionCount (getG z) f
  let pList := (limit : ℝ) / W.card
  let badList (z : A × ((Fin m → ↥W) × (Fin N → ↥(positions.powersetCard q) × Ω))) :=
    ∃ (f : Fin s → Fin N) (v : Fin s → V), Function.Injective f ∧
      (pList ≤ (FiniteLaw.uniform ↥W).event (fun y => ∀ k, G.Adj y.val (v k)) ∧
        listCommonCount (fun (y : ↥W) x => G.Adj y.val x) z.2.1 v < pList * m / 2) ∧
      ∀ k, v k ∈ getP z (f k)
  let bad z := badEmpty z ∨ badDisj z ∨ badDeg z ∨ badGroup z ∨ badList z
  have hEmpty' : full.event badEmpty ≤ 2 * missing := by
    have h := FiniteLaw.event_many_failures_in_staged_draws (η.staged (fun _ => ξ))
      (fun a (_ : Fin N) => σ.staged (ν a.1 a.2)) (fun a _ w => draw a.1 a.2 w.1 w.2 = ∅)
      (p := missing) (fun _ => by
        rw [FiniteLaw.staged_event, FiniteLaw.staged_mean]
        simpa only [FiniteLaw.staged_event] using hEmpty)
      (show 0 < (N : ℝ) / 2 by exact div_pos (by exact_mod_cast hN) (by norm_num))
    have he : full.event badEmpty =
        ((η.staged (fun _ => ξ)).staged (fun a => FiniteLaw.product
          (fun _ : Fin N => σ.staged (ν a.1 a.2)))).event
          (fun z => (N : ℝ) / 2 ≤ ∑ i : Fin N,
            if draw z.1.1 z.1.2 (z.2 i).1 (z.2 i).2 = ∅ then (1 : ℝ) else 0) := by
      simp only [full, FiniteLaw.staged_event, FiniteLaw.staged_mean, badEmpty, getP]
    rw [he]
    refine h.trans_eq ?_
    simp only [Fintype.card_fin]
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_div_eq_mul_div, div_eq_iff hNz]
    ring
  have hDisj' : full.event badDisj ≤ (N : ℝ) ^ 2 * (b * p) := by
    simp only [full, FiniteLaw.staged_event]
    refine (η.mean_mono (Y := fun _ => _) (fun a => ?_)).trans_eq (η.mean_const _)
    refine (ξ.mean_mono (Y := fun _ => _) (fun L => ?_)).trans_eq (ξ.mean_const _)
    exact event_intersecting_draws_le (σ.staged (ν a L)) (fun x => draw a L x.1 x.2) N b hp
      (fun w => ((hDraw a L w.1 w.2).2.2).elim (fun h => by simp [h]) Eq.le)
      (fun x => by
        rw [FiniteLaw.staged_event]
        exact (σ.mean_mono (fun g => (hMarginal a L g x).trans (hMargMax a g x))).trans_eq (σ.mean_const _))
  have hGroup' : full.event badGroup ≤ errGroup := by
    have h := event_many_shared_positions positions hPos hq N r d hd (((lost * (cap + 1) : ℕ) : ℝ) / 2)
    have he : full.event badGroup =
        (FiniteLaw.product (fun _ : Fin N => σ)).event (fun ω =>
          ∃ f : Fin r → Fin N, Function.Injective f ∧
            (lost * (cap + 1) : ℕ) ≤ groupCollisionCount Subtype.val (ω ∘ f)) := by
      rw [FiniteLaw.staged_event]
      have hG (a : A) :
          (ξ.staged (fun L => FiniteLaw.product (fun _ : Fin N => σ.staged (ν a L)))).event
            (fun z => badGroup (a, z)) = _ :=
        event_group_property_under_draws ξ σ (ν a) N (fun ω =>
          ∃ f : Fin r → Fin N, Function.Injective f ∧
            (lost * (cap + 1) : ℕ) ≤ groupCollisionCount Subtype.val (ω ∘ f))
      simp_rw [hG, η.mean_const]
    rw [he]
    dsimp at h
    rw [show 2 * (((lost * (cap + 1) : ℕ) : ℝ) / 2) =
      (((lost * (cap + 1) : ℕ) : ℝ)) by ring] at h
    simpa only [errGroup, div_div] using h
  have hList' := event_bad_location_list W hW G η σ (m := m) (s := s) (N := N) ν draw
    marginal hmarginal hMarginal ht hMargTotal (p := pList)
  change full.event badList ≤ _ at hList'
  have hbad : full.event bad ≤ 2 * missing + (N : ℝ) ^ 2 * (b * p) + badDegrees + errGroup +
      Real.exp (-(pList * m) / 8) * ((N : ℝ) * t) ^ s := by
    have hd : full.event badDeg ≤ badDegrees := hDegrees
    have h0 := (full.event_union_le badGroup badList).trans (add_le_add hGroup' hList')
    have h1 := (full.event_union_le badDeg (fun z => badGroup z ∨ badList z)).trans (add_le_add hd h0)
    have h2 := (full.event_union_le badDisj (fun z => badDeg z ∨ badGroup z ∨ badList z)).trans (add_le_add hDisj' h1)
    have h3 := (full.event_union_le badEmpty (fun z => badDisj z ∨ badDeg z ∨ badGroup z ∨ badList z)).trans
      (add_le_add hEmpty' h2)
    change full.event bad ≤ _ at h3
    linarith only [h3]
  refine (show _ ≤ full.event (fun z => ¬bad z) from by rw [full.event_not]; linarith only [hbad]).trans
    (full.event_mono ?_)
  intro z hz
  have hD : Pairwise fun i j => Disjoint (getP z i) (getP z j) := fun i j hij =>
    by_contra (fun h => hz (Or.inr (Or.inl ⟨i, j, hij, h⟩)))
  have hCoverage : M ≤ (Finset.univ.biUnion (getP z)).card := by
    have hE : (∑ i : Fin N, if getP z i = ∅ then (1 : ℝ) else 0) < (N : ℝ) / 2 :=
      lt_of_not_ge (fun h => hz (Or.inl h))
    rw [Finset.card_biUnion (fun i _ j _ h => hD h)]
    have hEq (i : Fin N) : (getP z i).card = if getP z i = ∅ then 0 else b := by
      by_cases h : getP z i = ∅
      · simp [h]
      · simp only [h, ite_false]
        exact (hDraw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2).2.2.resolve_left h
    have hSum (i : Fin N) : ((getP z i).card : ℝ) +
        (if getP z i = ∅ then (1 : ℝ) else 0) * b = b := by
      rw [hEq]
      split <;> simp
    have hTotal := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl (fun i _ => hSum i)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hTotal
    have hL : 2 * (M : ℝ) ≤ (N : ℝ) * b := by exact_mod_cast hLarge
    have hb : 0 ≤ (b : ℝ) := by positivity
    have hfin : (M : ℝ) ≤ ∑ i : Fin N, ((getP z i).card : ℝ) := by
      nlinarith only [hL, hTotal, mul_le_mul_of_nonneg_right hE.le hb]
    exact_mod_cast hfin
  refine ⟨hD, locate_clique_from_good_draws W hW z.2.1 (getP z) (getG z)
    (fun i => (hDraw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2).1)
    (fun i => (hDraw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2).2.1) hD hCoverage hRamsey
    (fun f hf => (lt_of_not_ge (fun h => hz (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, h⟩)))))).le)
    hlost (fun j => le_of_not_gt (fun h => hz (Or.inr (Or.inr (Or.inl ⟨j, h⟩)))))
    hCollision hSmall ?_ hLimit⟩
  intro f v hf hv hd
  exact le_of_not_gt (fun h => hz (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, v, hf, ⟨hd, h⟩, hv⟩)))))
theorem event_many_list_degree_hits {Y T : Type*} [Fintype T]
    (η : FiniteLaw A) (ξ : FiniteLaw T) (σ : FiniteLaw J)
    {m N degreeCap : ℕ}
    (read : T → Fin m → Y)
    (ν : A → T → J → FiniteLaw Ω)
    (test : A → T → J → Ω → Y → Prop)
    (score : A → J → Y → ℝ)
    {γ e : ℝ} (hγ : 0 ≤ γ)
    (hAvg : ∀ y, η.event (fun a => γ < σ.mean (fun g => score a g y)) ≤ e)
    (hTest : ∀ a L j i, (ν a L j).event (fun ω => test a L j ω (read L i)) ≤
      2 * score a j (read L i)) :
    let full := η.staged (fun a => ξ.staged (fun L =>
      FiniteLaw.product (fun _ : Fin N => σ.staged (ν a L))))
    full.event (fun z => ∃ i : Fin m, degreeCap <
      ((Finset.univ : Finset (Fin N)).filter (fun j => test z.1 z.2.1
        (z.2.2 j).1 (z.2.2 j).2 (read z.2.1 i))).card) ≤
      (m : ℝ) * (e + Real.exp (2 * (N : ℝ) * γ - Real.log 2 * degreeCap)) := by
  intro full
  let bad (i : Fin m) (z : A × (T × (Fin N → J × Ω))) := degreeCap <
    ((Finset.univ : Finset (Fin N)).filter (fun j => test z.1 z.2.1
      (z.2.2 j).1 (z.2.2 j).2 (read z.2.1 i))).card
  let tail := Real.exp (2 * (N : ℝ) * γ - Real.log 2 * degreeCap)
  have hOne (i : Fin m) : full.event (bad i) ≤ e + tail := by
    simp only [full, FiniteLaw.staged_event]
    rw [η.mean_mean_comm ξ]
    refine (ξ.mean_mono (Y := fun _ => _) (fun L => ?_)).trans_eq (ξ.mean_const _)
    let tooLarge (a : A) := γ < σ.mean (fun g => score a g (read L i))
    have hBound (a : A) :
        (FiniteLaw.product (fun _ : Fin N => σ.staged (ν a L))).event
          (fun w => bad i (a, L, w)) ≤ (if tooLarge a then 1 else 0) + tail := by
      let μ := σ.staged (ν a L)
      let τ := FiniteLaw.product (fun _ : Fin N => μ)
      let X (_ : Fin N) (w : J × Ω) :=
        if test a L w.1 w.2 (read L i) then (1 : ℝ) else 0
      by_cases h : tooLarge a
      · rw [ite_eq_left h]
        have hb := τ.event_nonneg (fun w => ¬bad i (a, L, w))
        rw [τ.event_not] at hb
        exact (sub_nonneg.mp hb).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [ite_eq_right h, zero_add]
        have hmean (j : Fin N) : μ.mean (X j) ≤ 2 * γ := by
          rw [show μ.mean (X j) = μ.event (fun w => test a L w.1 w.2 (read L i)) from μ.mean_indicator _,
            show μ = σ.staged (ν a L) by rfl, FiniteLaw.staged_event]
          calc
            _ ≤ σ.mean (fun g => 2 * score a g (read L i)) := σ.mean_mono (fun g => hTest a L g i)
            _ = 2 * σ.mean (fun g => score a g (read L i)) := σ.mean_mul_const _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by norm_num)
        refine (τ.event_mono (Q := fun w => (degreeCap : ℝ) ≤ ∑ j, X j (w j)) ?_).trans ?_
        · intro w hw
          have he : (∑ j, X j (w j)) =
              (((Finset.univ : Finset (Fin N)).filter (fun j => test a L (w j).1 (w j).2 (read L i))).card : ℝ) := by
            simp [X]
          rw [he]
          exact_mod_cast Nat.le_of_lt hw
        · refine (FiniteLaw.prob_sum_ge_le (fun _ : Fin N => μ) X (fun j w => by
              dsimp [X]; split <;> norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)) degreeCap).trans ?_
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ => hmean j)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          dsimp [tail]
          rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          linarith only [hsum]
    refine (η.mean_mono hBound).trans ?_
    rw [η.mean_add, η.mean_const, η.mean_indicator]
    exact add_le_add_left (hAvg (read L i)) tail
  refine (full.event_exists_le_sum bad).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hOne i)).trans_eq (by simp [tail, mul_add])
end LocallyRamsey
end
