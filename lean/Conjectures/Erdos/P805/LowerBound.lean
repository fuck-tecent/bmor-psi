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
import Conjectures.Erdos.P805.Location

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Lower.GroupDrawRule
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V A J : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype J]
theorem exists_group_draw_rule (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW : W.Nonempty) (η : FiniteLaw A) (σ : FiniteLaw J)
    {m d k b : ℕ} (hb : 0 < b) (C : A → J → Finset V) (good : A → J → Prop)
    (hC : ∀ a j, C a j ⊆ W)
    (hCne : ∀ a j, good a j → (C a j).Nonempty)
    (hNum : ∀ a j, good a j → (m + 1) ^ d * k * 4 ≤ (C a j).card)
    (hSupply : ∀ X : Finset V, X ⊆ W → k ≤ X.card →
      ∃ P : Finset V, P ⊆ X ∧ P.card = b ∧ Gᶜ.IsClique (P : Set V))
    {density error : ℝ} (hd : 0 ≤ density)
    (hDegree : ∀ x ∈ W, ((W.filter (G.Adj x)).card : ℝ) ≤ density * W.card)
    (hGood : ∀ j, η.event (fun a => ¬ good a j) ≤ error) :
    letI : Nonempty ↥W := hW.to_subtype
    let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
    let cap (a : A) (j : J) (x : V) :=
      if good a j ∧ x ∈ C a j then 2 * (b : ℝ) / (C a j).card else 0
    let degree (a : A) (j : J) (y : V) :=
      if good a j then ((C a j).filter (G.Adj y)).card / ((C a j).card : ℝ) else 0
    ∃ (ν : A → (Fin m → ↥W) → J → FiniteLaw (Finset V))
      (draw : A → (Fin m → ↥W) → J → Finset V → Finset V),
      (∀ a L j S, draw a L j S ⊆ C a j ∧ Gᶜ.IsClique (draw a L j S : Set V) ∧
        (draw a L j S = ∅ ∨ good a j ∧ (draw a L j S).card = b)) ∧
      (∀ a L j x, (ν a L j).event (fun S => x ∈ draw a L j S) ≤ cap a j x) ∧
      (∀ a L j i, (ν a L j).event (fun S => ∃ x ∈ draw a L j S, G.Adj (L i).val x) ≤
        2 * degree a j (L i).val) ∧
      (∀ a j, (∑ x : V, cap a j x) ≤ 2 * b) ∧
      (η.staged (fun a => ξ.staged (fun L => σ.staged (ν a L)))).event
        (fun z => draw z.1 z.2.1 z.2.2.1 z.2.2.2 = ∅) ≤
        error + 4 * Real.exp ((m : ℝ) * density - Real.log 2 * d) ∧
      (∀ a a' j j' L, C a j = C a' j' → (good a j ↔ good a' j') →
        ν a L j = ν a' L j' ∧ draw a L j = draw a' L j') := by
  let _ : Nonempty ↥W := hW.to_subtype
  intro ξ cap degree
  let adj (y : ↥W) (x : V) := G.Adj y.val x
  let _ : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (G.Adj _ _))
  let family (S : Finset V) := Gᶜ.IsClique (S : Set V)
  have pick (B : Finset V) (L : Fin m → ↥W)
      (hBW : B ⊆ W) (hB : B.Nonempty) (hn : (m + 1) ^ d * k * 4 ≤ B.card) :=
    exists_supported_list_draw adj L B hB hb family
      (fun X hX => hSupply X (hX.trans hBW)) hn
  have hDraw (a : A) (L : Fin m → ↥W) (j : J) (h : good a j) :=
    pick (C a j) L (hC a j) (hCne a j h) (hNum a j h)
  let ν (a : A) (L : Fin m → ↥W) (j : J) : FiniteLaw (Finset V) :=
    if h : good a j then Classical.choose (hDraw a L j h) else FiniteLaw.single ∅
  let draw (a : A) (L : Fin m → ↥W) (j : J) : Finset V → Finset V :=
    if h : good a j then Classical.choose (Classical.choose_spec (hDraw a L j h)) else fun _ => ∅
  have hs (a : A) (L : Fin m → ↥W) (j : J) (h : good a j) :=
    Classical.choose_spec (Classical.choose_spec (hDraw a L j h))
  refine ⟨ν, draw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a L j S
    by_cases h : good a j
    · rcases (hs a L j h).1 S with hS | hS
      · have hEmp : draw a L j S = ∅ := by simpa only [draw, dite_eq_left h] using hS
        simp [hEmp]
      · simpa only [draw, dite_eq_left h] using ⟨hS.1, hS.2.2, Or.inr ⟨h, hS.2.1⟩⟩
    · simp [draw, h]
  · intro a L j x
    by_cases h : good a j
    · simpa only [ν, draw, cap, dite_eq_left h, h, true_and] using (hs a L j h).2.1 x
    · simp [ν, draw, cap, h, FiniteLaw.single_event]
  · intro a L j i
    by_cases h : good a j
    · have he : (C a j).filter (adj (L i)) = (C a j).filter (G.Adj (L i).val) := by
        ext x
        simp [adj]
      have htest := (hs a L j h).2.2.1 i
      rw [he] at htest
      rw [show ν a L j = Classical.choose (hDraw a L j h) by simp only [ν, dite_eq_left h],
        show draw a L j = Classical.choose (Classical.choose_spec (hDraw a L j h)) by
          simp only [draw, dite_eq_left h]]
      rw [show degree a j (L i).val = ((C a j).filter (G.Adj (L i).val)).card /
          ((C a j).card : ℝ) by simp only [degree, ite_eq_left h]]
      rw [← he] at htest ⊢
      convert htest using 1
      <;> ring
    · simp [ν, draw, degree, h, FiniteLaw.single_event]
  · intro a j
    by_cases h : good a j
    · have hc : ((C a j).card : ℝ) ≠ 0 := by exact_mod_cast (hCne a j h).card_ne_zero
      have he : (Finset.univ : Finset V).filter (fun x => x ∈ C a j) = C a j := by ext; simp
      simp only [cap, h, true_and, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
      field_simp
      rfl
    · simp [cap, h]
  · let loss := 4 * Real.exp ((m : ℝ) * density - Real.log 2 * d)
    let P (a : A) (L : Fin m → ↥W) (j : J) := (ν a L j).event (fun S => draw a L j S = ∅)
    have hs' (a : A) (j : J) : ξ.mean (fun L => P a L j) ≤
        (if ¬good a j then 1 else 0) + loss := by
      by_cases h : good a j
      · simp only [h, not_true_eq_false, ite_false, zero_add]
        let removed (L : Fin m → ↥W) := (C a j).filter (fun x => d < (listSignature adj L x).card)
        let E (L : Fin m → ↥W) := ((C a j).card : ℝ) / 4 < (removed L).card
        have hprob : ξ.event E ≤ loss :=
          event_many_long_signatures_le W (C a j) hW G.Adj m d hd (fun x hx => by
            have hEq : (W.filter (fun y => G.Adj y x)) = W.filter (G.Adj x) := by
              ext y
              simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
            rw [hEq]
            exact hDegree x (hC a j hx))
        refine (ξ.mean_mono (Y := fun L => if E L then (1 : ℝ) else 0) ?_).trans
          ((ξ.mean_indicator E).trans_le hprob)
        intro L
        by_cases hE : E L
        · rw [ite_eq_left hE]
          have hp := (ν a L j).event_nonneg (fun S => ¬draw a L j S = ∅)
          rw [FiniteLaw.event_not] at hp
          exact sub_nonneg.mp hp
        · rw [ite_eq_right hE]
          have hCeq : ((C a j).filter (fun x => (listSignature adj L x).card ≤ d)).card +
              (removed L).card = (C a j).card := by
            let f (x : V) := (listSignature adj L x).card ≤ d
            simpa [f, removed] using (Finset.card_filter_add_card_filter_not (s := C a j) f)
          have hEq : (((C a j).filter (fun x =>
              (listSignature adj L x).card ≤ d)).card : ℝ) + (removed L).card = (C a j).card := by
            exact_mod_cast hCeq
          have hsize : ((C a j).card : ℝ) * 3 / 4 ≤
              (((C a j).filter (fun x => (listSignature adj L x).card ≤ d)).card : ℝ) := by
            have ht : ((removed L).card : ℝ) ≤ (C a j).card / 4 := le_of_not_gt hE
            linarith only [ht, hEq]
          exact (show P a L j = 0 by
            simpa only [P, ν, draw, dite_eq_left h] using (hs a L j h).2.2.2 hsize).le
      · simp only [h, not_false_eq_true, ite_true]
        have he : ∀ L, P a L j = 1 := by
          intro L
          simp [P, ν, draw, h, FiniteLaw.single_event]
        simp_rw [he, ξ.mean_const]
        exact le_add_of_nonneg_right (by dsimp [loss]; positivity)
    simp only [FiniteLaw.staged_event]
    change η.mean (fun a => ξ.mean (fun L => σ.mean (fun j => P a L j))) ≤ _
    simp_rw [ξ.mean_mean_comm σ]
    have hBound (a : A) : σ.mean (fun j => ξ.mean (fun L => P a L j)) ≤
        σ.mean (fun j => (if ¬good a j then 1 else 0)) + loss := by
      exact (σ.mean_mono (hs' a)).trans_eq (by rw [σ.mean_add, σ.mean_const])
    refine (η.mean_mono hBound).trans ?_
    rw [η.mean_add, η.mean_const, η.mean_mean_comm σ]
    simp_rw [η.mean_indicator]
    exact add_le_add_left ((σ.mean_mono hGood).trans_eq (σ.mean_const _)) loss
  · intro a a' j j' L he hg
    by_cases h : good a j
    · have h' := hg.mp h
      simp only [ν, draw, dite_eq_left h, dite_eq_left h']
      have aux (B B' : Finset V) (hBW : B ⊆ W) (hB'W : B' ⊆ W)
          (hB : B.Nonempty) (hB' : B'.Nonempty)
          (hn : (m + 1) ^ d * k * 4 ≤ B.card) (hn' : (m + 1) ^ d * k * 4 ≤ B'.card)
          (he : B = B') :
          Classical.choose (pick B L hBW hB hn) = Classical.choose (pick B' L hB'W hB' hn') ∧
          Classical.choose (Classical.choose_spec (pick B L hBW hB hn)) =
            Classical.choose (Classical.choose_spec (pick B' L hB'W hB' hn')) := by
        subst B'
        exact ⟨rfl, rfl⟩
      exact aux _ _ (hC a j) (hC a' j') (hCne a j h) (hCne a' j' h')
        (hNum a j h) (hNum a' j' h') he
    · have h' : ¬ good a' j' := fun h' => h (hg.mpr h')
      simp only [ν, draw, dite_eq_right h, dite_eq_right h', and_self]
theorem mean_good_intersection_fraction {Ω : Type*} [Fintype Ω]
    (W D : Finset V) (hW : W.Nonempty) (hDW : D ⊆ W)
    (π : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    (hWeight : ∀ x ∈ W, π.mean (fun s => sampleWeight W contains s x) = 1)
    {q : ℕ} (good : (Fin q → Ω) → Prop) [DecidablePred good]
    {τ : ℝ} (hτ : 0 < τ)
    (hGood : ∀ z, good z → (1 : ℝ) / 2 ≤ intersectionDensity (sampleWeight W contains) W z ∧
      ∀ i, τ ≤ sampleDensity W contains (z i)) :
    let C (z : Fin q → Ω) := W.filter (fun x => ∀ i, contains (z i) x)
    (FiniteLaw.product (fun _ : Fin q => π)).mean
      (fun z => if good z then ((D ∩ C z).card : ℝ) / (C z).card else 0) ≤
      2 * (D.card : ℝ) / W.card := by
  intro C
  let ν := FiniteLaw.product (fun _ : Fin q => π)
  let L := sampleWeight W contains
  have hW0 : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hL0 (s : Ω) (x : V) : 0 ≤ L s x := by
    change 0 ≤ (if contains s x then 1 else 0) / sampleDensity W contains s
    apply div_nonneg _ (sampleDensity_nonneg W contains s)
    split <;> norm_num
  have hPoint (z : Fin q → Ω) :
      (if good z then ((D ∩ C z).card : ℝ) / (C z).card else 0) ≤
      2 * (∑ x ∈ D, ∏ i, L (z i) x) / W.card := by
    by_cases hg : good z
    · rw [ite_eq_left hg, Finset.mul_sum, Finset.sum_div]
      have hs := (good_intersection_support W hW contains z hτ (hGood z hg).2 (hGood z hg).1).2
      have he : ((D ∩ C z).card : ℝ) / (C z).card =
          ∑ _x ∈ D ∩ C z, (1 : ℝ) / (C z).card := by simp [Finset.sum_const, div_eq_mul_inv, mul_comm]
      rw [he]
      exact (Finset.sum_le_sum (fun x hx => hs x (Finset.mem_inter.mp hx).2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          (fun x _ _ => div_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg (fun i _ => hL0 (z i) x))) hW0.le))
    · simp only [hg, ite_false]
      exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ =>
        Finset.prod_nonneg (fun i _ => hL0 (z i) x)))) hW0.le
  refine (ν.mean_mono hPoint).trans_eq ?_
  have hFactor (x : V) (hx : x ∈ D) : ν.mean (fun z => ∏ i, L (z i) x) = 1 := by
    change (FiniteLaw.product (fun _ : Fin q => π)).mean (fun z => ∏ i, L (z i) x) = 1
    rw [FiniteLaw.mean_product (fun _ : Fin q => π) (fun _ s => L s x)]
    simp [L, hWeight x (hDW hx)]
  simp_rw [div_eq_inv_mul, ν.mean_mul_const, ν.mean_sum]
  rw [Finset.sum_congr rfl hFactor]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
end LocallyRamsey
end

-- LocallyRamsey.Lower.BiasedGroupDraws
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem exists_biased_group_draws (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW : W.Nonempty) (π : FiniteLaw (Finset V))
    {q h m d k b N degreeCap : ℕ} (hq : 0 < q) (hh : 0 < h) (hb : 0 < b)
    {τ γ density δ minSize : ℝ} (hτ : 0 < τ) (hdensity : 0 ≤ density)
    (hγ : 0 ≤ γ) (hdensityγ : 8 * density ≤ γ) (hminSize : 0 < minSize)
    (hSupply : ∀ C : Finset V, C ⊆ W → k ≤ C.card →
      ∃ P : Finset V, P ⊆ C ∧ P.card = b ∧ Gᶜ.IsClique (P : Set V))
    (hDegree : ∀ x ∈ W, ((W.filter (G.Adj x)).card : ℝ) ≤ density * W.card)
    (hSize : minSize ≤ (W.card : ℝ) * τ ^ q / 2)
    (hSig : (((m + 1) ^ d * k * 4 : ℕ) : ℝ) ≤ minSize)
    (hWeight : ∀ x ∈ W, π.mean (fun S => sampleWeight W (fun S x => x ∈ S) S x) = 1)
    (hGood : let L := sampleWeight W (fun (S : Finset V) x => x ∈ S)
      (FiniteLaw.product (fun _ : Fin q => π)).event (fun z =>
        ¬((1 : ℝ) / 2 ≤ intersectionDensity L W z ∧ intersectionDensity L W z ≤ 2 ∧
          ∀ i, τ ≤ sampleDensity W (fun S x => x ∈ S) (z i))) ≤ δ) :
    letI : Nonempty ↥W := hW.to_subtype
    let I := Fin (q * h)
    let groups := (Finset.univ : Finset I).powersetCard q
    letI : Nonempty ↥groups := (Finset.powersetCard_nonempty.mpr (by
      simp only [Finset.card_univ, Fintype.card_fin, I]
      exact Nat.le_mul_of_pos_right q hh)).to_subtype
    let η := FiniteLaw.product (fun _ : I => π)
    let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
    let σ := FiniteLaw.uniform ↥groups
    let L := sampleWeight W (fun (S : Finset V) x => x ∈ S)
    let byPosition (z : I → Finset V) (J : ↥groups) (i : Fin q) :=
      z ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).val
    let Y (z : Fin q → Finset V) := intersectionDensity L W z
    let good (z : I → Finset V) (J : ↥groups) :=
      (1 : ℝ) / 2 ≤ Y (byPosition z J) ∧ Y (byPosition z J) ≤ 2 ∧
      ∀ i, τ ≤ sampleDensity W (fun S x => x ∈ S) (byPosition z J i)
    let C (z : I → Finset V) (J : ↥groups) := W.filter (fun x => ∀ i, x ∈ byPosition z J i)
    ∃ (ν : (I → Finset V) → (Fin m → ↥W) → ↥groups → FiniteLaw (Finset V))
      (draw : (I → Finset V) → (Fin m → ↥W) → ↥groups → Finset V → Finset V)
      (marginal : (I → Finset V) → ↥groups → V → ℝ),
      (∀ z list J S, draw z list J S ⊆ W ∧ Gᶜ.IsClique (draw z list J S : Set V) ∧
        (draw z list J S = ∅ ∨ good z J ∧ (draw z list J S).card = b)) ∧
      (∀ z list J x, (ν z list J).event (fun S => x ∈ draw z list J S) ≤ marginal z J x) ∧
      (∀ z J x, 0 ≤ marginal z J x ∧ marginal z J x ≤ 2 * b / minSize ∧
        (good z J → marginal z J x ≤
          4 * b * (∏ i, L (byPosition z J i) x) / W.card)) ∧
      (∀ z J, ∑ x, marginal z J x ≤ 2 * b) ∧
      (η.staged (fun a => ξ.staged (fun list => σ.staged (ν a list)))).event
        (fun z => draw z.1 z.2.1 z.2.2.1 z.2.2.2 = ∅) ≤
        δ + 4 * Real.exp ((m : ℝ) * density - Real.log 2 * d) ∧
      (η.staged (fun a => ξ.staged (fun list => FiniteLaw.product
        (fun _ : Fin N => σ.staged (ν a list))))).event
        (fun z => ∃ j : Fin m, degreeCap < ((Finset.univ : Finset (Fin N)).filter
          (fun i => ∃ x ∈ draw z.1 z.2.1 (z.2.2 i).1 (z.2.2 i).2, G.Adj (z.2.1 j).val x)).card) ≤
        (m : ℝ) * (Real.exp (-(h * γ) / 2) + Real.exp (2 * (N : ℝ) * γ - Real.log 2 * degreeCap)) ∧
      (∀ z z' list (J : ↥groups), (∀ i ∈ J.val, z i = z' i) →
        ν z list J = ν z' list J ∧ draw z list J = draw z' list J) := by
  let _ : Nonempty ↥W := hW.to_subtype
  intro I groups η ξ σ L byPosition Y good C
  let marginal (z : I → Finset V) (J : ↥groups) (x : V) :=
    if good z J ∧ x ∈ C z J then 2 * (b : ℝ) / (C z J).card else 0
  let _ : Nonempty ↥groups := (Finset.powersetCard_nonempty.mpr (by
    simp only [Finset.card_univ, Fintype.card_fin, I]
    exact Nat.le_mul_of_pos_right q hh)).to_subtype
  have hC (z : I → Finset V) (J : ↥groups) : C z J ⊆ W := Finset.filter_subset _ _
  have hCS (z : I → Finset V) (J : ↥groups) (hg : good z J) : minSize ≤ ((C z J).card : ℝ) :=
    hSize.trans (good_intersection_support W hW (fun S x => x ∈ S) (byPosition z J) hτ hg.2.2 hg.1).1
  have hNe (z : I → Finset V) (J : ↥groups) (hg : good z J) : (C z J).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hminSize.trans_le (hCS z J hg))
  have hNum (z : I → Finset V) (J : ↥groups) (hg : good z J) :
      (m + 1) ^ d * k * 4 ≤ (C z J).card := by exact_mod_cast hSig.trans (hCS z J hg)
  have hG' (J : ↥groups) : η.event (fun z => ¬good z J) ≤ δ := by
    let f (i : Fin q) := ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).val
    have hf : Function.Injective f := Subtype.val_injective.comp
      (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm.injective
    change (FiniteLaw.product (fun _ : I => π)).event (fun z =>
      ¬((1 : ℝ) / 2 ≤ Y (z ∘ f) ∧ Y (z ∘ f) ≤ 2 ∧
        ∀ i, τ ≤ sampleDensity W (fun S x => x ∈ S) ((z ∘ f) i))) ≤ δ
    rw [FiniteLaw.event_injective_projection π f hf (fun z => ¬((1 : ℝ) / 2 ≤ Y z ∧ Y z ≤ 2 ∧
      ∀ i, τ ≤ sampleDensity W (fun S x => x ∈ S) (z i)))]
    exact hGood
  obtain ⟨ν, draw, hD, hMarg, hAdj, hTotal, hEmpty, hLocal⟩ := exists_group_draw_rule G W hW η σ
    hb C good hC hNe hNum hSupply hdensity hDegree hG'
  refine ⟨ν, draw, marginal, ?_, ?_, ?_, ?_, hEmpty, ?_, ?_⟩
  · intro z list J S
    obtain ⟨hs, hi, hb⟩ := hD z list J S
    exact ⟨hs.trans (hC z J), hi, hb⟩
  · intro z list J x
    have hm := hMarg z list J x
    by_cases hx : good z J ∧ x ∈ C z J <;> simpa only [marginal, hx, if_true, if_false] using hm
  · intro z J x
    have hb0 : 0 ≤ 2 * (b : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hn0 : 0 ≤ 2 * (b : ℝ) / minSize := div_nonneg hb0 hminSize.le
    by_cases hx : good z J ∧ x ∈ C z J
    · rw [show marginal z J x = 2 * (b : ℝ) / (C z J).card by simp [marginal, hx]]
      refine ⟨div_nonneg hb0 (Nat.cast_nonneg _),
        div_le_div_of_nonneg_left hb0 hminSize (hCS z J hx.1), fun hg => ?_⟩
      have hP := (good_intersection_support W hW (fun S x => x ∈ S)
        (byPosition z J) hτ hg.2.2 hg.1).2 x hx.2
      have h := mul_le_mul_of_nonneg_left hP hb0
      convert h using 1 <;> dsimp only [L, C] <;> ring
    · rw [show marginal z J x = 0 by simp [marginal, hx]]
      exact ⟨le_rfl, hn0, fun _ => by
        apply div_nonneg _ (Nat.cast_nonneg _)
        refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
        dsimp [L, sampleWeight]
        apply div_nonneg _ (sampleDensity_nonneg _ _ _)
        split <;> norm_num⟩
  · intro z J
    refine le_trans ?_ (hTotal z J)
    apply le_of_eq
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : good z J ∧ x ∈ C z J <;> simp only [marginal, hx, if_true, if_false]
  · let score (z : I → Finset V) (J : ↥groups) (y : ↥W) :=
      if good z J then ((C z J).filter (G.Adj y.val)).card / ((C z J).card : ℝ) else 0
    have hAvg (y : ↥W) : η.event (fun z => γ < σ.mean (fun J => score z J y)) ≤
        Real.exp (-(h * γ) / 2) := by
      let T := W.filter (G.Adj y.val)
      let good' (z : Fin q → Finset V) := (1 : ℝ) / 2 ≤ Y z ∧ Y z ≤ 2 ∧
        ∀ i, τ ≤ sampleDensity W (fun S x => x ∈ S) (z i)
      let inters (z : Fin q → Finset V) := W.filter (fun x => ∀ i, x ∈ z i)
      let X (z : Fin q → Finset V) :=
        if good' z then ((T ∩ inters z).card : ℝ) / (inters z).card else 0
      have hX (z : Fin q → Finset V) : X z ∈ Set.Icc (0 : ℝ) 1 := by
        by_cases hz : good' z
        · rw [show X z = ((T ∩ inters z).card : ℝ) / (inters z).card by simp [X, hz]]
          have hin := (good_intersection_support W hW (fun S x => x ∈ S) z hτ hz.2.2 hz.1).1
          have hpos : (0 : ℝ) < (inters z).card := (by positivity :
            0 < (W.card : ℝ) * τ ^ q / 2).trans_le hin
          exact ⟨by positivity, (div_le_one hpos).mpr
            (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)⟩
        · simp [X, hz, Set.mem_Icc]
      have hXmean : (FiniteLaw.product (fun _ : Fin q => π)).mean X ≤ γ / 4 := by
        refine (mean_good_intersection_fraction W T hW (Finset.filter_subset _ _) π
          (fun S x => x ∈ S) hWeight good' hτ (fun z hz => ⟨hz.1, hz.2.2⟩)).trans ?_
        have hW0 : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
        have h : (T.card : ℝ) / W.card ≤ density := (div_le_iff₀ hW0).mpr (hDegree y.val y.property)
        rw [mul_div_assoc]
        linarith only [h, hdensityγ]
      let Y' (J : Finset I) (ω : I → Finset V) :=
        if hs : True ∧ J.card = q then
          X (fun i => ω ((Finset.equivFinOfCardEq hs.2).symm i).val) else 0
      have hEq (z : I → Finset V) : σ.mean (fun J => score z J y) =
          (∑ J ∈ groups, Y' J z) / groups.card := by
        change (∑ J : ↥groups, (Fintype.card ↥groups : ℝ)⁻¹ * score z J y) = _
        rw [← Finset.mul_sum, inv_mul_eq_div, Fintype.card_coe]
        congr 1
        rw [← Finset.sum_coe_sort groups (fun J => Y' J z)]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        have hj := (Finset.mem_powersetCard.mp J.property).2
        have hc : (C z J).filter (G.Adj y.val) = T ∩ C z J := by
          ext x
          constructor
          · intro hx
            obtain ⟨hxC, hxA⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hC _ _ hxC, hxA⟩, hxC⟩
          · intro hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2,
              (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩
        simp only [Y', true_and, hj, dite_true, score, hc]
        rfl
      simp_rw [hEq]
      exact event_eligible_group_average_gt_le π hh (by simp [I]) (fun _ : Finset I => True) X hX hγ hXmean
    have hAdj' (z : I → Finset V) (list : Fin m → ↥W) (J : ↥groups) (i : Fin m) :
        (ν z list J).event (fun S => ∃ x ∈ draw z list J S, G.Adj (list i).val x) ≤
          2 * score z J (list i) := by
      have ha := hAdj z list J i
      by_cases hg : good z J <;> simpa only [score, hg, ite_true, ite_false] using ha
    have hs := event_many_list_degree_hits (N := N) (degreeCap := degreeCap)
      η ξ σ (fun L i => L i) ν (fun z L J S y => ∃ x ∈ draw z L J S, G.Adj y.val x)
      score hγ hAvg hAdj'
    refine le_trans ?_ hs
    apply FiniteLaw.event_mono
    intro z hz
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, ?_⟩
    convert hj using 2
    ext i
    simp
  · intro z z' list J he
    have hProj : byPosition z J = byPosition z' J := by
      funext i
      exact he _ ((Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp J.property).2).symm i).property
    apply hLocal
    · simp only [C, hProj]
    · simp only [good, hProj]
end LocallyRamsey
end

-- LocallyRamsey.Lower.LocationScales
noncomputable section
open Filter
namespace LocallyRamsey
structure LocationScales (n r w : ℕ) where
  listLength : ℕ
  recorded : ℕ
  degreeCap : ℕ
  regionSize : ℕ
  draws : ℕ
  occupancy : ℕ
  lost : ℕ
  collisionCap : ℕ
  list_pos : 0 < listLength
  records_pos : 0 < recorded
  draws_pos : 0 < draws
  occupancy_pos : 0 < occupancy
  draw_cover : 2 * lowerTestSize r ≤ draws * largeCliqueOrder r
  record_size : (recorded : ℝ) ≤ Real.log (r : ℝ)
  region_upper : regionSize ≤ w
  region_fraction_lower : (w : ℝ) / (r : ℝ) ^ 2 ≤ regionSize
  region_fraction_upper : (regionSize : ℝ) / w ≤ 2 * Real.log (r : ℝ) ^ 6 / (r : ℝ) ^ 2
  region_large : (n : ℝ) ^ (1 / 7 : ℝ) ≤ regionSize
  startLarge : (n : ℝ) ^ (1 / 7 : ℝ) ≤ (w : ℝ) * ((r : ℝ)⁻¹ ^ 10) ^ overlapGroupSize r / 2
  signature_budget :
    let d := ⌊2 * (100 * Real.log (r : ℝ) / r) * (listLength : ℝ)⌋₊
    let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
    (((listLength + 1) ^ d * cutoff * 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 7 : ℝ)
  density_quota : 8 * (100 * Real.log (r : ℝ) / r) ≤ overlapQuota r
  lost_lt : lost < r
  small_collision : (recorded : ℝ) ^ 2 / (r - (lost : ℝ)) ≤ 1 / 2
  small_common : (listLength : ℝ) * ((degreeCap : ℝ) / (r - (lost : ℝ))) ^ recorded <
    ((regionSize : ℝ) / w) * listLength / 4
  half_clique : (r : ℝ) / 2 + 1 + recorded * ((collisionCap : ℝ) + 1) +
    2 * draws * overlapQuota r ≤ r
  draws_lower : 4 * r * samplingRatio r ≤ draws
  draws_upper : (draws : ℝ) ≤ 5 * r * samplingRatio r
  drawR : (draws : ℝ) ≤ (r : ℝ) ^ 2
  err :
    let R : ℝ := r
    let u := Real.log R
    let b := largeCliqueOrder r
    let q := overlapGroupSize r
    let h := overlapBlockCount r
    let γ := overlapQuota r
    let d := ⌊2 * (100 * u / R) * (listLength : ℝ)⌋₊
    2 * (1 / 100 + 4 * Real.exp ((listLength : ℝ) * (100 * u / R) - Real.log 2 * d)) +
      (draws : ℝ) ^ 2 * (b * (2 * b / (n : ℝ) ^ (1 / 7 : ℝ))) +
      (listLength : ℝ) * (Real.exp (-(h * γ) / 2) +
        Real.exp (2 * draws * γ - Real.log 2 * degreeCap)) +
      ((q * h : ℕ) : ℝ) * Real.exp ((draws : ℝ) * ((q : ℝ) / ((q * h : ℕ) : ℝ)) - Real.log 2 * occupancy) +
      (draws : ℝ) ^ r * Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / ((q * h : ℕ) : ℝ)) *
        ((R * q) / occupancy) * R - ((lost * (collisionCap + 1) : ℕ) : ℝ) / (2 * occupancy)) +
      Real.exp (-(((regionSize : ℝ) / w) * listLength) / 8) * ((draws : ℝ) * (2 * b)) ^ recorded ≤
        1 / 5
theorem eventually_log_pow_le_target (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.log (target n : ℝ) ^ k ≤ (target n : ℝ) := by
  have hr : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [hr.eventually_gt_atTop 1,
    hr.eventually (isLittleO_log_rpow_rpow_atTop k (by norm_num : (0 : ℝ) < 1)).eventuallyLE] with n h hn
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg (target n)),
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h.le) k)] using hn
theorem location_errors_small {R u Wn b p m N q h γ d dSig c rLoss cap s : ℝ} {r records : ℕ}
    (hR : R = r) (hs : s = records)
    (hR0 : 0 < R) (hu : 10000 ≤ u) (hLog : u = Real.log R)
    (hRbig : u ^ 100 ≤ R) (hWn : R ^ 20 ≤ Wn)
    (hparams : 0 ≤ b ∧ b ≤ R ^ 2 ∧ 0 ≤ N ∧ N ≤ R ^ 2 ∧ 0 ≤ m ∧ m ≤ R ^ 2 ∧
      0 < q ∧ 0 < h ∧ q * h ≤ R ∧ 0 < d ∧ 0 ≤ s ∧ s ≤ u)
    (hRec : s ≤ u / 5000)
    (hSig : dSig ≥ 2 * m * (100 * u / R) - 1)
    (hm : R ^ 2 / (2 * u ^ 4) ≤ m)
    (hγh : u ^ 10 ≤ h * γ)
    (hγN : N * γ ≤ 5 * R / u ^ 8)
    (hcap : R / (2 * u ^ 4) ≤ c)
    (hd : 2 * N / h ≤ d)
    (hdlo : 4 * R / u ^ 18 ≤ d)
    (hdhi : d ≤ 12 * R / u ^ 18)
    (hq : q / h ≤ 2 / u ^ 6)
    (hLoss : R ^ 2 / u ^ 5 ≤ rLoss * (cap + 1))
    (hp : u ^ 6 / R ^ 2 ≤ p)
    (hS : 0 ≤ p) :
    2 * (1 / 100 + 4 * Real.exp (m * (100 * u / R) - Real.log 2 * dSig)) +
      N ^ 2 * (b * (2 * b / Wn)) +
      m * (Real.exp (-(h * γ) / 2) + Real.exp (2 * N * γ - Real.log 2 * c)) +
      (q * h) * Real.exp (N * (q / (q * h)) - Real.log 2 * d) +
      N ^ r * Real.exp ((Real.exp 1 - 1) * (q / (q * h)) *
        ((R * q) / d) * R - (rLoss * (cap + 1)) / (2 * d)) +
      Real.exp (-(p * m) / 8) * (N * (2 * b)) ^ records ≤ 1 / 5 := by
  obtain ⟨hb0, hb, hN0, hN, hm0, hmU, hq0, hh0, hqh, hd0, hs0, hsU⟩ := hparams
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huP (j : ℕ) (hj : j ≤ 100) : u ^ j ≤ R :=
    (pow_le_pow_right₀ hu1 hj).trans hRbig
  have hR1 : 10000 ≤ R := hu.trans (by simpa only [pow_one] using huP 1 (by decide))
  have hExp (k : ℕ) : Real.exp (-((k : ℝ) * u)) = (R ^ k)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, hLog, Real.exp_log hR0]
  have hExp4 : Real.exp (-(4 * u)) = (R ^ 4)⁻¹ := hExp 4
  have hLog2 : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hExp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hRlog : Real.exp u = R := hLog ▸ Real.exp_log hR0
  have hProd (j k : ℕ) (hj : j + k ≤ 100) : u ^ j ≤ R / u ^ k := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact huP _ hj
  have hSigLarge : 50 * u ^ 3 ≤ m * (100 * u / R) := by
    have hp := mul_le_mul_of_nonneg_right hm (show 0 ≤ 100 * u / R by positivity)
    have he : (R ^ 2 / (2 * u ^ 4)) * (100 * u / R) = 50 * (R / u ^ 3) := by field_simp; ring
    rw [he] at hp
    exact (mul_le_mul_of_nonneg_left (hProd 3 3 (by decide)) (by norm_num : (0 : ℝ) ≤ 50)).trans hp
  have hSigPos : 0 ≤ dSig := by
    have h3 : u ≤ u ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 3 by decide)
    linarith only [h3, hu, hSig, hSigLarge]
  have hExpSig : m * (100 * u / R) - Real.log 2 * dSig ≤ -(4 * u) := by
    have hmul := mul_le_mul_of_nonneg_right hLog2 hSigPos
    have h3 : u ≤ u ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 3 by decide)
    linarith only [hSig, hSigLarge, hmul, h3, hu]
  have hExpDegree1 : -(h * γ) / 2 ≤ -(4 * u) := by
    have h0 : 8 * u ≤ u ^ 10 := by
      have hh : (8 : ℝ) ≤ u ^ 9 := (by linarith : 8 ≤ u).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 9 by decide))
      nlinarith only [mul_le_mul_of_nonneg_right hh hu0.le]
    linarith only [hγh, h0]
  have hExpDegree2 : 2 * N * γ - Real.log 2 * c ≤ -(4 * u) := by
    have hT : 10 * R / u ^ 8 ≤ R / (16 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 160 ≤ u ^ 4 := (by linarith : 160 ≤ u).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 4 by decide))
      calc
        _ = (160 : ℝ) * (R * u ^ 4) := by ring
        _ ≤ u ^ 4 * (R * u ^ 4) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by ring
    have hc0 : 0 ≤ c := (by positivity : 0 ≤ R / (2 * u ^ 4)).trans hcap
    have hlead := mul_le_mul_of_nonneg_right hLog2 hc0
    have hlow := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 5 / 8)
    rw [show (5 / 8 : ℝ) * (R / (2 * u ^ 4)) = 5 * (R / (16 * u ^ 4)) by ring] at hlow
    have huPow := hProd 5 4 (by decide)
    have hU : 16 * u ≤ u ^ 5 := by
      have hh : (16 : ℝ) ≤ u ^ 4 := (by linarith : 16 ≤ u).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 4 by decide))
      nlinarith only [mul_le_mul_of_nonneg_right hh hu0.le]
    rw [show R / (16 * u ^ 4) = (R / u ^ 4) / 16 by ring] at hT hlow
    rw [show 5 * R / u ^ 8 = 5 * (R / u ^ 8) by ring] at hγN
    rw [show 10 * R / u ^ 8 = 10 * (R / u ^ 8) by ring] at hT
    nlinarith only [hlead, hlow, hT, hγN, huPow, hU]
  have hqdiv : q / (q * h) = 1 / h := by field_simp
  have hExpOccupancy : N * (q / (q * h)) - Real.log 2 * d ≤ -(4 * u) := by
    rw [hqdiv]
    have hLogMul := mul_le_mul_of_nonneg_right hLog2 hd0.le
    have hPow := hProd 2 18 (by decide)
    have hU : 8 * u ≤ u ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right (show 8 ≤ u by linarith) hu0.le]
    rw [show N * (1 / h) = N / h by ring]
    rw [show 2 * N / h = 2 * (N / h) by ring] at hd
    rw [show 4 * R / u ^ 18 = 4 * (R / u ^ 18) by ring] at hdlo
    linarith only [hLogMul, hd, hdlo, hPow, hU]
  have hPairBound : (Real.exp 1 - 1) * (q / (q * h)) * (R * q / d) * R -
      rLoss * (cap + 1) / (2 * d) ≤ -(R * (2 * u + 4)) := by
    have hpositive : 0 ≤ Real.exp 1 - 1 :=
      sub_nonneg.mpr (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
    rw [hqdiv]
    have hEq : (Real.exp 1 - 1) * (1 / h) * (R * q / d) * R =
        (Real.exp 1 - 1) * (q / h) * (R ^ 2 / d) := by field_simp <;> ring
    rw [hEq]
    have hGt : (Real.exp 1 - 1) * (q / h) * (R ^ 2 / d) ≤ 4 * R ^ 2 / u ^ 6 / d := by
      have ha := mul_le_mul (show Real.exp 1 - 1 ≤ 2 by linarith) hq
        (by positivity : 0 ≤ q / h) (by norm_num : (0 : ℝ) ≤ 2)
      exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ R ^ 2 / d)).trans_eq (by ring)
    have hLt := div_le_div_of_nonneg_right hLoss (by positivity : 0 ≤ 2 * d)
    have he : 4 * R ^ 2 / u ^ 6 / d ≤ (R ^ 2 / u ^ 5) / (4 * d) := by
      apply (div_le_div_iff₀ hd0 (by positivity : 0 < 4 * d)).mpr
      have hu16 : (16 : ℝ) ≤ u := by linarith
      have hU := div_le_div_of_nonneg_left (sq_nonneg R) (by positivity : 0 < 16 * u ^ 5)
        (show 16 * u ^ 5 ≤ u ^ 6 by
          nlinarith only [mul_le_mul_of_nonneg_right hu16 (show 0 ≤ u ^ 5 by positivity)])
      exact (show 4 * R ^ 2 / u ^ 6 * (4 * d) = (R ^ 2 / u ^ 6) * (16 * d) by ring).le.trans
        ((mul_le_mul_of_nonneg_right hU (show 0 ≤ 16 * d by positivity)).trans_eq (by ring))
    have hA : R * (2 * u + 4) ≤ (R ^ 2 / u ^ 5) / (4 * d) := by
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 4 * d)
        (mul_le_mul_of_nonneg_left hdhi (by norm_num : (0 : ℝ) ≤ 4)))
      have hx : (96 * u + 192 : ℝ) ≤ u ^ 13 := by
        have h13 : u ^ 2 ≤ u ^ 13 := pow_le_pow_right₀ hu1 (by decide)
        nlinarith only [h13, mul_le_mul_of_nonneg_right (show 1000 ≤ u by linarith) hu0.le, hu]
      rw [show R ^ 2 / u ^ 5 / (4 * (12 * R / u ^ 18)) = R * (u ^ 13 / 48) by field_simp <;> ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hx]) hR0.le
    linarith only [hGt, hLt, he, hA,
      show R ^ 2 / u ^ 5 / (2 * d) = 2 * (R ^ 2 / u ^ 5 / (4 * d)) by ring]
  have hPair : N ^ r * Real.exp ((Real.exp 1 - 1) * (q / (q * h)) *
      ((R * q) / d) * R - (rLoss * (cap + 1)) / (2 * d)) ≤ (R ^ 4)⁻¹ := by
    have hPow : N ^ r ≤ Real.exp (2 * R * u) := by
      refine (pow_le_pow_left₀ hN0 hN r).trans_eq ?_
      rw [← hRlog, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hRlog, ← hR]
      congr 1
      ring
    refine (mul_le_mul hPow (Real.exp_le_exp.mpr hPairBound) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← hExp 4]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hR1, huP 1 (by decide)]
  have hCommon : Real.exp (-(p * m) / 8) * (N * (2 * b)) ^ records ≤ (R ^ 4)⁻¹ := by
    have hpm : u ^ 2 / 2 ≤ p * m := by
      have hprod := mul_le_mul hp hm (by positivity : 0 ≤ R ^ 2 / (2 * u ^ 4)) hS
      rwa [show u ^ 6 / R ^ 2 * (R ^ 2 / (2 * u ^ 4)) = u ^ 2 / 2 by field_simp <;> ring] at hprod
    have hbN : N * (2 * b) ≤ R ^ 5 := by
      have hm := mul_le_mul hN (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
        (mul_nonneg (by norm_num) hb0) (by positivity : 0 ≤ R ^ 2)
      exact hm.trans (by
        have h := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) (show 0 ≤ R ^ 4 by positivity)
        nlinarith only [h])
    have hPow : (N * (2 * b)) ^ records ≤ Real.exp (5 * u * s) := by
      refine (pow_le_pow_left₀ (by positivity) hbN records).trans_eq ?_
      rw [← hRlog, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← hs]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left hPow (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← hExp 4]
    apply Real.exp_le_exp.mpr
    have hS' := mul_le_mul_of_nonneg_left hRec (show 0 ≤ 5 * u by positivity)
    have hU := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ u from hu) hu0.le
    nlinarith only [hpm, hS', hU, hu]
  have hSmall4 : (R ^ 4)⁻¹ ≤ 1 / 1000 := by
    rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact (by linarith : (1000 : ℝ) ≤ R).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ R) (show 1 ≤ 4 by decide))
  have hErrPair : N ^ 2 * (b * (2 * b / Wn)) ≤ 1 / 1000 := by
    have hWpos : 0 < Wn := (by positivity : 0 < R ^ 20).trans_le hWn
    have hp : N ^ 2 * (b * (2 * b / Wn)) ≤ 2 * R ^ 8 / Wn := by
      have hm := mul_le_mul (pow_le_pow_left₀ hN0 hN 2)
        (mul_le_mul hb (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hWpos.le)
          (by positivity : 0 ≤ 2 * b / Wn) (by positivity : 0 ≤ R ^ 2))
          (by positivity : 0 ≤ b * (2 * b / Wn)) (by positivity : 0 ≤ (R ^ 2) ^ 2)
      exact hm.trans_eq (by ring)
    refine hp.trans ?_
    rw [div_le_iff₀ hWpos]
    have hR12 : (2000 : ℝ) ≤ R ^ 12 := (by linarith : (2000 : ℝ) ≤ R).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ R) (show 1 ≤ 12 by decide))
    have h := mul_le_mul_of_nonneg_right hR12 (show 0 ≤ R ^ 8 by positivity)
    nlinarith only [hWn, h, show R ^ 12 * R ^ 8 = R ^ 20 by rw [← pow_add]]
  have hErrDegree : m * (Real.exp (-(h * γ) / 2) + Real.exp (2 * N * γ - Real.log 2 * c)) ≤ 1 / 1000 := by
    have hmE := mul_le_mul hmU (add_le_add (Real.exp_le_exp.mpr hExpDegree1)
      (Real.exp_le_exp.mpr hExpDegree2)) (by positivity) (by positivity : 0 ≤ R ^ 2)
    rw [hExp4] at hmE
    refine hmE.trans ?_
    rw [show R ^ 2 * ((R ^ 4)⁻¹ + (R ^ 4)⁻¹) = 2 / R ^ 2 by field_simp <;> ring]
    rw [div_le_iff₀ (by positivity : 0 < R ^ 2)]
    nlinarith only [hR1, sq_nonneg (R - 10000)]
  have hErrOccupancy : (q * h) * Real.exp (N * (q / (q * h)) - Real.log 2 * d) ≤ 1 / 1000 := by
    refine (mul_le_mul hqh (Real.exp_le_exp.mpr hExpOccupancy) (Real.exp_pos _).le hR0.le).trans ?_
    rw [hExp4, show R * (R ^ 4)⁻¹ = 1 / R ^ 3 by field_simp]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact (by linarith : (1000 : ℝ) ≤ R).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ R) (show 1 ≤ 3 by decide))
  have hSigErr := (Real.exp_le_exp.mpr hExpSig).trans_eq hExp4
  linarith only [hSigErr, hSmall4, hErrPair, hErrDegree, hErrOccupancy, hPair, hCommon]
set_option maxHeartbeats 1200000 in
theorem eventually_location_scales :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, (n : ℝ) ^ (1 / 6 : ℝ) ≤ w →
      Nonempty (LocationScales n (target n) w) := by
  have rn : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have un := Real.tendsto_log_atTop.comp rn
  have nn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), rn.eventually_ge_atTop 200000,
    un.eventually_ge_atTop 10000, (Real.tendsto_log_atTop.comp un).eventually_ge_atTop 10000,
    eventually_log_pow_le_target 100, sampling_ratio_bounds, overlap_sampling_parameter_bounds,
    overlap_group_size_products, eventually_target_pow_le_graph_rpow 20 (by norm_num : (0 : ℝ) < 1 / 7),
    eventually_target_pow_le_graph_rpow 2 (by norm_num : (0 : ℝ) < 1 / 42),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7 - (1 / 40 + 1 / 1000))).comp nn).eventually_ge_atTop 8,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 84)).comp nn).eventually_ge_atTop 2]
    with n hn hr hu hlu hRBig ha hO hQ hn20 hn2 hnS hnB
  intro w hW
  let r := target n
  let R : ℝ := r
  let u := Real.log R
  let a := samplingRatio r
  let M := lowerTestSize r
  let b := largeCliqueOrder r
  let q := overlapGroupSize r
  let h := overlapBlockCount r
  let γ := overlapQuota r
  have hR0 : 0 < R := by change 200000 ≤ R at hr; linarith
  have hR1 : 1 ≤ R := by change 200000 ≤ R at hr; linarith
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  change (10000 : ℝ) ≤ u at hu
  have hu1 : 1 ≤ u := by linarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn
  have hw0 : 0 < (w : ℝ) := (by positivity : 0 < (n : ℝ) ^ (1 / 6 : ℝ)).trans_le hW
  have huP (j : ℕ) (hj : j ≤ 100) : u ^ j ≤ R :=
    (pow_le_pow_right₀ hu1 hj).trans hRBig
  have hprod (j k : ℕ) (hj : j + k ≤ 100) : u ^ j ≤ R / u ^ k := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact huP _ hj
  have hlarge (j : ℕ) (hj : 1 ≤ j) : u ≤ u ^ j := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu1 hj)
  have hf (x : ℝ) (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one x, hx]
  have hceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hx), hx]
  have hA2 : a ^ 2 ≤ R := ha.2.trans (div_le_self hR0.le (one_le_pow₀ hu1))
  have hAs : a ≤ Real.sqrt R := le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hR0.le]; exact hA2)
  have hW7 : (n : ℝ) ^ (1 / 7 : ℝ) ≤ w :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hW
  have hw20 : R ^ 20 ≤ (w : ℝ) := hn20.trans hW7
  have hw2 : R ^ 2 ≤ (w : ℝ) := (pow_le_pow_right₀ hR1 (show 2 ≤ 20 by decide)).trans hw20
  have hbU : (b : ℝ) ≤ R ^ 2 := by
    have hf : (b : ℝ) ≤ R ^ 2 / (24000 * u) := Nat.floor_le (by positivity)
    exact hf.trans (div_le_self (by positivity) (by linarith))
  have hb0 : 0 < b := by
    by_contra! h
    have hz : b = 0 := Nat.eq_zero_of_le_zero h
    have ha' : 1 ≤ (M : ℝ) / (R * b) := ha.1
    rw [hz, Nat.cast_zero, mul_zero, div_zero] at ha'
    norm_num at ha'
  have hrlog : R / 4 ≤ Real.log (n : ℝ) := by
    have h1 := target_log_relation hn
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ R - 1 by linarith)
    change (R - 1) * Real.log 2 ≤ Real.log (n : ℝ) at h1
    change (200000 : ℝ) ≤ R at hr
    linarith only [h1, h2, hr]
  obtain ⟨hD, hγ0, hq2, hh0, _, _, hqγ, hhγ, hDγ, hqh⟩ := hO
  change 2 ≤ q at hq2
  change 0 < h at hh0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hhP : (0 : ℝ) < h := by exact_mod_cast hh0
  have hγ0' : 0 < γ := hγ0
  obtain ⟨_, hhUpper, hqSquare, hqhR, hqu⟩ := hQ
  have hhLower : a * u ^ 18 ≤ (h : ℝ) := Nat.le_ceil _
  let m := ⌊R ^ 2 / u ^ 4⌋₊
  let s := ⌈u / 10000⌉₊
  let c := ⌊R / u ^ 4⌋₊
  let B := ⌈u ^ 6 * (w : ℝ) / R ^ 2⌉₊
  let N := ⌈4 * R * a⌉₊
  let d := ⌈2 * (N : ℝ) / h⌉₊
  let lost := ⌈R / u ^ 2⌉₊
  let cap := ⌊R / u ^ 3⌋₊
  have hc0 : 2 ≤ R / u ^ 4 :=
    (by linarith : (2 : ℝ) ≤ u).trans (by simpa only [pow_one] using (hprod 1 4 (by decide)))
  have hm0 : 2 ≤ R ^ 2 / u ^ 4 := hc0.trans
    (div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hR1 hR0.le] : R ≤ R ^ 2)
      (by positivity))
  have hmL : R ^ 2 / (2 * u ^ 4) ≤ (m : ℝ) := by
    rw [show R ^ 2 / (2 * u ^ 4) = R ^ 2 / u ^ 4 / 2 by ring]
    exact hf _ hm0
  have hmU : (m : ℝ) ≤ R ^ 2 / u ^ 4 := Nat.floor_le (by positivity)
  have hmP : (0 : ℝ) < m := (by positivity : 0 < R ^ 2 / (2 * u ^ 4)).trans_le hmL
  have hcL : R / (2 * u ^ 4) ≤ (c : ℝ) := by
    rw [show R / (2 * u ^ 4) = R / u ^ 4 / 2 by ring]
    exact hf _ hc0
  have hcU : (c : ℝ) ≤ R / u ^ 4 := Nat.floor_le (by positivity)
  have hsL : u / 10000 ≤ (s : ℝ) := Nat.le_ceil _
  have hsU : (s : ℝ) ≤ u / 5000 := by
    have h1 : 1 ≤ u / 10000 := by change 10000 ≤ u at hu; linarith
    have h2 := hceil _ h1
    linarith only [h2]
  have hNL : 4 * R * a ≤ (N : ℝ) := Nat.le_ceil _
  have hNU : (N : ℝ) ≤ 5 * R * a := by
    have h1 := mul_le_mul_of_nonneg_left ha.1 hR0.le
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * R * a by positivity)
    linarith only [h1, h2, hr]
  have hNP : (0 : ℝ) < N := (by positivity : 0 < 4 * R * a).trans_le hNL
  have hNR : (N : ℝ) ≤ R ^ 2 := by
    have he : 5 * a ≤ R := by
      have hs : 5 ≤ Real.sqrt R := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt hR0.le]
        linarith
      have hx := mul_le_mul hs hAs ha0.le (by positivity : 0 ≤ Real.sqrt R)
      rwa [← pow_two, Real.sq_sqrt hR0.le] at hx
    exact hNU.trans (by nlinarith only [mul_le_mul_of_nonneg_left he hR0.le])
  have hNγ : (N : ℝ) * γ ≤ 5 * R / u ^ 8 :=
    (mul_le_mul_of_nonneg_right hNU hγ0'.le).trans_eq (by
      change 5 * R * a * (1 / (a * u ^ 8)) = _
      field_simp)
  have hdL : 2 * (N : ℝ) / h ≤ (d : ℝ) := Nat.le_ceil _
  have hd0 : 4 * R / u ^ 18 ≤ 2 * (N : ℝ) / h := by
    have hb : h ≤ 2 * a * u ^ 18 := hhUpper
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
      hhP hb)
    rw [le_div_iff₀ (by positivity : 0 < 2 * a * u ^ 18)]
    rw [show 4 * R / u ^ 18 * (2 * a * u ^ 18) = 2 * (4 * R * a) by field_simp <;> ring]
    linarith only [hNL]
  have hdU : (d : ℝ) ≤ 12 * R / u ^ 18 := by
    have hb : 2 * (N : ℝ) / h ≤ 10 * R / u ^ 18 := by
      refine le_trans ?_ (by rfl : (10 * R / u ^ 18 : ℝ) ≤ _)
      rw [div_le_div_iff₀ hhP (by positivity)]
      have hx := mul_le_mul_of_nonneg_left hhLower (show 0 ≤ 10 * R by positivity)
      have hy := mul_le_mul_of_nonneg_right hNU (show 0 ≤ u ^ 18 by positivity)
      nlinarith only [hx, hy]
    have hs := Nat.ceil_lt_add_one (show 0 ≤ 2 * (N : ℝ) / h by positivity)
    have hlarge := hprod 1 18 (by decide)
    rw [show 10 * R / u ^ 18 = 10 * (R / u ^ 18) by ring] at hb
    rw [show 12 * R / u ^ 18 = 12 * (R / u ^ 18) by ring]
    linarith only [hb, hs, hlarge, hu1]
  have hdP : (0 : ℝ) < d := (by positivity : 0 < 2 * (N : ℝ) / h).trans_le hdL
  have hLost : (lost : ℝ) ≤ R / 2 := by
    have h0 : u ≤ R / u ^ 2 := by simpa only [pow_one] using (hprod 1 2 (by decide))
    have hl := hceil (R / u ^ 2) (hu1.trans h0)
    refine hl.trans ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [show 2 * (R / u ^ 2) * 2 = 4 * R / u ^ 2 by ring,
      div_le_iff₀ (by positivity : 0 < u ^ 2)]
    have he : (4 : ℝ) ≤ u ^ 2 := (by change 10000 ≤ u at hu; linarith : 4 ≤ u).trans (hlarge 2 (by decide))
    nlinarith only [mul_le_mul_of_nonneg_right he hR0.le]
  have hLost' : lost < r := by
    have hh : (lost : ℝ) < (r : ℝ) := hLost.trans_lt (by linarith : R / 2 < R)
    exact_mod_cast hh
  have hcap : (cap : ℝ) + 1 ≤ 2 * (R / u ^ 3) := by
    have hh := Nat.floor_le (show 0 ≤ R / u ^ 3 by positivity)
    have h := hprod 1 3 (by decide)
    linarith only [hh, h, hu1]
  have hLossProd : R ^ 2 / u ^ 5 ≤ (lost : ℝ) * ((cap : ℝ) + 1) := by
    apply le_trans _ (mul_le_mul (Nat.le_ceil (R / u ^ 2)) (Nat.lt_floor_add_one (R / u ^ 3)).le
      (by positivity : 0 ≤ R / u ^ 3) (Nat.cast_nonneg lost))
    ring_nf
    exact le_rfl
  have hBbase : 1 ≤ u ^ 6 * (w : ℝ) / R ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul, one_mul] using hw2.trans
      (le_mul_of_one_le_left (Nat.cast_nonneg w) (one_le_pow₀ hu1 : 1 ≤ u ^ 6))
  have hBL : u ^ 6 / R ^ 2 ≤ (B : ℝ) / w := by
    rw [le_div_iff₀ hw0, show u ^ 6 / R ^ 2 * w = u ^ 6 * (w : ℝ) / R ^ 2 by ring]
    exact Nat.le_ceil _
  have hBU : (B : ℝ) / w ≤ 2 * u ^ 6 / R ^ 2 := by
    rw [div_le_iff₀ hw0, show 2 * u ^ 6 / R ^ 2 * w = 2 * (u ^ 6 * (w : ℝ) / R ^ 2) by ring]
    exact hceil _ hBbase
  have hBsub : B ≤ w := by
    have h1 : 2 * u ^ 6 / R ^ 2 ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      have h := huP 6 (by decide)
      nlinarith only [h, mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) hR0.le]
    exact_mod_cast (div_le_one hw0).mp (hBU.trans h1)
  have hBfrac : (w : ℝ) / R ^ 2 ≤ B := by
    refine le_trans ?_ (Nat.le_ceil _)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg w)
      (one_le_pow₀ hu1)) (by positivity)
  have hB7 : (n : ℝ) ^ (1 / 7 : ℝ) ≤ B := by
    have hn52 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ))
      (by positivity : 0 < R ^ 2) hn2
    rw [← Real.rpow_sub hn0, show (1 / 6 - 1 / 42 : ℝ) = 1 / 7 by norm_num] at hn52
    exact hn52.trans ((div_le_div_of_nonneg_right hW (by positivity)).trans hBfrac)
  have hStart : (n : ℝ) ^ (1 / 7 : ℝ) ≤ w * (R⁻¹ ^ 10) ^ q / 2 := by
    have hA : ((n : ℝ) ^ (-(1 / 84) : ℝ)) ≤ (R⁻¹ ^ 10) ^ q := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < R⁻¹ ^ 10),
        Real.rpow_def_of_pos hn0, Real.exp_le_exp, Real.log_pow, Real.log_inv]
      change Real.log (n : ℝ) * (-(1 / 84)) ≤ (10 : ℝ) * (-u) * q
      change (q : ℝ) * u ≤ R / 10000 at hqu
      nlinarith only [hrlog, hqu, hR0]
    have hp := mul_le_mul hW hA (Real.rpow_nonneg hn0.le _) (Nat.cast_nonneg w)
    rw [← Real.rpow_add hn0, show (1 / 6 + -(1 / 84) : ℝ) = 1 / 7 + 1 / 84 by norm_num,
      Real.rpow_add hn0] at hp
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((mul_le_mul_of_nonneg_left hnB (Real.rpow_nonneg hn0.le _)).trans hp)
  have hSigBudget :
      let dSig := ⌊2 * (100 * u / R) * (m : ℝ)⌋₊
      let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
      (((m + 1) ^ dSig * cutoff * 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 7 : ℝ) := by
    intro dSig cutoff
    have h100 : (100 : ℝ) ≤ (r : ℝ) := by change 100 ≤ R; linarith
    have hs : (((m + 1) ^ dSig : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      initial_signature_count_le hn (by exact_mod_cast h100) hu hrlog hmU
    have hC : (cutoff : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 40 : ℝ) :=
      hceil _ (Real.one_le_rpow hn1 (by norm_num))
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs hC (Nat.cast_nonneg _) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    rw [show (n : ℝ) ^ (1 / 7 : ℝ) = (n : ℝ) ^ (1 / 40 + 1 / 1000 : ℝ) *
          (n : ℝ) ^ (1 / 7 - (1 / 40 + 1 / 1000) : ℝ) by rw [← Real.rpow_add hn0, add_sub_cancel]]
    rw [Real.rpow_add hn0]
    change (8 : ℝ) ≤ (n : ℝ) ^ (1 / 7 - (1 / 40 + 1 / 1000) : ℝ) at hnS
    have hh := mul_le_mul_of_nonneg_left hnS
      (show 0 ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) by positivity)
    nlinarith only [hh]
  have hDensity : 8 * (100 * u / R) ≤ γ := by
    change 8 * (100 * u / R) ≤ 1 / (a * u ^ 8)
    rw [show 8 * (100 * u / R) = 800 * u / R by ring, div_le_div_iff₀ hR0 (by positivity), one_mul]
    have huS : 800 * u ^ 9 ≤ Real.sqrt R := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hR0.le]
      have hbig : (640000 : ℝ) ≤ u ^ 2 := by
        change 10000 ≤ u at hu
        nlinarith only [hu, sq_nonneg (u - 10000)]
      exact (show (800 * u ^ 9) ^ 2 ≤ u ^ 20 by
        nlinarith only [mul_le_mul_of_nonneg_right hbig (show 0 ≤ u ^ 18 by positivity)]).trans
        (huP 20 (by decide))
    have hx := mul_le_mul huS hAs ha0.le (Real.sqrt_nonneg R)
    rw [← pow_two, Real.sq_sqrt hR0.le] at hx
    nlinarith only [hx]
  have hC' : (s : ℝ) ^ 2 / (R - (lost : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < R - (lost : ℝ))).mpr
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg s) (hsU.trans (by linarith : u / 5000 ≤ u)) 2
    have he : 4 * u ^ 2 ≤ R := by
      have hh := mul_le_mul_of_nonneg_right (show 4 ≤ u by linarith) (show 0 ≤ u ^ 2 by positivity)
      exact (show 4 * u ^ 2 ≤ u ^ 3 by nlinarith only [hh]).trans (huP _ (by decide))
    linarith only [hh, he, hLost]
  have hSmall : (m : ℝ) * ((c : ℝ) / (R - (lost : ℝ))) ^ s < ((B : ℝ) / w) * m / 4 := by
    have hRat : (c : ℝ) / (R - (lost : ℝ)) ≤ u⁻¹ ^ 3 := by
      refine (div_le_div_of_nonneg_right hcU (by linarith : 0 ≤ R - (lost : ℝ))).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ R / u ^ 4)
        (by positivity : 0 < R / 2) (by linarith : R / 2 ≤ R - (lost : ℝ))).trans ?_
      rw [show R / u ^ 4 / (R / 2) = 2 / u ^ 4 by field_simp <;> ring,
        inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ u by linarith) (show 0 ≤ u ^ 3 by positivity)]
    have hpow := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg c)
      (show 0 ≤ R - (lost : ℝ) by linarith)) hRat s
    have hExp : (u⁻¹ ^ 3) ^ s ≤ R⁻¹ ^ 3 := by
      rw [show (u⁻¹ ^ 3) ^ s = Real.exp (Real.log (u⁻¹ ^ 3) * s) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < u⁻¹ ^ 3)],
        show R⁻¹ ^ 3 = Real.exp (Real.log R⁻¹ * (3 : ℝ)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < R⁻¹)]
          norm_num,
        Real.exp_le_exp, Real.log_pow, Real.log_inv, Real.log_inv]
      have hMul := mul_le_mul hsL (show (10000 : ℝ) ≤ Real.log u from hlu)
        (by norm_num : (0 : ℝ) ≤ 10000) (Nat.cast_nonneg s)
      change (3 : ℝ) * (-Real.log u) * (s : ℝ) ≤ -u * 3
      nlinarith only [hMul]
    have h4 : R⁻¹ ^ 3 < (B : ℝ) / w / 4 := by
      refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hBL (by norm_num))
      rw [inv_pow, inv_eq_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : (4 : ℝ) < R := by linarith
      have hp := mul_lt_mul_of_pos_right (h1.trans_le (le_mul_of_one_le_right hR0.le (one_le_pow₀ hu1 : 1 ≤ u ^ 6)))
        (show 0 < R ^ 2 by positivity)
      nlinarith only [hp]
    have hlt := mul_lt_mul_of_pos_left (hpow.trans_lt (hExp.trans_lt h4)) hmP
    nlinarith only [hlt]
  have hBudget : R / 2 + 1 + (s : ℝ) * ((cap : ℝ) + 1) + 2 * (N : ℝ) * γ ≤ R := by
    have hsCap := mul_le_mul (hsU.trans (by linarith : u / 5000 ≤ u)) hcap
      (by positivity : 0 ≤ (cap : ℝ) + 1) hu0.le
    rw [show u * (2 * (R / u ^ 3)) = 2 * R / u ^ 2 by field_simp <;> ring] at hsCap
    have h1 : 2 * R / u ^ 2 ≤ R / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      have h := mul_le_mul_of_nonneg_right
        ((by linarith : (16 : ℝ) ≤ u).trans (hlarge 2 (by decide))) hR0.le
      nlinarith only [h]
    have h2 : 5 * R / u ^ 8 ≤ R / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have h := mul_le_mul_of_nonneg_right
        ((by linarith : (80 : ℝ) ≤ u).trans (hlarge 8 (by decide))) hR0.le
      nlinarith only [h]
    nlinarith only [hsCap, hNγ, h1, h2, hr]
  refine ⟨⟨m, s, c, B, N, d, lost, cap, by exact_mod_cast hmP,
    by exact_mod_cast ((by positivity : 0 < u / 10000).trans_le hsL),
    by exact_mod_cast hNP, by exact_mod_cast hdP, ?_, hsU.trans (by linarith), hBsub, hBfrac,
    hBU, hB7, hStart, hSigBudget, hDensity, hLost', hC', hSmall, hBudget, hNL, hNU, hNR, ?_⟩⟩
  · have haM : R * a * (b : ℝ) = M := by
      change R * ((M : ℝ) / (R * b)) * b = M
      field_simp
    have hx := mul_le_mul_of_nonneg_right hNL (Nat.cast_nonneg b)
    have hxx : (2 : ℝ) * M ≤ (N : ℝ) * b := by nlinarith only [hx, haM, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    change 2 * M ≤ N * b
    exact_mod_cast hxx
  · dsimp only
    push_cast
    let dSig := ⌊2 * (100 * u / R) * (m : ℝ)⌋₊
    have hdSig : (dSig : ℝ) ≥ 2 * (m : ℝ) * (100 * u / R) - 1 := by
      have hx := Nat.lt_floor_add_one (2 * (100 * u / R) * (m : ℝ))
      linarith only [hx]
    exact location_errors_small rfl rfl hR0 hu rfl hRBig hn20
      ⟨Nat.cast_nonneg b, hbU, Nat.cast_nonneg N, hNR, Nat.cast_nonneg m,
        hmU.trans (div_le_self (by positivity) (one_le_pow₀ hu1)), hq0, hhP, hqhR, hdP,
        Nat.cast_nonneg s, hsU.trans (by linarith)⟩ hsU hdSig hmL hhγ hNγ hcL hdL
      (hd0.trans hdL) hdU hqh hLossProd hBL (by positivity)
end LocallyRamsey
end

-- LocallyRamsey.Lower.LocationRecords
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
variable {V I Ω : Type*} [DecidableEq V] [DecidableEq I]
variable {b N s : ℕ}
noncomputable def enumerateDraw (b : ℕ) (default : V) (P : Finset V) (i : Fin b) : V :=
  if h : P.card = b then ((Finset.equivFinOfCardEq h).symm i).val else default
theorem exists_enumerateDraw_of_mem (default : V) {P : Finset V} (hP : P.card = b)
    {x : V} (hx : x ∈ P) : ∃ i : Fin b, enumerateDraw b default P i = x := by
  let e := Finset.equivFinOfCardEq hP
  refine ⟨e ⟨x, hx⟩, ?_⟩
  rw [enumerateDraw, dite_eq_left hP]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
def describedPositions (d : RecordDescription N b s)
    (g : {j // j ∈ namedDraws d} → Finset I) : Finset I :=
  (namedDraws d).attach.biUnion g
theorem subset_describedPositions (d : RecordDescription N b s)
    (g : {j // j ∈ namedDraws d} → Finset I) (j : {j // j ∈ namedDraws d}) :
    g j ⊆ describedPositions d g := fun _ h => Finset.mem_biUnion.mpr ⟨j, Finset.mem_attach _ _, h⟩
theorem recode_located_clique (enumerate : Ω → Fin b → V) (ω : Fin N → Ω)
    (P : Ω → Finset V) (group : Ω → Finset I)
    (hEnum : ∀ w x, x ∈ P w → ∃ i, enumerate w i = x)
    (f : Fin s → Fin N) (v : Fin s → V) (hv : ∀ j, v j ∈ P (ω (f j))) :
    ∃ d : RecordDescription N b s,
      decodeRecordDescription d enumerate (fun i => ω i.val) = Finset.univ.image v ∧
      (∀ w : Ω, (∀ j, Disjoint (group (ω (f j))) (group w)) →
        Disjoint (describedPositions d (fun i => group (ω i.val))) (group w)) := by
  classical
  let k (j : Fin s) := Classical.choose (hEnum (ω (f j)) (v j) (hv j))
  let desc (j : Fin s) : Option (Fin N × Fin b) := some (f j, k j)
  have he (j : Fin s) : enumerate (ω (f j)) (k j) = v j :=
    Classical.choose_spec (hEnum (ω (f j)) (v j) (hv j))
  refine ⟨desc, ?_, ?_⟩
  · ext x
    rw [mem_decodeRecordDescription]
    constructor
    · rintro ⟨j, i, a, h, rfl⟩
      have hm : f j = i ∧ k j = a := by simpa [desc] using h
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← hm.1, ← hm.2, he]⟩
    · rintro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, f j, k j, rfl, (he j).symm⟩
  · intro w h
    apply Finset.disjoint_left.mpr
    intro i hi hiw
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    have hj := j.property
    unfold namedDraws at hj
    obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hj
    have he' : j.val = f j' := by simpa [desc] using hj'
    exact Finset.disjoint_left.mp (h j') (he' ▸ hij) hiw
end LocallyRamsey
end

-- LocallyRamsey.Lower.FiniteCompletion
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
open RetainedGroups
variable {V I Ω X T F : Type*} [Fintype V] [LinearOrder V]
  [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype X] [Fintype T] [Fintype F]
variable {q h N b s r region : ℕ} [Nonempty (PositionGroup I q)]
structure LowerExperiment (V I Ω X T F : Type*) (q h N b s r region : ℕ)
    [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype X] [Fintype T] [Fintype F] where
  G : SimpleGraph V
  W : Finset V
  samples : FiniteLaw Ω
  list : FiniteLaw X
  drawLaw : (I → Ω) → X → PositionGroup I q → FiniteLaw T
  draw : (I → Ω) → X → PositionGroup I q × T → Finset V
  fallback : V
  sampleDefault : Ω
  aux : Finset V → Ω → FiniteLaw F
  frequency : ℝ
  factor : Ω → V → ℝ
  singleFactor : Ω → ℝ
  good : (Fin q → Ω) → Prop
  retained : Finset V → Ω × F → Finset V
  blocks : (i : I) → Fin h → Finset ↥((Finset.univ : Finset I).erase i)
namespace LowerExperiment
abbrev BaseOutcome (I Ω X T : Type*) [Fintype I] [DecidableEq I] (q N : ℕ) :=
  (I → Ω) × (X × (Fin N → PositionGroup I q × T))
abbrev FullOutcome (V I Ω X T F : Type*) [Fintype I] [DecidableEq I] (q N : ℕ) :=
  BaseOutcome I Ω X T q N × (Finset V → I → F)
variable (e : LowerExperiment V I Ω X T F q h N b s r region)
noncomputable def baseLaw : FiniteLaw (BaseOutcome I Ω X T q N) :=
  (FiniteLaw.product (fun _ : I => e.samples)).staged (fun w => e.list.staged (fun x =>
    FiniteLaw.product (fun _ : Fin N => (FiniteLaw.uniform (PositionGroup I q)).staged (e.drawLaw w x))))
noncomputable def fullLaw : FiniteLaw (FullOutcome V I Ω X T F q N) :=
  e.baseLaw.staged (fun w => FiniteLaw.regionTable e.aux w.1)
noncomputable def decode (ω : I → Ω) (x : X) (d : RecordDescription N b s)
    (t : ↥(namedDraws d) → PositionGroup I q × T) : Finset V :=
  commonRegion e.G e.W (decodeRecordDescription d
    (fun w => enumerateDraw b e.fallback (e.draw ω x w)) t) region
noncomputable def tests (B : Finset V) (exposed : Finset I) : Tests V I (Ω × F) q h :=
  ⟨e.G, B, exposed, fun s => e.factor s.1, e.retained B, fun s => e.singleFactor s.1,
    fun w => e.good (Prod.fst ∘ w), e.frequency, e.blocks⟩
noncomputable def testsOf (d : RecordDescription N b s)
    (w : BaseOutcome I Ω X T q N) : Tests V I (Ω × F) q h :=
  e.tests (e.decode w.1 w.2.1 d (fun i => w.2.2 i.val))
    (describedPositions d (fun i => (w.2.2 i.val).1.val))
def located (cost : ℕ) (w : BaseOutcome I Ω X T q N) : Prop :=
  ∃ (f : Fin s → Fin N) (v : Fin s → V) (Q : Finset V),
    (∀ j, v j ∈ e.draw w.1 w.2.1 (w.2.2 (f j))) ∧
    let B := commonRegion e.G e.W (Finset.univ.image v) region
    B ⊆ e.W ∧ B.card = region ∧ Q ⊆ B ∧ e.G.IsClique (Q : Set V) ∧ r ≤ Q.card + cost ∧
    ∀ x ∈ Q, ∃ i, x ∈ e.draw w.1 w.2.1 (w.2.2 i) ∧
      ∀ j, Disjoint (w.2.2 (f j)).1.val (w.2.2 i).1.val
noncomputable def validRegion (B : Finset V) : Prop := B ⊆ e.W ∧ B.card = region
theorem decoded_subset (ω : I → Ω) (x : X) (d : RecordDescription N b s)
    (t : ↥(namedDraws d) → PositionGroup I q × T) : e.decode ω x d t ⊆ e.W := by
  unfold decode commonRegion
  split
  · rename_i hh
    exact (Classical.choose_spec (exists_region_enlarging_common _ _ hh.1 hh.2)).1
  · exact Finset.empty_subset _
def badRetention [DecidableRel e.G.Adj]
    (d : RecordDescription N b s) (w : FullOutcome V I Ω X T F q N) : Prop :=
  let u := e.testsOf d w.1
  e.validRegion u.region ∧ u.badEvent N (fun i => (w.1.1 i, w.2 u.region i))
    (fun i : {i // i ∉ namedDraws d} => (w.1.2.2 i.val).1)
theorem event_badRetention_le [DecidableRel e.G.Adj]
    (hLaw : ∀ u v x j, (∀ i ∈ j.val, u i = v i) → e.drawLaw u x j = e.drawLaw v x j)
    (hDraw : ∀ u v x (j : PositionGroup I q) t, (∀ i ∈ j.val, u i = v i) →
      e.draw u x (j, t) = e.draw v x (j, t))
    (default : F) {err : ℝ} (herr : 0 ≤ err)
    (hTest : ∀ (B : Finset V) (exposed : Finset I) (d : RecordDescription N b s),
      e.validRegion B →
      let t := e.tests B exposed
      let μ := e.samples.staged (e.aux B)
      ((FiniteLaw.uniform (PositionGroup I q) |> fun σ =>
          (FiniteLaw.product (fun _ : {j // j ∉ namedDraws d} => σ)).staged (fun _ =>
            FiniteLaw.product (fun _ : I => μ)))).event
        (fun z => t.badEvent N z.2 z.1) ≤ err) :
    e.fullLaw.event (fun w => ∃ d, e.badRetention d w) ≤
      Fintype.card (RecordDescription N b s) * err := by
  classical
  refine (e.fullLaw.event_exists_le_sum (fun d w => e.badRetention d w)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun d _ => ?_)
  let A := namedDraws d
  let active (g : ↥A → PositionGroup I q) := describedPositions d (fun j => (g j).val)
  let decode (x : X) (g : ↥A → PositionGroup I q) (S : ↥(active g) → Ω) (t : ↥A → T) :=
    e.decode (FiniteLaw.fillPositions (active g) S (fun _ => e.sampleDefault)) x d (fun j => (g j, t j))
  let P (x : X) (ω : I → Ω) (g : ↥A → PositionGroup I q) (t : ↥A → T)
      (fresh : {j // j ∉ A} → PositionGroup I q) (f : I → F) :=
    let B := e.decode ω x d (fun j => (g j, t j))
    e.validRegion B ∧ (e.tests B (active g)).badEvent N (fun i => (ω i, f i)) fresh
  have hDecode (x : X) (g : ↥A → PositionGroup I q) (t : ↥A → T) (ω : I → Ω) :
      decode x g (fun i => ω i.val) t = e.decode ω x d (fun j => (g j, t j)) := by
    unfold decode LowerExperiment.decode
    congr 1
    unfold decodeRecordDescription
    congr 1
    funext j
    congr 1
    funext k
    apply congrArg (fun P => enumerateDraw b e.fallback P k)
    apply hDraw
    intro i hi
    exact dif_pos (subset_describedPositions d (fun j => (g j).val) j hi)
  have hb := FiniteLaw.event_fixed_description_le e.samples e.list
    (FiniteLaw.uniform (PositionGroup I q)) e.drawLaw Subtype.val hLaw A active
    (fun g j => subset_describedPositions d (fun j => (g j).val) j) decode e.aux P e.sampleDefault
    (err := err) ?_
  · refine le_trans ?_ hb
    apply FiniteLaw.event_mono
    intro w hw
    unfold badRetention testsOf at hw
    simp only [P, hDecode]
    exact hw
  · intro x g S t
    let B := decode x g S t
    have hr (fr : {i // i ∉ active g} → Ω) :
        e.decode (FiniteLaw.fillPositions (active g) S fr) x d (fun j => (g j, t j)) = B := by
      rw [← hDecode]
      congr 1
      funext i
      simp [FiniteLaw.fillPositions, i.property]
    by_cases hB : e.validRegion B
    · simp only [P, hr, hB, true_and]
      let test (j : {j // j ∉ A} → PositionGroup I q) (u : I → Ω × F) :=
        (e.tests B (active g)).badEvent N u j
      refine (FiniteLaw.event_replacing_exposed_with_fresh (active g) e.samples (e.aux B)
        (FiniteLaw.product (fun _ : {j // j ∉ A} => FiniteLaw.uniform (PositionGroup I q))) test
        (fun j u v huv => (e.tests B (active g)).badEvent_local N u v j huv)
        default S).le.trans ?_
      exact hTest B (active g) d hB
    · have hz (fr : {i // i ∉ active g} → Ω) :
          ((FiniteLaw.product
            (fun _ : {j // j ∉ A} => FiniteLaw.uniform (PositionGroup I q))).staged
              (fun _ => FiniteLaw.product (fun i : I => e.aux B (FiniteLaw.fillPositions (active g) S fr i)))).event
            (fun z => P x (FiniteLaw.fillPositions (active g) S fr) g t z.1 z.2) = 0 := by
          rw [← FiniteLaw.mean_indicator]
          simp [P, hr, hB, FiniteLaw.mean_const]
      refine Eq.trans_le ?_ herr
      rw [← (FiniteLaw.product (fun _ : {i // i ∉ active g} => e.samples)).mean_const 0]
      congr 1
      funext fr
      exact hz fr
theorem kept_clique_of_located [DecidableRel e.G.Adj]
    (hq : 0 < q) (cost r' : ℕ)
    (hCost : (r' : ℝ) + cost + 2 * (N : ℝ) * e.frequency ≤ r)
    (hInd : ∀ ω x j, e.Gᶜ.IsClique (e.draw ω x j : Set V))
    (hSize : ∀ ω x j, e.draw ω x j = ∅ ∨ (e.draw ω x j).card = b)
    (hGood : ∀ ω x j, (e.draw ω x j).Nonempty → e.good (ω ∘ groupPosition j.1))
    (w : FullOutcome V I Ω X T F q N) (hloc : e.located cost w.1)
    (hNo : ¬ ∃ d, e.badRetention d w) :
    ∃ d : RecordDescription N b s,
      let t := e.testsOf d w.1
      let u := t.experiment (fun i => (w.1.1 i, w.2 t.region i))
      e.validRegion t.region ∧
      ∃ Q : Finset V, Q ⊆ t.region ∧ e.G.IsClique (Q : Set V) ∧ r' ≤ Q.card ∧
        ∀ x ∈ Q, ∃ j, x ∈ e.draw w.1.1 w.1.2.1 (w.1.2.2 j) ∧ u.kept (w.1.2.2 j).1.val := by
  classical
  obtain ⟨f, v, Q, hv, hB, hBc, hQB, hQcl, hQsize, hQ⟩ := hloc
  let P := e.draw w.1.1 w.1.2.1
  let enum (z : PositionGroup I q × T) := enumerateDraw b e.fallback (P z)
  have hEnum (z : PositionGroup I q × T) (x : V) (hx : x ∈ P z) : ∃ i, enum z i = x := by
    rcases hSize w.1.1 w.1.2.1 z with h | h
    · exact False.elim (by simpa [P, h] using hx)
    · exact exists_enumerateDraw_of_mem e.fallback h hx
  obtain ⟨d, he, hdisj⟩ := recode_located_clique enum w.1.2.2 P
    (fun w => w.1.val) hEnum f v hv
  let t := e.testsOf d w.1
  let a (i : I) := (w.1.1 i, w.2 t.region i)
  let u := t.experiment a
  have hReg : t.region = commonRegion e.G e.W (Finset.univ.image v) region := by
    unfold t testsOf tests decode
    change commonRegion e.G e.W (decodeRecordDescription d enum _) region = _
    rw [he]
  have hvReg : e.validRegion t.region := by rw [hReg]; exact ⟨hB, hBc⟩
  have hFresh : ¬ t.badEvent N a
      (fun j : {j // j ∉ namedDraws d} => (w.1.2.2 j.val).1) :=
    fun h => hNo ⟨d, hvReg, h⟩
  have hN (j : Fin N) : (w.1.2.2 j).1.val.Nonempty := by
    apply Finset.card_pos.mp
    rw [(Finset.mem_powersetCard.mp (w.1.2.2 j).1.property).2]
    exact hq
  let rejected := (Finset.univ : Finset (Fin N)).filter (fun j => t.reject a (w.1.2.2 j).1)
  have hreject (j : Fin N) (hj : j ∈ rejected) : j ∉ namedDraws d := by
    intro hn
    have hd := (Finset.mem_filter.mp hj).2.1
    obtain ⟨i, hi⟩ := hN j
    exact Finset.disjoint_left.mp hd
      (subset_describedPositions d (fun j => (w.1.2.2 j.val).1.val) ⟨j, hn⟩ hi) hi
  have hCard : (rejected.card : ℝ) ≤ 2 * (N : ℝ) * e.frequency := by
    let R := (Finset.univ : Finset {j // j ∉ namedDraws d}).filter
      (fun j => t.reject a (w.1.2.2 j.val).1)
    let f (i : ↥rejected) : ↥R :=
      ⟨⟨i.val, hreject i.val i.property⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
    have hinj : Function.Injective f := fun i j heq => Subtype.ext
      (congrArg (fun k : ↥R => k.val.val) heq)
    have hc := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hc
    refine (show (rejected.card : ℝ) ≤ R.card by exact_mod_cast hc).trans ?_
    rw [show (R.card : ℝ) = ∑ j : {j // j ∉ namedDraws d},
        if t.reject a (w.1.2.2 j.val).1 then (1 : ℝ) else 0 by
      rw [← Finset.sum_filter]
      simp [R]]
    exact le_of_not_gt (fun h => hFresh (Or.inl h))
  let assign (x : ↥Q) := Classical.choose (hQ x.val x.property)
  have has (x : ↥Q) := Classical.choose_spec (hQ x.val x.property)
  obtain ⟨Q', hQQ, hcl, hCard', hRet⟩ := clique_after_rejecting_draws Q hQcl
    (fun j => P (w.1.2.2 j)) (fun j => hInd w.1.1 w.1.2.1 _) rejected assign (fun x => (has x).1)
  refine ⟨d, hvReg, Q', hQQ.trans (hReg.symm ▸ hQB), hcl, ?_, ?_⟩
  · have H₁ : (r : ℝ) ≤ Q.card + cost := by exact_mod_cast hQsize
    have H₂ : (Q.card : ℝ) ≤ Q'.card + rejected.card := by exact_mod_cast hCard'
    exact_mod_cast (show (r' : ℝ) ≤ Q'.card by linarith only [hCost, H₁, H₂, hCard])
  · intro x hx
    let y : ↥Q := ⟨x, hQQ hx⟩
    let j := assign y
    have hmem := (has y).1
    have hAvoid := hdisj (w.1.2.2 j) (has y).2
    have hGood' : u.good (w.1.2.2 j).1.val := (isGood_group _ _ _).mpr
      (hGood w.1.1 w.1.2.1 (w.1.2.2 j) ⟨x, hmem⟩)
    have hnot : j ∉ rejected := hRet y hx
    exact ⟨j, hmem, hAvoid, hGood', le_of_not_gt
      (fun hh => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAvoid, hGood', hh⟩))⟩
def lowerOverlap (u : RetainedGroups V I (Ω × F)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {D g : ℝ} (C : Finset V) : Prop :=
  let σ := FiniteLaw.uniform (PositionGroup I q)
  let v := σ.mean (fun j => mass (u.weight j.val) C)
  C ⊆ u.region ∧ g ≤ v ∧
    (∀ x ∈ C, σ.mean (fun j => mass (u.weight j.val) (nonNeighbors G C x)) ≤ 2 * v / D) ∧
    u.quota * v / 9 ≤ σ.mean (fun j => (∑ i, mass (u.weight j.val) (C ∩ u.survivors j i)) / q)
theorem event_missing_lower_overlap_le [DecidableRel e.G.Adj] [DecidableRel e.Gᶜ.Adj]
    (hq : 0 < q) {H r' : ℕ} {g η D K : ℝ}
    (hη : 0 < η) (hD : 1 < D) (hγ : 0 ≤ e.frequency) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (hγg : 9 * e.frequency ≤ g) (hηg : 8 * η ≤ g)
    (hH : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hL : ∀ ω x, 0 ≤ e.factor ω x)
    (hInd : ∀ ω x j, e.Gᶜ.IsClique (e.draw ω x j : Set V))
    (hSize : ∀ ω x j, e.draw ω x j = ∅ ∨ (e.draw ω x j).card = b)
    (hMarg : ∀ (w : I → Ω) (x : X) (J : PositionGroup I q) (B : Finset V) (y : V),
      e.validRegion B → e.good (w ∘ groupPosition J) →
      (e.drawLaw w x J).event (fun z => y ∈ e.draw w x (J, z)) ≤
        K * ((∏ i ∈ J.val, e.factor (w i) y) / B.card)) :
    e.fullLaw.event (fun w => ∃ d : RecordDescription N b s,
      let t := e.testsOf d w.1
      let u := t.experiment (fun i => (w.1.1 i, w.2 t.region i))
      e.validRegion t.region ∧ (FiniteLaw.uniform (PositionGroup I q)).mean (t.loss u.outcome) ≤ e.frequency ∧
      (∃ Q : Finset V, Q ⊆ t.region ∧ e.G.IsClique (Q : Set V) ∧ r' ≤ Q.card ∧
        ∀ x ∈ Q, ∃ j, x ∈ e.draw w.1.1 w.1.2.1 (w.1.2.2 j) ∧ u.kept (w.1.2.2 j).1.val) ∧
      ¬ ∃ C, lowerOverlap (q := q) u e.G (g := g) (D := D) C) ≤
      ((Fintype.card (RecordDescription N b s) : ℝ) * ((N * b : ℕ) + 1 : ℕ) ^ H) *
        Real.exp ((N : ℝ) * (K * g) - Real.log 2 * ((r' : ℝ) - s - H)) := by
  classical
  let σ := FiniteLaw.uniform (PositionGroup I q)
  let err := ((Fintype.card (RecordDescription N b s) : ℝ) * ((N * b : ℕ) + 1 : ℕ) ^ H) *
        Real.exp ((N : ℝ) * (K * g) - Real.log 2 * ((r' : ℝ) - s - H))
  let P (w : FullOutcome V I Ω X T F q N) := ∃ d : RecordDescription N b s,
    let t := e.testsOf d w.1
    let u := t.experiment (fun i => (w.1.1 i, w.2 t.region i))
    e.validRegion t.region ∧ σ.mean (t.loss u.outcome) ≤ e.frequency ∧
    (∃ Q : Finset V, Q ⊆ t.region ∧ e.G.IsClique (Q : Set V) ∧ r' ≤ Q.card ∧
      ∀ x ∈ Q, ∃ j, x ∈ e.draw w.1.1 w.1.2.1 (w.1.2.2 j) ∧ u.kept (w.1.2.2 j).1.val) ∧
    ¬ ∃ C, lowerOverlap (q := q) u e.G (g := g) (D := D) C
  change e.fullLaw.event P ≤ err
  rw [fullLaw, FiniteLaw.staged_event, baseLaw, FiniteLaw.staged_mean]
  simp_rw [FiniteLaw.staged_mean]
  have hBound (w : I → Ω) (x : X) (aux : Finset V → I → F) :
      (FiniteLaw.product (fun _ : Fin N => σ.staged (e.drawLaw w x))).event
        (fun z => P ((w, x, z), aux)) ≤ err := by
    let t (d : RecordDescription N b s) (δ : ↥(namedDraws d) → PositionGroup I q × T) :=
      e.tests (e.decode w x d δ) (describedPositions d (fun j => (δ j).1.val))
    let u (d : RecordDescription N b s) (δ : ↥(namedDraws d) → PositionGroup I q × T) :=
      (t d δ).experiment (fun i => (w i, aux (t d δ).region i))
    let data (d : RecordDescription N b s) (δ : ↥(namedDraws d) → PositionGroup I q × T) :=
      (u d δ).overlapData Prod.fst (e.draw w x)
    let valid (d : RecordDescription N b s) (δ : ↥(namedDraws d) → PositionGroup I q × T) :=
      e.validRegion (t d δ).region ∧ σ.mean ((t d δ).loss (u d δ).outcome) ≤ e.frequency
    let enum (z : PositionGroup I q × T) := enumerateDraw b e.fallback (e.draw w x z)
    have hData (d : RecordDescription N b s) (δ : ↥(namedDraws d) → PositionGroup I q × T)
        (hvalid : valid d δ) :
        (∀ j a, 0 ≤ (data d δ).groupWeight j a) ∧
        σ.mean (fun j => mass ((data d δ).groupWeight j) (data d δ).region) ≤ 8 ∧
        σ.mean (fun j => mass ((data d δ).groupWeight j) ((data d δ).badVertices j)) ≤ e.frequency ∧
        (∀ j a, a ∈ (data d δ).region → a ∉ (data d δ).badVertices j →
          e.frequency / 8 * (q : ℝ) ≤
            ((Finset.univ.filter (fun i => a ∈ (data d δ).retained j i)).card : ℝ)) ∧
        (∀ z, e.Gᶜ.IsClique ((data d δ).keptDraw z : Set V)) ∧
        (∀ z a, a ∈ (data d δ).keptDraw z → ∃ i, enum z i = a) ∧
        (∀ C : Finset V, C ⊆ (data d δ).region →
          (σ.staged (e.drawLaw w x)).event (fun z => ¬ Disjoint C ((data d δ).keptDraw z)) ≤
            K * σ.mean (fun j => mass ((data d δ).groupWeight j) C)) := by
      refine ⟨fun j a => (u d δ).weight_nonneg (fun z a => hL z.1 a) j.val a,
        ?_, hvalid.2, ?_, ?_, ?_, ?_⟩
      · exact (σ.mean_mono (Y := fun _ => (8 : ℝ)) (fun J =>
          (u d δ).mass_weight_le J.val)).trans_eq (σ.mean_const _)
      · intro J a ha hno
        exact le_of_not_gt (fun h => hno (Finset.mem_filter.mpr ⟨ha, h⟩))
      · intro z
        change e.Gᶜ.IsClique ((if (u d δ).kept z.1.val then e.draw w x z else ∅ : Finset V) : Set V)
        split
        · exact hInd w x z
        · simp
      · intro z a ha
        change a ∈ (if (u d δ).kept z.1.val then e.draw w x z else ∅ : Finset V) at ha
        split at ha
        · rcases hSize w x z with hz | hz
          · simp [hz] at ha
          · exact exists_enumerateDraw_of_mem e.fallback hz ha
        · simp at ha
      · intro C hC
        refine (u d δ).kept_draw_hit_le (e.drawLaw w x) (e.draw w x) hK C (fun J y hkeep => ?_)
        exact hMarg w x J (t d δ).region y hvalid.1 ((isGood_group _ _ J).mp hkeep.2.1)
    have h := event_no_lower_overlap_after_location_le e.G σ (σ.staged (e.drawLaw w x))
      (r := r') hq namedDraws namedDraws_card_le data valid enum e.frequency g η D K 8
      hη hD hγ hg hK hγg (by simpa [mul_comm] using hηg) hH hData
    refine le_trans ?_ h
    apply FiniteLaw.event_mono
    intro z hz
    obtain ⟨d, hvalid, hloss, ⟨Q, hQ, hQcl, hQsize, hcover⟩, hno⟩ := hz
    refine ⟨d, ⟨hvalid, hloss⟩, ⟨Q, hQ, hQcl, hQsize, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨j, hj, hk⟩ := hcover a ha
      have hh : (u d (fun i => z i.val)).kept (z j).1.val := hk
      exact ⟨j, by change a ∈ (if _ then _ else ∅ : Finset V); rw [if_pos hh]; exact hj⟩
    · rintro ⟨C, hC, hv, hnC, hmC⟩
      exact hno ⟨C, hC, hv, hnC, hmC⟩
  refine ((FiniteLaw.product (fun _ : I => e.samples)).mean_mono (Y := fun _ => err) (fun w => ?_)).trans_eq
    (FiniteLaw.mean_const _ _)
  refine (e.list.mean_mono (Y := fun _ => err) (fun x => ?_)).trans_eq (e.list.mean_const err)
  simp_rw [← FiniteLaw.mean_indicator]
  rw [FiniteLaw.mean_mean_comm]
  refine ((FiniteLaw.regionTable e.aux w).mean_mono (Y := fun _ => err) (fun aux => ?_)).trans_eq
    ((FiniteLaw.regionTable e.aux w).mean_const err)
  rw [FiniteLaw.mean_indicator]
  exact hBound w x aux
theorem impossible [adj : DecidableRel e.G.Adj] [DecidableRel e.Gᶜ.Adj]
    (default : F) (hq : 2 ≤ q) (hh : 0 < h) (hI : Fintype.card I = q * h)
    (hBlockSize : ∀ i : I, 2 * (q - 1) * (q - 1) ≤ ((Finset.univ : Finset I).erase i).card)
    (hblock : ∀ i j, (e.blocks i j).card = q - 1)
    (hdisj : ∀ i, Pairwise (fun j l => Disjoint (e.blocks i j) (e.blocks i l)))
    {cost H r' : ℕ} {g η D K err : ℝ}
    (hη : 0 < η) (hD : 0 < D) (hhD : 1 < (h : ℝ) * D)
    (hγ : 0 < e.frequency) (hg : 0 < g) (hK : 0 ≤ K)
    (hγg : 9 * e.frequency ≤ g) (hηg : 8 * η ≤ g)
    (hH : ⌈(h : ℝ) * D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hhγ : (h : ℝ)⁻¹ ≤ e.frequency)
    (hExp : 2 * (s : ℝ) ≤ (h : ℝ) * e.frequency)
    (hsmall : 4 / (D * e.frequency) + 288 * e.frequency / g < 1 / 9)
    (herr : 0 ≤ err)
    (hBudget : (Fintype.card (RecordDescription N b s) : ℝ) * err +
      ((Fintype.card (RecordDescription N b s) : ℝ) * ((N * b : ℕ) + 1 : ℕ) ^ H) *
        Real.exp ((N : ℝ) * (K * g) - Real.log 2 * ((r' : ℝ) - s - H)) < 4 / 5)
    (hCost : (r' : ℝ) + cost + 2 * (N : ℝ) * e.frequency ≤ r)
    (hLoc : 4 / 5 ≤ e.baseLaw.event (e.located cost))
    (hL : ∀ ω x, 0 ≤ e.factor ω x) (hc : ∀ ω, 0 ≤ e.singleFactor ω)
    (hF : ∀ B, e.validRegion B → ∀ ω, e.retained B ω ⊆ B)
    (hz : ∀ B, e.validRegion B → ∀ ω : Ω × F,
      ((e.retained B ω).card : ℝ) * e.singleFactor ω.1 / B.card ≤ 2)
    (hInd : ∀ ω x j, e.Gᶜ.IsClique (e.draw ω x j : Set V))
    (hSize : ∀ ω x j, e.draw ω x j = ∅ ∨ (e.draw ω x j).card = b)
    (hGood : ∀ ω x j, (e.draw ω x j).Nonempty → e.good (ω ∘ groupPosition j.1))
    (hLaw : ∀ u v x j, (∀ i ∈ j.val, u i = v i) → e.drawLaw u x j = e.drawLaw v x j)
    (hDraw : ∀ u v x (j : PositionGroup I q) t, (∀ i ∈ j.val, u i = v i) →
      e.draw u x (j, t) = e.draw v x (j, t))
    (hMarg : ∀ (w : I → Ω) (x : X) (J : PositionGroup I q) (B : Finset V) (y : V),
      e.validRegion B → e.good (w ∘ groupPosition J) →
      (e.drawLaw w x J).event (fun z => y ∈ e.draw w x (J, z)) ≤
        K * ((∏ i ∈ J.val, e.factor (w i) y) / B.card))
    (hTest : ∀ (B : Finset V) (exposed : Finset I) (d : RecordDescription N b s),
      e.validRegion B →
      let t := e.tests B exposed
      let μ := e.samples.staged (e.aux B)
      ((FiniteLaw.product (fun _ : {j // j ∉ namedDraws d} =>
        FiniteLaw.uniform (PositionGroup I q))).staged (fun _ => FiniteLaw.product (fun _ : I => μ))).event
        (fun z => t.badEvent N z.2 z.1) ≤ err) : False := by
  classical
  let σ := FiniteLaw.uniform (PositionGroup I q)
  let retainedBad (w : FullOutcome V I Ω X T F q N) := ∃ d, e.badRetention d w
  let lowerBad (w : FullOutcome V I Ω X T F q N) := ∃ d : RecordDescription N b s,
    let t := e.testsOf d w.1
    let u := t.experiment (fun i => (w.1.1 i, w.2 t.region i))
    e.validRegion t.region ∧ σ.mean (t.loss u.outcome) ≤ e.frequency ∧
    (∃ Q : Finset V, Q ⊆ t.region ∧ e.G.IsClique (Q : Set V) ∧ r' ≤ Q.card ∧
      ∀ x ∈ Q, ∃ j, x ∈ e.draw w.1.1 w.1.2.1 (w.1.2.2 j) ∧ u.kept (w.1.2.2 j).1.val) ∧
    ¬ ∃ C, lowerOverlap (q := q) u e.G (g := g) (D := (h : ℝ) * D) C
  have hRet := e.event_badRetention_le hLaw hDraw default herr hTest
  have hLower := e.event_missing_lower_overlap_le (r' := r') (by omega : 0 < q)
    hη hhD hγ.le hg.le hK hγg hηg hH hL hInd hSize hMarg
  have hLoc' : 4 / 5 ≤ e.fullLaw.event (fun w => e.located cost w.1) := by
    rw [fullLaw, FiniteLaw.staged_event]
    have hInner (w : BaseOutcome I Ω X T q N) :
        (FiniteLaw.regionTable e.aux w.1).event (fun _ => e.located cost w) =
          if e.located cost w then (1 : ℝ) else 0 := by
      rw [← FiniteLaw.mean_indicator, FiniteLaw.mean_const]
    simp_rw [hInner, FiniteLaw.mean_indicator]
    exact hLoc
  have hInc (w : FullOutcome V I Ω X T F q N) (hLoc : e.located cost w.1) :
      retainedBad w ∨ lowerBad w := by
    by_cases hn : retainedBad w
    · exact Or.inl hn
    right
    obtain ⟨d, hReg, Q, hQ, hcl, hs, hCov⟩ :=
      e.kept_clique_of_located (by omega) cost r' hCost hInd hSize hGood w hLoc hn
    let t := e.testsOf d w.1
    let a (i : I) := (w.1.1 i, w.2 t.region i)
    let u := t.experiment a
    have ht : ¬ t.badEvent N a (fun j : {j // j ∉ namedDraws d} => (w.1.2.2 j.val).1) :=
      fun h => hn ⟨d, hReg, h⟩
    have hLoss : σ.mean (t.loss a) ≤ e.frequency := le_of_not_gt (fun h => ht (Or.inr (Or.inl h)))
    have hMark (i : I) : t.markedMass a i ≤ ((h : ℝ)⁻¹) ^ 2 :=
      le_of_not_gt (fun hi => ht (Or.inr (Or.inr (Or.inl ⟨i, hi⟩))))
    have hZm : t.unrevealedMass a ≤ 4 * (Fintype.card I : ℝ) * e.frequency :=
      le_of_not_gt (fun hi => ht (Or.inr (Or.inr (Or.inr hi))))
    have hS : t.exposed.card ≤ s * q := by
      unfold t testsOf tests describedPositions
      refine Finset.card_biUnion_le.trans ?_
      have he (j : ↥(namedDraws d)) : (w.1.2.2 j.val).1.val.card = q :=
        (Finset.mem_powersetCard.mp (w.1.2.2 j.val).1.property).2
      simp only [he, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      exact Nat.mul_le_mul_right q (namedDraws_card_le d)
    have hM : (∑ i : I, 16 * (u.positionMass i + e.frequency)) / Fintype.card I ≤ 96 * e.frequency := by
      have hE : ∑ i ∈ t.exposed, u.positionMass i ≤ 2 * (s : ℝ) * q := by
        refine (Finset.sum_le_sum (fun i _ => hz t.region hReg (a i))).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hS' : (t.exposed.card : ℝ) ≤ (s : ℝ) * q := by exact_mod_cast hS
        linarith only [hS']
      have hSum := Finset.sum_sdiff (Finset.subset_univ t.exposed) (f := u.positionMass)
      have hPos : (0 : ℝ) < Fintype.card I := by rw [hI, Nat.cast_mul]; positivity
      have hZsum : ∑ i : I, u.positionMass i ≤ 5 * (Fintype.card I : ℝ) * e.frequency := by
        have he : 2 * (s : ℝ) * q ≤ Fintype.card I * e.frequency := by
          rw [hI, Nat.cast_mul]
          nlinarith only [mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg q)]
        change (∑ i ∈ Finset.univ \ t.exposed, u.positionMass i) ≤ _ at hZm
        linarith only [hE, hSum, hZm, he]
      rw [div_le_iff₀ hPos, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      nlinarith only [hZsum]
    refine ⟨d, hReg, hLoss, ⟨Q, hQ, hcl, hs, hCov⟩, ?_⟩
    rintro ⟨C, hCB, hv, hNon, hLO⟩
    have hAdjEq : adj = (fun x y => Classical.propDecidable (e.G.Adj x y)) := Subsingleton.elim _ _
    refine @RetainedGroups.overlap_contradiction V I (Ω × F) _ _ _ _ _ u q h e.G adj
      hq hh hI hBlockSize _ e.blocks hblock hdisj
      (hF t.region hReg) (fun w x => hL w.1 x) (fun w => hc w.1)
      D g 96 hγ hD hg (by norm_num) hhγ (by norm_num; exact hsmall)
      hM ?_ C hCB _ hv hNon hLO
    intro i
    rw [hAdjEq]
    exact hMark i
  have hAll := (e.fullLaw.event_mono hInc).trans (e.fullLaw.event_union_le retainedBad lowerBad)
  exact (not_lt_of_ge (hLoc'.trans (hAll.trans (add_le_add hRet hLower)))) hBudget
end LowerExperiment
end LocallyRamsey
end

-- LocallyRamsey.Lower.CompletionScales
noncomputable section
open Filter
namespace LocallyRamsey
structure CompletionScales (n r w : ℕ) (p : LocationScales n r w) where
  records : ℕ
  mass : ℝ
  probabilityError : ℝ
  hMass : mass = (r : ℝ) /
    (100 * largeCliqueOrder r * p.draws * ((p.regionSize : ℝ) / w))
  mass_pos : 0 < mass
  hγ : 9 * overlapQuota r ≤ mass
  hη : 8 * (r : ℝ)⁻¹ ^ 3 ≤ mass
  hRecords :
    ⌈(overlapBlockCount r : ℝ) * overlapDegree r * Real.log (1 + 1 / ((r : ℝ)⁻¹ ^ 3))⌉₊ ≤ records
  hSize : 2 * (overlapGroupSize r - 1) * (overlapGroupSize r - 1) ≤
    overlapGroupSize r * overlapBlockCount r - 1
  hExposed : 2 * (p.recorded : ℝ) ≤ (overlapBlockCount r : ℝ) * overlapQuota r
  hGap : 4 / (overlapDegree r * overlapQuota r) + 288 * overlapQuota r / mass < 1 / 9
  hError : let h := overlapBlockCount r
    let q := overlapGroupSize r
    let γ := overlapQuota r
    (Real.exp (-(h * γ) / 2) +
      Real.exp ((p.draws : ℝ) * γ - Real.log 2 * (2 * p.draws * γ))) +
      Real.exp (-(h * γ) / 16) +
      ((q * h : ℕ) : ℝ) * (Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1)) / ((h : ℝ)⁻¹) ^ 2) +
      Real.exp (-((q * h : ℕ) : ℝ) * γ / 2) ≤ probabilityError
  hError0 : 0 ≤ probabilityError
  hBoth : let N := p.draws
    let b := largeCliqueOrder r
    let s := p.recorded
    let K := 4 * b * ((p.regionSize : ℝ) / w)
    ((Fintype.card (RecordDescription N b s) : ℝ) * probabilityError) +
      ((Fintype.card (RecordDescription N b s) : ℝ) * ((N * b : ℕ) + 1 : ℕ) ^ records) *
        Real.exp ((N : ℝ) * (K * mass) - Real.log 2 * (((r / 2 : ℕ) : ℝ) - s - records)) < 4 / 5
set_option maxHeartbeats 1200000 in
theorem eventually_completion_scales :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, (n : ℝ) ^ (1 / 6 : ℝ) ≤ w →
      ∀ p : LocationScales n (target n) w, Nonempty (CompletionScales n (target n) w p) := by
  have rn : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have un := Real.tendsto_log_atTop.comp rn
  filter_upwards [eventually_gt_atTop (0 : ℕ), rn.eventually_ge_atTop 200000,
    un.eventually_ge_atTop 10000, eventually_log_pow_le_target 100, sampling_ratio_bounds,
    overlap_sampling_parameter_bounds, overlap_group_size_products,
    eventually_overlap_gap (A := 96) (by norm_num)] with n hn hr hu hrU har hO hQ hGap
  intro w hw p
  let r := target n
  let R : ℝ := r
  let u := Real.log R
  let a := samplingRatio r
  let γ := overlapQuota r
  let D := overlapDegree r
  let q := overlapGroupSize r
  let h := overlapBlockCount r
  let η := R⁻¹ ^ 3
  let b := largeCliqueOrder r
  let N := p.draws
  let s := p.recorded
  let P := (p.regionSize : ℝ) / w
  let g := R / (100 * (b : ℝ) * N * P)
  let H := ⌈(h : ℝ) * D * Real.log (1 + 1 / η)⌉₊
  let err := 5 * Real.exp (-(10 * u ^ 2))
  change (200000 : ℝ) ≤ R at hr
  change (10000 : ℝ) ≤ u at hu
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 : 0 < a := zero_lt_one.trans_le har.1
  have hw0 : (0 : ℝ) < w := (by positivity : 0 < (n : ℝ) ^ (1 / 6 : ℝ)).trans_le hw
  have hRlog : Real.exp u = R := Real.exp_log hR0
  have hProd (j k : ℕ) (hj : j + k ≤ 100) : u ^ j ≤ R / u ^ k := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ hu1 hj).trans hrU
  have hUP (k : ℕ) (hk : 1 ≤ k) : u ≤ u ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hu1 hk
  have hb0 : (0 : ℝ) < b := by
    by_contra! hh
    have hz : b = 0 := by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg b))
    have ha : 1 ≤ (lowerTestSize r : ℝ) / (R * b) := har.1
    rw [hz, Nat.cast_zero, mul_zero, div_zero] at ha
    norm_num at ha
  have hbU : (b : ℝ) ≤ R ^ 2 / u :=
    (Nat.floor_le (by positivity : 0 ≤ R ^ 2 / (24000 * u))).trans
      (div_le_div_of_nonneg_left (by positivity) hu0 (by linarith))
  have hbR : (b : ℝ) ≤ R ^ 2 := hbU.trans (div_le_self (by positivity) hu1)
  have hP : 0 < P := div_pos ((by positivity : 0 < (w : ℝ) / R ^ 2).trans_le p.region_fraction_lower) hw0
  have hN : (0 : ℝ) < N := by exact_mod_cast p.draws_pos
  have hs : (s : ℝ) ≤ u := p.record_size
  obtain ⟨hD, hγ, hq, hh, _, _, hqγ, hhγ, hDγ, hqh⟩ := hO
  change 2 ≤ q at hq
  change 0 < h at hh
  change u ^ 10 ≤ (h : ℝ) * γ at hhγ
  change (q : ℝ) / h ≤ 2 / u ^ 6 at hqh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨_, hhUp, hqSq, hqhR, _⟩ := hQ
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hhR : (h : ℝ) ≤ R := by
    have hh := mul_le_mul_of_nonneg_right hq1 hh0.le
    linarith only [hh, hqhR]
  have hNγlow : 4 * R / u ^ 8 ≤ (N : ℝ) * γ := by
    have hn := mul_le_mul_of_nonneg_right p.draws_lower hγ.le
    have he : 4 * R * a * γ = 4 * R / u ^ 8 := by
      change 4 * R * a * (1 / (a * u ^ 8)) = _
      field_simp
    exact he ▸ hn
  have hMass := overlap_mass_scale_le hR0 ha0 hu0 hb0 hN hP hbU p.draws_upper p.region_fraction_upper
  have hg : 0 < g := (hGap g hMass).1
  have hGap' : 4 / (D * γ) + 288 * γ / g < 1 / 9 := by
    have h := (hGap g hMass).2
    norm_num at h
    exact h
  have hγg : 9 * γ ≤ g := by
    refine le_trans ?_ hMass
    change 9 * (1 / (a * u ^ 8)) ≤ 1 / (1000 * a * u ^ 5)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hx := mul_le_mul_of_nonneg_right
      ((by change 10000 ≤ u at hu; linarith : (9000 : ℝ) ≤ u).trans (hUP 3 (by decide)))
      (show 0 ≤ a * u ^ 5 by positivity)
    nlinarith only [hx]
  have hηg : 8 * η ≤ g := by
    have hγR : R⁻¹ ≤ γ := by
      rw [inv_eq_one_div, div_le_iff₀ hR0]
      have hh := (div_le_iff₀ hγ).mp hDγ
      linarith only [hh, hD]
    have hηR : η ≤ R⁻¹ := by
      exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hR1) (show 1 ≤ 3 by decide)).trans_eq
        (by rw [pow_one])
    linarith only [hηR, hγR, hγg, hγ]
  have hBlock : 2 * (q - 1) * (q - 1) ≤ q * h - 1 := by
    have hFrac : 4 * (q : ℝ) ≤ h := by
      have h2 : (8 : ℝ) ≤ u ^ 6 := (by linarith : (8 : ℝ) ≤ u).trans (hUP 6 (by decide))
      rw [div_le_div_iff₀ hh0 (by positivity : 0 < u ^ 6)] at hqh
      nlinarith only [hqh, mul_le_mul_of_nonneg_right h2 hq0.le]
    have h4q : 4 * q ≤ h := by exact_mod_cast hFrac
    have hx : 4 * (q * q) ≤ q * h := by
      calc
        _ = q * (4 * q) := by ring
        _ ≤ _ := Nat.mul_le_mul_left q h4q
    have hp : 0 < q * q := Nat.mul_pos (by omega) (by omega)
    have hsq := Nat.mul_le_mul (Nat.sub_le q 1) (Nat.sub_le q 1)
    calc
      _ = 2 * ((q - 1) * (q - 1)) := by ring
      _ ≤ 2 * (q * q) := Nat.mul_le_mul_left 2 hsq
      _ ≤ _ := by omega
  have hExposed : 2 * (s : ℝ) ≤ (h : ℝ) * γ := by
    have hU := mul_le_mul_of_nonneg_right
      ((by linarith : (2 : ℝ) ≤ u).trans (hUP 9 (by decide))) hu0.le
    nlinarith only [hs, hhγ, hU]
  have hHlog : Real.log (1 + 1 / η) ≤ 4 * u := by
    have he : 1 / η = R ^ 3 := by dsimp [η]; field_simp
    rw [he, ← show Real.log (R ^ 4) = 4 * u by rw [Real.log_pow]; rfl]
    apply Real.log_le_log (by positivity)
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) (show 0 ≤ R ^ 3 by positivity)
    have h1 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    nlinarith only [h, h1]
  have hH : (H : ℝ) ≤ 8 * R / u ^ 8 + 1 := by
    have hD0 : 0 < D := zero_lt_one.trans hD
    have hlog0 : 0 ≤ Real.log (1 + 1 / η) := Real.log_nonneg
      (le_add_of_nonneg_right (by dsimp [η]; positivity))
    have h1 := mul_le_mul hhUp (le_refl D) hD0.le (by positivity : 0 ≤ 2 * a * u ^ 18)
    have h2 := mul_le_mul h1 hHlog hlog0 (by positivity : 0 ≤ 2 * a * u ^ 18 * D)
    have hEq : 2 * a * u ^ 18 * D * (4 * u) = a ^ 2 * (8 * u ^ 37) := by
      change 2 * a * u ^ 18 * (a * u ^ 18) * (4 * u) = _
      ring
    rw [hEq] at h2
    have h3 := mul_le_mul_of_nonneg_right har.2 (show 0 ≤ 8 * u ^ 37 by positivity)
    rw [show R / u ^ 45 * (8 * u ^ 37) = 8 * R / u ^ 8 by field_simp] at h3
    have hCeil := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hh0.le hD0.le) hlog0)
    linarith only [h2, h3, hCeil]
  have hHsm : (H : ℝ) + s ≤ R / (100 * u) := by
    have h1 : 8 * R / u ^ 8 ≤ R / (200 * u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right
        ((by linarith : (1600 : ℝ) ≤ u).trans (hUP 7 (by decide))) (show 0 ≤ R * u by positivity)
      nlinarith only [h]
    have h2 : u + 1 ≤ R / (200 * u) := by
      rw [show R / (200 * u) = (R / u) / 200 by ring]
      have h : u ^ 2 ≤ R / u := by simpa only [pow_one] using (hProd 2 1 (by decide))
      have h' := mul_le_mul_of_nonneg_right (show 1000 ≤ u by linarith) hu0.le
      nlinarith only [h, h', hu]
    have he : R / (100 * u) = 2 * (R / (200 * u)) := by ring
    rw [he]
    linarith only [hH, hs, h1, h2]
  let A : ℝ := (N * b : ℕ) + 1
  have hA1 : 1 ≤ A := by
    exact le_add_of_nonneg_left (Nat.cast_nonneg (N * b))
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hAR : A ≤ R ^ 5 := by
    have hx := mul_le_mul p.drawR hbR hb0.le (by positivity : 0 ≤ R ^ 2)
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) (show 0 ≤ R ^ 4 by positivity)
    have h1 := one_le_pow₀ hR1 (n := 4)
    dsimp [A]
    push_cast
    nlinarith only [hx, hh, h1]
  have hALog : Real.log A ≤ 5 * u := by
    have h := Real.log_le_log hA0 hAR
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hdCard : (Fintype.card (RecordDescription N b s) : ℝ) = A ^ s := by
    norm_num [RecordDescription, A, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      (add_comm)]
  have hAexp (j : ℕ) : A ^ j ≤ Real.exp (5 * u * (j : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hA0]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hALog (Nat.cast_nonneg _))
  have hCardErr : (Fintype.card (RecordDescription N b s) : ℝ) * err ≤ 1 / 10 := by
    rw [hdCard]
    have he := (hAexp s).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5 * u)))
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ err)).trans ?_
    change Real.exp (5 * u * u) * (5 * Real.exp (-(10 * u ^ 2))) ≤ _
    rw [mul_left_comm, ← Real.exp_add, show 5 * u * u + -(10 * u ^ 2) = -(5 * u ^ 2) by ring]
    have hh : Real.exp (-(5 * u ^ 2)) ≤ 1 / 50 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      have h := Real.add_one_le_exp (5 * u ^ 2)
      nlinarith only [h, hu, sq_nonneg (u - 10000)]
    linarith only [hh]
  have hRecErr : let K := 4 * (b : ℝ) * P
      ((Fintype.card (RecordDescription N b s) : ℝ) * A ^ H) *
        Real.exp ((N : ℝ) * (K * g) - Real.log 2 * (((r / 2 : ℕ) : ℝ) - s - H)) ≤ 1 / 10 := by
    intro K
    rw [hdCard, ← pow_add]
    have hCard := hAexp (s + H)
    have hT : 5 * u * (↑(s + H) : ℝ) ≤ R / 20 := by
      push_cast
      have h := mul_le_mul_of_nonneg_left hHsm (show 0 ≤ 5 * u by positivity)
      rw [show 5 * u * (R / (100 * u)) = R / 20 by field_simp <;> ring] at h
      simpa only [add_comm (s : ℝ)] using h
    have hK : (N : ℝ) * (K * g) = R / 25 := by
      dsimp [K, g]
      field_simp
      <;> ring
    have hrH : R / 3 ≤ (↑(r / 2 : ℕ) : ℝ) - s - H := by
      have ha : (r : ℝ) ≤ 2 * (↑(r / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
      have hb : (H : ℝ) + s ≤ R / 100 :=
        hHsm.trans (div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith))
      linarith only [ha, hb, hr]
    have hlog := mul_le_mul
      (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      hrH (by positivity : 0 ≤ R / 3) (by linarith [Real.log_two_gt_d9] : 0 ≤ Real.log 2)
    refine (mul_le_mul_of_nonneg_right (hCard.trans (Real.exp_le_exp.mpr hT)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hK]
    refine (Real.exp_le_exp.mpr (show R / 20 + (R / 25 - Real.log 2 * _) ≤ -(R / 20) by
      linarith only [hlog, hR0])).trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
    have hh := Real.add_one_le_exp (R / 20)
    linarith only [hh, hr]
  have hError :
      (Real.exp (-(h * γ) / 2) +
        Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ))) +
        Real.exp (-(h * γ) / 16) +
        ((q * h : ℕ) : ℝ) * (Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1)) / ((h : ℝ)⁻¹) ^ 2) +
        Real.exp (-((q * h : ℕ) : ℝ) * γ / 2) ≤ err := by
    have hBasic : 1000 * u ^ 2 ≤ u ^ 10 := by
      have h1 := mul_le_mul_of_nonneg_right
        ((by linarith : (1000 : ℝ) ≤ u).trans (hUP 8 (by decide))) (show 0 ≤ u ^ 2 by positivity)
      nlinarith only [h1]
    have hNγ' : 1000 * u ^ 2 ≤ (N : ℝ) * γ := by
      have hU := hProd 3 8 (by decide)
      have hy := mul_le_mul_of_nonneg_right (show (1000 : ℝ) ≤ u by linarith) (show 0 ≤ u ^ 2 by positivity)
      rw [show 4 * R / u ^ 8 = 4 * (R / u ^ 8) by ring] at hNγlow
      nlinarith only [hNγlow, hU, hy, sq_nonneg u]
    have hlog2 : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hE₁ : Real.exp (-(h * γ) / 2) ≤ Real.exp (-(10 * u ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hhγ, hBasic, sq_nonneg u])
    have hE₂ : Real.exp ((N : ℝ) * γ - Real.log 2 * (2 * N * γ)) ≤ Real.exp (-(10 * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 2 * (N : ℝ) * γ by positivity)
      nlinarith only [h, hNγ', sq_nonneg u]
    have hE₃ : Real.exp (-(h * γ) / 16) ≤ Real.exp (-(10 * u ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hhγ, hBasic, sq_nonneg u])
    have hE₄ : ((q * h : ℕ) : ℝ) * (Real.exp (1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1)) /
        ((h : ℝ)⁻¹) ^ 2) ≤ Real.exp (-(10 * u ^ 2)) := by
      have ht : 1 / 8 - Real.log 2 * ((h : ℝ) * γ - 1) ≤ -(20 * u ^ 2) := by
        have ht0 : 0 ≤ (h : ℝ) * γ - 1 := by
          nlinarith only [hhγ, hBasic, hu, sq_nonneg (u - 10000)]
        have h := mul_le_mul_of_nonneg_right hlog2 ht0
        nlinarith only [h, hhγ, hBasic, hu, sq_nonneg (u - 10000)]
      rw [show ((h : ℝ)⁻¹) ^ 2 = ((h : ℝ) ^ 2)⁻¹ by rw [inv_pow], div_inv_eq_mul]
      have hp := mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.exp_le_exp.mpr ht) (pow_le_pow_left₀ hh0.le hhR 2)
          (by positivity : 0 ≤ (h : ℝ) ^ 2) (Real.exp_pos _).le) (show 0 ≤ ((q * h : ℕ) : ℝ) by positivity)
      refine hp.trans ?_
      have hk : ((q * h : ℕ) : ℝ) * (Real.exp (-(20 * u ^ 2)) * R ^ 2) ≤
          R ^ 3 * Real.exp (-(20 * u ^ 2)) := by
        push_cast
        exact (mul_le_mul_of_nonneg_right hqhR (by positivity)).trans_eq (by ring)
      refine hk.trans ?_
      rw [← hRlog, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith only [hu, sq_nonneg (u - 10000)])
    have hE₅ : Real.exp (-((q * h : ℕ) : ℝ) * γ / 2) ≤ Real.exp (-(10 * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hhh := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ (h : ℝ) * γ by positivity)
      push_cast
      nlinarith only [hhh, hhγ, hBasic, sq_nonneg u]
    dsimp [err]
    linarith only [hE₁, hE₂, hE₃, hE₄, hE₅]
  refine ⟨⟨H, g, err, rfl, hg, hγg, hηg, le_rfl, hBlock, hExposed, hGap', hError,
    by positivity, ?_⟩⟩
  have h := (add_le_add hCardErr hRecErr).trans_lt (show (1 / 10 : ℝ) + 1 / 10 < 4 / 5 by norm_num)
  simpa only [A, Nat.cast_add, Nat.cast_one] using h
end LocallyRamsey
end

-- LocallyRamsey.Lower.MainBound
noncomputable section
open Filter
open scoped BigOperators Classical
namespace LocallyRamsey
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem eventually_no_graph_at_lower_test_size :
    ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), ¬ IsLocallyRamsey G (lowerTestSize (target n)) (target n) := by
  classical
  filter_upwards [balanced_initial_rule, prepared_intersections, prepared_capped_retention,
    prepared_region_tests, eventually_location_scales, eventually_completion_scales,
    overlap_sampling_parameter_bounds, lower_clique_supply, lower_parameter_bounds]
    with n hInitial hPrepared hCapped hRegions hScales hFinish hPar hSupply hLower
  intro G hG
  let r := target n
  let R : ℝ := r
  let D := overlapDegree r
  let γ := overlapQuota r
  let ρ := R⁻¹ ^ 10
  let q := overlapGroupSize r
  let h := overlapBlockCount r
  let b := largeCliqueOrder r
  let M := lowerTestSize r
  let u := Real.log R
  let δ := 100 * u / R
  let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
  let V := Fin n
  let Ω := Finset V
  let I := Fin (q * h)
  let J := PositionGroup I q
  obtain ⟨V₀, family, μ, K, p, hK, hV₀, hFam, hClique, _, hp, hu, hSample⟩ := hInitial G hG
  obtain ⟨W, hW, hp0, hUnif, hWV, hW6, hDegree, hClose, hGood⟩ :=
    hPrepared G hG V₀ μ p hV₀ hp.1 hu
  obtain ⟨sc⟩ := hScales W.card hW6
  obtain ⟨fin⟩ := hFinish W.card hW6 sc
  obtain ⟨hD, hγ0, hq2, hh, hhD, hhγ, _, _, _, _⟩ := hPar
  change 2 ≤ q at hq2
  change 0 < h at hh
  have hq : 0 < q := by omega
  have hqm : q ≤ Fintype.card I := by simp only [I, Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hh
  haveI : Nonempty J := (Finset.powersetCard_nonempty.mpr (by simpa only [Finset.card_univ] using hqm)).to_subtype
  let σ := FiniteLaw.uniform J
  let m := sc.listLength
  let N := sc.draws
  let s := sc.recorded
  let region := sc.regionSize
  let dSig := ⌊2 * δ * (m : ℝ)⌋₊
  let contains (S : Ω) (x : V) := x ∈ S
  let π := biasedLaw W hW μ contains p hp0 hUnif
  let L := sampleWeight W contains
  let c (S : Ω) := (sampleDensity W contains S)⁻¹
  let good (w : Fin q → Ω) := goodPositionGroup W contains ρ w
  letI : Nonempty ↥W := hW.to_subtype
  let ξ := FiniteLaw.product (fun _ : Fin m => FiniteLaw.uniform ↥W)
  let valid (B : Finset V) := B ⊆ W ∧ B.card = region
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hLower.1
  have hr100 : 100 ≤ r := hLower.2.1
  have hrpos : 0 < r := by omega
  have hR0 : 0 < R := by
    change (0 : ℝ) < (r : ℝ)
    exact_mod_cast hrpos
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR1 : 1 < R := by
    change (1 : ℝ) < (r : ℝ)
    exact_mod_cast (show 1 < r by omega)
  have hu0 : 0 < u := Real.log_pos hR1
  have hb : 0 < b := by
    have h := sc.draw_cover
    by_contra! hb
    have hz : b = 0 := Nat.eq_zero_of_le_zero hb
    have hMR : r ≤ M := hLower.2.2.1
    have hM : 0 < M := hrpos.trans_le hMR
    change 2 * M ≤ N * b at h
    rw [hz, mul_zero] at h
    omega
  have hLarge : 0 < (n : ℝ) ^ (1 / 7 : ℝ) := by positivity
  have hWht (x : V) (hx : x ∈ W) : π.mean (fun S => L S x) = 1 :=
    biasedLaw_mean_weight W hW μ contains p hp0 hUnif hx
  have hL (S : Ω) (x : V) : 0 ≤ L S x := by
    change 0 ≤ (if contains S x then 1 else 0) / sampleDensity W contains S
    apply div_nonneg _ (sampleDensity_nonneg _ _ _)
    split <;> norm_num
  have hGood' : (FiniteLaw.product (fun _ : Fin q => π)).event (fun w => ¬ good w) ≤ 1 / 100 := by
    refine (FiniteLaw.event_mono _ (Q := fun w =>
      intersectionDensity L W w < 1 / 2 ∨ 2 < intersectionDensity L W w ∨
      ∃ i, sampleDensity W contains (w i) < ρ) ?_).trans hGood
    intro w hw
    change ¬ (1 / 2 ≤ intersectionDensity L W w ∧ intersectionDensity L W w ≤ 2 ∧
      ∀ i, ρ ≤ sampleDensity W contains (w i)) at hw
    push Not at hw
    by_cases h1 : intersectionDensity L W w < 1 / 2
    · exact Or.inl h1
    · by_cases h2 : 2 < intersectionDensity L W w
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hw (le_of_not_gt h1) (le_of_not_gt h2)))
  have hOpp (B : Finset V) (_ : B ⊆ W) (hB : cutoff ≤ B.card) :
      ∃ C : Finset V, C ⊆ B ∧ C.card = b ∧ Gᶜ.IsClique (C : Set V) := by
    have h' : (n : ℝ) ^ (1 / 40 : ℝ) ≤ (B.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hB)
    obtain ⟨C, hC⟩ := (hSupply G hG B
      ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans h')).2
    exact ⟨C, mem_cliquesIn.mp hC⟩
  obtain ⟨law, draw, cap, hDraw, hMarg, hMargBound, hTotal, hEmpty, hDegrees, hLocal⟩ :=
    exists_biased_group_draws G W hW π (q := q) (h := h) (m := m) (d := dSig) (k := cutoff)
      (N := N) (degreeCap := sc.degreeCap) (density := δ) (γ := γ) (τ := ρ)
      (δ := 1 / 100) (minSize := (n : ℝ) ^ (1 / 7 : ℝ))
      hq hh hb hρ (show 0 ≤ δ by dsimp [δ]; positivity) hγ0.le
      sc.density_quota hLarge hOpp hDegree sc.startLarge sc.signature_budget hWht hGood'
  have hRamsey (B : Finset V) (_ : B ⊆ W) (hB : M ≤ B.card) :
      ∃ C : Finset V, C ⊆ B ∧ C.card = r ∧ G.IsClique (C : Set V) := by
    obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq hB
    obtain ⟨⟨C, hCA, hC⟩, _⟩ := hG A hA
    exact ⟨C, hCA.trans hAB, hC.card_eq, hC.isClique⟩
  have hDraw' (w : I → Ω) (l : Fin m → ↥W) (j : J) (S : Ω) :
      draw w l j S ⊆ W ∧ Gᶜ.IsClique (draw w l j S : Set V) ∧
      (draw w l j S = ∅ ∨ (draw w l j S).card = b) :=
    ⟨(hDraw w l j S).1, (hDraw w l j S).2.1, (hDraw w l j S).2.2.imp id And.right⟩
  have hloc := probability_locate_clique (cap := sc.collisionCap) G W hW (Finset.univ : Finset I)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by simp [I, Nat.mul_pos hq hh])))
    (by simpa only [Finset.card_univ] using hqm) sc.draws_pos sc.occupancy_pos
    (FiniteLaw.product (fun _ : I => π)) law draw hDraw' sc.draw_cover hRamsey
    (by positivity : 0 ≤ 2 * (b : ℝ) / (n : ℝ) ^ (1 / 7 : ℝ))
    (by positivity : 0 ≤ 2 * (b : ℝ)) cap
    (fun w j x => (hMargBound w j x).1) hMarg (fun w j x => (hMargBound w j x).2.1)
    hTotal sc.small_collision sc.lost_lt sc.small_common sc.region_upper hEmpty hDegrees
  let blocks (i : I) : Fin h → Finset ↥((Finset.univ : Finset I).erase i) :=
    Classical.choose (exists_anchored_blocks (Finset.univ : Finset I) i (Finset.mem_univ i) hh hq
      (by simp [I]))
  have hblocks (i : I) := Classical.choose_spec
    (exists_anchored_blocks (Finset.univ : Finset I) i (Finset.mem_univ i) hh hq
      (by simp [I]))
  let ruleSpec (B : Finset V) (ν : Ω → FiniteLaw Ω) (F : Ω × Ω → Finset V) :=
      (∀ s, F s ⊆ B ∧ F s ⊆ s.1) ∧
      (∀ s, ((F s).card * c s.1 / B.card : ℝ) ∈ Set.Icc 0 2) ∧
      (π.staged ν).mean (fun s => (F s).card * c s.1 / B.card) ≤ γ ∧
      (∀ s x, x ∈ F s → mass (fun _ => c s.1 / B.card) (neighborsIn G (F s) x) ≤
        ((F s).card * c s.1 / B.card + γ) / D) ∧
      (∀ w : Fin q → Ω × Ω, ∀ i, good (Prod.fst ∘ w) → c (w i).1 / B.card ≤ γ / D) ∧
      ((FiniteLaw.product (fun _ : Fin q => π.staged ν)).event
        (fun w => good (Prod.fst ∘ w) ∧ 8 < intersectionDensity (fun s => L s.1) B w) ≤ γ / 4) ∧
      (∀ w, poorlyRetainedMass B (fun s => L s.1) F (fun s => c s.1) γ
        (fun w => good (Prod.fst ∘ w) ∧ intersectionDensity (fun s => L s.1) B w ≤ 8) w ∈ Set.Icc 0 8) ∧
      (FiniteLaw.product (fun _ : Fin q => π.staged ν)).mean
        (poorlyRetainedMass B (fun s => L s.1) F (fun s => c s.1) γ
          (fun w => good (Prod.fst ∘ w) ∧ intersectionDensity (fun s => L s.1) B w ≤ 8)) ≤ γ / 32
  let regionRule (B : Finset V) := ∃ ν F, ruleSpec B ν F
  have hRule (B : Finset V) (hB : valid B) : regionRule B := by
    have hsize : (n : ℝ) ^ (1 / 7 : ℝ) ≤ B.card := hB.2 ▸ sc.region_large
    have hsize' : (W.card : ℝ) / R ^ 2 ≤ B.card := hB.2 ▸ sc.region_fraction_lower
    obtain ⟨ν, hν, hMarg, hExc⟩ := hCapped G V₀ family μ K p hK.2.1 hK.2.2 hp0 hp.2
      hFam hClique hSample B (hB.1.trans hWV) hsize
    obtain ⟨F, hF⟩ := hRegions G W B hW hB.1 μ p hp0 hUnif ν hsize hsize' hClose hν hMarg hExc
    exact ⟨ν, F, hF⟩
  let retentionLaw (B : Finset V) : Ω → FiniteLaw Ω :=
    if hB : valid B then Classical.choose (hRule B hB) else fun _ => FiniteLaw.single ∅
  let F (B : Finset V) : Ω × Ω → Finset V :=
    if hB : valid B then Classical.choose (Classical.choose_spec (hRule B hB)) else fun _ => ∅
  have hSpec (B : Finset V) (hB : valid B) := Classical.choose_spec (Classical.choose_spec (hRule B hB))
  have hChosen (B : Finset V) (hB : valid B) : ruleSpec B (retentionLaw B) (F B) := by
    simpa only [retentionLaw, F, dite_eq_left hB] using hSpec B hB
  let e : LowerExperiment V I Ω (Fin m → ↥W) Ω Ω q h N b s r region :=
    ⟨G, W, π, ξ, law, fun w l jt => draw w l jt.1 jt.2, hW.choose, ∅,
      retentionLaw, γ, L, c, good, F, blocks⟩
  let K' := 4 * (b : ℝ) * ((region : ℝ) / W.card)
  have region_pos : 0 < (region : ℝ) := hLarge.trans_le sc.region_large
  have hhD' : 1 < (h : ℝ) * D := by
    have hH : (1 : ℝ) ≤ h := by exact_mod_cast (Nat.succ_le_of_lt hh)
    exact hD.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hD).le hH)
  refine e.impossible ∅ hq2 hh (by simp [I]) (fun i => ?_)
    (fun i j => (hblocks i).1 j) (fun i => (hblocks i).2)
    (cost := s * (sc.collisionCap + 1)) (r' := r / 2) (H := fin.records)
    (g := fin.mass) (η := R⁻¹ ^ 3) (D := D) (K := K') (err := fin.probabilityError)
    (by positivity) (zero_lt_one.trans hD) hhD' hγ0 fin.mass_pos (by positivity)
    fin.hγ fin.hη fin.hRecords hhγ fin.hExposed fin.hGap fin.hError0 fin.hBoth ?_ ?_
    hL (fun S => inv_nonneg.mpr (sampleDensity_nonneg _ _ _)) ?_ ?_
    (fun w l j => (hDraw' w l j.1 j.2).2.1)
    (fun w l j => (hDraw' w l j.1 j.2).2.2) ?_
    (fun w w' l j h => (hLocal w w' l j h).1)
    (fun w w' l j t h => congrFun (hLocal w w' l j h).2 t) ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact fin.hSize
  · have hrHalf : (↑(r / 2 : ℕ) : ℝ) ≤ R / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      change (↑(r / 2 : ℕ) : ℝ) * 2 ≤ (r : ℝ)
      exact_mod_cast (show r / 2 * 2 ≤ r by omega)
    have hCost := sc.half_clique
    push_cast
    change (↑(r / 2 : ℕ) : ℝ) + (s : ℝ) * (sc.collisionCap + 1) + 2 * (N : ℝ) * γ ≤ R
    linarith only [hrHalf, hCost]
  · refine le_trans ?_ ((FiniteLaw.event_mono _ (fun w hw => ?_)).trans' hloc)
    · have hErr := sc.err
      dsimp only at hErr
      have hI : Fintype.card I = q * h := Fintype.card_fin _
      simp only [Finset.card_univ, hI]
      dsimp only [m, N, δ, dSig, γ, q, h, R, r, u] at *
      linarith only [hErr]
    · exact hw.2.imp (fun f h => h.imp (fun v h => h.imp (fun Q h => ⟨h.2.1, h.2.2⟩)))
  · intro B hB s'
    have h : valid B := hB
    exact ((hChosen B h).1 s').1
  · intro B hB s'
    have h : valid B := hB
    exact ((hChosen B h).2.1 s').2
  · intro w l j hn
    rcases (hDraw w l j.1 j.2).2.2 with he | hg
    · exact False.elim (by simpa [e, he] using hn)
    · exact hg.1
  · intro w l j B x hB hgood
    have hcard : B.card = region := hB.2
    have hg := (hMargBound w j x).2.2 hgood
    have h := (hMarg w l j x).trans hg
    change (law w l j).event (fun S => x ∈ draw w l j S) ≤
      4 * (b : ℝ) * (∏ i : Fin q, L (w (groupPosition j i)) x) / W.card at h
    rw [groupPosition_prod j (fun i => L (w i) x)] at h
    refine h.trans_eq ?_
    change 4 * (b : ℝ) * (∏ i ∈ j.val, L (w i) x) / W.card =
      K' * ((∏ i ∈ j.val, L (w i) x) / B.card)
    rw [hcard]
    dsimp [K']
    field_simp
  · intro B exposed d hB
    have hB' : valid B := hB
    let t := e.tests B exposed
    let α := π.staged (retentionLaw B)
    obtain ⟨hF0, hz, hMean, hdeg, hAtom, hRej, hLoss, hLossMean⟩ := hChosen B hB'
    have hCard : Fintype.card {j // j ∉ namedDraws d} ≤ N := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective (fun i : {j // j ∉ namedDraws d} => i.val) Subtype.val_injective)
    have hL1 (x : V) (hx : x ∈ B) : α.mean (fun s => L s.1 x) = 1 := by
      rw [show α = π.staged (retentionLaw B) from rfl, FiniteLaw.staged_mean]
      have he (S : Ω) : (retentionLaw B S).mean (fun _ => L S x) = L S x :=
        (retentionLaw B S).mean_const _
      simp_rw [he]
      exact hWht x (hB'.1 hx)
    have hFact (z : Ω × Ω) (x : V) (hx : x ∈ F B z) : L z.1 x = c z.1 := by
      simp [L, c, sampleWeight, contains, (hF0 z).2 hx, one_div]
    have hDeg' (z : Ω × Ω) (x : V) (hx : x ∈ F B z) :
        ((neighborsIn G (F B z) x).card : ℝ) * (c z.1 / B.card) ≤
          ((F B z).card * c z.1 / B.card + γ) / D := by
      simpa only [mass, Finset.sum_const, nsmul_eq_mul] using hdeg z x hx
    have hAtom' (i : I) (w : I → Ω × Ω) (J' : Finset I) (hi : i ∈ J')
        (hg : RetainedGroups.isGood t.good w J') : c (w i).1 / B.card ≤ γ / D := by
      obtain ⟨hc, hg⟩ := hg
      let ep := Finset.equivFinOfCardEq hc
      let j := ep ⟨i, hi⟩
      have hj : (ep.symm j).val = i := congrArg Subtype.val (ep.symm_apply_apply ⟨i, hi⟩)
      simpa only [hj] using hAtom (fun j => w (ep.symm j).val) j hg
    have hE := t.event_bad_le α hCard hh (by simp [I]) hγ0 (zero_lt_one.trans hD) hhD
      (fun i => (hblocks i).2) (fun s => (hF0 s).1) hFact (fun s x => hL s.1 x) hL1
      (fun s => inv_nonneg.mpr (sampleDensity_nonneg _ _ _)) hz hMean hDeg' hAtom' hRej hLoss hLossMean
    have hI : Fintype.card I = q * h := Fintype.card_fin _
    refine le_trans ?_ (hE.trans (by rw [hI]; exact fin.hError))
    change ((FiniteLaw.product (fun _ : {j // j ∉ namedDraws d} => σ)).staged (fun _ =>
      FiniteLaw.product (fun _ : I => α))).event (fun w => t.badEvent N w.2 w.1) ≤ _
    rw [FiniteLaw.staged_event, FiniteLaw.staged_event]
    simp_rw [← FiniteLaw.mean_indicator]
    rw [FiniteLaw.mean_mean_comm]
theorem main_lower_bound :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (Real.logb 2 (n : ℝ)) ^ (7 / 2 : ℝ) / (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 24
        < (threshold n (target n) : ℝ) := by
  apply lower_bound_of_integer_target
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_no_graph_at_lower_test_size
  refine ⟨n₀, fun n hn => ?_⟩
  have h : 0 ≤ lowerScale (target n) := by unfold lowerScale; positivity
  exact (lt_threshold_iff h).mpr (hn₀ n hn)
end LocallyRamsey
end
