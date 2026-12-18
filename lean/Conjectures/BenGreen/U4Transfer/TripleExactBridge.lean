import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.MatrixExact
import Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
import Conjectures.BenGreen.U4Transfer.TripleExact
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
import Conjectures.BenGreen.U4Transfer.TripleExactBridgeCore

/-!
# TripleExact Bridge Discharging `U4Steps1to4Bridge.TripleExactUpstreamHyp`

Section 4 of the TripleExact bridge (core Sections 1-3 live in `TripleExactBridgeCore.lean`):
- Sequential 72-step local fold (all 6 permutations x 4 `configPair`s x 3 cyclic
  triangle projections) + 12 `V0` steps + 3 `V1` steps = 87 sequential nesting steps
  (well inside the 162-step `Dstar R` budget), exporting `triple_exact_bridge : TripleExactUpstreamHyp p`.
-/

open scoped BigOperators
open Finset Classical PFRLogM

namespace Conjectures.BenGreen.U4Transfer.TripleExactBridge

noncomputable section

open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact hiding inS_add inS_neg inS_sub dotV_comm
open Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule hiding global_v0_step global_v1_step
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.TripleExactBridgeCore
/-! ## Section 4: 72 Local Steps + 12 V0 Steps + 3 V1 Steps = 87-Step Fold -/

/-- The 6 permutation equivalences of `(a, b, -a-b)` on `Config V = V × V × V`. -/
def permEquiv (p n : ℕ) (k : Fin 6) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n × VSpace p n) :=
  match k with
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ =>
      { toFun := fun ⟨a, b, t⟩ => (b, a, t)
        invFun := fun ⟨a, b, t⟩ => (b, a, t)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  | ⟨2, _⟩ =>
      { toFun := fun ⟨a, b, t⟩ => (a, -a - b, t)
        invFun := fun ⟨a, b, t⟩ => (a, -a - b, t)
        left_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel }
  | ⟨3, _⟩ =>
      { toFun := fun ⟨a, b, t⟩ => (-a - b, a, t)
        invFun := fun ⟨a, b, t⟩ => (b, -a - b, t)
        left_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel }
  | ⟨4, _⟩ =>
      { toFun := fun ⟨a, b, t⟩ => (b, -a - b, t)
        invFun := fun ⟨a, b, t⟩ => (-a - b, a, t)
        left_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel }
  | ⟨5, _⟩ =>
      { toFun := fun ⟨a, b, t⟩ => (-a - b, b, t)
        invFun := fun ⟨a, b, t⟩ => (-a - b, b, t)
        left_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨a, b, t⟩ => by ext <;> simp <;> abel }

/-- The 4 `configPair` projections `Config V ≃ (V × V) × V` for a fixed permutation `(x, y, t)`. -/
def pairProjEquiv (p n : ℕ) (j : Fin 4) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n) × VSpace p n :=
  match j with
  | ⟨0, _⟩ =>
      { toFun := fun ⟨x, y, t⟩ => ((x, y), t)
        invFun := fun ⟨⟨x, y⟩, t⟩ => (x, y, t)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  | ⟨1, _⟩ =>
      { toFun := fun ⟨x, y, t⟩ => ((x, t), y)
        invFun := fun ⟨⟨x, t⟩, y⟩ => (x, y, t)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  | ⟨2, _⟩ =>
      { toFun := fun ⟨x, y, t⟩ => ((y, t - y), x)
        invFun := fun ⟨⟨y, w⟩, x⟩ => (x, y, w + y)
        left_inv := fun ⟨x, y, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨⟨y, w⟩, x⟩ => by ext <;> simp <;> abel }
  | ⟨3, _⟩ =>
      { toFun := fun ⟨x, y, t⟩ => ((x + y, t - y), y)
        invFun := fun ⟨⟨s, w⟩, y⟩ => (s - y, y, w + y)
        left_inv := fun ⟨x, y, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨⟨s, w⟩, y⟩ => by ext <;> simp <;> abel }

/-- The 3 cyclic triangle permutations on `V × V` preserving `triDefect M0`. -/
def triSwapEquiv (p n : ℕ) (m : Fin 3) :
    (VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n) :=
  match m with
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ =>
      { toFun := fun ⟨u, v⟩ => (u, -u - v)
        invFun := fun ⟨u, v⟩ => (u, -u - v)
        left_inv := fun ⟨u, v⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨u, v⟩ => by ext <;> simp <;> abel }
  | ⟨2, _⟩ =>
      { toFun := fun ⟨u, v⟩ => (v, -u - v)
        invFun := fun ⟨u, v⟩ => (-u - v, u)
        left_inv := fun ⟨u, v⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨u, v⟩ => by ext <;> simp <;> abel }

/-- Composite projection indexed by `(k, j, m) : Fin 6 × Fin 4 × Fin 3` (72 projections total). -/
def localProjEquiv (p n : ℕ) (idx : Fin 6 × Fin 4 × Fin 3) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n) × VSpace p n :=
  (permEquiv p n idx.1).trans
    ((pairProjEquiv p n idx.2.1).trans
      ((triSwapEquiv p n idx.2.2).prodCongr (Equiv.refl _)))

lemma triDefect_triSwap {p n : ℕ} [Fact p.Prime]
    (M0 : VSpace p n → MatSpace p n) (m : Fin 3) (u v : VSpace p n) :
    triDefect M0 (triSwapEquiv p n m (u, v)).1 (triSwapEquiv p n m (u, v)).2 =
      triDefect M0 u v := by
  fin_cases m
  · rfl
  · simp only [triSwapEquiv, Equiv.coe_fn_mk, triDefect]
    have h1 : -u - (-u - v) = v := by abel
    rw [h1]; abel
  · simp only [triSwapEquiv, Equiv.coe_fn_mk, triDefect]
    have h1 : -v - (-u - v) = u := by abel
    rw [h1]; abel

lemma configPair_of_permPair_proj {p n : ℕ} [Fact p.Prime]
    (q : VSpace p n × VSpace p n × VSpace p n) (k : Fin 6) (j : Fin 4) :
    TripleExact.configPair q
      ((permEquiv p n k).trans (pairProjEquiv p n j) q).1.1
      ((permEquiv p n k).trans (pairProjEquiv p n j) q).1.2 := by
  let v := permEquiv p n k q
  have hv : TripleExact.permPair q.1 q.2.1 v.1 v.2.1 ∧ v.2.2 = q.2.2 := by
    rcases q with ⟨a,b,t⟩
    unfold v
    fin_cases k <;> simp [permEquiv, TripleExact.permPair]
  refine ⟨v.1, v.2.1, hv.1, ?_⟩
  simp only [Equiv.trans_apply, ← hv.2]
  fin_cases j <;> simp [pairProjEquiv, v]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Inductive list-fold running `local_step_2B5` sequentially over any list of projections `es`. -/
lemma local_fold_list {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    (M0 : VSpace p n → MatSpace p n)
    (hM0_odd : ∀ h, M0 (-h) = -M0 h)
    (hM0_symm : ∀ h x y, dotV (M0 h x) y = dotV (M0 h y) x)
    (r1 : ℕ) (R0 : ℝ) (hR0 : 1 ≤ R0) (hr1 : (r1 : ℝ) ≤ R0)
    (es : List ((VSpace p n × VSpace p n × VSpace p n) ≃
      (VSpace p n × VSpace p n) × VSpace p n))
    (Ω0 : Finset (VSpace p n × VSpace p n × VSpace p n))
    (hΩ0_card : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-R0) ≤ (Ω0.card : ℝ))
    (hΩ0_rk : ∀ e ∈ es, ∀ q ∈ Ω0,
      Module.finrank (ZMod p) (LinearMap.range (triDefect M0 (e q).1.1 (e q).1.2)) ≤ r1) :
    ∃ (Ω : Finset (VSpace p n × VSpace p n × VSpace p n))
      (U : VSpace p n → Submodule (ZMod p) (VSpace p n)),
      Ω ⊆ Ω0 ∧
      (∀ g, U (-g) = U g) ∧
      (∀ g, Module.finrank (ZMod p) (U g) ≤ Nat.floor (iterBudget R0 es.length)) ∧
      ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 es.length) ≤ (Ω.card : ℝ) ∧
      (∀ e ∈ es, ∀ q ∈ Ω,
        inS (U (e q).1.1 ⊔ U (e q).1.2) (U ((e q).1.1 + (e q).1.2))
          (triDefect M0 (e q).1.1 (e q).1.2)) := by
  induction es with
  | nil =>
      refine ⟨Ω0, fun _ => ⊥, Subset.refl _, fun _ => rfl, fun _ => by simp,
        by simpa [iterBudget_zero] using hΩ0_card, fun _ he => by simp at he⟩
  | cons e rest ih =>
      obtain ⟨Ω1, U1, hΩ1_sub, hU1_even, hU1_dim, hΩ1_card, hU1_inS⟩ :=
        ih (fun e' he' q hq => hΩ0_rk e' (List.mem_cons_of_mem e he') q hq)
      have hd1 : 0 ≤ iterBudget R0 rest.length := iterBudget_nonneg (by linarith) rest.length
      obtain ⟨Ω2, Ustep, hΩ2_sub, hUstep_even, hUstep_dim, hΩ2_card, hUstep_inS⟩ :=
        local_step_2B5 hp hSingle M0 hM0_odd hM0_symm r1 Ω1 e
          (iterBudget R0 rest.length) hd1 hΩ1_card
          (fun q hq => hΩ0_rk e (List.mem_cons_self) q (hΩ1_sub hq))
      let U2 : VSpace p n → Submodule (ZMod p) (VSpace p n) := fun g => U1 g ⊔ Ustep g
      have hC0_pos : 0 < C0 := by unfold C0 B0; positivity
      have hC1_eq : C1 = 2000 * (C0 + 1) := rfl
      have hRk : 1 ≤ iterBudget R0 rest.length := one_le_iterBudget hR0 rest.length
      have hR0_le_Rk : R0 ≤ iterBudget R0 rest.length := by
        conv_lhs => rw [← iterBudget_zero R0]
        exact iterBudget_mono (by linarith) (Nat.zero_le _)
      refine ⟨Ω2, U2, hΩ2_sub.trans hΩ1_sub, ?_, ?_, ?_, ?_⟩
      · intro g; simp only [U2, hU1_even g, hUstep_even g]
      · intro g
        have hsup := finrank_sup_le_add (U1 g) (Ustep g)
        have h1 : (Module.finrank (ZMod p) (U1 g) : ℝ) ≤ iterBudget R0 rest.length :=
          le_trans (Nat.cast_le.mpr (hU1_dim g)) (Nat.floor_le hd1)
        have h2 : (Module.finrank (ZMod p) (Ustep g) : ℝ) ≤ 8 * (r1 : ℝ) + 4 * C0 * (r1 : ℝ) := by
          have hf : (Nat.floor (2 * C0 * (r1 : ℝ)) : ℝ) ≤ 2 * C0 * (r1 : ℝ) :=
            Nat.floor_le (by positivity)
          have hcast : (Module.finrank (ZMod p) (Ustep g) : ℝ) ≤
              8 * (r1 : ℝ) + 2 * (Nat.floor (2 * C0 * (r1 : ℝ)) : ℝ) := by
            exact_mod_cast hUstep_dim g
          linarith
        have htot : (Module.finrank (ZMod p) (U2 g) : ℝ) ≤ iterBudget R0 (rest.length + 1) := by
          have hcast : (Module.finrank (ZMod p) (U2 g) : ℝ) ≤
              (Module.finrank (ZMod p) (U1 g) : ℝ) + (Module.finrank (ZMod p) (Ustep g) : ℝ) := by
            exact_mod_cast hsup
          rw [iterBudget_succ]
          unfold Bstep
          rw [hC1_eq]
          nlinarith
        exact Nat.le_floor htot
      · refine le_trans ?_ hΩ2_card
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
        have hexp : 5 * iterBudget R0 rest.length + 4 * C0 * (r1 : ℝ) + 5 ≤
            iterBudget R0 (rest.length + 1) := by
          rw [iterBudget_succ]
          unfold Bstep
          rw [hC1_eq]
          nlinarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hexp)) (pow_nonneg (le_of_lt hNpos) 3)
      · intro e' he' q hq
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact inS_mono (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
            le_sup_right (hUstep_inS q hq)
        · exact inS_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
            le_sup_left (hU1_inS e' hmem q (hΩ2_sub hq))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- One global intersection absorption step on `Ω ⊆ Config V` along a product equivalence
    `e : Config V ≃ α × β` using `SingleCoverHyp p`. -/
lemma global_v0_step {p n : ℕ} [Fact p.Prime] {α β : Type} [Fintype α] [Fintype β]
    (hp : 5 ≤ p) (hSingle : SingleCoverHyp p)
    (e : (VSpace p n × VSpace p n × VSpace p n) ≃ α × β)
    (hcard_ab : (Fintype.card (α × β) : ℝ) = ((p : ℝ) ^ n) ^ 3)
    (R0 : ℝ) (hR0 : 1 ≤ R0) (k : ℕ)
    (Ω : Finset (VSpace p n × VSpace p n × VSpace p n))
    (hΩ_card : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 k) ≤ (Ω.card : ℝ))
    (A : α → Submodule (ZMod p) (VSpace p n))
    (B : β → Submodule (ZMod p) (VSpace p n))
    (hA : ∀ a, Module.finrank (ZMod p) (A a) ≤ Nat.floor (iterBudget R0 k))
    (hB : ∀ b, Module.finrank (ZMod p) (B b) ≤ Nat.floor (iterBudget R0 k)) :
    ∃ (Ω' : Finset (VSpace p n × VSpace p n × VSpace p n))
      (W : Submodule (ZMod p) (VSpace p n)),
      Ω' ⊆ Ω ∧
      Module.finrank (ZMod p) W ≤ Nat.floor (C1 * iterBudget R0 k) ∧
      ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 (k + 1)) ≤ (Ω'.card : ℝ) ∧
      (∀ q ∈ Ω', A (e q).1 ⊓ B (e q).2 ≤ W) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  let Ωab : Finset (α × β) := Ω.map e.toEmbedding
  have hΩab_card : (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-iterBudget R0 k) ≤ (Ωab.card : ℝ) := by
    rw [hcard_ab, Finset.card_map]
    exact hΩ_card
  obtain ⟨Ωab', W, hsub, hcard', hW_dim, hAbs⟩ :=
    global_cover_prod_of_single hp hSingle Ωab A B (iterBudget R0 k) (one_le_iterBudget hR0 k) hA hB hΩab_card
  let Ω' : Finset (VSpace p n × VSpace p n × VSpace p n) := Ωab'.map e.symm.toEmbedding
  refine ⟨Ω', W, ?_, hW_dim, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_map.mp hq with ⟨ab, hab, rfl⟩
    have hmem := hsub hab
    rcases Finset.mem_map.mp hmem with ⟨q0, hq0, hEq⟩
    have : q0 = e.symm ab := by
      have : e q0 = ab := hEq
      exact (e.eq_symm_apply).mpr this
    exact this ▸ hq0
  · rw [Finset.card_map]
    rw [hcard_ab] at hcard'
    refine le_trans ?_ hcard'
    have hexp : C1 * iterBudget R0 k ≤ iterBudget R0 (k + 1) := by
      rw [iterBudget_succ]; unfold Bstep
      have := iterBudget_nonneg (by linarith : 0 ≤ R0) k
      have := C1_pos
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hexp)) (pow_nonneg (le_of_lt hNpos) 3)
  · intro q hq
    rcases Finset.mem_map.mp hq with ⟨ab, hab, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hAbs ab hab

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- One global intersection absorption step on `Ω2 ⊆ V × V` along an equivalence `e : V × V ≃ V × V`. -/
lemma global_v1_step {p n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hSingle : SingleCoverHyp p)
    (e : (VSpace p n × VSpace p n) ≃ (VSpace p n × VSpace p n))
    (R0 : ℝ) (hR0 : 1 ≤ R0) (k : ℕ)
    (Ω2 : Finset (VSpace p n × VSpace p n))
    (hΩ2_card : ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-iterBudget R0 k) ≤ (Ω2.card : ℝ))
    (A B : VSpace p n → Submodule (ZMod p) (VSpace p n))
    (hA : ∀ a, Module.finrank (ZMod p) (A a) ≤ Nat.floor (iterBudget R0 k))
    (hB : ∀ b, Module.finrank (ZMod p) (B b) ≤ Nat.floor (iterBudget R0 k)) :
    ∃ (Ω2' : Finset (VSpace p n × VSpace p n))
      (W : Submodule (ZMod p) (VSpace p n)),
      Ω2' ⊆ Ω2 ∧
      Module.finrank (ZMod p) W ≤ Nat.floor (C1 * iterBudget R0 k) ∧
      ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-iterBudget R0 (k + 1)) ≤ (Ω2'.card : ℝ) ∧
      (∀ xy ∈ Ω2', A (e xy).1 ⊓ B (e xy).2 ≤ W) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have hcard_vv : (Fintype.card (VSpace p n × VSpace p n) : ℝ) = ((p : ℝ) ^ n) ^ 2 := by
    simp [VSpace, Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_two]
  let Ωab : Finset (VSpace p n × VSpace p n) := Ω2.map e.toEmbedding
  have hΩab_card : (Fintype.card (VSpace p n × VSpace p n) : ℝ) * (p : ℝ) ^ (-iterBudget R0 k) ≤
      (Ωab.card : ℝ) := by
    rw [hcard_vv, Finset.card_map]
    exact hΩ2_card
  obtain ⟨Ωab', W, hsub, hcard', hW_dim, hAbs⟩ :=
    global_cover_prod_of_single hp hSingle Ωab A B (iterBudget R0 k) (one_le_iterBudget hR0 k) hA hB hΩab_card
  let Ω2' : Finset (VSpace p n × VSpace p n) := Ωab'.map e.symm.toEmbedding
  refine ⟨Ω2', W, ?_, hW_dim, ?_, ?_⟩
  · intro xy hxy
    rcases Finset.mem_map.mp hxy with ⟨ab, hab, rfl⟩
    rcases Finset.mem_map.mp (hsub hab) with ⟨xy0, hxy0, hEq⟩
    have : xy0 = e.symm ab := by
      have : e xy0 = ab := hEq
      exact (e.eq_symm_apply).mpr this
    exact this ▸ hxy0
  · rw [Finset.card_map]
    rw [hcard_vv] at hcard'
    refine le_trans ?_ hcard'
    have hexp : C1 * iterBudget R0 k ≤ iterBudget R0 (k + 1) := by
      rw [iterBudget_succ]; unfold Bstep
      have := iterBudget_nonneg (by linarith : 0 ≤ R0) k
      have := C1_pos
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hexp)) (sq_nonneg _)
  · intro xy hxy
    rcases Finset.mem_map.mp hxy with ⟨ab, hab, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hAbs ab hab

set_option maxRecDepth 4096 in
private lemma budget_ninety {R : ℝ} (hR : 1 ≤ R) :
    iterBudget (60007 * R) 90 ≤ Dstar R := by
  have h6 : (6 : ℝ) ^ 90 ≤ C1 ^ 2 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (show 90 ≤ 162 by decide)).trans six_pow_162_le_C1_sq
  have hb : Bstep ^ 90 ≤ C1 ^ 170 := by
    rw [Bstep, mul_pow]
    refine (mul_le_mul_of_nonneg_right h6 (pow_nonneg C1_pos.le 90)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_C1 (by decide)
  unfold iterBudget Dstar
  rw [← mul_assoc, mul_comm _ 60007]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num) hb (pow_nonneg Bstep_pos.le _) (by norm_num)) (by linarith)

set_option maxRecDepth 4096 in
/-- The global absorption steps have room for a factor of two. -/
lemma budget_87_le_half_Dstar {R : ℝ} (hR : 1 ≤ R) :
    iterBudget (60007 * R) 87 ≤ Dstar R / 2 := by
  have h0 : 0 ≤ 60007 * R := by linarith
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ iterBudget (60007 * R) 88 := by
      rw [iterBudget_succ _ 87, mul_comm _ 2]
      exact mul_le_mul_of_nonneg_right (by unfold Bstep; linarith [one_le_C1]) (iterBudget_nonneg h0 _)
    _ ≤ iterBudget (60007 * R) 90 := iterBudget_mono h0 (by decide)
    _ ≤ Dstar R := budget_ninety hR


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Master bridge theorem discharging `U4Steps1to4Bridge.TripleExactUpstreamHyp p`
    directly from `TripleExact.build_triple_exact_config` and `SingleCoverHyp p`. -/
theorem triple_exact_bridge {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    TripleExactUpstreamHyp p := by
  intro hSingle n R hR1 r0 η0 hr0_le hη0_ge hη0_le1 H' M hM_symm hquads
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
  have hη0_pos : 0 < η0 := lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hη0_ge
  -- Step 1: Invoke `TripleExact.build_triple_exact_config`.
  have hquads_te : η0 * ((p : ℝ) ^ n) ^ 3 ≤
      ((TripleExact.quads H' (fun a b c d =>
        TripleExact.rk (M a + M d - M b - M c) ≤ r0)).card : ℝ) :=
    le_trans hquads (filter_triples_le_quads_card H' M r0)
  obtain ⟨M0, Ω_te, r1, ρ0, hr1_te, hΩ_te_card, hρ0_te, hM0_odd, hM0_symm_te,
      hpair_rk, hwit_te, _, _, _, _⟩ :=
    TripleExact.build_triple_exact_config hp H' M (fun h _ => isSymMat_of_dotV (hM_symm h))
      r0 η0 hη0_pos hη0_le1 hquads_te
  have hM0_symm : ∀ h x y, dotV (M0 h x) y = dotV (M0 h y) x :=
    fun h => dotV_of_isSymMat (hM0_symm_te h)
  -- Bound `R_te := 1 + r0 + log(1/η0)/log p <= 3 * R`, so `20002 * R_te + 1 <= R0 := 60007 * R`.
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlog_η0 : Real.log (1 / η0) / Real.log (p : ℝ) ≤ R := by
    rw [div_le_iff₀ hlogp_pos]
    have h1 : (1 / η0 : ℝ) ≤ (p : ℝ) ^ R := by
      rw [one_div]
      have hi := inv_anti₀ (Real.rpow_pos_of_pos hp0 _) hη0_ge
      rwa [Real.rpow_neg hp0.le, inv_inv] at hi
    have h2 := Real.log_le_log (one_div_pos.mpr hη0_pos) h1
    rwa [Real.log_rpow hp0] at h2
  let R_te : ℝ := 1 + (r0 : ℝ) + Real.log (1 / η0) / Real.log (p : ℝ)
  have hRte_le : R_te ≤ 3 * R := by unfold R_te; linarith
  let R0 : ℝ := 60007 * R
  have hR0_ge1 : 1 ≤ R0 := by unfold R0; linarith
  have h20002_le_R0 : 20002 * R_te ≤ R0 := by unfold R0; linarith
  have hr1_le_R0 : (r1 : ℝ) ≤ R0 := by
    have h1 : (r1 : ℝ) ≤ (Nat.ceil (20002 * R_te) : ℝ) := Nat.cast_le.mpr hr1_te
    have h2 : (Nat.ceil (20002 * R_te) : ℝ) < 20002 * R_te + 1 := Nat.ceil_lt_add_one (by
      unfold R_te
      have h0 : 0 ≤ Real.log (1 / η0) / Real.log (p : ℝ) :=
        div_nonneg (Real.log_nonneg (one_le_one_div hη0_pos hη0_le1)) hlogp_pos.le
      have : (0 : ℝ) ≤ (r0 : ℝ) := Nat.cast_nonneg _
      linarith)
    unfold R0; linarith
  have hΩ_te_R0 : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-R0) ≤ (Ω_te.card : ℝ) := by
    refine le_trans ?_ hΩ_te_card
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg h20002_le_R0)) (pow_nonneg (le_of_lt hNpos) 3)
  -- Step 2: Run the 72 sequential local selection steps over all `(k, j, m) : Fin 6 × Fin 4 × Fin 3`.
  let allIdx := (Finset.univ : Finset (Fin 6 × Fin 4 × Fin 3)).toList
  have hallIdx_mem : ∀ idx : Fin 6 × Fin 4 × Fin 3, idx ∈ allIdx := by simp [allIdx]
  have hallIdx_len : allIdx.length = 72 := by simp [allIdx]
  let es : List ((VSpace p n × VSpace p n × VSpace p n) ≃
      (VSpace p n × VSpace p n) × VSpace p n) := allIdx.map (localProjEquiv p n)
  have hes_len : es.length = 72 := by simp [es, hallIdx_len]
  have hΩ_rk_es : ∀ e ∈ es, ∀ q ∈ Ω_te,
      Module.finrank (ZMod p) (LinearMap.range (triDefect M0 (e q).1.1 (e q).1.2)) ≤ r1 := by
    intro e he q hq
    rcases List.mem_map.mp he with ⟨⟨k, j, m⟩, _, rfl⟩
    have htri := triDefect_triSwap M0 m
      ((permEquiv p n k).trans (pairProjEquiv p n j) q).1.1
      ((permEquiv p n k).trans (pairProjEquiv p n j) q).1.2
    have hpair := hpair_rk q hq _ _ (configPair_of_permPair_proj q k j)
    have hodd : ∀ u v, triDefect M0 u v = M0 u + M0 v - M0 (u + v) := by
      intro u v
      simp only [triDefect, show -u - v = -(u + v) by abel, hM0_odd, sub_eq_add_neg]
    change Module.finrank (ZMod p) (LinearMap.range
      (triDefect M0 (triSwapEquiv p n m ((permEquiv p n k).trans (pairProjEquiv p n j) q).1).1
                    (triSwapEquiv p n m ((permEquiv p n k).trans (pairProjEquiv p n j) q).1).2)) ≤ r1
    rw [htri, hodd]
    exact hpair
  obtain ⟨Ω72, U, hΩ72_sub, hU_even, hU_dim, hΩ72_card, hU_inS⟩ :=
    local_fold_list hp hSingle M0 hM0_odd hM0_symm r1 R0 hR0_ge1 hr1_le_R0 es Ω_te hΩ_te_R0 hΩ_rk_es
  rw [hes_len] at hU_dim hΩ72_card
  -- Helper: from `hU_inS`, every `(k, j)` pair `(u, v)` on `q ∈ Ω72` satisfies all 3 `inS` bounds.
  have hK_symm : ∀ u v x y, dotV (triDefect M0 u v x) y = dotV (triDefect M0 u v y) x := by
    intro u v x y
    simp only [triDefect, LinearMap.add_apply, dotV_add_left]
    rw [hM0_symm u x y, hM0_symm v x y, hM0_symm (-u - v) x y]
  have hU_pair_inS : ∀ q ∈ Ω72, ∀ (k : Fin 6) (j : Fin 4),
      let uv := ((permEquiv p n k).trans (pairProjEquiv p n j) q).1
      inS (U uv.1 ⊔ U uv.2) (U (uv.1 + uv.2)) (triDefect M0 uv.1 uv.2) ∧
      inS (U uv.2) (U uv.1 ⊔ U (uv.1 + uv.2)) (triDefect M0 uv.1 uv.2) := by
    intro q hq k j
    dsimp only
    set uv := ((permEquiv p n k).trans (pairProjEquiv p n j) q).1
    constructor
    · have hm0 : localProjEquiv p n (k, j, 0) ∈ es :=
        List.mem_map.mpr ⟨(k, j, 0), hallIdx_mem _, rfl⟩
      simpa [localProjEquiv, triSwapEquiv, uv] using hU_inS _ hm0 q hq
    · have hm1 : localProjEquiv p n (k, j, 1) ∈ es :=
        List.mem_map.mpr ⟨(k, j, 1), hallIdx_mem _, rfl⟩
      have h1 := hU_inS _ hm1 q hq
      have htri := triDefect_triSwap M0 1 uv.1 uv.2
      have hsum : uv.1 + (-uv.1 - uv.2) = -uv.2 := by abel
      have hneg1 : -uv.1 - uv.2 = -(uv.1 + uv.2) := by abel
      simp only [localProjEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst] at h1
      change inS (U (triSwapEquiv p n 1 uv).1 ⊔ U (triSwapEquiv p n 1 uv).2)
        (U ((triSwapEquiv p n 1 uv).1 + (triSwapEquiv p n 1 uv).2))
        (triDefect M0 (triSwapEquiv p n 1 uv).1 (triSwapEquiv p n 1 uv).2) at h1
      rw [htri] at h1
      simp only [triSwapEquiv, Equiv.coe_fn_mk, hsum] at h1
      rw [hneg1, hU_even, hU_even] at h1
      exact inS_symm_swap (hK_symm uv.1 uv.2) h1
  -- Step 3: Define `J x y` with `range (J x y) <= U x`, `range (J x y)^T <= U x`,
  -- and `E x y = K x y - J x y ∈ inS (U y) (U (x + y))` whenever `hK1 ∧ hK2`.
  let J (x y : VSpace p n) : MatSpace p n :=
    if h : inS (U x ⊔ U y) (U (x + y)) (triDefect M0 x y) ∧
           inS (U y) (U x ⊔ U (x + y)) (triDefect M0 x y)
    then Classical.choose (extract_J_decomp (hK_symm x y) h.1 h.2)
    else 0
  have hJ_rng : ∀ x y, LinearMap.range (J x y) ≤ U x := by
    intro x y; simp only [J]; split_ifs with h
    · exact (Classical.choose_spec (extract_J_decomp (hK_symm x y) h.1 h.2)).1
    · simp
  have hJ_tr_rng : ∀ x y, LinearMap.range (transposeLinear (J x y)) ≤ U x := by
    intro x y; simp only [J]; split_ifs with h
    · exact (Classical.choose_spec (extract_J_decomp (hK_symm x y) h.1 h.2)).2.1
    · have ht : transposeLinear (0 : MatSpace p n) = 0 :=
        transposeLinear_symm_eq (by simp [dotV])
      rw [ht]; simp
  have hJ_E : ∀ x y,
      inS (U x ⊔ U y) (U (x + y)) (triDefect M0 x y) →
      inS (U y) (U x ⊔ U (x + y)) (triDefect M0 x y) →
      inS (U y) (U (x + y)) (triDefect M0 x y - J x y) := by
    intro x y h1 h2
    have h : inS (U x ⊔ U y) (U (x + y)) (triDefect M0 x y) ∧
             inS (U y) (U x ⊔ U (x + y)) (triDefect M0 x y) := ⟨h1, h2⟩
    simp only [J, h, ↓reduceDIte]
    exact (Classical.choose_spec (extract_J_decomp (hK_symm x y) h1 h2)).2.2
  -- Step 4: 12 sequential `V0` absorption steps (2 intersections × 6 permutations).
  have hcard_v2 : (Fintype.card (VSpace p n × (VSpace p n × VSpace p n)) : ℝ) = ((p : ℝ) ^ n) ^ 3 := by
    simp [VSpace, Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_succ, pow_two, mul_assoc]
  -- Two `Config V ≃ V × (V × V)` equivalences for each permutation `k : Fin 6`.
  let eV0_1 (k : Fin 6) : (VSpace p n × VSpace p n × VSpace p n) ≃ VSpace p n × (VSpace p n × VSpace p n) :=
    permEquiv p n k
  let eV0_2 (k : Fin 6) : (VSpace p n × VSpace p n × VSpace p n) ≃ VSpace p n × (VSpace p n × VSpace p n) :=
    (permEquiv p n k).trans
      { toFun := fun ⟨x, y, t⟩ => (x, (x + y, x + t))
        invFun := fun ⟨x, s, w⟩ => (x, s - x, w - x)
        left_inv := fun ⟨x, y, t⟩ => by ext <;> simp <;> abel
        right_inv := fun ⟨x, s, w⟩ => by ext <;> simp <;> abel }
  let B_V0 (pq : VSpace p n × VSpace p n) : Submodule (ZMod p) (VSpace p n) :=
    U pq.1 ⊔ U pq.2 ⊔ U (pq.2 - pq.1)
  have hB_V0_dim : ∀ pq, Module.finrank (ZMod p) (B_V0 pq) ≤ 3 * Nat.floor (iterBudget R0 72) := by
    intro pq
    have h1 := finrank_sup_le_add (U pq.1 ⊔ U pq.2) (U (pq.2 - pq.1))
    have h2 := finrank_sup_le_add (U pq.1) (U pq.2)
    have ha := hU_dim pq.1; have hb := hU_dim pq.2; have hc := hU_dim (pq.2 - pq.1)
    unfold B_V0; omega
  have h3_le_73 : ∀ m, 73 ≤ m → 3 * Nat.floor (iterBudget R0 72) ≤ Nat.floor (iterBudget R0 m) := by
    intro m hm
    have h72 : 0 ≤ iterBudget R0 72 := iterBudget_nonneg (zero_le_one.trans hR0_ge1) 72
    have hf : (Nat.floor (iterBudget R0 72) : ℝ) ≤ iterBudget R0 72 := Nat.floor_le h72
    have hgrow : 3 * iterBudget R0 72 ≤ iterBudget R0 m := by
      have h1 : iterBudget R0 73 ≤ iterBudget R0 m := iterBudget_mono (zero_le_one.trans hR0_ge1) hm
      have h2 : 3 * iterBudget R0 72 ≤ iterBudget R0 73 := by
        rw [iterBudget_succ _ 72]
        exact mul_le_mul_of_nonneg_right (by unfold Bstep; linarith only [one_le_C1]) h72
      exact h2.trans h1
    exact Nat.le_floor (by push_cast; linarith only [hf, hgrow])
  have hU_le_m : ∀ m, 73 ≤ m → ∀ g, Module.finrank (ZMod p) (U g) ≤ Nat.floor (iterBudget R0 m) := by
    intro m hm g
    exact le_trans (hU_dim g) (Nat.floor_mono (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)))
  -- Pad step 72 -> 73 so `3 * floor(R_72) <= floor(R_73)`.
  have hΩ73_card : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 73) ≤ (Ω72.card : ℝ) := by
    refine le_trans ?_ hΩ72_card
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega))))
      (pow_nonneg (le_of_lt hNpos) 3)
  -- Sequential fold over the 12 `V0` equivalences `(eV0_1 k, eV0_2 k)` for `k : Fin 6`.
  let v0Equivs : List ((VSpace p n × VSpace p n × VSpace p n) ≃
      VSpace p n × (VSpace p n × VSpace p n)) :=
    (List.finRange 6).flatMap fun k => [eV0_1 k, eV0_2 k]
  have hv0_len : v0Equivs.length = 12 := by
    rfl
  have hv0_fold : ∀ (l : List ((VSpace p n × VSpace p n × VSpace p n) ≃
        VSpace p n × (VSpace p n × VSpace p n))),
      ∃ (Ωv : Finset (VSpace p n × VSpace p n × VSpace p n))
        (V0 : Submodule (ZMod p) (VSpace p n)),
        Ωv ⊆ Ω72 ∧
        Module.finrank (ZMod p) V0 ≤ l.length * Nat.floor (C1 * iterBudget R0 (73 + l.length)) ∧
        ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 (73 + l.length)) ≤ (Ωv.card : ℝ) ∧
        (∀ e ∈ l, ∀ q ∈ Ωv, U (e q).1 ⊓ B_V0 (e q).2 ≤ V0) := by
    intro l
    induction l with
    | nil =>
        exact ⟨Ω72, ⊥, Subset.refl _, by simp, by simpa using hΩ73_card, fun _ h => by simp at h⟩
    | cons e rest ih =>
        obtain ⟨Ω1, V1', hsub1, hdim1, hcard1, habs1⟩ := ih
        obtain ⟨Ω2, Wstep, hsub2, hWdim, hcard2, habs2⟩ :=
          global_v0_step hp hSingle e hcard_v2 R0 hR0_ge1 (73 + rest.length) Ω1 hcard1
            U B_V0 (hU_le_m _ (by omega))
            (fun pq => le_trans (hB_V0_dim pq) (h3_le_73 _ (by omega)))
        refine ⟨Ω2, V1' ⊔ Wstep, hsub2.trans hsub1, ?_, ?_, ?_⟩
        · have hsup := finrank_sup_le_add V1' Wstep
          have hmono1 : Nat.floor (C1 * iterBudget R0 (73 + rest.length)) ≤
              Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) :=
            Nat.floor_mono (mul_le_mul_of_nonneg_left
              (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)) (le_of_lt C1_pos))
          have hlen : (e :: rest).length = rest.length + 1 := rfl
          rw [hlen]
          have hmul : rest.length * Nat.floor (C1 * iterBudget R0 (73 + rest.length)) ≤
              rest.length * Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) :=
            Nat.mul_le_mul_left rest.length hmono1
          have h1 : Module.finrank (ZMod p) Wstep ≤
              Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) := le_trans hWdim hmono1
          have hmul2 : (rest.length + 1) * Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) =
              rest.length * Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) +
              Nat.floor (C1 * iterBudget R0 (73 + (rest.length + 1))) := by ring
          rw [hmul2]
          exact hsup.trans (Nat.add_le_add (hdim1.trans hmul) h1)
        · simpa [List.length_cons, Nat.add_assoc] using hcard2
        · intro e' he' q hq
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact (habs2 q hq).trans le_sup_right
          · exact (habs1 e' hmem q (hsub2 hq)).trans le_sup_left
  obtain ⟨Ω85, V0, hΩ85_sub, hV0_dim_raw, hΩ85_card, hV0_abs⟩ := hv0_fold v0Equivs
  rw [hv0_len] at hV0_dim_raw hΩ85_card
  -- Step 5: Fix `t0` with average-or-better fiber density in `Ω85`, set `F a = J a t0`, `X a = U a ⊔ V0`.
  have hpick_t0 : ∃ t0 : VSpace p n,
      ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-iterBudget R0 85) ≤
        ((Finset.univ.filter (fun ab : VSpace p n × VSpace p n => (ab.1, ab.2, t0) ∈ Ω85)).card : ℝ) := by
    by_contra hnone; push_neg at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := VSpace p n))
      (fun t0 _ => hnone t0)
    have hL : (∑ t0 : VSpace p n,
        ((Finset.univ.filter (fun ab : VSpace p n × VSpace p n => (ab.1, ab.2, t0) ∈ Ω85)).card : ℝ)) =
        (Ω85.card : ℝ) := by
      have h1 : (∑ t0 : VSpace p n,
          (Finset.univ.filter (fun ab : VSpace p n × VSpace p n => (ab.1, ab.2, t0) ∈ Ω85)).card) =
          Ω85.card := by
        simp only [Finset.card_filter]
        let eT : VSpace p n × (VSpace p n × VSpace p n) ≃ VSpace p n × VSpace p n × VSpace p n :=
          { toFun := fun ⟨t, a, b⟩ => (a, b, t)
            invFun := fun ⟨a, b, t⟩ => (t, a, b)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp eT (fun q => if q ∈ Ω85 then (1 : ℕ) else 0)).trans (by simp)
      exact_mod_cast h1
    have hR : (∑ _t0 : VSpace p n, ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-iterBudget R0 85)) =
        ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-iterBudget R0 85) := by
      simp [VSpace, Fintype.card_fun, ZMod.card]; ring
    rw [hL, hR] at hlt
    exact hlt.not_ge hΩ85_card
  obtain ⟨t0, ht0_card⟩ := hpick_t0
  let Ω_t0 : Finset (VSpace p n × VSpace p n) :=
    Finset.univ.filter (fun ab : VSpace p n × VSpace p n => (ab.1, ab.2, t0) ∈ Ω85)
  let F : VSpace p n → MatSpace p n := fun a => J a t0
  let X : VSpace p n → Submodule (ZMod p) (VSpace p n) := fun a => U a ⊔ V0
  -- On `Ω_t0`, `triDefect (M0 - F) a b` lies in `inS (X y) (X z)` for all 6 permutations of `(a, b, -a-b)`.
  have hDF_inS : ∀ ab ∈ Ω_t0, ∀ k : Fin 6,
      let qk := permEquiv p n k (ab.1, ab.2, t0)
      inS (X qk.2.1) (X (qk.1 + qk.2.1))
        ((M0 ab.1 - F ab.1) + (M0 ab.2 - F ab.2) + (M0 (-ab.1 - ab.2) - F (-ab.1 - ab.2))) := by
    intro ⟨a, b⟩ hab k
    dsimp only
    have hq85 : (a, b, t0) ∈ Ω85 := (Finset.mem_filter.mp hab).2
    have hq72 : (a, b, t0) ∈ Ω72 := hΩ85_sub hq85
    set qk := permEquiv p n k (a, b, t0)
    set x := qk.1; set y := qk.2.1; set z := -x - y
    have hqk_t : qk.2.2 = t0 := by fin_cases k <;> rfl
    -- Verify `triDefect (M0 - F) a b = triDefect (M0 - F) x y`.
    have htri_eq : (M0 a - F a) + (M0 b - F b) + (M0 (-a - b) - F (-a - b)) =
        (M0 x - F x) + (M0 y - F y) + (M0 z - F z) := by
      fin_cases k
      all_goals
        simp only [x, y, z, qk, permEquiv, Equiv.refl_apply, Equiv.coe_fn_mk]
        try (have : -a - (-a - b) = b := by abel; rw [this])
        try (have : -(-a - b) - a = b := by abel; rw [this])
        try (have : -b - (-a - b) = a := by abel; rw [this])
        try (have : -(-a - b) - b = a := by abel; rw [this])
        try (have : -b - a = -a - b := by abel; rw [this])
        try abel
    rw [htri_eq]
    -- Cocycle decomposition of `J x y - J x t0`:
    have hcocycle : J x y - J x t0 =
        triDefect M0 y (t0 - y) - triDefect M0 (x + y) (t0 - y) -
        (triDefect M0 x y - J x y) + (triDefect M0 x t0 - J x t0) := by
      have h1 : -y - (t0 - y) = -t0 := by abel
      have h2 : -(x + y) - (t0 - y) = -x - t0 := by abel
      have h3 : -x - y = -(x + y) := by abel
      unfold triDefect
      rw [h1, h2, h3, hM0_odd t0, hM0_odd (x + y)]
      abel
    have hp0 := hU_pair_inS (a, b, t0) hq72 k 0
    have hp1' := hU_pair_inS (a, b, t0) hq72 k 1
    have hp2' := hU_pair_inS (a, b, t0) hq72 k 2
    have hp3' := hU_pair_inS (a, b, t0) hq72 k 3
    change (permEquiv p n k (a, b, t0)).2.2 = t0 at hqk_t
    simp only [pairProjEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hqk_t] at hp0 hp1' hp2' hp3'
    have hE_xy : inS (U y) (U (x + y)) (triDefect M0 x y - J x y) := hJ_E x y hp0.1 hp0.2
    have hE_xt : inS (U t0) (U (x + t0)) (triDefect M0 x t0 - J x t0) := hJ_E x t0 hp1'.1 hp1'.2
    have hyt : inS (U (t0 - y)) (U y ⊔ U t0) (triDefect M0 y (t0 - y)) := by
      have ht : inS (U (t0 - y)) (U y ⊔ U (y + (t0 - y))) (triDefect M0 y (t0 - y)) := hp2'.2
      rwa [show y + (t0 - y) = t0 by abel] at ht
    have hxyt : inS (U (t0 - y)) (U (x + y) ⊔ U (x + t0)) (triDefect M0 (x + y) (t0 - y)) := by
      have ht : inS (U (t0 - y)) (U (x + y) ⊔ U (x + y + (t0 - y)))
          (triDefect M0 (x + y) (t0 - y)) := hp3'.2
      rwa [show x + y + (t0 - y) = x + t0 by abel] at ht
    let BL := U y ⊔ U t0 ⊔ U (t0 - y)
    let BR := U (x + y) ⊔ U (x + t0) ⊔ U (t0 - y)
    have hJdiff_BLBR : inS BL BR (J x y - J x t0) := by
      rw [hcocycle]
      apply inS_add
      · apply inS_sub
        · apply inS_sub
          · exact inS_mono le_sup_left le_sup_right (inS_symm_swap (hK_symm y (t0 - y)) hyt)
          · exact inS_mono le_sup_right le_sup_left hxyt
        · exact inS_mono (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left) hE_xy
      · exact inS_mono (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left) hE_xt
    -- Intersect both sides with `U x`, then absorb into `V0`.
    have hJdiff_UxL : inS (U x) BR (J x y - J x t0) :=
      inS_sub (inS_of_range_le (hJ_rng x y)) (inS_of_range_le (hJ_rng x t0))
    have hJdiff_UxR : inS (U x ⊓ BL) (U x) (J x y - J x t0) :=
      inS_sub (inS_of_transpose_range_le (hJ_tr_rng x y)) (inS_of_transpose_range_le (hJ_tr_rng x t0))
    have hJdiff_inf : inS (U x ⊓ BL) (U x ⊓ BR) (J x y - J x t0) :=
      by simpa only [sup_idem] using inS_inf_right hJdiff_UxR (inS_inf_left hJdiff_UxL hJdiff_BLBR)
    have hmem1 : eV0_1 k ∈ v0Equivs := by
      simp only [v0Equivs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨k, List.mem_finRange k, Or.inl rfl⟩
    have hmem2 : eV0_2 k ∈ v0Equivs := by
      simp only [v0Equivs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨k, List.mem_finRange k, Or.inr rfl⟩
    have hL_le_V0 : U x ⊓ BL ≤ V0 := by
      simpa [eV0_1, B_V0, BL, x, y, qk, hqk_t] using hV0_abs (eV0_1 k) hmem1 (a, b, t0) hq85
    have hR_le_V0 : U x ⊓ BR ≤ V0 := by
      have hsub : x + t0 - (x + y) = t0 - y := by abel
      simpa [eV0_2, B_V0, BR, x, y, qk, hqk_t, hsub] using hV0_abs (eV0_2 k) hmem2 (a, b, t0) hq85
    have hJdiff_V0 : inS V0 V0 (J x y - J x t0) := inS_mono hL_le_V0 hR_le_V0 hJdiff_inf
    -- Assemble `(M0 x - F x) + (M0 y - F y) + (M0 z - F z) = (K x y - J x y) + (J x y - F x) - F y - F z`.
    have hdecomp : (M0 x - F x) + (M0 y - F y) + (M0 z - F z) =
        (triDefect M0 x y - J x y) + (J x y - J x t0) - F y - F z := by
      simp only [triDefect, F, z]; abel
    rw [hdecomp]
    have hFy : inS (X y) (X (x + y)) (F y) :=
      inS_of_range_le ((hJ_rng y t0).trans le_sup_left)
    have hFz : inS (X y) (X (x + y)) (F z) := by
      have hUz : U z = U (x + y) := by
        have : z = -(x + y) := by simp only [z]; abel
        rw [this, hU_even]
      exact inS_of_transpose_range_le ((hJ_tr_rng z t0).trans (by rw [hUz]; exact le_sup_left))
    exact inS_sub (inS_sub (inS_add (inS_mono le_sup_left le_sup_left hE_xy)
      (inS_mono le_sup_right le_sup_right hJdiff_V0)) hFy) hFz
  -- Step 6: 3 sequential `V1` steps on `Ω_t0` for `(a, b)`, `(a, -a-b)`, `(b, -a-b)`.
  have hX_dim_87 : ∀ g, Module.finrank (ZMod p) (X g) ≤ Nat.floor (iterBudget R0 87) := by
    intro g
    have hsup := finrank_sup_le_add (U g) V0
    have h85_nn : 0 ≤ iterBudget R0 85 := iterBudget_nonneg (zero_le_one.trans hR0_ge1) 85
    have hU85 : (Module.finrank (ZMod p) (U g) : ℝ) ≤ iterBudget R0 85 :=
      le_trans (Nat.cast_le.mpr (hU_dim g))
        (le_trans (Nat.floor_le (iterBudget_nonneg (zero_le_one.trans hR0_ge1) 72))
          (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)))
    have hV0_85 : (Module.finrank (ZMod p) V0 : ℝ) ≤ 12 * (C1 * iterBudget R0 85) := by
      have hf : (Nat.floor (C1 * iterBudget R0 85) : ℝ) ≤ C1 * iterBudget R0 85 :=
        Nat.floor_le (mul_nonneg (le_of_lt C1_pos) h85_nn)
      have hcast : (Module.finrank (ZMod p) V0 : ℝ) ≤ 12 * (Nat.floor (C1 * iterBudget R0 85) : ℝ) := by
        exact_mod_cast hV0_dim_raw
      linarith only [hf, hcast]
    have htot : (Module.finrank (ZMod p) (X g) : ℝ) ≤ iterBudget R0 87 := by
      have hcast : (Module.finrank (ZMod p) (X g) : ℝ) ≤
          (Module.finrank (ZMod p) (U g) : ℝ) + (Module.finrank (ZMod p) V0 : ℝ) := by
        exact_mod_cast hsup
      rw [iterBudget_succ _ 86, iterBudget_succ _ 85]
      unfold Bstep
      have h1 := le_mul_of_one_le_left h85_nn one_le_C1
      have h2 := mul_le_mul_of_nonneg_right one_le_C1 (mul_nonneg C1_pos.le h85_nn)
      linarith only [hcast, hU85, hV0_85, h1, h2, h85_nn]
    exact Nat.le_floor htot
  have hΩ87_card : ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-iterBudget R0 87) ≤ (Ω_t0.card : ℝ) := by
    refine le_trans ?_ ht0_card
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega))))
      (sq_nonneg _)
  -- Step 87 -> 88: absorb `X a ⊓ X b <= W_ab`.
  obtain ⟨Ω88, W_ab, h88_sub, hWab_dim, h88_card, h88_abs⟩ :=
    global_v1_step hp hSingle (triSwapEquiv p n 0) R0 hR0_ge1 87 Ω_t0 hΩ87_card X X hX_dim_87 hX_dim_87
  -- Step 88 -> 89: absorb `X a ⊓ X (-a - b) <= W_ac`.
  have hX_dim_88 : ∀ g, Module.finrank (ZMod p) (X g) ≤ Nat.floor (iterBudget R0 88) :=
    fun g => le_trans (hX_dim_87 g) (Nat.floor_mono (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)))
  obtain ⟨Ω89, W_ac, h89_sub, hWac_dim, h89_card, h89_abs⟩ :=
    global_v1_step hp hSingle (triSwapEquiv p n 1) R0 hR0_ge1 88 Ω88 h88_card X X hX_dim_88 hX_dim_88
  -- Step 89 -> 90: absorb `X b ⊓ X (-a - b) <= W_bc`.
  have hX_dim_89 : ∀ g, Module.finrank (ZMod p) (X g) ≤ Nat.floor (iterBudget R0 89) :=
    fun g => le_trans (hX_dim_87 g) (Nat.floor_mono (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)))
  obtain ⟨Ω90, W_bc, h90_sub, hWbc_dim, h90_card, h90_abs⟩ :=
    global_v1_step hp hSingle (triSwapEquiv p n 2) R0 hR0_ge1 89 Ω89 h89_card X X hX_dim_89 hX_dim_89
  let V1 : Submodule (ZMod p) (VSpace p n) := W_ab ⊔ W_ac ⊔ W_bc
  -- Check budget: `3 * C1 * iterBudget R0 89 <= iterBudget R0 90 <= Dstar R`.
  have hB90_le_Dstar : iterBudget R0 90 ≤ Dstar R := by
    exact budget_ninety hR1
  -- Define `A_wit` (all directions `a` with `>= ρ0 * N` witnesses).
  let A_wit : Finset (VSpace p n) :=
    Finset.univ.filter (fun a => ρ0 * (p : ℝ) ^ n ≤
      ((Finset.univ.filter (fun u : VSpace p n =>
        u ∈ H' ∧ u + a ∈ H' ∧
        Module.finrank (ZMod p) (LinearMap.range (M u - M (u + a) - M0 a)) ≤ r1)).card : ℝ))
  refine ⟨M0, F, V1, Ω90, A_wit, r1, ρ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `finrank V1 <= floor (Dstar R)`
    have hsup1 := finrank_sup_le_add (W_ab ⊔ W_ac) W_bc
    have hsup2 := finrank_sup_le_add W_ab W_ac
    have h89_nn : 0 ≤ iterBudget R0 89 := iterBudget_nonneg (zero_le_one.trans hR0_ge1) 89
    have hm1 : C1 * iterBudget R0 87 ≤ C1 * iterBudget R0 89 :=
      mul_le_mul_of_nonneg_left (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)) (le_of_lt C1_pos)
    have hm2 : C1 * iterBudget R0 88 ≤ C1 * iterBudget R0 89 :=
      mul_le_mul_of_nonneg_left (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega)) (le_of_lt C1_pos)
    have hf1 : (Module.finrank (ZMod p) W_ab : ℝ) ≤ C1 * iterBudget R0 89 :=
      le_trans (Nat.cast_le.mpr hWab_dim)
        (le_trans (Nat.floor_le (mul_nonneg (le_of_lt C1_pos) (iterBudget_nonneg (zero_le_one.trans hR0_ge1) 87))) hm1)
    have hf2 : (Module.finrank (ZMod p) W_ac : ℝ) ≤ C1 * iterBudget R0 89 :=
      le_trans (Nat.cast_le.mpr hWac_dim)
        (le_trans (Nat.floor_le (mul_nonneg (le_of_lt C1_pos) (iterBudget_nonneg (zero_le_one.trans hR0_ge1) 88))) hm2)
    have hf3 : (Module.finrank (ZMod p) W_bc : ℝ) ≤ C1 * iterBudget R0 89 :=
      le_trans (Nat.cast_le.mpr hWbc_dim) (Nat.floor_le (mul_nonneg (le_of_lt C1_pos) h89_nn))
    have hcast : (Module.finrank (ZMod p) V1 : ℝ) ≤
        (Module.finrank (ZMod p) W_ab : ℝ) + (Module.finrank (ZMod p) W_ac : ℝ) +
        (Module.finrank (ZMod p) W_bc : ℝ) := by exact_mod_cast (by exact hsup1.trans (Nat.add_le_add_right hsup2 _) : Module.finrank (ZMod p) V1 ≤
          Module.finrank (ZMod p) W_ab + Module.finrank (ZMod p) W_ac + Module.finrank (ZMod p) W_bc)
    have h3 : 3 * (C1 * iterBudget R0 89) ≤ iterBudget R0 90 := by
      rw [iterBudget_succ _ 89]; unfold Bstep
      linarith only [mul_nonneg C1_pos.le h89_nn]
    exact Nat.le_floor (by linarith only [hcast, hf1, hf2, hf3, h3, hB90_le_Dstar])
  · -- `r1 <= floor (Dstar R)`
    have hR0_le : R0 ≤ iterBudget R0 90 := by
      exact (iterBudget_zero R0).symm.le.trans (iterBudget_mono (zero_le_one.trans hR0_ge1) (Nat.zero_le _))
    exact Nat.le_floor (hr1_le_R0.trans (hR0_le.trans hB90_le_Dstar))
  · -- `∀ a, finrank (range (F a)) <= floor (Dstar R)`
    intro a
    have hle : Module.finrank (ZMod p) (LinearMap.range (F a)) ≤ Module.finrank (ZMod p) (U a) :=
      Submodule.finrank_mono (hJ_rng a t0)
    have h72_le : iterBudget R0 72 ≤ Dstar R :=
      le_trans (iterBudget_mono (zero_le_one.trans hR0_ge1) (by omega : 72 ≤ 90)) hB90_le_Dstar
    exact le_trans hle (le_trans (hU_dim a) (Nat.floor_mono h72_le))
  · -- `p^(-Dstar R) <= ρ0`
    refine le_trans ?_ hρ0_te
    have hR0_le : R0 ≤ iterBudget R0 90 := by
      exact (iterBudget_zero R0).symm.le.trans (iterBudget_mono (zero_le_one.trans hR0_ge1) (Nat.zero_le _))
    exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (h20002_le_R0.trans (hR0_le.trans hB90_le_Dstar)))
  · -- `Ω90 ⊆ A_wit ×ˢ A_wit`
    intro ⟨a, b⟩ hab
    have h85 : (a, b, t0) ∈ Ω85 := (Finset.mem_filter.mp (h88_sub (h89_sub (h90_sub hab)))).2
    have hte : (a, b, t0) ∈ Ω_te := hΩ72_sub (hΩ85_sub h85)
    have hw0 := hwit_te (a, b, t0) hte 0
    have hw1 := hwit_te (a, b, t0) hte 1
    have hwit_eq : ∀ h : VSpace p n,
        TripleExact.witnesses H' M M0 r1 h =
          Finset.univ.filter (fun u : VSpace p n =>
            u ∈ H' ∧ u + h ∈ H' ∧
            Module.finrank (ZMod p) (LinearMap.range (M u - M (u + h) - M0 h)) ≤ r1) := by
      intro h; ext u; simp [TripleExact.memWitnesses, TripleExact.rk]
    rw [Finset.mem_product]
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [TripleExact.forms, hwit_eq] using hw0
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [TripleExact.forms, hwit_eq] using hw1
  · -- `N^2 * p^(-Dstar R) <= Ω90.card`
    refine le_trans ?_ h90_card
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hB90_le_Dstar)) (sq_nonneg _)
  · -- `∀ x y, (x, y) ∈ Ω90 → inS V1 V1 (triDefect (M0 - F) x y)`
    intro a b hab
    have hab_t0 : (a, b) ∈ Ω_t0 := h88_sub (h89_sub (h90_sub hab))
    have hX_even : ∀ g, X (-g) = X g := fun g => by simp only [X, hU_even g]
    let D := (M0 a - F a) + (M0 b - F b) + (M0 (-a - b) - F (-a - b))
    -- From `hDF_inS` for `k = 0, 1, 2, 3, 4, 5`:
    have h_bc : inS (X b) (X (-a - b)) D := by
      have h := hDF_inS (a, b) hab_t0 0
      change inS (X b) (X (a + b)) D at h
      rwa [show -a - b = -(a + b) by abel, hX_even]
    have h_ac : inS (X a) (X (-a - b)) D := by
      have h := hDF_inS (a, b) hab_t0 1
      change inS (X a) (X (b + a)) D at h
      rwa [show -a - b = -(b + a) by abel, hX_even]
    have h_cb : inS (X (-a - b)) (X b) D := by
      have h := hDF_inS (a, b) hab_t0 2
      simpa [permEquiv, D, show a + (-a - b) = -b by abel, hX_even] using h
    have h_ab : inS (X a) (X b) D := by
      have h := hDF_inS (a, b) hab_t0 3
      simpa [permEquiv, D, show -a - b + a = -b by abel, hX_even] using h
    have h_V1c : inS V1 (X (-a - b)) D :=
      inS_mono ((h88_abs (a, b) (h89_sub (h90_sub hab))).trans (le_sup_left.trans le_sup_left))
        le_rfl (by simpa only [sup_idem, triSwapEquiv, Equiv.refl_apply, Equiv.coe_fn_mk] using inS_inf_left h_ac h_bc)
    have h_V1b : inS V1 (X b) D :=
      inS_mono ((h89_abs (a, b) (h90_sub hab)).trans (le_sup_right.trans le_sup_left))
        le_rfl (by simpa only [sup_idem, triSwapEquiv, Equiv.refl_apply, Equiv.coe_fn_mk] using inS_inf_left h_ab h_cb)
    exact inS_mono le_rfl ((h90_abs (a, b) hab).trans le_sup_right) (by simpa only [sup_idem, triSwapEquiv, Equiv.refl_apply, Equiv.coe_fn_mk] using inS_inf_right h_V1b h_V1c)
  · -- `∀ a ∈ A_wit, ρ0 * N <= (witnesses ...).card`
    intro a ha
    exact (Finset.mem_filter.mp ha).2

end

end Conjectures.BenGreen.U4Transfer.TripleExactBridge
