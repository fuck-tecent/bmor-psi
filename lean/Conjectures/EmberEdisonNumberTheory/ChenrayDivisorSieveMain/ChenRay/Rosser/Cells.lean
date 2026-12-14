import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.Refine
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.Cells (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser

open Finset

section
variable (e : ℕ → ℝ) (Z : ℕ)

noncomputable def clampC (c : ℕ) (x : ℝ) : ℝ := min (max x (((c - 1 : ℕ) : ℝ) / Z)) ((c : ℝ) / Z)

noncomputable def ug (c i : ℕ) : ℝ := 1 - clampC Z c (e (i + 1)) / clampC Z c (e i)

noncomputable def cl (i : ℕ) : ℕ := ⌊e (i + 1) * Z⌋₊ + 1
noncomputable def ct (i : ℕ) : ℕ := ⌈e i * Z⌉₊

noncomputable def pieces (i : ℕ) : List Item :=
  if ct e Z i = cl e Z i then [det (ct e Z i) (ug e Z (ct e Z i) i)]
  else [det (ct e Z i) (ug e Z (ct e Z i) i), det (cl e Z i) (ug e Z (cl e Z i) i)]

noncomputable def labelItem (i : ℕ) : Item :=
  if ct e Z i = cl e Z i then det (ct e Z i) (1 - e (i + 1) / e i)
  else straddle (cl e Z i) (1 - e (i + 1) / ((cl e Z i : ℝ) / Z)) (1 - ((cl e Z i : ℝ) / Z) / e i)

noncomputable def refList (n : ℕ) : List Item := ((List.range n).map (pieces e Z)).flatten

noncomputable def labelList (n : ℕ) : List Item := (List.range n).map (labelItem e Z)

noncomputable def gsC (c n : ℕ) : List ℝ := (List.range n).map (ug e Z c)

noncomputable def cellsOp (n : ℕ) : ℕ → Tab → Tab
  | 0 => id
  | c + 1 => fun T => stepsDet (c + 1) (gsC e Z (c + 1) n) (cellsOp n c T)

structure WinHyp (n : ℕ) : Prop where
  Zpos : 0 < Z
  pos : ∀ i ≤ n, 0 < e i
  dec : ∀ i < n, e (i + 1) < e i
  top : e 0 ≤ 1
  width : ∀ i < n, ct e Z i ≤ cl e Z i + 1

end

lemma step_det_zero (c : ℕ) (T : Tab) : Step (det c 0) T = T := by
  funext ε k; cases ε <;> simp [Step, det, Item.g]

lemma stepsDet_append_single (j : ℕ) (u : ℝ) : ∀ (gs : List ℝ) (T : Tab),
    stepsDet j (gs ++ [u]) T = stepsDet j gs (Step (det j u) T)
  | [], T => rfl
  | g :: gs, T => by simp only [List.cons_append, stepsDet, stepsDet_append_single j u gs T]

lemma stepsDet_zeros (j : ℕ) : ∀ (gs : List ℝ), (∀ g ∈ gs, g = 0) → ∀ T, stepsDet j gs T = T
  | [], _, T => rfl
  | g :: gs, h, T => by
    simp only [stepsDet]
    rw [stepsDet_zeros j gs (fun x hx => h x (by simp [hx])) T, h g (by simp), step_det_zero]

lemma refines_append : ∀ {A A' B B' : List Item}, Refines A A' → Refines B B' →
    Refines (A ++ B) (A' ++ B')
  | _, _, _, _, .nil, hB => hB
  | _, _, _, _, .keep x hx hg h, hB => .keep x hx hg (refines_append h hB)
  | _, _, _, _, .split c g₁ g₂ h1 h1' h2 h2' h, hB => .split c g₁ g₂ h1 h1' h2 h2' (refines_append h hB)

section
variable {e : ℕ → ℝ} {Z : ℕ}

lemma Zpos_real {n : ℕ} (H : WinHyp e Z n) : (0 : ℝ) < Z := by exact_mod_cast H.Zpos

lemma le_one {n : ℕ} (H : WinHyp e Z n) : ∀ i ≤ n, e i ≤ 1 := by
  intro i hi
  induction i with
  | zero => exact H.top
  | succ i ih => exact (H.dec i (by omega)).le.trans (ih (by omega))

lemma clamp_eq_top {c : ℕ} {x : ℝ} (hx : (c : ℝ) / Z ≤ x) (hc : ((c - 1 : ℕ) : ℝ) ≤ c) :
    clampC Z c x = (c : ℝ) / Z := by
  unfold clampC
  apply min_eq_right
  exact hx.trans (le_max_left _ _)

lemma clamp_eq_bot {c : ℕ} {x : ℝ} (hx : x ≤ ((c - 1 : ℕ) : ℝ) / Z) (hZ : (0 : ℝ) ≤ Z) :
    clampC Z c x = ((c - 1 : ℕ) : ℝ) / Z := by
  unfold clampC
  rw [max_eq_right hx]
  apply min_eq_left
  apply div_le_div_of_nonneg_right _ hZ
  exact_mod_cast Nat.sub_le c 1

lemma clamp_eq_self {c : ℕ} {x : ℝ} (h1 : ((c - 1 : ℕ) : ℝ) / Z ≤ x) (h2 : x ≤ (c : ℝ) / Z) :
    clampC Z c x = x := by
  unfold clampC; rw [max_eq_left h1, min_eq_left h2]

lemma ug_zero_of_top {c i : ℕ} (h1 : (c : ℝ) / Z ≤ e (i + 1)) (h2 : (c : ℝ) / Z ≤ e i)
    (hc : (c : ℝ) / Z ≠ 0) : ug e Z c i = 0 := by
  unfold ug
  rw [clamp_eq_top h1 (by exact_mod_cast Nat.sub_le c 1),
    clamp_eq_top h2 (by exact_mod_cast Nat.sub_le c 1), div_self hc, sub_self]

lemma ug_zero_of_bot {c i : ℕ} (hZ : (0 : ℝ) ≤ Z) (h1 : e (i + 1) ≤ ((c - 1 : ℕ) : ℝ) / Z)
    (h2 : e i ≤ ((c - 1 : ℕ) : ℝ) / Z) (hc : ((c - 1 : ℕ) : ℝ) / Z ≠ 0) : ug e Z c i = 0 := by
  unfold ug
  rw [clamp_eq_bot h1 hZ, clamp_eq_bot h2 hZ, div_self hc, sub_self]

lemma cl_pos (i : ℕ) : 1 ≤ cl e Z i := by unfold cl; omega

lemma e_lt_cl {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) : e (i + 1) < (cl e Z i : ℝ) / Z := by
  have hZ := Zpos_real H
  rw [lt_div_iff₀ hZ]; unfold cl; push_cast
  exact Nat.lt_floor_add_one _

lemma clm1_le_e {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) :
    ((cl e Z i - 1 : ℕ) : ℝ) / Z ≤ e (i + 1) := by
  have hZ := Zpos_real H
  rw [div_le_iff₀ hZ]; unfold cl
  simp only [Nat.add_sub_cancel]
  exact Nat.floor_le (by have := H.pos (i + 1) (by omega); positivity)

lemma e_le_ct {n i : ℕ} (H : WinHyp e Z n) (hi : i ≤ n) : e i ≤ (ct e Z i : ℝ) / Z := by
  have hZ := Zpos_real H
  rw [le_div_iff₀ hZ]; unfold ct; exact Nat.le_ceil _

lemma ctm1_lt_e {n i : ℕ} (H : WinHyp e Z n) (hi : i ≤ n) : ((ct e Z i - 1 : ℕ) : ℝ) / Z < e i := by
  have hZ := Zpos_real H
  have hp : 0 < e i * Z := mul_pos (H.pos i hi) hZ
  have h1 : 1 ≤ ct e Z i := by unfold ct; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [div_lt_iff₀ hZ]
  have := Nat.ceil_lt_add_one hp.le
  unfold ct at h1 ⊢
  rw [Nat.cast_sub h1]; push_cast; linarith

lemma ct_pos {n i : ℕ} (H : WinHyp e Z n) (hi : i ≤ n) : 1 ≤ ct e Z i := by
  have hp : 0 < e i * Z := mul_pos (H.pos i hi) (Zpos_real H)
  unfold ct; exact Nat.one_le_iff_ne_zero.2 (by positivity)

lemma cl_le_ct {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) : cl e Z i ≤ ct e Z i := by
  have h1 := e_lt_cl H hi
  have h2 := ctm1_lt_e H hi.le
  have h3 := H.dec i hi
  have hZ := Zpos_real H
  by_contra hlt
  push Not at hlt
  have : (ct e Z i : ℝ) ≤ (cl e Z i - 1 : ℕ) := by exact_mod_cast (show ct e Z i ≤ cl e Z i - 1 by omega)
  have : (ct e Z i : ℝ) / Z ≤ ((cl e Z i - 1 : ℕ) : ℝ) / Z := div_le_div_of_nonneg_right this hZ.le
  linarith [e_le_ct H hi.le, clm1_le_e H hi]

lemma ct_le_Z {n i : ℕ} (H : WinHyp e Z n) (hi : i ≤ n) : ct e Z i ≤ Z := by
  unfold ct
  apply Nat.ceil_le.2
  have := le_one H i hi
  have hZ := Zpos_real H
  nlinarith

lemma e_anti {N : ℕ} (H : WinHyp e Z N) {i j : ℕ} (hji : j ≤ i) (hi : i ≤ N) : e i ≤ e j := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi' ih => exact (H.dec i (by omega)).le.trans (ih (by omega))

lemma ug_single {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) (hs : ct e Z i = cl e Z i) :
    ug e Z (ct e Z i) i = 1 - e (i + 1) / e i := by
  unfold ug
  rw [clamp_eq_self (by rw [hs]; exact clm1_le_e H hi)
      ((H.dec i hi).le.trans (e_le_ct H hi.le)),
    clamp_eq_self (ctm1_lt_e H hi.le).le (e_le_ct H hi.le)]

lemma ug_ct_straddle {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) (hs : ct e Z i = cl e Z i + 1) :
    ug e Z (ct e Z i) i = 1 - ((cl e Z i : ℝ) / Z) / e i := by
  unfold ug
  have hb : ((ct e Z i - 1 : ℕ) : ℝ) = cl e Z i := by rw [hs]; simp
  rw [clamp_eq_self (ctm1_lt_e H hi.le).le (e_le_ct H hi.le)]
  unfold clampC
  rw [hb, max_eq_right (e_lt_cl H hi).le, min_eq_left]
  apply div_le_div_of_nonneg_right _ (Zpos_real H).le
  rw [hs]; push_cast; linarith

lemma ug_cl_straddle {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) (hs : ct e Z i = cl e Z i + 1) :
    ug e Z (cl e Z i) i = 1 - e (i + 1) / ((cl e Z i : ℝ) / Z) := by
  unfold ug
  rw [clamp_eq_self (clm1_le_e H hi) (e_lt_cl H hi).le]
  have : (cl e Z i : ℝ) / Z ≤ e i := by
    have := ctm1_lt_e H hi.le
    rw [hs, Nat.add_sub_cancel] at this; exact this.le
  rw [clamp_eq_top this (by exact_mod_cast Nat.sub_le _ 1)]

lemma g_bounds_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ 1 - a / b ∧ 1 - a / b < 1 := by
  have hb : 0 < b := ha.trans_le hab
  constructor
  · rw [sub_nonneg, div_le_one hb]; exact hab
  · have : 0 < a / b := div_pos ha hb
    linarith

theorem refines_label {n i : ℕ} (H : WinHyp e Z n) (hi : i < n) :
    Refines [labelItem e Z i] (pieces e Z i) := by
  have hZ := Zpos_real H
  have he1 := H.pos (i + 1) (by omega)
  have hdec := H.dec i hi
  unfold labelItem pieces
  by_cases hs : ct e Z i = cl e Z i
  · simp only [hs, ↓reduceIte]
    rw [← hs, ug_single H hi hs]
    obtain ⟨h0, h1⟩ := g_bounds_div he1 hdec.le
    exact .keep _ (det_valid h0 h1.le) (det_g_lt h1) .nil
  · have hs' : ct e Z i = cl e Z i + 1 := by
      have := cl_le_ct H hi; have := H.width i hi; omega
    simp only [hs, ↓reduceIte]
    rw [ug_ct_straddle H hi hs', ug_cl_straddle H hi hs', hs']
    have hb := e_lt_cl H hi
    have hb2 : (cl e Z i : ℝ) / Z ≤ e i := by
      have := ctm1_lt_e H hi.le
      rw [hs', Nat.add_sub_cancel] at this; exact this.le
    obtain ⟨a0, a1⟩ := g_bounds_div he1 hb.le
    obtain ⟨b0, b1⟩ := g_bounds_div (he1.trans hb) hb2
    exact .split _ _ _ a0 a1 b0 b1 .nil

theorem refines_labels {n : ℕ} (H : WinHyp e Z n) :
    ∀ m ≤ n, Refines (labelList e Z m) (refList e Z m)
  | 0, _ => by simp [labelList, refList]; exact .nil
  | m + 1, hm => by
    unfold labelList refList
    rw [List.range_succ, List.map_append, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact refines_append (refines_labels H m (by omega)) (refines_label H (by omega))

lemma gsC_succ (c n : ℕ) : gsC e Z c (n + 1) = gsC e Z c n ++ [ug e Z c n] := by
  simp [gsC, List.range_succ]

lemma ug_zero_below {N n i c : ℕ} (H : WinHyp e Z N) (hn : n < N) (hi : i ≤ n) (hc1 : 1 ≤ c)
    (hc : c < cl e Z n) : ug e Z c i = 0 := by
  have hZ := Zpos_real H
  have hcZ : (c : ℝ) / Z ≤ e (n + 1) := by
    have := clm1_le_e H hn
    rw [show cl e Z n - 1 = ⌊e (n + 1) * Z⌋₊ by unfold cl; omega] at this
    refine le_trans ?_ this
    apply div_le_div_of_nonneg_right _ hZ.le
    have : c ≤ ⌊e (n + 1) * Z⌋₊ := by unfold cl at hc; omega
    exact_mod_cast this
  have anti : ∀ j, j ≤ n + 1 → e (n + 1) ≤ e j := fun j hj => e_anti H hj (by omega)
  have hc0 : (c : ℝ) / Z ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc1
    positivity
  exact ug_zero_of_top (hcZ.trans (anti _ (by omega))) (hcZ.trans (anti _ (by omega))) hc0

lemma cellsOp_id_below {N n m : ℕ} (H : WinHyp e Z N) (hn : n < N) (hm : m ≤ n + 1) :
    ∀ c, c < cl e Z n → cellsOp e Z m c = id
  | 0, _ => rfl
  | c + 1, hc => by
    funext T
    simp only [cellsOp]
    rw [cellsOp_id_below H hn hm c (by omega)]
    apply stepsDet_zeros
    intro g hg
    simp only [gsC, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    exact ug_zero_below H hn (by omega) (by omega) hc

lemma cellsOp_at_ct {N n : ℕ} (H : WinHyp e Z N) (hn : n < N) :
    ∀ T, cellsOp e Z (n + 1) (ct e Z n) T =
      cellsOp e Z n (ct e Z n) ((pieces e Z n).foldr Step T) := by
  intro T
  have hct := ct_pos H hn.le
  have hcl := cl_le_ct H hn
  obtain ⟨c, hc⟩ : ∃ c, ct e Z n = c + 1 := ⟨ct e Z n - 1, by omega⟩
  by_cases hs : ct e Z n = cl e Z n
  · unfold pieces
    simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    rw [← hs, hc]
    simp only [cellsOp]
    rw [cellsOp_id_below H hn le_rfl c (by omega), cellsOp_id_below H hn (by omega) c (by omega)]
    simp only [id, gsC_succ, stepsDet_append_single]
  · have hs' : ct e Z n = cl e Z n + 1 := by have := H.width n hn; omega
    unfold pieces
    simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    have hcc : c = cl e Z n := by omega
    rw [hc]
    simp only [cellsOp]
    rw [hcc]
    obtain ⟨d, hd⟩ : ∃ d, cl e Z n = d + 1 := ⟨cl e Z n - 1, by have := cl_pos (e := e) (Z := Z) n; omega⟩
    rw [hd]
    simp only [cellsOp]
    rw [cellsOp_id_below H hn le_rfl d (by omega), cellsOp_id_below H hn (by omega) d (by omega)]
    simp only [id]
    rw [← hd, ← hcc, ← hc, gsC_succ, stepsDet_append_single, gsC_succ, stepsDet_append_single]

    have hz : ∀ g ∈ gsC e Z (cl e Z n) n, g = 0 := by
      intro g hg
      simp only [gsC, List.mem_map, List.mem_range] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      have hZ := Zpos_real H
      have hb : (cl e Z n : ℝ) / Z ≤ e n := by
        have := ctm1_lt_e H hn.le
        rw [hs', Nat.add_sub_cancel] at this; exact this.le
      have anti : ∀ j, j ≤ n → e n ≤ e j := fun j hj => e_anti H hj hn.le
      have hc0 : (cl e Z n : ℝ) / Z ≠ 0 := by
        have : (0 : ℝ) < cl e Z n := by exact_mod_cast cl_pos (e := e) (Z := Z) n
        positivity
      exact ug_zero_of_top (hb.trans (anti _ (by omega))) (hb.trans (anti _ (by omega))) hc0
    rw [← hcc] at hz
    rw [stepsDet_zeros _ _ hz, stepsDet_zeros _ _ hz]

lemma cellsOp_above {N n : ℕ} (H : WinHyp e Z N) (hn : n < N) :
    ∀ c, ct e Z n ≤ c → ∀ T, cellsOp e Z (n + 1) c T =
      cellsOp e Z n c ((pieces e Z n).foldr Step T) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => exact cellsOp_at_ct H hn
  | succ c hc ih =>
    intro T
    simp only [cellsOp]
    rw [ih T, gsC_succ, stepsDet_append_single]
    have hZ := Zpos_real H
    have h0 : ug e Z (c + 1) n = 0 := by
      have hb : e n ≤ ((c + 1 - 1 : ℕ) : ℝ) / Z := by
        rw [Nat.add_sub_cancel]
        exact (e_le_ct H hn.le).trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) hZ.le)
      have hc0 : ((c + 1 - 1 : ℕ) : ℝ) / Z ≠ 0 := by
        rw [Nat.add_sub_cancel]
        have : (0 : ℝ) < c := by exact_mod_cast (lt_of_lt_of_le (ct_pos H hn.le) hc)
        positivity
      exact ug_zero_of_bot hZ.le ((H.dec n hn).le.trans hb) hb hc0
    rw [h0, step_det_zero]

lemma cellsOp_zero : ∀ C T, cellsOp e Z 0 C T = T
  | 0, T => rfl
  | c + 1, T => by
    simp only [cellsOp, gsC, List.range_zero, List.map_nil, stepsDet]
    exact cellsOp_zero c T

theorem fold_pieces_eq_cellsOp {N : ℕ} (H : WinHyp e Z N) {C : ℕ} (hC : Z ≤ C) :
    ∀ m ≤ N, ∀ T, (refList e Z m).foldr Step T = cellsOp e Z m C T
  | 0, _, T => by
    simp only [refList, List.range_zero, List.map_nil, List.flatten_nil, List.foldr_nil]
    exact (cellsOp_zero C T).symm
  | m + 1, hm, T => by
    unfold refList
    rw [List.range_succ, List.map_append, List.flatten_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [← refList, fold_pieces_eq_cellsOp H hC m (by omega)]
    exact (cellsOp_above H (by omega) C ((ct_le_Z H (by omega)).trans hC) T).symm

lemma prodc_append_single (u : ℝ) : ∀ gs : List ℝ, prodc (gs ++ [u]) = prodc gs * (1 - u)
  | [] => by simp [prodc]
  | g :: gs => by simp only [List.cons_append, prodc, prodc_append_single u gs]; ring

lemma clamp_pos {N i c : ℕ} (H : WinHyp e Z N) (hi : i ≤ N) (hc : 1 ≤ c) : 0 < clampC Z c (e i) := by
  have hZ := Zpos_real H
  unfold clampC
  apply lt_min
  · exact lt_max_of_lt_left (H.pos i hi)
  · have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity

lemma clamp_mono (c : ℕ) {x y : ℝ} (h : x ≤ y) : clampC Z c x ≤ clampC Z c y := by
  unfold clampC
  exact min_le_min_right _ (max_le_max_right _ h)

theorem prodc_gsC {N : ℕ} (H : WinHyp e Z N) {c : ℕ} (hc : 1 ≤ c) :
    ∀ n ≤ N, prodc (gsC e Z c n) = clampC Z c (e n) / clampC Z c (e 0)
  | 0, _ => by
    simp only [gsC, List.range_zero, List.map_nil, prodc]
    rw [div_self (clamp_pos H (Nat.zero_le _) hc).ne']
  | n + 1, hn => by
    rw [gsC_succ, prodc_append_single, prodc_gsC H hc n (by omega)]
    unfold ug
    have h1 := (clamp_pos H (show n ≤ N by omega) hc).ne'
    have h0 := (clamp_pos H (Nat.zero_le N) hc).ne'
    field_simp
    ring

lemma ug_bounds {N i c : ℕ} (H : WinHyp e Z N) (hi : i < N) (hc : 1 ≤ c) :
    0 ≤ ug e Z c i ∧ ug e Z c i < 1 := by
  have ha := clamp_pos H (show i + 1 ≤ N by omega) hc
  exact g_bounds_div ha (clamp_mono c (H.dec i hi).le)

lemma gsC_bounds {N n c : ℕ} (H : WinHyp e Z N) (hn : n ≤ N) (hc : 1 ≤ c) :
    ∀ g ∈ gsC e Z c n, 0 ≤ g ∧ g < 1 := by
  intro g hg
  simp only [gsC, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  exact ug_bounds H (by omega) hc

lemma prodc_pos : ∀ {gs : List ℝ}, (∀ g ∈ gs, g < 1) → 0 < prodc gs
  | [], _ => by simp [prodc]
  | g :: gs, h => by
    simp only [prodc]
    have := h g (by simp)
    exact mul_pos (by linarith) (prodc_pos fun x hx => h x (by simp [hx]))

theorem lsum_le_neg_log : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g ∧ g < 1) →
    lsum gs ≤ -Real.log (prodc gs)
  | [], _ => by simp [lsum, prodc]
  | g :: gs, h => by
    have hg := h g (by simp)
    have ht : ∀ x ∈ gs, 0 ≤ x ∧ x < 1 := fun x hx => h x (by simp [hx])
    have ih := lsum_le_neg_log ht
    have hp := prodc_pos fun x hx => (ht x hx).2
    simp only [lsum, prodc]
    rw [Real.log_mul (by linarith [hg.2]) hp.ne']
    have : g ≤ -Real.log (1 - g) := by
      have h1 : 0 < 1 - g := by linarith [hg.2]
      have := Real.add_one_le_exp (-g)
      have h2 : Real.log (1 - g) ≤ -g := by
        rw [Real.log_le_iff_le_exp h1]; linarith
      linarith
    linarith

end

end ChenRay.Rosser
