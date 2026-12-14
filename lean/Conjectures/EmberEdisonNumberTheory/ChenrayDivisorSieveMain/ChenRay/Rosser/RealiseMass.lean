import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.Cells
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedData
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.ExpChk

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.RealiseMass (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Rosser ChenRay.Pack ChenRay.Support Real

def cellChk (Z : ℕ) (t0 : ℚ) (c : ℕ) (d : StepData) : StepMeta → Bool
  | .cell mn md rn rd =>
    let lo : ℚ := max (((c - 1 : ℕ) : ℚ) / Z) t0
    decide (d.j = c) && decide (0 < md) && decide (0 < rn) && decide (0 < lo) &&
    decide (lo < (c : ℚ) / Z) && expLowChk ((mn : ℚ) / md) 24 (((c : ℚ) / Z) / lo) &&
    decide ((rd : ℚ) / rn ≤ lo / ((c : ℚ) / Z))
  | .single _ => false

def cellsChk (Z : ℕ) (t0 : ℚ) : ℕ → List StepData → List StepMeta → Bool
  | c, [], [] => decide (c = Z + 1)
  | c, d :: ds, m :: ms => cellChk Z t0 c d m && cellsChk Z t0 (c + 1) ds ms
  | _, _, _ => false

def smallsChk : List (ℕ × ℕ) → List StepData → List StepMeta → Bool
  | [], [], [] => true
  | jp :: js, d :: ds, .single p :: ms =>
    decide (d.j = jp.1) && decide (p = jp.2) && decide (3 ≤ p) && smallsChk js ds ms
  | _, _, _ => false

def smallsOf (ds : List StepData) (ms : List StepMeta) : List (ℕ × ℕ) :=
  List.zipWith (fun d m => (d.j, match m with | .single p => p | .cell _ _ _ _ => 0)) ds ms

variable {e : ℕ → ℝ} {Z : ℕ}

noncomputable def cellRs (e : ℕ → ℝ) (Z N : ℕ) (a len : ℕ) : List (Tab → Tab) :=
  (List.range' (a + 1) len).map fun c => stepsDet c (gsC e Z c N)

noncomputable def smallRs (js : List (ℕ × ℕ)) : List (Tab → Tab) :=
  js.map fun jp => stepsDet jp.1 [1 / ((jp.2 : ℝ) - 1)]

noncomputable def smallItems (js : List (ℕ × ℕ)) : List Item :=
  (js.map fun jp => det jp.1 (1 / ((jp.2 : ℝ) - 1))).reverse

lemma foldl_cellRs (N a : ℕ) : ∀ len T,
    (cellRs e Z N a len).foldl (fun T R => R T) (cellsOp e Z N a T) = cellsOp e Z N (a + len) T
  | 0, T => by simp [cellRs]
  | len + 1, T => by
    rw [cellRs, List.range'_concat, List.map_append, List.foldl_append, ← cellRs,
      foldl_cellRs N a len T]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [show a + (len + 1) = (a + len) + 1 by omega, cellsOp,
      show a + 1 + 1 * len = a + len + 1 by omega]

lemma cellsOp_id_low {N : ℕ} (H : WinHyp e Z N) {a : ℕ} (ha : (a : ℝ) / Z ≤ e N) :
    ∀ c ≤ a, cellsOp e Z N c = id
  | 0, _ => rfl
  | c + 1, hc => by
    funext T
    simp only [cellsOp]
    rw [cellsOp_id_low H ha c (by omega)]
    apply stepsDet_zeros
    intro g hg
    simp only [gsC, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    have hZ := Zpos_real H
    have hcN : ((c + 1 : ℕ) : ℝ) / Z ≤ e N := by
      refine le_trans ?_ ha
      apply div_le_div_of_nonneg_right _ hZ.le
      exact_mod_cast hc
    apply ug_zero_of_top (hcN.trans (e_anti H (by omega) le_rfl))
      (hcN.trans (e_anti H (by omega) le_rfl))
    have : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos c
    positivity

lemma foldl_smallRs : ∀ (js : List (ℕ × ℕ)) (T : Tab),
    (smallRs js).foldl (fun T R => R T) T = (smallItems js).foldr Step T
  | [], T => rfl
  | jp :: js, T => by
    simp only [smallRs, smallItems, List.map_cons, List.foldl_cons, List.reverse_cons,
      List.foldr_append, List.foldr_cons, List.foldr_nil] at *
    rw [← smallItems, ← smallRs, foldl_smallRs js]
    rfl

theorem cell_real {N : ℕ} (H : WinHyp e Z N) {t0 : ℚ} (ht0 : (t0 : ℝ) ≤ e N) {c : ℕ}
    (hc : 1 ≤ c) (d : StepData) (m : StepMeta) (hm : cellChk Z t0 c d m = true) :
    MetaReal d m (stepsDet c (gsC e Z c N)) := by
  cases m with
  | single p => simp [cellChk] at hm
  | cell mn md rn rd =>
    simp only [cellChk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨hj, hmd⟩, hrn⟩, hlo⟩, hlt⟩, hexp⟩, hr⟩ := hm
    set lo : ℚ := max (((c - 1 : ℕ) : ℚ) / Z) t0 with hlo_def
    have hZ := Zpos_real H
    have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
    have hltR : (lo : ℝ) < (c : ℝ) / Z := by
      have := (Rat.cast_lt (K := ℝ)).2 hlt; push_cast at this; exact this
    have hbR : (0 : ℝ) < (c : ℝ) / Z := hloR.trans hltR
    have hgs := gsC_bounds H le_rfl hc

    have hcl0 : clampC Z c (e 0) ≤ (c : ℝ) / Z := min_le_right _ _
    have hcl0p := clamp_pos H (Nat.zero_le N) hc
    have hclN : (lo : ℝ) ≤ clampC Z c (e N) := by
      unfold clampC
      refine le_min ?_ hltR.le
      have : (lo : ℝ) = max ((((c - 1 : ℕ) : ℚ) / Z : ℚ) : ℝ) (t0 : ℝ) := by
        rw [hlo_def]; push_cast; rfl
      rw [this]
      push_cast
      exact max_le (le_max_right _ _) (ht0.trans (le_max_left _ _))
    have hP : (lo : ℝ) / ((c : ℝ) / Z) ≤ prodc (gsC e Z c N) := by
      rw [prodc_gsC H hc N le_rfl]
      exact div_le_div₀ (hloR.le.trans hclN) hclN hcl0p hcl0
    refine ⟨gsC e Z c N, hgs, ?_, ?_, by rw [hj]⟩
    · refine (lsum_le_neg_log hgs).trans ?_
      have hPp : 0 < (lo : ℝ) / ((c : ℝ) / Z) := div_pos hloR hbR
      have h1 : -Real.log (prodc (gsC e Z c N)) ≤ -Real.log ((lo : ℝ) / ((c : ℝ) / Z)) :=
        neg_le_neg (Real.log_le_log hPp hP)
      refine h1.trans ?_
      rw [← Real.log_inv, inv_div]
      have he := le_exp_of_chk hexp
      have hq : ((((c : ℚ) / Z) / lo : ℚ) : ℝ) = ((c : ℝ) / Z) / lo := by push_cast; rfl
      rw [hq] at he
      have : Real.log (((c : ℝ) / Z) / lo) ≤ (((mn : ℚ) / md : ℚ) : ℝ) := by
        rw [Real.log_le_iff_le_exp (div_pos hbR hloR)]; exact he
      simpa using this
    · have hrR : ((((rd : ℚ) / rn) : ℚ) : ℝ) ≤ (((lo / ((c : ℚ) / Z)) : ℚ) : ℝ) := by
        exact_mod_cast hr
      push_cast at hrR
      exact hrR.trans hP

theorem cells_forall₂ {N : ℕ} (H : WinHyp e Z N) {t0 : ℚ} (ht0 : (t0 : ℝ) ≤ e N) :
    ∀ (c : ℕ) (ds : List StepData) (ms : List StepMeta), 1 ≤ c → cellsChk Z t0 c ds ms = true →
    List.Forall₂ (fun (dm : StepData × StepMeta) R => MetaReal dm.1 dm.2 R) (ds.zip ms)
      (cellRs e Z N (c - 1) ds.length) ∧ ds.length = ms.length ∧ c + ds.length = Z + 1
  | c, [], [], _, h => by
    simp only [cellsChk, decide_eq_true_eq] at h
    simp [cellRs, h]
  | c, d :: ds, m :: ms, hc, h => by
    simp only [cellsChk, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := cells_forall₂ H ht0 (c + 1) ds ms (by omega) h.2
    refine ⟨?_, by simp [h2], by simp; omega⟩
    have e1 : cellRs e Z N (c - 1) (d :: ds).length =
        stepsDet c (gsC e Z c N) :: cellRs e Z N (c + 1 - 1) ds.length := by
      simp only [cellRs, List.length_cons]
      rw [show c - 1 + 1 = c by omega, List.range'_succ, List.map_cons,
        show c + 1 - 1 + 1 = c + 1 by omega]
    rw [e1, List.zip_cons_cons]
    exact List.Forall₂.cons (cell_real H ht0 hc d m h.1) h1
  | _, [], _ :: _, _, h => by simp [cellsChk] at h
  | _, _ :: _, [], _, h => by simp [cellsChk] at h

theorem smalls_forall₂ : ∀ (js : List (ℕ × ℕ)) (ds : List StepData) (ms : List StepMeta),
    smallsChk js ds ms = true →
    List.Forall₂ (fun (dm : StepData × StepMeta) R => MetaReal dm.1 dm.2 R) (ds.zip ms)
      (smallRs js) ∧ ds.length = ms.length ∧ ∀ jp ∈ js, 3 ≤ jp.2
  | [], [], [], _ => by simp [smallRs]
  | jp :: js, d :: ds, .single p :: ms, h => by
    simp only [smallsChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj, hp⟩, h3⟩, hr⟩ := h
    obtain ⟨h1, h2, h4⟩ := smalls_forall₂ js ds ms hr
    refine ⟨?_, by simp [h2], ?_⟩
    · simp only [smallRs, List.map_cons, List.zip_cons_cons] at h1 ⊢
      refine List.Forall₂.cons ?_ h1
      simp only [MetaReal, hj, hp]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact h4 x hx
  | [], _ :: _, _, h | [], _, _ :: _, h => by simp [smallsChk] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [smallsChk] at h
  | _ :: _, _ :: _, .cell _ _ _ _ :: _, h => by simp [smallsChk] at h

lemma refines_valid : ∀ {L L' : List Item}, Refines L L' → ∀ x ∈ L, x.Valid ∧ x.g < 1
  | _, _, .nil => by simp
  | _, _, .keep x hx hg h => by
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hx, hg⟩
    · exact refines_valid h y hy
  | _, _, .split c g₁ g₂ h1 h1' h2 h2' h => by
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨straddle_valid h1 h1' h2 h2', ?_⟩
      rw [straddle_g]; nlinarith
    · exact refines_valid h y hy

lemma smallItems_valid (js : List (ℕ × ℕ)) (h : ∀ jp ∈ js, 3 ≤ jp.2) :
    ∀ x ∈ smallItems js, x.Valid ∧ x.g < 1 := by
  intro x hx
  simp only [smallItems, List.mem_reverse, List.mem_map] at hx
  obtain ⟨jp, hjp, rfl⟩ := hx
  have h3 : (3 : ℝ) ≤ jp.2 := by exact_mod_cast h jp hjp
  have hp : (0 : ℝ) < (jp.2 : ℝ) - 1 := by linarith
  have h0 : 0 ≤ 1 / ((jp.2 : ℝ) - 1) := by positivity
  have h1 : 1 / ((jp.2 : ℝ) - 1) < 1 := by rw [div_lt_one hp]; linarith
  exact ⟨det_valid h0 h1.le, det_g_lt h1⟩

lemma foldr_nonneg_valid {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ L : List Item, (∀ x ∈ L, x.Valid ∧ x.g < 1) → ∀ ε k, 0 ≤ L.foldr Step T ε k
  | [], _ => hT
  | x :: L, h => by
    have hx := h x (by simp)
    exact step_nonneg hx.1 hx.2 (foldr_nonneg_valid hT L fun y hy => h y (by simp [hy]))

noncomputable def segItems (e : ℕ → ℝ) (Z N : ℕ) (js : List (ℕ × ℕ)) : List Item :=
  labelList e Z N ++ smallItems js

theorem seg_mass_bound (n s b : ℕ) (hn : 1 ≤ n) (hs : s ≤ 96) (hb : b ≤ 96) {N : ℕ}
    (H : WinHyp e Z N) (t0 : ℚ) (ht0 : (t0 : ℝ) ≤ e N) (js : List (ℕ × ℕ))
    (dsS dsC : List StepData) (msS msC : List StepMeta) (a : ℕ)
    (hS : smallsChk js dsS msS = true) (hC : cellsChk Z t0 (a + 1) dsC msC = true)
    (ha : (a : ℚ) / Z ≤ t0) (hmeta : metaOk n s (dsS ++ dsC) (msS ++ msC) = true) (Y : ℕ × ℕ)
    (hrun : run 96 n s b (dsS ++ dsC) (0, 0) = some Y) :
    ∀ k : ℤ, k.toNat < n →
      W true k (segItems e Z N js) ≤
        V (segItems e Z N js) * (1 + (slot 96 Y.1 k.toNat : ℝ) / 2 ^ s) ∧
      V (segItems e Z N js) * (1 - (slot 96 Y.2 k.toNat : ℝ) / 2 ^ s) ≤
        W false k (segItems e Z N js) := by
  obtain ⟨hFS, hlS, h3⟩ := smalls_forall₂ js dsS msS hS
  obtain ⟨hFC, hlC, hZ⟩ := cells_forall₂ H ht0 (a + 1) dsC msC (by omega) hC
  rw [Nat.add_sub_cancel] at hFC
  have hF : List.Forall₂ (fun (dm : StepData × StepMeta) R => MetaReal dm.1 dm.2 R)
      ((dsS ++ dsC).zip (msS ++ msC)) (smallRs js ++ cellRs e Z N a dsC.length) := by
    rw [List.zip_append hlS]
    exact List.rel_append hFS hFC
  have hD := forall₂_dom n s _ _ _ hmeta hF
  have hle := run_sound_zero n s b hn hs hb hD Y hrun
  rw [List.foldl_append, foldl_smallRs] at hle
  set T1 := (smallItems js).foldr Step (fun _ _ => 0) with hT1
  have hval := smallItems_valid js h3
  have hT1n : ∀ ε k, 0 ≤ T1 ε k := foldr_nonneg_valid (fun _ _ => le_rfl) _ hval
  have haR : (a : ℝ) / Z ≤ e N := by
    refine le_trans ?_ ht0
    have := (Rat.cast_le (K := ℝ)).2 ha; push_cast at this; exact this
  have hid := cellsOp_id_low H haR a le_rfl
  have hcells : (cellRs e Z N a dsC.length).foldl (fun T R => R T) T1 = cellsOp e Z N Z T1 := by
    have := foldl_cellRs (e := e) (Z := Z) N a dsC.length T1
    rw [hid, id] at this
    rw [this]; congr 1; omega
  rw [hcells, ← fold_pieces_eq_cellsOp H le_rfl N le_rfl T1] at hle
  have href := refines_labels H N le_rfl
  have hTLe := foldr_le_of_refines hT1n href
  have hvalL : ∀ x ∈ segItems e Z N js, x.Valid ∧ x.g < 1 := by
    intro x hx
    simp only [segItems, List.mem_append] at hx
    rcases hx with hx | hx
    · exact refines_valid href x hx
    · exact hval x hx
  have hB := bnd_foldr _ hvalL (T := fun _ _ => 0) (fun _ _ => le_rfl)
  have hfold : (segItems e Z N js).foldr Step (fun _ _ => 0) = (labelList e Z N).foldr Step T1 := by
    simp [segItems, List.foldr_append, hT1]
  rw [hfold] at hB
  have hV : 0 ≤ V (segItems e Z N js) := V_nonneg fun x hx => (hvalL x hx).1
  intro k hk
  obtain ⟨b1, b2⟩ := hB k
  have u1 := (hTLe true k.toNat).trans (hle true k.toNat hk)
  have u2 := (hTLe false k.toNat).trans (hle false k.toNat hk)
  simp only [↓reduceIte, Bool.false_eq_true] at u1 u2
  constructor
  · refine b1.trans (mul_le_mul_of_nonneg_left ?_ hV); linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hV) b2; linarith

end ChenRay.Rosser.Packed
