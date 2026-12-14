import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.RealiseMass
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedMSMeta
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.CellsM
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.RealiseMom (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Rosser ChenRay.Pack ChenRay.Support Real

def msSingleChk (k : ℕ) (q : ℚ) (jp : ℕ × ℕ) (d : StepData) : MSMeta → Bool
  | .single mn md cn cd =>
    decide (d.j = jp.1) && decide (0 < md) && decide (0 < cd) && decide (0 < jp.2) &&
    decide (1 ≤ ((cn : ℚ) / cd) ^ 2 * (jp.2 : ℚ) ^ k) &&
    decide ((cn : ℚ) / cd * q ^ jp.1 ≤ (mn : ℚ) / md)
  | .cell _ _ _ _ => false

def msSmallsChk (k : ℕ) (q : ℚ) : List (ℕ × ℕ) → List StepData → List MSMeta → Bool
  | [], [], [] => true
  | jp :: js, d :: ds, m :: ms => msSingleChk k q jp d m && msSmallsChk k q js ds ms
  | _, _, _ => false

def msCellChk (Z : ℕ) (t0 r : ℚ) (c : ℕ) (d : StepData) : MSMeta → Bool
  | .cell mn md cn cd =>
    let lo : ℚ := max (((c - 1 : ℕ) : ℚ) / Z) t0
    decide (d.j = c) && decide (0 < md) && decide (0 < cd) && decide (0 < lo) &&
    decide (lo < (c : ℚ) / Z) && expLowChk ((mn : ℚ) / md) 24 (((c : ℚ) / Z) / lo) &&
    decide ((mn : ℚ) / md * r ^ c ≤ (cn : ℚ) / cd)
  | .single _ _ _ _ => false

def msCellsChk (Z : ℕ) (t0 r : ℚ) : ℕ → List StepData → List MSMeta → Bool
  | c, [], [] => decide (c = Z + 1)
  | c, d :: ds, m :: ms => msCellChk Z t0 r c d m && msCellsChk Z t0 r (c + 1) ds ms
  | _, _, _ => false

noncomputable def uw (k p : ℕ) : ℝ := (p : ℝ) ^ (-((k : ℝ) / 2))

noncomputable def msmallItems (k : ℕ) (js : List (ℕ × ℕ)) : List Item :=
  (js.map fun jp => det jp.1 (uw k jp.2)).reverse

noncomputable def smallGroups (k : ℕ) (js : List (ℕ × ℕ)) : List (ℕ × List ℝ) :=
  js.map fun jp => (jp.1, [uw k jp.2])

noncomputable def cellGroups (e : ℕ → ℝ) (Z N : ℕ) (α : ℝ) (a len : ℕ) : List (ℕ × List ℝ) :=
  (List.range' (a + 1) len).map fun c => (c, gsCM e Z (fun c => exp (α * c)) c N)

noncomputable def unsc (G : List (ℕ × List ℝ)) : List (Tab → Tab) := G.map fun g => MstepsDet g.1 g.2

noncomputable def scal (α : ℝ) (G : List (ℕ × List ℝ)) : List (Tab → Tab) :=
  G.map fun g => MstepsDetS α g.1 g.2

lemma uw_nonneg (k p : ℕ) : 0 ≤ uw k p := rpow_nonneg (Nat.cast_nonneg _) _

lemma uw_le {k p : ℕ} (hp : 0 < p) {c : ℚ} (hc0 : 0 ≤ c) (h : 1 ≤ c ^ 2 * (p : ℚ) ^ k) :
    uw k p ≤ c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hR : (1 : ℝ) ≤ (c : ℝ) ^ 2 * (p : ℝ) ^ k := by exact_mod_cast h
  have hu0 := uw_nonneg k p
  have hsq : uw k p ^ 2 * (p : ℝ) ^ k = 1 := by
    unfold uw
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hpR.le, ← rpow_add hpR]
    norm_num
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have : uw k p ^ 2 ≤ (c : ℝ) ^ 2 := by
    by_contra hlt; push Not at hlt
    have := mul_lt_mul_of_pos_right hlt hpk
    linarith
  exact (pow_le_pow_iff_left₀ hu0 (by exact_mod_cast hc0) (by norm_num)).1 this

lemma exp_neg_mul_le {α : ℝ} {q : ℝ} (hq : exp (-α) ≤ q) (j : ℕ) : exp (-α * j) ≤ q ^ j := by
  rw [show -α * j = j * (-α) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hq j

lemma exp_mul_le {α : ℝ} {r : ℝ} (hr : exp α ≤ r) (c : ℕ) : exp (α * c) ≤ r ^ c := by
  rw [show α * c = c * α by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hr c

variable {e : ℕ → ℝ} {Z : ℕ}

lemma lsum_gsC_le_chk {N : ℕ} (H : WinHyp e Z N) {t0 : ℚ} (ht0 : (t0 : ℝ) ≤ e N) {c : ℕ}
    (hc : 1 ≤ c) {mn md : ℕ} (hlo : 0 < max (((c - 1 : ℕ) : ℚ) / Z) t0)
    (hlt : max (((c - 1 : ℕ) : ℚ) / Z) t0 < (c : ℚ) / Z)
    (hexp : expLowChk ((mn : ℚ) / md) 24 (((c : ℚ) / Z) / max (((c - 1 : ℕ) : ℚ) / Z) t0) = true) :
    lsum (gsC e Z c N) ≤ (((mn : ℚ) / md : ℚ) : ℝ) := by
  set lo : ℚ := max (((c - 1 : ℕ) : ℚ) / Z) t0 with hlo_def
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
    rw [this]; push_cast
    exact max_le (le_max_right _ _) (ht0.trans (le_max_left _ _))
  have hP : (lo : ℝ) / ((c : ℝ) / Z) ≤ prodc (gsC e Z c N) := by
    rw [prodc_gsC H hc N le_rfl]
    exact div_le_div₀ (hloR.le.trans hclN) hclN hcl0p hcl0
  refine (lsum_le_neg_log hgs).trans ?_
  have hPp : 0 < (lo : ℝ) / ((c : ℝ) / Z) := div_pos hloR hbR
  refine (neg_le_neg (Real.log_le_log hPp hP)).trans ?_
  rw [← Real.log_inv, inv_div]
  have he := le_exp_of_chk hexp
  have hq : ((((c : ℚ) / Z) / lo : ℚ) : ℝ) = ((c : ℝ) / Z) / lo := by push_cast; rfl
  rw [hq] at he
  rw [Real.log_le_iff_le_exp (div_pos hbR hloR)]; exact he

lemma lsum_scaled_eq (α : ℝ) (c : ℕ) (gs : List ℝ) :
    lsum ((gs.map (exp (α * c) * ·)).map (· * exp (-α * c))) = lsum gs := by
  rw [List.map_map]
  have : ((· * exp (-α * c)) ∘ (exp (α * c) * ·)) = id := by
    funext x; simp only [Function.comp, id]
    rw [mul_comm, ← mul_assoc, ← exp_add]; ring_nf; simp
  rw [this, List.map_id]

theorem msCell_real {N : ℕ} (H : WinHyp e Z N) {t0 r : ℚ} (ht0 : (t0 : ℝ) ≤ e N) (α : ℝ)
    (hr : exp α ≤ r) {c : ℕ} (hc : 1 ≤ c) (d : StepData) (m : MSMeta)
    (hm : msCellChk Z t0 r c d m = true) :
    MSMetaReal α d m (MstepsDetS α c (gsCM e Z (fun c => exp (α * c)) c N)) := by
  cases m with
  | single => simp [msCellChk] at hm
  | cell mn md cn cd =>
    simp only [msCellChk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨hj, hmd⟩, hcd⟩, hlo⟩, hlt⟩, hexp⟩, hcu⟩ := hm
    have hL := lsum_gsC_le_chk H ht0 hc hlo hlt hexp
    have hgs := gsC_bounds H le_rfl hc
    have hl0 : 0 ≤ lsum (gsC e Z c N) := lsum_nonneg fun g hg => (hgs g hg).1
    refine ⟨gsCM e Z (fun c => exp (α * c)) c N, ?_, ?_, ?_, by rw [hj]⟩
    · intro u hu
      simp only [gsCM, List.mem_map] at hu
      obtain ⟨g, hg, rfl⟩ := hu
      exact mul_nonneg (exp_pos _).le (hgs g hg).1
    · rw [hj]; unfold gsCM; rw [lsum_scaled_eq]
      push_cast at hL; exact hL
    · unfold gsCM; rw [lsum_map_mul]
      have hcuR : ((((mn : ℚ) / md * r ^ c : ℚ)) : ℝ) ≤ (((cn : ℚ) / cd : ℚ) : ℝ) := by
        exact_mod_cast hcu
      push_cast at hcuR hL
      have hm0 : (0 : ℝ) ≤ (mn : ℝ) / md := hl0.trans hL
      calc exp (α * c) * lsum (gsC e Z c N) ≤ (r : ℝ) ^ c * ((mn : ℝ) / md) :=
            mul_le_mul (exp_mul_le hr c) hL hl0 (pow_nonneg ((exp_pos α).le.trans hr) c)
        _ = (mn : ℝ) / md * (r : ℝ) ^ c := by ring
        _ ≤ _ := hcuR

theorem msSingle_real (k : ℕ) {q : ℚ} (α : ℝ) (hq : exp (-α) ≤ q) (jp : ℕ × ℕ) (d : StepData)
    (m : MSMeta) (hm : msSingleChk k q jp d m = true) :
    MSMetaReal α d m (MstepsDetS α jp.1 [uw k jp.2]) := by
  cases m with
  | cell => simp [msSingleChk] at hm
  | single mn md cn cd =>
    simp only [msSingleChk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨hj, hmd⟩, hcd⟩, hp⟩, hsq⟩, hmt⟩ := hm
    have hc0 : (0 : ℚ) ≤ (cn : ℚ) / cd := by positivity
    have hu := uw_le hp hc0 hsq
    have hu0 := uw_nonneg k jp.2
    refine ⟨uw k jp.2, hu0, ?_, by push_cast at hu; exact hu, by rw [hj]⟩
    have hmtR : ((((cn : ℚ) / cd * q ^ jp.1 : ℚ)) : ℝ) ≤ (((mn : ℚ) / md : ℚ) : ℝ) := by
      exact_mod_cast hmt
    push_cast at hmtR hu
    rw [hj]
    calc uw k jp.2 * exp (-α * jp.1) ≤ ((cn : ℝ) / cd) * (q : ℝ) ^ jp.1 :=
          mul_le_mul hu (exp_neg_mul_le hq jp.1) (exp_pos _).le (by positivity)
      _ ≤ _ := hmtR

theorem msCells_forall₂ {N : ℕ} (H : WinHyp e Z N) {t0 r : ℚ} (ht0 : (t0 : ℝ) ≤ e N) (α : ℝ)
    (hr : exp α ≤ r) :
    ∀ (c : ℕ) (ds : List StepData) (ms : List MSMeta), 1 ≤ c → msCellsChk Z t0 r c ds ms = true →
    List.Forall₂ (fun (dm : StepData × MSMeta) R => MSMetaReal α dm.1 dm.2 R) (ds.zip ms)
      (scal α (cellGroups e Z N α (c - 1) ds.length)) ∧ ds.length = ms.length ∧
      c + ds.length = Z + 1
  | c, [], [], _, h => by
    simp only [msCellsChk, decide_eq_true_eq] at h
    simp [scal, cellGroups, h]
  | c, d :: ds, m :: ms, hc, h => by
    simp only [msCellsChk, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := msCells_forall₂ H ht0 α hr (c + 1) ds ms (by omega) h.2
    refine ⟨?_, by simp [h2], by simp; omega⟩
    have e1 : scal α (cellGroups e Z N α (c - 1) (d :: ds).length) =
        MstepsDetS α c (gsCM e Z (fun c => exp (α * c)) c N) ::
          scal α (cellGroups e Z N α (c + 1 - 1) ds.length) := by
      simp only [scal, cellGroups, List.length_cons]
      rw [show c - 1 + 1 = c by omega, List.range'_succ, List.map_cons, List.map_cons,
        show c + 1 - 1 + 1 = c + 1 by omega]
    rw [e1, List.zip_cons_cons]
    exact List.Forall₂.cons (msCell_real H ht0 α hr hc d m h.1) h1
  | _, [], _ :: _, _, h => by simp [msCellsChk] at h
  | _, _ :: _, [], _, h => by simp [msCellsChk] at h

theorem msSmalls_forall₂ (k : ℕ) {q : ℚ} (α : ℝ) (hq : exp (-α) ≤ q) :
    ∀ (js : List (ℕ × ℕ)) (ds : List StepData) (ms : List MSMeta),
    msSmallsChk k q js ds ms = true →
    List.Forall₂ (fun (dm : StepData × MSMeta) R => MSMetaReal α dm.1 dm.2 R) (ds.zip ms)
      (scal α (smallGroups k js)) ∧ ds.length = ms.length
  | [], [], [], _ => by simp [scal, smallGroups]
  | jp :: js, d :: ds, m :: ms, h => by
    simp only [msSmallsChk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := msSmalls_forall₂ k α hq js ds ms h.2
    refine ⟨?_, by simp [h2]⟩
    simp only [scal, smallGroups, List.map_cons, List.zip_cons_cons] at h1 ⊢
    exact List.Forall₂.cons (msSingle_real k α hq jp d m h.1) h1
  | [], _ :: _, _, h | [], _, _ :: _, h => by simp [msSmallsChk] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [msSmallsChk] at h

lemma mstepsS_nonneg' (α : ℝ) (j : ℕ) : ∀ (us : List ℝ), (∀ u ∈ us, 0 ≤ u) →
    ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ MstepsDetS α j us T ε k
  | [], _, T, hT => hT
  | u :: us, h, T, hT => by
    simp only [MstepsDetS]
    exact mstepS_nonneg (h u (by simp)) (mstepsS_nonneg' α j us (fun v hv => h v (by simp [hv])) T hT)

theorem rel_groups {α : ℝ} (hα : 0 ≤ α) : ∀ (G : List (ℕ × List ℝ)), (∀ g ∈ G, ∀ u ∈ g.2, 0 ≤ u) →
    ∀ (T T' : Tab), (∀ ε k, 0 ≤ T' ε k) → Rel α T T' →
      Rel α ((unsc G).foldl (fun T R => R T) T) ((scal α G).foldl (fun T R => R T) T')
  | [], _, T, T', _, h => h
  | g :: G, hG, T, T', hT', h => by
    simp only [unsc, scal, List.map_cons, List.foldl_cons]
    have hg : ∀ u ∈ g.2, 0 ≤ u := hG g (by simp)
    exact rel_groups hα G (fun g' hg' => hG g' (by simp [hg'])) _ _
      (mstepsS_nonneg' α g.1 g.2 hg T' hT') (rel_msteps hα g.1 hg hT' h)

lemma foldl_smallGroups (k : ℕ) : ∀ (js : List (ℕ × ℕ)) (T : Tab),
    (unsc (smallGroups k js)).foldl (fun T R => R T) T = (msmallItems k js).foldr MStep T
  | [], T => rfl
  | jp :: js, T => by
    simp only [unsc, smallGroups, msmallItems, List.map_cons, List.foldl_cons, List.reverse_cons,
      List.foldr_append, List.foldr_cons, List.foldr_nil] at *
    rw [← smallGroups, ← unsc, foldl_smallGroups k js, ← msmallItems]
    rfl

lemma foldl_cellGroups (N : ℕ) (α : ℝ) (a : ℕ) : ∀ len T,
    (unsc (cellGroups e Z N α a len)).foldl (fun T R => R T)
        (mcellsOp e Z (fun c => exp (α * c)) N a T) =
      mcellsOp e Z (fun c => exp (α * c)) N (a + len) T
  | 0, T => by simp [unsc, cellGroups]
  | len + 1, T => by
    rw [cellGroups, List.range'_concat, List.map_append, unsc, List.map_append,
      List.foldl_append, ← unsc, ← cellGroups, foldl_cellGroups N α a len T]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [show a + (len + 1) = (a + len) + 1 by omega, mcellsOp,
      show a + 1 + 1 * len = a + len + 1 by omega]

lemma mcellsOp_id_low {N : ℕ} (H : WinHyp e Z N) {K : ℕ → ℝ} {a : ℕ} (ha : (a : ℝ) / Z ≤ e N) :
    ∀ c ≤ a, mcellsOp e Z K N c = id
  | 0, _ => rfl
  | c + 1, hc => by
    funext T
    simp only [mcellsOp]
    rw [mcellsOp_id_low H ha c (by omega)]
    apply mstepsDet_zeros
    apply gsCM_zero_of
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

noncomputable def segMItems (e : ℕ → ℝ) (Z N : ℕ) (α : ℝ) (k : ℕ) (js : List (ℕ × ℕ)) :
    List Item :=
  mlabelList e Z (fun c => exp (α * c)) N ++ msmallItems k js

theorem seg_mom_bound (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hs : s ≤ W) (hb : b ≤ W) {N : ℕ}
    (H : WinHyp e Z N) (t0 : ℚ) (ht0 : (t0 : ℝ) ≤ e N) (α : ℝ) (hα : 0 ≤ α) (q r : ℚ)
    (hq : exp (-α) ≤ q) (hr : exp α ≤ r) (k : ℕ) (js : List (ℕ × ℕ))
    (dsS dsC : List StepData) (msS msC : List MSMeta) (a : ℕ)
    (hS : msSmallsChk k q js dsS msS = true) (hC : msCellsChk Z t0 r (a + 1) dsC msC = true)
    (ha : (a : ℚ) / Z ≤ t0) (hmeta : msMetaOk n s (dsS ++ dsC) (msS ++ msC) = true)
    (y0 : ℕ) (hy0 : pk W (tab (slot W y0) n) = y0) (hyb : ∀ k < n, slot W y0 k < 2 ^ b)
    (hinit : ∀ k < n, exp (-α * k) ≤ (slot W y0 k : ℝ) / 2 ^ s)
    (Y : ℕ × ℕ) (hrun : runMS W n s b (dsS ++ dsC) (y0, y0) = some Y) :
    ∀ ε (kk : ℤ), kk.toNat < n → M ε kk (segMItems e Z N α k js) ≤
      exp (α * kk.toNat) * ((slot W (if ε then Y.1 else Y.2) kk.toNat : ℝ) / 2 ^ s) := by
  obtain ⟨hFS, hlS⟩ := msSmalls_forall₂ k α hq js dsS msS hS
  obtain ⟨hFC, hlC, hZ⟩ := msCells_forall₂ H ht0 α hr (a + 1) dsC msC (by omega) hC
  rw [Nat.add_sub_cancel] at hFC
  have hF : List.Forall₂ (fun (dm : StepData × MSMeta) R => MSMetaReal α dm.1 dm.2 R)
      ((dsS ++ dsC).zip (msS ++ msC)) (scal α (smallGroups k js ++ cellGroups e Z N α a dsC.length)) := by
    rw [List.zip_append hlS, scal, List.map_append, ← scal, ← scal]
    exact List.rel_append hFS hFC
  have hD := forall₂_msdom n s α _ _ _ hmeta hF

  set T0' : Tab := fun _ kk => if kk < n then (slot W y0 kk : ℝ) / 2 ^ s else exp (-α * kk)
    with hT0'
  have hT0'n : ∀ ε kk, 0 ≤ T0' ε kk := by
    intro ε kk; simp only [hT0']; split_ifs <;> positivity
  have hrun' : runMS W n s b (dsS ++ dsC) (pk W (tab (slot W y0) n), pk W (tab (slot W y0) n)) =
      some Y := by rw [hy0]; exact hrun
  have hle := runMS_sound W n s b hW hn hs hb hD T0' (slot W y0) (slot W y0)
    hT0'n (fun kk hk => ⟨hyb kk hk, hyb kk hk⟩)
    (fun ε kk hk => by simp only [hT0', hk, ↓reduceIte]; cases ε <;> simp) Y hrun'

  have hG0 : ∀ g ∈ smallGroups k js ++ cellGroups e Z N α a dsC.length, ∀ u ∈ g.2, 0 ≤ u := by
    intro g hg u hu
    simp only [List.mem_append, smallGroups, cellGroups, List.mem_map] at hg
    rcases hg with ⟨jp, _, rfl⟩ | ⟨c, hc, rfl⟩
    · simp only [List.mem_singleton] at hu; rw [hu]; exact uw_nonneg _ _
    · simp only [gsCM, List.mem_map] at hu
      obtain ⟨g, hg, rfl⟩ := hu
      have hc1 : 1 ≤ c := by simp at hc; omega
      exact mul_nonneg (exp_pos _).le (gsC_bounds H le_rfl hc1 g hg).1
  have hRel0 : Rel α (fun _ _ => 1) T0' := by
    intro ε kk
    simp only [hT0']
    split_ifs with hk
    · have := hinit kk hk
      have e1 : exp (α * kk) * exp (-α * kk) = 1 := by rw [← exp_add]; simp
      calc (1 : ℝ) = exp (α * kk) * exp (-α * kk) := e1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this (exp_pos _).le
    · rw [← exp_add]; simp
  have hRel := rel_groups hα _ hG0 _ _ hT0'n hRel0

  have hval : ∀ x ∈ msmallItems k js, NN x := by
    intro x hx
    simp only [msmallItems, List.mem_reverse, List.mem_map] at hx
    obtain ⟨jp, _, rfl⟩ := hx
    exact NN_det (uw_nonneg _ _)
  set T1 := (msmallItems k js).foldr MStep (fun _ _ => 1) with hT1
  have hT1n : ∀ ε kk, 0 ≤ T1 ε kk := mfold_nonneg hval (fun _ _ => zero_le_one)
  have hK : ∀ c, 0 ≤ (fun c : ℕ => exp (α * c)) c := fun c => (exp_pos _).le
  have haR : (a : ℝ) / Z ≤ e N := by
    refine le_trans ?_ ht0
    have := (Rat.cast_le (K := ℝ)).2 ha; push_cast at this; exact this
  have hunsc : (unsc (smallGroups k js ++ cellGroups e Z N α a dsC.length)).foldl
      (fun T R => R T) (fun _ _ => 1) = mcellsOp e Z (fun c => exp (α * c)) N Z T1 := by
    rw [unsc, List.map_append, List.foldl_append, ← unsc, ← unsc, foldl_smallGroups, ← hT1]
    have := foldl_cellGroups (e := e) (Z := Z) N α a dsC.length T1
    rw [mcellsOp_id_low H haR a le_rfl, id] at this
    rw [this]; congr 1; omega
  have hlab := mfold_labels_le H hK N le_rfl T1 hT1n
  rw [mfold_pieces_eq_mcellsOp H le_rfl N le_rfl T1] at hlab
  have hNN : ∀ x ∈ segMItems e Z N α k js, NN x := by
    intro x hx
    simp only [segMItems, List.mem_append] at hx
    rcases hx with hx | hx
    · exact mlabelList_NN H hK N le_rfl x hx
    · exact hval x hx
  have hB := mbnd_foldr _ hNN (T := fun _ _ => 1) (fun _ _ => le_rfl)
  have hfold : (segMItems e Z N α k js).foldr MStep (fun _ _ => 1) =
      (mlabelList e Z (fun c => exp (α * c)) N).foldr MStep T1 := by
    simp [segMItems, List.foldr_append, hT1]
  rw [hfold] at hB
  intro ε kk hk
  refine (hB ε kk).trans ((hlab ε _).trans ?_)
  rw [← hunsc]
  refine (hRel ε _).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have := hle ε _ hk
  cases ε <;> simpa using this

theorem seg_mom_bound_chk (W b : ℕ) (hW : 40 ≤ b ∧ b ≤ W) (n : ℕ) (hn : 1 ≤ n) {N : ℕ} (H : WinHyp e Z N) (t0 : ℚ)
    (ht0 : (t0 : ℝ) ≤ e N) (α : ℚ) (hα : 0 ≤ α) (qn qd : ℕ) (hqd : 0 < qd) (hqn : 0 < qn)
    (hqc : expLowChk α 8 ((qd : ℚ) / qn) = true) (r : ℚ) (hrc : expUpChk α 64 r = true)
    (k : ℕ) (js : List (ℕ × ℕ)) (dsS dsC : List StepData) (msS msC : List MSMeta) (a : ℕ)
    (hS : msSmallsChk k ((qn : ℚ) / qd) js dsS msS = true)
    (hC : msCellsChk Z t0 r (a + 1) dsC msC = true)
    (ha : (a : ℚ) / Z ≤ t0) (hmeta : msMetaOk n 40 (dsS ++ dsC) (msS ++ msC) = true)
    (y0 : ℕ) (hy0 : pk W (tab (slot W y0) n) = y0) (hfit : fitsB W n b y0 = true)
    (hinit : initOk (n - 1) 40 qn qd (slot W y0) = true)
    (Y : ℕ × ℕ) (hrun : runMS W n 40 b (dsS ++ dsC) (y0, y0) = some Y) :
    ∀ ε (kk : ℤ), kk.toNat < n → M ε kk (segMItems e Z N (α : ℝ) k js) ≤
      exp ((α : ℝ) * kk.toNat) * ((slot W (if ε then Y.1 else Y.2) kk.toNat : ℝ) / 2 ^ 40) := by
  have hqR : exp (-(α : ℝ)) ≤ (((qn : ℚ) / qd : ℚ) : ℝ) := by
    have h := le_exp_of_chk hqc
    have hqnR : (0 : ℝ) < qn := by exact_mod_cast hqn
    have hqdR : (0 : ℝ) < qd := by exact_mod_cast hqd
    push_cast at h ⊢
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]; exact h
  have hrR := exp_le_of_chk hrc
  have hyb : ∀ kk < n, slot W y0 kk < 2 ^ b :=
    fitsB_spec W n b (by omega) hW.2 (slot W y0)
      (fun kk _ => Nat.mod_lt _ (by positivity)) (by rw [hy0]; exact hfit)
  have hinit' : ∀ kk < n, exp (-(α : ℝ) * kk) ≤ (slot W y0 kk : ℝ) / 2 ^ 40 := by
    intro kk hk
    refine init_scaled (n - 1) 40 qn qd (slot W y0) α hinit ?_ hqd kk (by omega)
    push_cast at hqR; exact hqR
  exact seg_mom_bound W n 40 b (by omega) hn (by omega) hW.2 H t0 ht0 α (by exact_mod_cast hα)
    _ r hqR hrR k js dsS dsC msS msC a hS hC ha hmeta y0 hy0 hyb hinit' Y hrun

end ChenRay.Rosser.Packed
