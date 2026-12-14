import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.Cells

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Support.CellsM (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Support

open Finset ChenRay.Rosser

section
variable (e : ℕ → ℝ) (Z : ℕ) (K : ℕ → ℝ)

noncomputable def mpieces (i : ℕ) : List Item :=
  if ct e Z i = cl e Z i then [det (ct e Z i) (K (ct e Z i) * ug e Z (ct e Z i) i)]
  else [det (ct e Z i) (K (ct e Z i) * ug e Z (ct e Z i) i),
    det (cl e Z i) (K (cl e Z i) * ug e Z (cl e Z i) i)]

noncomputable def mrefList (n : ℕ) : List Item := ((List.range n).map (mpieces e Z K)).flatten

noncomputable def mlabelItem (i : ℕ) : Item :=
  if ct e Z i = cl e Z i then det (ct e Z i) (K (ct e Z i) * (1 - e (i + 1) / e i))
  else two (cl e Z i) (K (cl e Z i) * (1 - e (i + 1) / ((cl e Z i : ℝ) / Z)))
    (K (cl e Z i + 1) * ((1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z))))

noncomputable def mlabelList (n : ℕ) : List Item := (List.range n).map (mlabelItem e Z K)

noncomputable def gsCM (c n : ℕ) : List ℝ := (gsC e Z c n).map (K c * ·)

noncomputable def mcellsOp (n : ℕ) : ℕ → Tab → Tab
  | 0 => id
  | c + 1 => fun T => MstepsDet (c + 1) (gsCM e Z K (c + 1) n) (mcellsOp n c T)

end

lemma mstep_det_zero (c : ℕ) (T : Tab) : MStep (det c 0) T = T := by
  funext ε k; cases ε <;> simp [MStep, det]

lemma mstepsDet_append_single (j : ℕ) (u : ℝ) : ∀ (us : List ℝ) (T : Tab),
    MstepsDet j (us ++ [u]) T = MstepsDet j us (MStep (det j u) T)
  | [], T => rfl
  | g :: us, T => by simp only [List.cons_append, MstepsDet, mstepsDet_append_single j u us T]

lemma mstepsDet_zeros (j : ℕ) : ∀ (us : List ℝ), (∀ g ∈ us, g = 0) → ∀ T, MstepsDet j us T = T
  | [], _, T => rfl
  | g :: us, h, T => by
    simp only [MstepsDet]
    rw [mstepsDet_zeros j us (fun x hx => h x (by simp [hx])) T, h g (by simp), mstep_det_zero]

lemma mstep_det_weight_mono {c : ℕ} {a a' : ℝ} {T : Tab} (h : a ≤ a') (hT : ∀ ε k, 0 ≤ T ε k) :
    TLe (MStep (det c a) T) (MStep (det c a') T) := by
  intro ε k
  cases ε
  · simp only [MStep, det, psum_cons, psum_nil, add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (hT _ _))
  · simp only [MStep, det, psum_cons, psum_nil, add_zero]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right h ?_)
    split_ifs
    · exact hT _ _
    · exact le_rfl

section
variable {e : ℕ → ℝ} {Z : ℕ} {K : ℕ → ℝ}

lemma gsCM_succ (c n : ℕ) : gsCM e Z K c (n + 1) = gsCM e Z K c n ++ [K c * ug e Z c n] := by
  simp [gsCM, gsC_succ]

lemma gsCM_zero_of {c n : ℕ} (h : ∀ g ∈ gsC e Z c n, g = 0) : ∀ g ∈ gsCM e Z K c n, g = 0 := by
  intro g hg
  simp only [gsCM, List.mem_map] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  rw [h x hx, mul_zero]

lemma mcellsOp_id_below {N n m : ℕ} (H : WinHyp e Z N) (hn : n < N) (hm : m ≤ n + 1) :
    ∀ c, c < cl e Z n → mcellsOp e Z K m c = id
  | 0, _ => rfl
  | c + 1, hc => by
    funext T
    simp only [mcellsOp]
    rw [mcellsOp_id_below H hn hm c (by omega)]
    apply mstepsDet_zeros
    apply gsCM_zero_of
    intro g hg
    simp only [gsC, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    exact ug_zero_below H hn (by omega) (by omega) hc

lemma mcellsOp_at_ct {N n : ℕ} (H : WinHyp e Z N) (hn : n < N) :
    ∀ T, mcellsOp e Z K (n + 1) (ct e Z n) T =
      mcellsOp e Z K n (ct e Z n) ((mpieces e Z K n).foldr MStep T) := by
  intro T
  have hct := ct_pos H hn.le
  have hcl := cl_le_ct H hn
  obtain ⟨c, hc⟩ : ∃ c, ct e Z n = c + 1 := ⟨ct e Z n - 1, by omega⟩
  by_cases hs : ct e Z n = cl e Z n
  · unfold mpieces
    simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    rw [← hs, hc]
    simp only [mcellsOp]
    rw [mcellsOp_id_below H hn le_rfl c (by omega), mcellsOp_id_below H hn (by omega) c (by omega)]
    simp only [id, gsCM_succ, mstepsDet_append_single]
  · have hs' : ct e Z n = cl e Z n + 1 := by have := H.width n hn; omega
    unfold mpieces
    simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    have hcc : c = cl e Z n := by omega
    rw [hc]
    simp only [mcellsOp]
    rw [hcc]
    obtain ⟨d, hd⟩ : ∃ d, cl e Z n = d + 1 := ⟨cl e Z n - 1, by have := cl_pos (e := e) (Z := Z) n; omega⟩
    rw [hd]
    simp only [mcellsOp]
    rw [mcellsOp_id_below H hn le_rfl d (by omega), mcellsOp_id_below H hn (by omega) d (by omega)]
    simp only [id]
    rw [← hd, ← hcc, ← hc, gsCM_succ, mstepsDet_append_single, gsCM_succ, mstepsDet_append_single]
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
    have hz' := gsCM_zero_of (K := K) hz
    rw [← hcc] at hz'
    rw [mstepsDet_zeros _ _ hz', mstepsDet_zeros _ _ hz']

lemma mcellsOp_above {N n : ℕ} (H : WinHyp e Z N) (hn : n < N) :
    ∀ c, ct e Z n ≤ c → ∀ T, mcellsOp e Z K (n + 1) c T =
      mcellsOp e Z K n c ((mpieces e Z K n).foldr MStep T) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => exact mcellsOp_at_ct H hn
  | succ c hc ih =>
    intro T
    simp only [mcellsOp]
    rw [ih T, gsCM_succ, mstepsDet_append_single]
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
    rw [h0, mul_zero, mstep_det_zero]

lemma mcellsOp_zero : ∀ C T, mcellsOp e Z K 0 C T = T
  | 0, T => rfl
  | c + 1, T => by
    simp only [mcellsOp, gsCM, gsC, List.range_zero, List.map_nil, MstepsDet]
    exact mcellsOp_zero c T

theorem mfold_pieces_eq_mcellsOp {N : ℕ} (H : WinHyp e Z N) {C : ℕ} (hC : Z ≤ C) :
    ∀ m ≤ N, ∀ T, (mrefList e Z K m).foldr MStep T = mcellsOp e Z K m C T
  | 0, _, T => by
    simp only [mrefList, List.range_zero, List.map_nil, List.flatten_nil, List.foldr_nil]
    exact (mcellsOp_zero C T).symm
  | m + 1, hm, T => by
    unfold mrefList
    rw [List.range_succ, List.map_append, List.flatten_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [← mrefList, mfold_pieces_eq_mcellsOp H hC m (by omega)]
    exact (mcellsOp_above H (by omega) C ((ct_le_Z H (by omega)).trans hC) T).symm

lemma mpieces_nonneg {N i : ℕ} (H : WinHyp e Z N) (hi : i < N) (hK : ∀ c, 0 ≤ K c) :
    ∀ x ∈ mpieces e Z K i, NN x := by
  intro x hx
  unfold mpieces at hx
  split_ifs at hx
  · simp at hx; rw [hx]
    exact NN_det (mul_nonneg (hK _) (ug_bounds H hi (ct_pos H hi.le)).1)
  · simp at hx
    rcases hx with rfl | rfl
    · exact NN_det (mul_nonneg (hK _) (ug_bounds H hi (ct_pos H hi.le)).1)
    · exact NN_det (mul_nonneg (hK _) (ug_bounds H hi (cl_pos _)).1)

lemma mfold_nonneg {L : List Item} (hL : ∀ x ∈ L, NN x) {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ ε k, 0 ≤ L.foldr MStep T ε k := by
  induction L with
  | nil => exact hT
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact mstep_nonneg (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))

lemma mrefList_nonneg {N : ℕ} (H : WinHyp e Z N) (hK : ∀ c, 0 ≤ K c) :
    ∀ m ≤ N, ∀ x ∈ mrefList e Z K m, NN x := by
  intro m hm x hx
  simp only [mrefList, List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨l, ⟨i, hi, rfl⟩, hx⟩ := hx
  exact mpieces_nonneg H (by omega) hK x hx

lemma mlabel_le {N i : ℕ} (H : WinHyp e Z N) (hi : i < N) (hK : ∀ c, 0 ≤ K c) {S : Tab}
    (hS : ∀ ε k, 0 ≤ S ε k) :
    TLe (MStep (mlabelItem e Z K i) S) ((mpieces e Z K i).foldr MStep S) := by
  have he1 := H.pos (i + 1) (by omega)
  unfold mlabelItem mpieces
  by_cases hs : ct e Z i = cl e Z i
  · simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    rw [← hs, ug_single H hi hs]
    exact fun _ _ => le_rfl
  · have hs' : ct e Z i = cl e Z i + 1 := by
      have := cl_le_ct H hi; have := H.width i hi; omega
    simp only [hs, ↓reduceIte, List.foldr_cons, List.foldr_nil]
    rw [ug_ct_straddle H hi hs', ug_cl_straddle H hi hs', hs']
    have hb := e_lt_cl H hi
    have hb2 : (cl e Z i : ℝ) / Z ≤ e i := by
      have := ctm1_lt_e H hi.le
      rw [hs', Nat.add_sub_cancel] at this; exact this.le
    obtain ⟨a0, a1⟩ := g_bounds_div he1 hb.le
    obtain ⟨b0, b1⟩ := g_bounds_div (he1.trans hb) hb2
    have hq0 : 0 ≤ e (i + 1) / ((cl e Z i : ℝ) / Z) := by
      have : (0 : ℝ) < (cl e Z i : ℝ) / Z := he1.trans hb
      positivity
    have hq1 : e (i + 1) / ((cl e Z i : ℝ) / Z) ≤ 1 := by
      rw [div_le_one (he1.trans hb)]; exact hb.le
    set a := K (cl e Z i) * (1 - e (i + 1) / ((cl e Z i : ℝ) / Z))
    set b := K (cl e Z i + 1) * ((1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z)))
    set b' := K (cl e Z i + 1) * (1 - ((cl e Z i : ℝ) / Z) / e i)
    have ha0 : 0 ≤ a := mul_nonneg (hK _) a0
    have hb0 : 0 ≤ b := mul_nonneg (hK _) (mul_nonneg b0 hq0)
    have hbb : b ≤ b' := mul_le_mul_of_nonneg_left
      (by nlinarith) (hK _)
    have hn1 := mstep_nonneg (NN_det (c := cl e Z i) ha0) hS
    intro ε k
    exact (two_mle ha0 hb0 hS ε k).trans (mstep_det_weight_mono hbb hn1 ε k)

lemma mlabel_NN {N i : ℕ} (H : WinHyp e Z N) (hi : i < N) (hK : ∀ c, 0 ≤ K c) :
    NN (mlabelItem e Z K i) := by
  have he1 := H.pos (i + 1) (by omega)
  unfold mlabelItem
  by_cases hs : ct e Z i = cl e Z i
  · simp only [hs, ↓reduceIte]
    exact NN_det (mul_nonneg (hK _) (g_bounds_div he1 (H.dec i hi).le).1)
  · have hs' : ct e Z i = cl e Z i + 1 := by
      have := cl_le_ct H hi; have := H.width i hi; omega
    simp only [hs, ↓reduceIte]
    have hb := e_lt_cl H hi
    have hb2 : (cl e Z i : ℝ) / Z ≤ e i := by
      have := ctm1_lt_e H hi.le
      rw [hs', Nat.add_sub_cancel] at this; exact this.le
    have hq0 : 0 ≤ e (i + 1) / ((cl e Z i : ℝ) / Z) := by
      have : (0 : ℝ) < (cl e Z i : ℝ) / Z := he1.trans hb
      positivity
    exact NN_two (mul_nonneg (hK _) (g_bounds_div he1 hb.le).1)
      (mul_nonneg (hK _) (mul_nonneg (g_bounds_div (he1.trans hb) hb2).1 hq0))

lemma mfold_mono {L : List Item} (hL : ∀ x ∈ L, NN x) {T T' : Tab} (h : TLe T T') :
    TLe (L.foldr MStep T) (L.foldr MStep T') := by
  induction L with
  | nil => exact h
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact mstep_mono (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))

lemma mlabelList_NN {N : ℕ} (H : WinHyp e Z N) (hK : ∀ c, 0 ≤ K c) :
    ∀ m ≤ N, ∀ x ∈ mlabelList e Z K m, NN x := by
  intro m hm x hx
  simp only [mlabelList, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact mlabel_NN H (by omega) hK

theorem mfold_labels_le {N : ℕ} (H : WinHyp e Z N) (hK : ∀ c, 0 ≤ K c) :
    ∀ m ≤ N, ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) →
      TLe ((mlabelList e Z K m).foldr MStep T) ((mrefList e Z K m).foldr MStep T)
  | 0, _, T, _ => by simp [mlabelList, mrefList]; exact fun _ _ => le_rfl
  | m + 1, hm, T, hT => by
    have hA : mlabelList e Z K (m + 1) = mlabelList e Z K m ++ [mlabelItem e Z K m] := by
      simp [mlabelList, List.range_succ]
    have hA' : mrefList e Z K (m + 1) = mrefList e Z K m ++ mpieces e Z K m := by
      simp [mrefList, List.range_succ]
    rw [hA, hA', List.foldr_append, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hP := mfold_nonneg (mpieces_nonneg H (show m < N by omega) hK) hT
    intro ε k
    exact (mfold_mono (mlabelList_NN H hK m (by omega)) (mlabel_le H (by omega) hK hT) ε k).trans
      (mfold_labels_le H hK m (by omega) _ hP ε k)

lemma lsum_map_mul (a : ℝ) : ∀ gs : List ℝ, lsum (gs.map (a * ·)) = a * lsum gs
  | [] => by simp [lsum]
  | g :: gs => by simp only [List.map_cons, lsum, lsum_map_mul a gs]; ring

theorem lsum_gsCM_le {N n c : ℕ} (H : WinHyp e Z N) (hn : n ≤ N) (hc : 1 ≤ c) (hK : 0 ≤ K c) :
    lsum (gsCM e Z K c n) ≤ K c * -Real.log (prodc (gsC e Z c n)) := by
  unfold gsCM
  rw [lsum_map_mul]
  exact mul_le_mul_of_nonneg_left (lsum_le_neg_log (gsC_bounds H hn hc)) hK

end

end ChenRay.Support
