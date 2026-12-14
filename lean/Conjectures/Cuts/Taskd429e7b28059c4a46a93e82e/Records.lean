import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Window
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs

section
/-!
# Field extraction, digit bounds and cumulative moments

Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K13–K16
(Apache-2.0). Only the lemmas used for real channels are retained.
-/

open CutSound
section
noncomputable section
namespace PrimeAP.NdRecG
open Finset CutSound.Word
set_option maxHeartbeats 4000000 in
theorem cstS_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainH.cstS, ChainUW.natStrict_eq]
theorem evenL_getD : ∀ (r : List ℕ) (i : ℕ), (Pilot.NodesPK.evenL r).getD i 0 = r.getD (2 * i) 0
  | [], i => by simp [Pilot.NodesPK.evenL]
  | [a], 0 => rfl
  | [a], i + 1 => by
    show ([a] : List ℕ).getD (i + 1) 0 = [a].getD (2 * (i + 1)) 0
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring]
    simp
  | a :: b :: r, 0 => rfl
  | a :: b :: r, i + 1 => by
    show (a :: Pilot.NodesPK.evenL r).getD (i + 1) 0 = (a :: b :: r).getD (2 * (i + 1)) 0
    rw [show 2 * (i + 1) = (2 * i) + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact evenL_getD r i
theorem oddL_getD : ∀ (r : List ℕ) (i : ℕ), (Pilot.NodesPK.oddL r).getD i 0 = r.getD (2 * i + 1) 0
  | [], i => by simp [Pilot.NodesPK.oddL]
  | [a], i => by
    show ([] : List ℕ).getD i 0 = [a].getD (2 * i + 1) 0
    simp
  | a :: b :: r, 0 => rfl
  | a :: b :: r, i + 1 => by
    show (b :: Pilot.NodesPK.oddL r).getD (i + 1) 0 = (a :: b :: r).getD (2 * (i + 1) + 1) 0
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ]
    exact oddL_getD r i
theorem shr_lt {X lb m c nW : ℕ} (hX : X < 2^(lb * m)) (hm : m = c + nW) : X >>> (lb * c) < 2^(lb * nW) := by
  have e1 : (2:ℕ)^(lb * c) * 2^(lb * nW) = 2^(lb * m) := by rw [← pow_add, ← Nat.mul_add, hm]
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [e1]
  exact hX
theorem extW_lt {lb hs w nW : ℕ} (h3w : 3 * w ≤ 128) {cs Xs : List ℕ}
    (hb : ∀ j, j < cs.length → j < Xs.length → Xs.getD j 0 >>> (lb * cs.getD j 0) < 2^(lb * nW)) :
    Pilot.CheckP.extW lb hs w nW cs Xs < 2^((lb * nW + 256 * hs) * min cs.length Xs.length) := by
  unfold Pilot.CheckP.extW
  simp only [ChainUW.natStrict_eq]
  refine lt_of_lt_of_eq (PagesPKRec.catW_lt _ _ (PagesPKRec.recWs_lt h3w cs Xs hb)) ?_
  rw [PagesPKRec.recWs_length]
theorem dsum_lt {c w : ℕ} (f : ℕ → ℕ) (hf : ∀ l, f l < 2^w) (hc : c ≤ 2^25) (hw1 : 25 ≤ w) (hw2 : w ≤ 30) :
    ∑ l ∈ range c, f l < 2^(3 * w) ∧ ∑ l ∈ range c, l * f l < 2^(3 * w) ∧
    ∑ l ∈ range c, f l < 2^128 ∧ ∑ l ∈ range c, l * f l < 2^128 := by
  have cfit : c ≤ 2^w := hc.trans (Nat.pow_le_pow_right (by decide) hw1)
  have small : (2 ^ w : ℕ) - 1 < 2^w := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have bound (i : ℕ) (_ : i < c) : f i ≤ 2^w - 1 := by have := hf i; omega
  have s₀ : ∑ l ∈ range c, f l < 2^(3*w) := by
    calc
      _ ≤ c * (2^w - 1) := PagesU1b.sum_le_mul bound
      _ ≤ 2^w * (2^w - 1) := Nat.mul_le_mul_right _ cfit
      _ < 2^w * 2^w := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
      _ ≤ 2^(3*w) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have s₁ : ∑ l ∈ range c, l * f l < 2^(3*w) := by
    calc
      _ ≤ c * (c * (2^w - 1)) := PagesU1b.msum_le bound
      _ ≤ 2^w * (2^w * (2^w - 1)) := Nat.mul_le_mul cfit (Nat.mul_le_mul_right _ cfit)
      _ < 2^w * (2^w * 2^w) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2^(3*w) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h₃ : (2:ℕ)^(3*w) ≤ 2^128 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨s₀, s₁, s₀.trans_le h₃, s₁.trans_le h₃⟩
theorem getD_mem' : ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l
  | [], i, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, h => by
    simp only [List.getD_cons_succ, List.length_cons] at h ⊢
    exact List.mem_cons_of_mem a (getD_mem' l i (by omega))
def dg (lb hs w X l b : ℕ) : ℕ := Nat.mod (X / 2^(lb * l + (hs + b) * w)) (2^w)
theorem dg_lt (lb hs w X l b : ℕ) : dg lb hs w X l b < 2^w := by
  unfold dg
  exact Nat.mod_lt _ (Nat.two_pow_pos w)
theorem slotD_dg (p : Pilot.NodesPK.ParamsP) (j X l b : ℕ) :
    BridgeP.slotD p j X l b = dg (p.lb.getD j 0) p.hs (p.w.getD j 0) X l b := rfl
def fl (lb hs w c X : ℕ) : List ℕ := (List.range hs).map fun b =>
  ∑ l ∈ range c, dg lb hs w X l b + ((∑ l ∈ range c, l * dg lb hs w X l b) <<< 128)
def recC (lb hs w nW C c X : ℕ) : ℕ :=
  Pilot.CheckP.recW lb hs w nW (Pilot.ones lb C * Pilot.CheckP.gmask0 hs w)
    ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< w) ((Pilot.ones lb C * Pilot.CheckP.gmask0 hs w) <<< (2 * w))
    c X
theorem hb_of {lb nW n : ℕ} {CS L : List ℕ} {Xf : ℕ → ℕ} (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ j, j < CS.length → j < L.length → L.getD j 0 >>> (lb * CS.getD j 0) < 2^(lb * nW) := by
  intro j h1 _
  rw [hX j (by omega)]
  exact shr_lt (htop j (by omega)) rfl
theorem fieldsX {v lb hs w nW n : ℕ} {CS L : List ℕ} (Xf : ℕ → ℕ) (h3w : 3 * w ≤ 128) (hCS : CS.length = n)
    (hL : L.length = n)
    (hv : ∀ i < n, Pilot.NodesU.fld (lb * nW + 256 * hs) i v =
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (Pilot.CheckP.extW lb hs w nW CS L))
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := hb_of hCS hL hX htop
  intro i hi
  obtain ⟨C, hC, hf⟩ := PagesPKRec.extW_fld (hs := hs) (w := w) h3w (i := i) (by omega) (by omega) hb
  exact ⟨C, hC _ (getD_mem' CS i (by omega)),
    (hv i hi).trans (hf.trans (congrArg (recC lb hs w nW C (CS.getD i 0)) (hX i hi)))⟩
theorem fieldsC {v E lb hs w nW n : ℕ} {ok : Bool} {CS L : List ℕ} (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.withChk E ok (Pilot.CheckP.extW lb hs w nW CS L))
    (hT : Pilot.CheckP.ckTop E v = true) (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128)
    (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := hb_of hCS hL hX htop
  have hx : Pilot.CheckP.extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨-, hv'⟩ := PagesPKRec.ckTop_withChk hT hv hx
  exact fieldsX Xf h3w hCS hL (fun i _ => congrArg _ hv') hX htop
theorem rec_form {lb hs w Kc nW c C X : ℕ} (hw : 0 < w) (hKc : 3 ≤ hs) (hhs : (hs + 2) / 3 = Kc)
    (hlb : lb = 2 * (hs * w)) (hcC : c ≤ C) (hX : X < 2^(lb * (c + nW))) (hc : c ≤ 2^25) (hw1 : 25 ≤ w)
    (hw2 : w ≤ 30) :
    ∃ Wl : ℕ → ℕ, Fits lb nW Wl ∧
      (∀ l < nW, ∀ b < hs, Nat.mod (Wl l >>> (hs * w + b * w)) (2^w) = dg lb hs w X (c + l) b) ∧
      (∀ l < nW, Wl l >>> (hs * w) = packed w hs (fun b => dg lb hs w X (c + l) b)) ∧
      recC lb hs w nW C c X = packed lb nW Wl + (Pilot.NodesU.catW 256 (fl lb hs w c X) <<< (lb * nW)) := by
  have hlow : ∀ l, packed w hs (fun s => laneE w (2 * hs * (c + l) + s) X) < 2^(hs * w) := fun l => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun s _ => PagesU1.lane_lt w _ X)
  have hdig : ∀ l, Fits w hs (fun b => dg lb hs w X (c + l) b) := fun l b _ => dg_lt lb hs w X (c + l) b
  refine ⟨fun l => packed w hs (fun s => laneE w (2 * hs * (c + l) + s) X) +
    packed w hs (fun b => dg lb hs w X (c + l) b) * 2^(hs * w), ?_, ?_, ?_, ?_⟩
  · intro l _
    have h := PagesPKRec.lane_fits (fun s _ => PagesU1.lane_lt w (2 * hs * (c + l) + s) X) (hdig l)
    rw [← hlb] at h
    exact h
  · intro l _ b hb
    exact PagesPKWin.dig_data rfl (hlow l) (hdig l) hb
  · intro l _
    exact PagesPKRec.lane_shr (hlow l)
  · have hK1 : hs ≤ 3 * Kc := by omega
    have hK2 : 3 * Kc ≤ hs + 2 := by omega
    have hK3 : 3 * Kc + 2 ≤ 2 * hs := by omega
    exact PagesPKRec2.recW_top2 hw hK1 hK2 hK3 hlb hcC rfl hX
      (fun f hf => ⟨(dsum_lt f hf hc hw1 hw2).1, (dsum_lt f hf hc hw1 hw2).2.1⟩)
theorem recG_form {L1 L2 hs w Kc nW d c C X : ℕ} (hw : 0 < w) (hKc : 3 ≤ hs) (hhs : (hs + 2) / 3 = Kc)
    (hlb : L1 = 2 * (hs * w)) (hL2 : hs * w ≤ L2) (h21 : L2 ≤ L1) (hnd : nW ≤ 2^d) (hcC : c ≤ C)
    (hX : X < 2^(L1 * (c + nW))) (hc : c ≤ 2^25) (hw1 : 25 ≤ w) (hw2 : w ≤ 30) :
    Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) < 2^(L2 * nW + 256 * hs) ∧
    ∃ P : ℕ → ℕ, Fits L2 nW P ∧
      (∀ l < nW, ∀ b < hs, Nat.mod (P l >>> (0 + b * w)) (2^w) = dg L1 hs w X (c + l) b) ∧
      Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) =
        packed L2 nW P + (Pilot.NodesU.catW 256 (fl L1 hs w c X) <<< (L2 * nW)) := by
  obtain ⟨Wl, hWf, -, hsh, hR⟩ := rec_form hw hKc hhs hlb hcC hX hc hw1 hw2
  have hPf : Fits (hs * w) nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) := fun l _ => by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun b _ => dg_lt L1 hs w X (c + l) b)
  have hP2 : Fits L2 nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) := fun l hl =>
    lt_of_lt_of_le (hPf l hl) (Nat.pow_le_pow_right (by norm_num) hL2)
  have hK : 0 < hs * w := Nat.mul_pos (by omega) hw
  have hE : Pilot.NodesPK.reG L1 L2 hs w nW d (recC L1 hs w nW C c X) =
      packed L2 nW (fun l => packed w hs (fun b => dg L1 hs w X (c + l) b)) +
        (Pilot.NodesU.catW 256 (fl L1 hs w c X) <<< (L2 * nW)) := by
    rw [hR]
    exact PagesPKRec.reG_eq hK hlb hL2 h21 hnd hWf hsh hPf
  have hS : ∀ b < hs, ∑ l ∈ range c, dg L1 hs w X l b < 2^128 := fun b _ =>
    (dsum_lt (fun l => dg L1 hs w X l b) (fun l => dg_lt L1 hs w X l b) hc hw1 hw2).2.2.1
  have hM : ∀ b < hs, ∑ l ∈ range c, l * dg L1 hs w X l b < 2^128 := fun b _ =>
    (dsum_lt (fun l => dg L1 hs w X l b) (fun l => dg_lt L1 hs w X l b) hc hw1 hw2).2.2.2
  refine ⟨?_, fun l => packed w hs (fun b => dg L1 hs w X (c + l) b), hP2, ?_, hE⟩
  · rw [hE]
    exact PagesPKRec.rec_lt hP2 (PagesPKRec.folds_lt (hs := hs) _ _ hS hM)
  · intro l _ b hb
    exact PagesPKWin.dig_g (fun b' _ => dg_lt L1 hs w X (c + l) b') hb
theorem fldAt_low {E x y : ℕ} (hx : x < 2^E) : Pilot.CheckP.fldAt 0 E (x + y * 2^E) = x := by
  unfold Pilot.CheckP.fldAt Pilot.lowMask
  rw [Nat.shiftRight_zero, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hx]
theorem fldAt_low' {E x y : ℕ} (hx : x < 2^E) : Pilot.CheckP.fldAt 0 E (x + (y <<< E)) = x := by
  rw [Nat.shiftLeft_eq]
  exact fldAt_low hx
theorem recB2_dec {v E K E3 x : ℕ} {ok : Bool} {vs : List ℕ} (hv : v = Pilot.CheckP.recB2 E K ok x vs)
    (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + vs.length * K) (hx : x < 2^E)
    (hvs : ∀ u ∈ vs, u < 2^K) :
    ok = true ∧ Pilot.CheckP.fldAt 0 E v = x ∧
      (∀ i < vs.length, Pilot.CheckP.fldAt (E + i * K) K v = vs.getD i 0) ∧
      ∀ wd i, wd * (i + 1) ≤ E → Pilot.NodesU.fld wd i v = Pilot.NodesU.fld wd i x := by
  subst hE3
  have hc : Pilot.NodesU.catW K vs < 2^(K * vs.length) := PagesPKRec.catW_lt K vs hvs
  have h2 : x + (Pilot.NodesU.catW K vs <<< E) < 2^(E + vs.length * K) := by
    rw [Nat.mul_comm vs.length K]
    exact PagesU1.add_shl_lt hx hc
  unfold Pilot.CheckP.recB2 at hv
  obtain ⟨hok, hv'⟩ := PagesPKRec.ckTop_withChk hT hv h2
  refine ⟨hok, ?_, ?_, ?_⟩
  · rw [hv']
    exact fldAt_low' hx
  · intro i hi
    rw [hv']
    show ((x + (Pilot.NodesU.catW K vs <<< E)) >>> (E + i * K)) &&& Pilot.lowMask K = vs.getD i 0
    rw [Nat.shiftRight_add, PagesU1.shr_add_shl hx, Nat.mul_comm i K]
    exact PagesU1.fld_catW hvs hi
  · intro wd i hwi
    rw [hv', PagesPKRec.fld_add_shl _ _ hwi]
theorem laneE_fldAt {w a n j W : ℕ} (hj : j < n) :
    laneE w j (Pilot.CheckP.fldAt (w * a) (w * n) W) = laneE w (a + j) W := by
  have hl : ∀ s X, laneE w s X = HMod.hMod (X / 2^(w * s)) (2^w) := fun s X => PagesPKRec.laneE_div w s X
  have hf : Pilot.CheckP.fldAt (w * a) (w * n) W = HMod.hMod (W / 2^(w * a)) (2^(w * n)) := by
    unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e1 : (2:ℕ)^(w * n) = 2^(w * j) * 2^(w * (n - j)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hj.le]
  have e2 : (2:ℕ)^w ∣ 2^(w * (n - j)) := pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (by omega))
  rw [hl, hl, hf, e1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ e2, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mul_add]
theorem split2 (D : ℕ → ℕ → ℕ) (b c m : ℕ) :
    ∑ l ∈ range (c + m), D l b = ∑ l ∈ range c, D l b + ∑ l ∈ range m, D (c + l) b ∧
    ∑ l ∈ range (c + m), l * D l b =
      ∑ l ∈ range c, l * D l b + (c * ∑ l ∈ range m, D (c + l) b + ∑ l ∈ range m, l * D (c + l) b) :=
  PagesL5.split_sums (fun l => D l b) c m
theorem foldAdd2 (D : ℕ → ℕ → ℕ) (b c m : ℕ) :
    Pilot.NodesL.foldAdd c (∑ l ∈ range c, D l b, ∑ l ∈ range c, l * D l b)
      (∑ l ∈ range m, D (c + l) b, ∑ l ∈ range m, l * D (c + l) b) =
      (∑ l ∈ range (c + m), D l b, ∑ l ∈ range (c + m), l * D l b) :=
  PagesL5.foldAdd_eq (fun l => D l b) c m
theorem foldK_gb {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {gb k b j hs : ℕ} {Wl S M dig : ℕ → ℕ}
    (hgb : 0 < gb) (hb : b < hs) (hL : 129 ≤ p.L)
    (hoff : (p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2 + (p.lay.getD j (0, 0)).2 ≤ p.L)
    (hgn : gb ≤ p.nW) (hW : Fits p.L p.nW Wl) (hS : ∀ b < hs, S b < 2^128) (hM : ∀ b < hs, M b < 2^128)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b => S b + (M b <<< 128)) <<< (p.L * p.nW)))
    (hd : ∀ l < gb, Nat.mod (Wl l >>> ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2))
      (2^(p.lay.getD j (0, 0)).2) = dig l)
    (h0 : ∑ l ∈ range gb, dig l < 2^128) (h1 : ∑ l ∈ range gb, l * dig l < 2^128) :
    Pilot.NodesPK.foldK p Xs gb k b j = Pilot.NodesL.foldAdd (p.cs.getD (k - 2) 0) (S b, M b)
      (∑ l ∈ range gb, dig l, ∑ l ∈ range gb, l * dig l) := by
  have hgb0 : ¬ gb = 0 := by omega
  have hL0 : 0 < p.L := by omega
  have hA : (2:ℕ)^128 ≤ 2^p.L - 1 := by
    have e1 : (2:ℕ)^129 ≤ 2^p.L := Nat.pow_le_pow_right (by norm_num) hL
    have e2 : (2:ℕ)^129 = 2 * 2^128 := by norm_num
    have e3 : 0 < (2:ℕ)^128 := Nat.two_pow_pos 128
    omega
  have hcut : Pilot.NodesU.cut p.L 0 gb (Pilot.NodesPK.recK p Xs k j) = packed p.L gb Wl := by
    rw [hrec, PagesPKWin.cut_rec (gb := 0) (nr := gb) hW (by omega)]
    simp only [Nat.zero_add]
  have hpl : Pilot.NodesPK.planeL p.L gb ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2)
      (p.lay.getD j (0, 0)).2 (packed p.L gb Wl) = packed p.L gb dig := by
    rw [PagesPKWin.planeL_packed hL0 hoff (le_refl gb) Wl dig (fun l _ => hW l (by omega)) hd]
    exact PagesPKCls.packed_pad (le_refl gb) dig
  have hfp : Pilot.NodesU.foldPair p.L (packed p.L gb dig) =
      ∑ l ∈ range gb, dig l + ((∑ l ∈ range gb, l * dig l) <<< 128) :=
    PagesU1b.foldPair_packed hL0 dig (by omega) (by omega)
  have hT : Pilot.NodesL.foldT (∑ l ∈ range gb, dig l + ((∑ l ∈ range gb, l * dig l) <<< 128)) =
      (∑ l ∈ range gb, dig l, ∑ l ∈ range gb, l * dig l) := by
    unfold Pilot.NodesL.foldT
    rw [PagesU4.pair_fld0 h0, PagesU4.pair_fld1 h0 h1]
  have hF : Pilot.NodesU.fld 256 b (Pilot.NodesPK.recK p Xs k j >>> (p.L * p.nW)) = S b + (M b <<< 128) := by
    rw [hrec, PagesU1.shr_add_shl (packed_lt _ _ _ hW)]
    exact PagesPKRec.folds_fld hb S M hS hM
  unfold Pilot.NodesPK.foldK
  simp only [ChainUW.natStrict_eq]
  rw [ite_eq_right hgb0, hcut, hpl, hfp, hT, hF, PagesU4.pair_fld0 (hS b hb), PagesU4.pair_fld1 (hS b hb) (hM b hb)]
theorem foldK_all {p : Pilot.NodesPK.PlanP} {Xs : List ℕ} {gb k b j hs : ℕ} {Wl : ℕ → ℕ} {Dd : ℕ → ℕ → ℕ}
    (hb : b < hs) (hL : 129 ≤ p.L)
    (hoff : (p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2 + (p.lay.getD j (0, 0)).2 ≤ p.L)
    (hgn : gb ≤ p.nW) (hW : Fits p.L p.nW Wl)
    (hrec : Pilot.NodesPK.recK p Xs k j = packed p.L p.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range hs).map fun b =>
        ∑ l ∈ range (p.cs.getD (k - 2) 0), Dd l b +
          ((∑ l ∈ range (p.cs.getD (k - 2) 0), l * Dd l b) <<< 128)) <<< (p.L * p.nW)))
    (hd : ∀ l < gb, Nat.mod (Wl l >>> ((p.lay.getD j (0, 0)).1 + b * (p.lay.getD j (0, 0)).2))
      (2^(p.lay.getD j (0, 0)).2) = Dd (p.cs.getD (k - 2) 0 + l) b)
    (h0 : ∀ b < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), Dd l b < 2^128)
    (h1 : ∀ b < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), l * Dd l b < 2^128) :
    Pilot.NodesPK.foldK p Xs gb k b j =
      (∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), Dd l b,
        ∑ l ∈ range (p.cs.getD (k - 2) 0 + gb), l * Dd l b) := by
  have hS : ∀ b' < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0), Dd l b' < 2^128 := fun b' hb' => by
    have e := (split2 Dd b' (p.cs.getD (k - 2) 0) gb).1
    have h := h0 b' hb'
    omega
  have hM : ∀ b' < hs, ∑ l ∈ range (p.cs.getD (k - 2) 0), l * Dd l b' < 2^128 := fun b' hb' => by
    have e := (split2 Dd b' (p.cs.getD (k - 2) 0) gb).2
    have h := h1 b' hb'
    omega
  by_cases hg : gb = 0
  · subst hg
    rw [Nat.add_zero]
    exact PagesPKWin.foldK_zero hb hW hS hM hrec
  · have w0 : ∑ l ∈ range gb, Dd (p.cs.getD (k - 2) 0 + l) b < 2^128 := by
      have e := (split2 Dd b (p.cs.getD (k - 2) 0) gb).1
      have h := h0 b hb
      omega
    have w1 : ∑ l ∈ range gb, l * Dd (p.cs.getD (k - 2) 0 + l) b < 2^128 := by
      have e := (split2 Dd b (p.cs.getD (k - 2) 0) gb).2
      have h := h1 b hb
      omega
    exact (foldK_gb (dig := fun l => Dd (p.cs.getD (k - 2) 0 + l) b) (Nat.pos_of_ne_zero hg) hb hL hoff hgn hW
      hS hM hrec hd w0 w1).trans (foldAdd2 Dd b (p.cs.getD (k - 2) 0) gb)
end PrimeAP.NdRecG
end
end
end

section
/-!
# From checked node records to the short contribution

Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K05 and K13–K16
(Apache-2.0). Only the lemmas used for real channels are retained.
-/

open CutSound
section
noncomputable section
namespace PrimeAP.NdG
open Finset CutSound.Word
structure NdCtx (q : ℕ) (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (pP : Pilot.NodesPK.PlanP)
    (P : CutSound.PagesQ9.Plan) (Kc KA : ℕ) : Prop where
  pq : p.q = q
  ht : p.t = t
  hN : 0 < t.N
  J0 : 0 < t.J
  hKc : 0 < Kc
  hhs : (p.hs + 2) / 3 = Kc
  pS : pP.S = 96
  pL : 129 ≤ pP.L
  ph3 : 3 ≤ pP.h
  ph16 : pP.h ≤ 16
  pa0 : pP.a0 = p.a0
  pn1 : pP.n1 = p.n1
  pbs : pP.bs = p.bs
  hbc : ∀ i < 6, pP.bs.getD i 0 + pP.cs.getD i 0 = pP.Wb0
  hcs19 : ∀ i < 6, pP.cs.getD i 0 + pP.nW ≤ 2 ^ 25
  hlenK : ∀ k, 2 ≤ k → k ≤ 7 → CutSound.BridgeP.lenP p k = pP.cs.getD (k - 2) 0 + pP.nW
  hW1 : p.a0 + p.n1 ≤ pP.Wb0
  hWtop : pP.Wb0 + pP.nW + 2 ^ pP.h ≤ 2 ^ 25
  hn19 : p.n1 ≤ 2 ^ 25
  hoff : ∀ j < t.J, ∀ b < p.hs,
    (pP.lay.getD j (0, 0)).1 + b * (pP.lay.getD j (0, 0)).2 + (pP.lay.getD j (0, 0)).2 ≤ pP.L
  hw : ∀ j < t.J, 25 ≤ p.w.getD j 0 ∧ p.w.getD j 0 ≤ 30
  hlbw : ∀ j < t.J, p.lb.getD j 0 = 2 * (p.hs * p.w.getD j 0)
  hbi0 : t.biasA 0 = 0
  hbi1 : ∀ j < t.J, j ≠ 0 → t.biasA j = 1
  hbw : ∀ j < t.J, t.biasA j * 2 ^ (p.w.getD j 0 - 1) = t.biasA j * pP.beta
  ress : ∀ a < q, Nat.gcd a q = 1 → ∃ x < t.nc, t.res.getD x 0 = a
  fib0 : ∀ b < p.hs, 0 < ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA 0 x else 0)
  fibj : ∀ b < p.hs, ∀ j < t.J, j ≠ 0 →
    ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA j x else 0) = 0
  kab : ∀ x < t.nc, ∀ j < t.J, -(KA : ℤ) ≤ t.kA j x ∧ t.kA j x ≤ (KA : ℤ)
  hKN : 6 * (t.J * (KA * 2 ^ 28)) ≤ t.N * 2 ^ 33
  hst : 0 < P.st
  hG : 0 < P.G
  hNG : P.N + 1 ≤ P.st * P.G
  hJ0 : P.J0 = pP.Wb0 + 4
  hPR : P.R = p.R
section Ctx
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
theorem baseP1 (p : Pilot.NodesPK.ParamsP) : CutSound.BridgeP.baseP p 1 = p.a0 := by
  unfold CutSound.BridgeP.baseP
  exact ite_eq_left rfl
theorem lenP1 (p : Pilot.NodesPK.ParamsP) : CutSound.BridgeP.lenP p 1 = p.n1 := by
  unfold CutSound.BridgeP.lenP
  exact ite_eq_left rfl
theorem baseK (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk : 2 ≤ k) : CutSound.BridgeP.baseP p k = pP.bs.getD (k - 2) 0 := by
  unfold CutSound.BridgeP.baseP
  rw [ite_eq_right (by omega), C.pbs]
theorem binK (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    CutSound.BridgeP.baseP p k + CutSound.BridgeP.lenP p k = pP.Wb0 + pP.nW := by
  rw [baseK C hk2, C.hlenK k hk2 hk7]
  have e := C.hbc (k - 2) (by omega)
  omega
theorem slotD_lt (p : Pilot.NodesPK.ParamsP) (j X l b : ℕ) : CutSound.BridgeP.slotD p j X l b < 2 ^ (p.w.getD j 0) := by
  unfold CutSound.BridgeP.slotD
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem mem_getD : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → ∃ c < xs.length, xs.getD c 0 = x
  | [], _, h => by simp at h
  | a :: r, x, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · exact ⟨0, by simp only [List.length_cons]; omega, by rw [List.getD_cons_zero, h1]⟩
    · obtain ⟨c, hc, e⟩ := mem_getD r x h1
      exact ⟨c + 1, by simp only [List.length_cons]; omega, by rw [List.getD_cons_succ]; exact e⟩
def Xo (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (j k : ℕ) : ℕ :=
  ((p.outs o).getD j []).getD (k - 1) 0
def RecP (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (pP : Pilot.NodesPK.PlanP) (Xs : List ℕ)
    (k j : ℕ) : Prop :=
  ∃ Wl : ℕ → ℕ, Fits pP.L pP.nW Wl ∧
    (∀ l < pP.nW, ∀ b < p.hs,
      Nat.mod (Wl l >>> ((pP.lay.getD j (0, 0)).1 + b * (pP.lay.getD j (0, 0)).2)) (2 ^ (pP.lay.getD j (0, 0)).2) =
      CutSound.BridgeP.slotD p j (Xo p o j k) (pP.cs.getD (k - 2) 0 + l) b) ∧
    Pilot.NodesPK.recK pP Xs k j = packed pP.L pP.nW Wl +
      (Pilot.NodesU.catW 256 ((List.range p.hs).map fun b =>
        ∑ l ∈ range (pP.cs.getD (k - 2) 0), CutSound.BridgeP.slotD p j (Xo p o j k) l b +
          ((∑ l ∈ range (pP.cs.getD (k - 2) 0), l * CutSound.BridgeP.slotD p j (Xo p o j k) l b) <<< 128))
        <<< (pP.L * pP.nW))
theorem topK (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j : ℕ} (hj : j < t.J)
    (k : ℕ) (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    Xo p o j k < 2 ^ (p.lb.getD j 0 * (pP.cs.getD (k - 2) 0 + pP.nW)) := by
  have h := hl.top j (by rw [C.ht]; exact hj) k hk2 hk7
  rw [C.hlenK k hk2 hk7] at h
  exact h
theorem recP_of (C : NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k j i v L w : ℕ} {CS jt kt : List ℕ} (hj : j < t.J) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hlb : p.lb.getD j 0 = L) (hw : p.w.getD j 0 = w) (hlay : pP.lay.getD j (0, 0) = (p.hs * w, w))
    (hpL : pP.L = L)
    (hf : ∃ Cc, CS.getD i 0 ≤ Cc ∧ Pilot.NodesU.fld (L * pP.nW + 256 * p.hs) i v =
      NdRecG.recC L p.hs w pP.nW Cc (CS.getD i 0) (Xo p o (jt.getD i 0) (kt.getD i 0)))
    (hjt : jt.getD i 0 = j) (hkt : kt.getD i 0 = k) (hcs : CS.getD i 0 = pP.cs.getD (k - 2) 0)
    (hrec : Pilot.NodesPK.recK pP Xs k j = Pilot.NodesU.fld (L * pP.nW + 256 * p.hs) i v) :
    RecP p o pP Xs k j := by
  rw [hjt, hkt, hcs] at hf
  obtain ⟨Cc, hcC, hfe⟩ := hf
  have hw2 := C.hw j hj
  rw [hw] at hw2
  have hL2 : L = 2 * (p.hs * w) := by
    rw [← hlb, ← hw]
    exact C.hlbw j hj
  have htop := topK C hl hj k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 25 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  obtain ⟨Wl, hWf, hWd, -, hR⟩ := NdRecG.rec_form (lb := L) (hs := p.hs) (w := w) (Kc := Kc) (nW := pP.nW)
    (by omega) hs3 C.hhs hL2 hcC htop hc19 hw2.1 hw2.2
  have hsl : ∀ X l b, CutSound.BridgeP.slotD p j X l b = NdRecG.dg L p.hs w X l b := fun X l b => by
    rw [NdRecG.slotD_dg, hlb, hw]
  unfold RecP
  rw [hpL]
  refine ⟨Wl, hWf, ?_, ?_⟩
  · intro l hl' b hb
    rw [hlay, hsl]
    exact hWd l hl' b hb
  · rw [hrec]
    simp only [hsl]
    exact hfe.trans hR
theorem recP_G (C : NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k i v L1 L2 wG dd : ℕ} {CS jt kt : List ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hlb : p.lb.getD 0 0 = L1) (hw : p.w.getD 0 0 = wG) (hlay : pP.lay.getD 0 (0, 0) = (0, wG))
    (hpL : pP.L = L2) (hL2 : p.hs * wG ≤ L2) (h21 : L2 ≤ L1) (hnd : pP.nW ≤ 2 ^ dd)
    (hf : ∃ Cc, CS.getD i 0 ≤ Cc ∧ Pilot.NodesU.fld (L1 * pP.nW + 256 * p.hs) i v =
      NdRecG.recC L1 p.hs wG pP.nW Cc (CS.getD i 0) (Xo p o (jt.getD i 0) (kt.getD i 0)))
    (hjt : jt.getD i 0 = 0) (hkt : kt.getD i 0 = k) (hcs : CS.getD i 0 = pP.cs.getD (k - 2) 0)
    (hrec : Pilot.NodesPK.recK pP Xs k 0 =
      Pilot.NodesPK.reG L1 L2 p.hs wG pP.nW dd (Pilot.NodesU.fld (L1 * pP.nW + 256 * p.hs) i v)) :
    RecP p o pP Xs k 0 := by
  rw [hjt, hkt, hcs] at hf
  obtain ⟨Cc, hcC, hfe⟩ := hf
  have hw2 := C.hw 0 C.J0
  rw [hw] at hw2
  have hL1 : L1 = 2 * (p.hs * wG) := by
    rw [← hlb, ← hw]
    exact C.hlbw 0 C.J0
  have htop := topK C hl C.J0 k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 25 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  obtain ⟨-, Pw, hPf, hPd, hR⟩ := NdRecG.recG_form (L1 := L1) (L2 := L2) (hs := p.hs) (w := wG) (Kc := Kc)
    (nW := pP.nW) (d := dd) (c := pP.cs.getD (k - 2) 0) (C := Cc) (X := Xo p o 0 k)
    (by omega) hs3 C.hhs hL1 hL2 h21 hnd hcC htop hc19 hw2.1 hw2.2
  have hsl : ∀ X l b, CutSound.BridgeP.slotD p 0 X l b = NdRecG.dg L1 p.hs wG X l b := fun X l b => by
    rw [NdRecG.slotD_dg, hlb, hw]
  unfold RecP
  rw [hpL]
  refine ⟨Pw, hPf, ?_, ?_⟩
  · intro l hl' b hb
    rw [hlay, hsl]
    exact hPd l hl' b hb
  · rw [hrec, hfe]
    simp only [hsl]
    exact hR
theorem reG_lt (C : NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {k Cc L1 L2 wG dd : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hlb : p.lb.getD 0 0 = L1) (hw : p.w.getD 0 0 = wG) (hL2 : p.hs * wG ≤ L2)
    (h21 : L2 ≤ L1) (hnd : pP.nW ≤ 2 ^ dd) (hcC : pP.cs.getD (k - 2) 0 ≤ Cc) :
    Pilot.NodesPK.reG L1 L2 p.hs wG pP.nW dd
      (NdRecG.recC L1 p.hs wG pP.nW Cc (pP.cs.getD (k - 2) 0) (Xo p o 0 k)) < 2 ^ (L2 * pP.nW + 256 * p.hs) := by
  have hw2 := C.hw 0 C.J0
  rw [hw] at hw2
  have hL1 : L1 = 2 * (p.hs * wG) := by
    rw [← hlb, ← hw]
    exact C.hlbw 0 C.J0
  have htop := topK C hl C.J0 k hk2 hk7
  rw [hlb] at htop
  have hc19 : pP.cs.getD (k - 2) 0 ≤ 2 ^ 25 := le_trans (Nat.le_add_right _ _) (C.hcs19 (k - 2) (by omega))
  exact (NdRecG.recG_form (L1 := L1) (L2 := L2) (hs := p.hs) (w := wG) (Kc := Kc) (nW := pP.nW) (d := dd)
    (c := pP.cs.getD (k - 2) 0) (C := Cc) (X := Xo p o 0 k)
    (by omega) hs3 C.hhs hL1 hL2 h21 hnd hcC htop hc19 hw2.1 hw2.2).1
def GX (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (xs : List ℕ) (c k i : ℕ) : ℕ :=
  PagesL4.gq p.q p.R p.M (t.res.getD (xs.getD c 0) 0) k i
theorem gq_cnt (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (x bb : ℕ) :
    PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bb = CutSound.BridgeP.cntP p k x bb := by
  unfold PagesL4.gq CutSound.BridgeP.cntP
  rw [ite_eq_left ⟨hk1, hk7⟩, C.ht]
theorem GX_cnt (C : NdCtx q p t pP P Kc KA) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (xs : List ℕ) (c bb : ℕ) :
    GX p t xs c k bb = CutSound.BridgeP.cntP p k (xs.getD c 0) bb :=
  gq_cnt C hk1 hk7 (xs.getD c 0) bb
theorem g1_nonneg (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {l b : ℕ}
    (hl1 : l < p.n1) (hb : b < p.hs) : 0 ≤ d 0 1 l b := by
  have key : ∀ x ∈ range t.nc,
      (if p.slot.getD x 0 = b then
        ((t.N : ℕ) : ℤ) * (CutSound.BridgeP.cntP p 1 x (CutSound.BridgeP.baseP p 1 + l) : ℤ) else 0) =
      ∑ j ∈ range t.J, (if p.slot.getD x 0 = b then t.kA j x else 0) * d j 1 l b := by
    intro x hx
    by_cases hs : p.slot.getD x 0 = b
    · have h := hl.lane 1 le_rfl (by norm_num) l (by rw [lenP1]; exact hl1) x
        (by rw [C.ht]; exact mem_range.mp hx)
      rw [C.ht, hs] at h
      rw [ite_eq_left hs, h]
      exact Finset.sum_congr rfl (fun j _ => by rw [ite_eq_left hs])
    · rw [ite_eq_right hs]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right hs, zero_mul]
  have hsum := Finset.sum_congr rfl key
  have hR : ∑ x ∈ range t.nc, ∑ j ∈ range t.J,
      (if p.slot.getD x 0 = b then t.kA j x else 0) * d j 1 l b =
      ∑ j ∈ range t.J, (∑ x ∈ range t.nc,
        (if p.slot.getD x 0 = b then t.kA j x else 0)) * d j 1 l b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
  have h0 : ∑ j ∈ range t.J, (∑ x ∈ range t.nc,
      (if p.slot.getD x 0 = b then t.kA j x else 0)) * d j 1 l b =
      (∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then t.kA 0 x else 0)) * d 0 1 l b := by
    refine Finset.sum_eq_single 0 (fun j hj h0 => ?_) (fun h => absurd (mem_range.mpr C.J0) h)
    rw [C.fibj b hb j (mem_range.mp hj) h0, zero_mul]
  have hpos : 0 ≤ ∑ x ∈ range t.nc, (if p.slot.getD x 0 = b then
      ((t.N : ℕ) : ℤ) * (CutSound.BridgeP.cntP p 1 x (CutSound.BridgeP.baseP p 1 + l) : ℤ) else 0) := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · positivity
    · exact le_refl 0
  rw [hsum, hR, h0] at hpos
  have hf := C.fib0 b hb
  by_contra hneg
  push Not at hneg
  have hm := mul_neg_of_pos_of_neg hf hneg
  linarith
theorem cnt_le (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {k x bb : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hx : x < t.nc)
    (hb : bb < CutSound.BridgeP.baseP p k + CutSound.BridgeP.lenP p k) :
    6 * CutSound.BridgeP.cntP p k x bb ≤ 2 ^ 33 := by
  by_cases hlo : bb < CutSound.BridgeP.baseP p k
  · rw [hl.low k hk1 hk7 x (by rw [C.ht]; exact hx) bb hlo]
    norm_num
  · obtain ⟨L, rfl⟩ : ∃ L, bb = CutSound.BridgeP.baseP p k + L := ⟨bb - CutSound.BridgeP.baseP p k, by omega⟩
    have h := hl.lane k hk1 hk7 L (by omega) x (by rw [C.ht]; exact hx)
    rw [C.ht] at h
    have hterm : ∀ j ∈ range t.J, t.kA j x * d j k L (p.slot.getD x 0) ≤ (KA : ℤ) * 2 ^ 28 := by
      intro j hj
      have hj' := mem_range.mp hj
      have hd := hl.bnd j (by rw [C.ht]; exact hj') k L (p.slot.getD x 0)
      have hw := C.hw j hj'
      have hd2 : (2:ℤ) ^ (p.w.getD j 0 - 2) ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
      have ha : |t.kA j x| ≤ (KA : ℤ) := abs_le.mpr (C.kab x hx j hj')
      calc t.kA j x * d j k L (p.slot.getD x 0)
          ≤ |t.kA j x * d j k L (p.slot.getD x 0)| := le_abs_self _
        _ = |t.kA j x| * |d j k L (p.slot.getD x 0)| := abs_mul _ _
        _ ≤ (KA : ℤ) * 2 ^ 28 := mul_le_mul ha (hd.le.trans hd2) (abs_nonneg _) (by positivity)
    have hs : ∑ j ∈ range t.J, t.kA j x * d j k L (p.slot.getD x 0) ≤ ∑ j ∈ range t.J, (KA : ℤ) * 2 ^ 28 :=
      Finset.sum_le_sum hterm
    have hc : ∑ j ∈ range t.J, (KA : ℤ) * 2 ^ 28 = (t.J : ℤ) * ((KA : ℤ) * 2 ^ 28) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((t.N : ℕ) : ℤ) * (CutSound.BridgeP.cntP p k x (CutSound.BridgeP.baseP p k + L) : ℤ) ≤
        (t.J : ℤ) * ((KA : ℤ) * 2 ^ 28) := by
      rw [h]
      exact hs.trans (le_of_eq hc)
    have h3 : t.N * CutSound.BridgeP.cntP p k x (CutSound.BridgeP.baseP p k + L) ≤ t.J * (KA * 2 ^ 28) := by
      exact_mod_cast h2
    have h4 : t.N * (6 * CutSound.BridgeP.cntP p k x (CutSound.BridgeP.baseP p k + L)) ≤ t.N * 2 ^ 33 := by
      calc t.N * (6 * CutSound.BridgeP.cntP p k x (CutSound.BridgeP.baseP p k + L))
          = 6 * (t.N * CutSound.BridgeP.cntP p k x (CutSound.BridgeP.baseP p k + L)) := by ring
        _ ≤ 6 * (t.J * (KA * 2 ^ 28)) := Nat.mul_le_mul_left 6 h3
        _ ≤ t.N * 2 ^ 33 := C.hKN
    exact le_of_mul_le_mul_left h4 C.hN
theorem gq_le (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {x k bb : ℕ}
    (hx : x < t.nc) (hbb : bb < pP.Wb0 + pP.nW) :
    6 * PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bb ≤ 2 ^ 33 := by
  by_cases hk : 1 ≤ k ∧ k ≤ 7
  · rw [gq_cnt C hk.1 hk.2 x bb]
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hh : p.a0 + p.n1 ≤ bb
      · rw [hl.high1 x (by rw [C.ht]; exact hx) bb hh]
        norm_num
      · exact cnt_le C hl le_rfl (by norm_num) hx (by rw [baseP1, lenP1]; omega)
    · have hk2 : 2 ≤ k := by omega
      exact cnt_le C hl hk.1 hk.2 hx (lt_of_lt_of_eq hbb (binK C hk2 hk.2).symm)
  · unfold PagesL4.gq
    rw [ite_eq_right hk]
    norm_num
theorem GX_le (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {xs : List ℕ}
    {c k bb : ℕ} (hx : xs.getD c 0 < t.nc) (hbb : bb < pP.Wb0 + pP.nW) : 6 * GX p t xs c k bb ≤ 2 ^ 33 :=
  gq_le C hl hx hbb
theorem bias_rng {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : |x| < 2 ^ (w - 2)) {bias : ℕ}
    (hb : bias = 1 ∨ (bias = 0 ∧ 0 ≤ x)) :
    0 ≤ x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) ∧ x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by
  obtain ⟨W, rfl⟩ : ∃ W, w = W + 2 := ⟨w - 2, by omega⟩
  have e0 : W + 2 - 2 = W := by omega
  have e1 : W + 2 - 1 = W + 1 := by omega
  rw [e0] at hx
  rw [e1]
  have hp : (0:ℤ) < 2 ^ W := by positivity
  have p1 : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
  have p2 : (2:ℤ) ^ (W + 2) = 4 * 2 ^ W := by ring
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  rcases hb with rfl | ⟨rfl, h0⟩
  · push_cast
    constructor <;> linarith [p1, p2]
  · push_cast
    constructor <;> linarith [p1, p2]
theorem bias_lt {w : ℕ} (hw : 2 ≤ w) {x : ℤ} (hx : |x| < 2 ^ (w - 2)) {bias : ℕ} (hb : bias ≤ 1) :
    (x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ)).toNat < 2 ^ w := by
  have hu : x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by
    obtain ⟨W, rfl⟩ : ∃ W, w = W + 2 := ⟨w - 2, by omega⟩
    have e0 : W + 2 - 2 = W := by omega
    have e1 : W + 2 - 1 = W + 1 := by omega
    rw [e0] at hx
    rw [e1]
    have hp : (0:ℤ) < 2 ^ W := by positivity
    have p1 : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
    have p2 : (2:ℤ) ^ (W + 2) = 4 * 2 ^ W := by ring
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have hbn : bias * 2 ^ (W + 1) ≤ 2 ^ (W + 1) := by
      calc bias * 2 ^ (W + 1) ≤ 1 * 2 ^ (W + 1) := Nat.mul_le_mul_right _ hb
        _ = 2 ^ (W + 1) := one_mul _
    have hbz : ((bias * 2 ^ (W + 1) : ℕ) : ℤ) ≤ (2:ℤ) ^ (W + 1) := by exact_mod_cast hbn
    linarith [p1, p2]
  have hu' : x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast hu
  have hQ : 0 < (2:ℕ) ^ w := Nat.two_pow_pos w
  generalize x + ((bias * 2 ^ (w - 1) : ℕ) : ℤ) = y at hu' ⊢
  generalize (2:ℕ) ^ w = Q at hu' hQ ⊢
  omega
def Dg (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (d : ℕ → ℕ → ℕ → ℕ → ℤ) (b k j L : ℕ) : ℕ :=
  if k = 1 then (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat
  else CutSound.BridgeP.slotD p j (Xo p o j k) L b
theorem Dg_one (b j L : ℕ) :
    Dg p o t d b 1 j L = (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat := by
  unfold Dg
  exact ite_eq_left rfl
theorem Dg_k (b : ℕ) {k : ℕ} (hk : 2 ≤ k) (j L : ℕ) :
    Dg p o t d b k j L = CutSound.BridgeP.slotD p j (Xo p o j k) L b := by
  unfold Dg
  exact ite_eq_right (by omega)
theorem dig1_ok (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j L b : ℕ}
    (hj : j < t.J) (hL : L < p.n1) (hb : b < p.hs) :
    0 ≤ d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ) ∧
      d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ) < 2 ^ (p.w.getD j 0) := by
  have hd := hl.bnd j (by rw [C.ht]; exact hj) 1 L b
  have hw := C.hw j hj
  refine bias_rng (by omega) hd ?_
  by_cases h0 : j = 0
  · subst h0
    exact Or.inr ⟨C.hbi0, g1_nonneg C hl hL hb⟩
  · exact Or.inl (C.hbi1 j hj h0)
theorem dig1_lt (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j : ℕ}
    (hj : j < t.J) (L b : ℕ) :
    (d j 1 L b + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat < 2 ^ (p.w.getD j 0) := by
  have hd := hl.bnd j (by rw [C.ht]; exact hj) 1 L b
  have hw := C.hw j hj
  refine bias_lt (by omega) hd ?_
  by_cases h0 : j = 0
  · subst h0
    have e := C.hbi0
    omega
  · have e := C.hbi1 j hj h0
    omega
theorem Dg_cast (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {k j L b : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hj : j < t.J) (hL : L < CutSound.BridgeP.lenP p k) (hb : b < p.hs) :
    (Dg p o t d b k j L : ℤ) = d j k L b + ((t.biasA j * pP.beta : ℕ) : ℤ) := by
  by_cases hk : k = 1
  · subst hk
    rw [Dg_one, ← C.hbw j hj]
    have hL' : L < p.n1 := by rw [lenP1] at hL; exact hL
    exact Int.toNat_of_nonneg (dig1_ok C hl hj hL' hb).1
  · rw [Dg_k b (by omega : 2 ≤ k)]
    have h := hl.dig j (by rw [C.ht]; exact hj) k (by omega) hk7 L hL b hb
    rw [C.ht] at h
    rw [← C.hbw j hj]
    push_cast
    unfold Xo
    exact h
theorem laneB (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {k x b L bin : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hx : x < t.nc) (hs : p.slot.getD x 0 = b) (hb : b < p.hs)
    (hL : L < CutSound.BridgeP.lenP p k) (hbin : CutSound.BridgeP.baseP p k + L = bin) :
    ((t.N * PagesL4.gq p.q p.R p.M (t.res.getD x 0) k bin : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j x * ((Dg p o t d b k j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
  subst hbin
  have h := hl.lane k hk1 hk7 L hL x (by rw [C.ht]; exact hx)
  rw [← gq_cnt C hk1 hk7 x, hs, C.ht] at h
  exact PagesPKCls.lane_D h (fun j hj => Dg_cast C hl hk1 hk7 hj hL hb)
/-- A representation-independent specification, valid also with an enlarged record. -/
def firstField (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (d : ℕ → ℕ → ℕ → ℕ → ℤ) (j : ℕ) : ℕ :=
  Pilot.NodesU.catW 256 ((List.range p.hs).map fun b =>
    ∑ l ∈ range p.n1, Dg p o t d b 1 j l +
      ((∑ l ∈ range p.n1, l * Dg p o t d b 1 j l) <<< 128))
abbrev REC1 (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (pP : Pilot.NodesPK.PlanP) (R1s : List ℕ) (j : ℕ) : Prop :=
  ∀ d, CutSound.BridgeP.LanesOKP p (p.outs o) d →
    Pilot.NodesU.fld (256 * pP.hs) (pP.src1.getD j (0, 0)).2 (R1s.getD (pP.src1.getD j (0, 0)).1 0) =
      firstField p o t d j
theorem winG (C : NdCtx q p t pP P Kc KA) {Xs : List ℕ} {k j gb nr b : ℕ} (hR : RecP p o pP Xs k j)
    (hk2 : 2 ≤ k) (hj : j < t.J) (hb : b < p.hs) (hgn : gb + nr ≤ pP.nW) (hnr : nr ≤ 2 ^ pP.h) :
    Pilot.NodesPK.winP pP Xs gb nr k j b =
      packed pP.L (2 ^ pP.h) (fun l => if l < nr then Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) else 0) := by
  obtain ⟨Wl, hWf, hdig, hrecK⟩ := hR
  have hL0 : 0 < pP.L := by have e := C.pL; omega
  refine PagesPKWin.winP_eq hL0 (C.hoff j hj b hb) hgn hnr hrecK hWf ?_
  intro l hl'
  rw [hdig (gb + l) (by omega) b hb, Dg_k b hk2,
    show pP.cs.getD (k - 2) 0 + gb + l = pP.cs.getD (k - 2) 0 + (gb + l) from Nat.add_assoc _ _ _]
set_option maxHeartbeats 1000000 in
theorem foldKG (C : NdCtx q p t pP P Kc KA) {Xs : List ℕ} {k j gb b : ℕ} (hR : RecP p o pP Xs k j)
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hj : j < t.J) (hb : b < p.hs) (hgb : gb ≤ pP.nW) :
    Pilot.NodesPK.foldK pP Xs gb k b j =
      (∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), Dg p o t d b k j L,
        ∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), L * Dg p o t d b k j L) := by
  obtain ⟨Wl, hWf, hdig, hrecK⟩ := hR
  have hw := C.hw j hj
  have hc : pP.cs.getD (k - 2) 0 + gb ≤ 2 ^ 25 :=
    le_trans (Nat.add_le_add_left hgb _) (C.hcs19 (k - 2) (by omega))
  have e := NdRecG.foldK_all (hs := p.hs)
    (Dd := fun l b' => CutSound.BridgeP.slotD p j (Xo p o j k) l b')
    hb C.pL (C.hoff j hj b hb) hgb hWf hrecK (fun l hl' => hdig l (by omega) b hb)
    (fun b' _ => (NdRecG.dsum_lt (fun l => CutSound.BridgeP.slotD p j (Xo p o j k) l b')
      (fun l => slotD_lt p j _ l b') hc (by omega) hw.2).2.2.1)
    (fun b' _ => (NdRecG.dsum_lt (fun l => CutSound.BridgeP.slotD p j (Xo p o j k) l b')
      (fun l => slotD_lt p j _ l b') hc (by omega) hw.2).2.2.2)
  rw [e]
  simp only [Dg_k (p := p) (o := o) (t := t) (d := d) b hk2]
set_option maxHeartbeats 1000000 in
theorem fold1G (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ} {j b : ℕ}
    (hr1 : REC1 p o t pP R1s j) (hj : j < t.J) (hb : b < p.hs) :
    Pilot.NodesPK.fold1 pP R1s b j =
      (∑ L ∈ range p.n1, Dg p o t d b 1 j L, ∑ L ∈ range p.n1, L * Dg p o t d b 1 j L) := by
  have hw := C.hw j hj
  have hsm := fun b' : ℕ => NdRecG.dsum_lt (c := p.n1)
    (fun l => Dg p o t d b' 1 j l)
    (fun l => by rw [Dg_one]; exact dig1_lt C hl hj l b') C.hn19 (by omega) hw.2
  exact PagesPKWin.fold1_eq (p := pP) (R1s := R1s) (hs := p.hs) hb
    (fun b' _ => (hsm b').2.2.1) (fun b' _ => (hsm b').2.2.2) (hr1 d hl)
set_option maxHeartbeats 1000000 in
theorem clsG (C : NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {Xs : List ℕ}
    {k gb nr b : ℕ} {xs : List ℕ} (hrec : ∀ j < t.J, RecP p o pP Xs k j) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hb : b < p.hs) (hsl : ∀ c < xs.length, xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b)
    (hgn : gb + nr ≤ pP.nW) (hnr : nr ≤ 2 ^ pP.h) :
    Pilot.NodesPK.clsWP pP t Xs gb nr k b xs =
      PagesPKChk.winK pP.L (2 ^ pP.h) xs.length (PagesPKChk.phiT (GX p t xs) nr (pP.Wb0 + gb)) k := by
  have hwin : ∀ j < t.J, Pilot.NodesPK.winP pP Xs gb nr k j b =
      packed pP.L (2 ^ pP.h)
        (fun l => if l < nr then Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) else 0) :=
    fun j hj => winG C (hrec j hj) hk2 hj hb hgn hnr
  have hlane : ∀ c < xs.length, ∀ l < nr,
      ((t.N * GX p t xs c k (pP.Wb0 + gb + l) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l) : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro c hc l hl'
    obtain ⟨hx, hs⟩ := hsl c hc
    have hb2 := C.hbc (k - 2) (by omega)
    exact laneB C hl (by omega) hk7 hx hs hb
      (by rw [C.hlenK k hk2 hk7]; omega)
      (by rw [baseK C hk2]; omega)
  have hL0 : 0 < pP.L := by have e := C.pL; omega
  rw [PagesPKCls.clsWP_sub (D := fun j l => Dg p o t d b k j (pP.cs.getD (k - 2) 0 + gb + l))
    (g := fun c l => GX p t xs c k (pP.Wb0 + gb + l)) C.hN hL0 hnr hwin hlane, C.pS]
  rfl
theorem cls_list {pP : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs : List ℕ} {gb nr b : ℕ} {xs : List ℕ}
    {V : ℕ → ℕ} (e : ∀ k, 2 ≤ k → k ≤ 7 → Pilot.NodesPK.clsWP pP t Xs gb nr k b xs = V k) :
    (List.range 6).map (fun i => Pilot.NodesPK.clsWP pP t Xs gb nr (i + 2) b xs) =
      [V 2, V 3, V 4, V 5, V 6, V 7] := by
  show [Pilot.NodesPK.clsWP pP t Xs gb nr 2 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 3 b xs,
    Pilot.NodesPK.clsWP pP t Xs gb nr 4 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 5 b xs,
    Pilot.NodesPK.clsWP pP t Xs gb nr 6 b xs, Pilot.NodesPK.clsWP pP t Xs gb nr 7 b xs] = _
  rw [e 2 (by norm_num) (by norm_num), e 3 (by norm_num) (by norm_num), e 4 (by norm_num) (by norm_num),
    e 5 (by norm_num) (by norm_num), e 6 (by norm_num) (by norm_num), e 7 (by norm_num) (by norm_num)]
theorem state_bound {g : ℕ → ℕ → ℕ → ℕ} {k s N : ℕ} (hN : N ≤ 2^25) (hD : ∀ b < N, 6 * g k b s ≤ 2^33) :
    PagesU5.A0 g k s N < 2^128 ∧ PagesU5.A1 g k s N < 2^128 := by
  have h0 : PagesU5.A0 g k s N ≤ N * 2^33 := PagesU1b.sum_le_mul hD
  have h1 : PagesU5.A1 g k s N ≤ N * (N * 2^33) := PagesU1b.msum_le hD
  have a0 : N * 2^33 ≤ 2^25 * 2^33 := Nat.mul_le_mul_right _ hN
  have a1 : N * (N * 2^33) ≤ 2^25 * (2^25 * 2^33) := Nat.mul_le_mul hN (Nat.mul_le_mul_right _ hN)
  have b0 : (2:ℕ)^25 * 2^33 < 2^128 := by norm_num
  have b1 : (2:ℕ)^25 * (2^25 * 2^33) < 2^128 := by norm_num
  constructor <;> omega
set_option maxHeartbeats 1000000 in
theorem stG (C : NdCtx q p t pP P Kc KA) {Xs R1s : List ℕ}
    (hrec : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j) (hrec1 : ∀ j < t.J, REC1 p o t pP R1s j)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {gb b c : ℕ} {xs : List ℕ} (hb : b < p.hs)
    (hx : xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b) (hgb : gb ≤ pP.nW) :
    PagesU5.StOK (PagesPKCls.gS (GX p t xs c)) (Pilot.NodesPK.stP pP t Xs R1s gb b (xs.getD c 0))
      (pP.Wb0 + gb) := by
  obtain ⟨hxn, hsx⟩ := hx
  have hW1 : pP.a0 + pP.n1 ≤ pP.Wb0 + gb := by
    rw [C.pa0, C.pn1]
    have e := C.hW1
    omega
  have hWk : ∀ k, 2 ≤ k → k ≤ 7 → pP.bs.getD (k - 2) 0 + (pP.cs.getD (k - 2) 0 + gb) = pP.Wb0 + gb := by
    intro k h2 h7
    have e := C.hbc (k - 2) (by omega)
    omega
  have hl1 : ∀ L < pP.n1, ((t.N * GX p t xs c 1 (pP.a0 + L) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b 1 j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro L hL
    rw [C.pn1] at hL
    rw [C.pa0]
    exact laneB C hl le_rfl (by norm_num) hxn hsx hb (by rw [lenP1]; exact hL) (by rw [baseP1])
  have hlk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ L < pP.cs.getD (k - 2) 0 + gb,
      ((t.N * GX p t xs c k (pP.bs.getD (k - 2) 0 + L) : ℕ) : ℤ) =
      ∑ j ∈ range t.J, t.kA j (xs.getD c 0) *
        ((Dg p o t d b k j L : ℤ) - ((t.biasA j * pP.beta : ℕ) : ℤ)) := by
    intro k h2 h7 L hL
    exact laneB C hl (by omega) h7 hxn hsx hb (by rw [C.hlenK k h2 h7]; omega) (by rw [baseK C h2])
  have hf1 : ∀ j < t.J, Pilot.NodesPK.fold1 pP R1s b j =
      (∑ L ∈ range pP.n1, Dg p o t d b 1 j L, ∑ L ∈ range pP.n1, L * Dg p o t d b 1 j L) := by
    intro j hj
    rw [C.pn1]
    exact fold1G C hl (hrec1 j hj) hj hb
  have hfk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, Pilot.NodesPK.foldK pP Xs gb k b j =
      (∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), Dg p o t d b k j L,
        ∑ L ∈ range (pP.cs.getD (k - 2) 0 + gb), L * Dg p o t d b k j L) := by
    intro k h2 h7 j hj
    exact foldKG C (hrec k h2 h7 j hj) h2 h7 hj hb hgb
  have hz1 : ∀ bb < pP.a0, GX p t xs c 1 bb = 0 := by
    intro bb hbb
    rw [C.pa0] at hbb
    rw [GX_cnt C le_rfl (by norm_num)]
    exact hl.low 1 le_rfl (by norm_num) _ (by rw [C.ht]; exact hxn) bb (by rw [baseP1]; exact hbb)
  have hzk : ∀ k, 2 ≤ k → k ≤ 7 → ∀ bb < pP.bs.getD (k - 2) 0, GX p t xs c k bb = 0 := by
    intro k h2 h7 bb hbb
    rw [GX_cnt C (by omega) h7]
    exact hl.low k (by omega) h7 _ (by rw [C.ht]; exact hxn) bb (by rw [baseK C h2]; exact hbb)
  have hh1 : ∀ bb, pP.a0 + pP.n1 ≤ bb → GX p t xs c 1 bb = 0 := by
    intro bb hbb
    rw [C.pa0, C.pn1] at hbb
    rw [GX_cnt C le_rfl (by norm_num)]
    exact hl.high1 _ (by rw [C.ht]; exact hxn) bb hbb
  have hWn : pP.Wb0 + gb ≤ 2 ^ 25 :=
    le_trans (Nat.add_le_add_left hgb _) (le_trans (Nat.le_add_right _ _) C.hWtop)
  have hA : ∀ k, 1 ≤ k → k ≤ 7 → PagesU5.A0 (PagesPKCls.gS (GX p t xs c)) k 0 (pP.Wb0 + gb) < 2 ^ 128 ∧
      PagesU5.A1 (PagesPKCls.gS (GX p t xs c)) k 0 (pP.Wb0 + gb) < 2 ^ 128 := by
    intro k _ _
    exact state_bound hWn (fun bb hbb => by
      rw [PagesPKCls.gS_zero]
      exact GX_le C hl hxn (by omega))
  exact PagesPKCls.stP_ok_of (G := GX p t xs c) (D := Dg p o t d b) C.hN hW1 hWk hl1 hlk hf1 hfk hz1 hzk hh1 hA
set_option maxHeartbeats 1000000 in
theorem wordG (C : NdCtx q p t pP P Kc KA) {Xs R1s : List ℕ}
    (hrec : ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j) (hrec1 : ∀ j < t.J, REC1 p o t pP R1s j)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {gb nn nr b : ℕ} {xs : List ℕ} {tlW thW : ℕ} (hb : b < p.hs)
    (hsl : ∀ c < xs.length, xs.getD c 0 < t.nc ∧ p.slot.getD (xs.getD c 0) 0 = b)
    (hc : Pilot.NodesPK.chkWordP pP t Xs R1s gb nn nr b xs tlW thW = true) :
    ∀ c < xs.length, ∀ j < nn,
      (laneE 96 j tlW : ℤ) - 2 ^ 89 ≤ (Split.shortF (fun k i => (GX p t xs c k i : ℤ)) (pP.Wb0 + gb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (GX p t xs c k i : ℤ)) (pP.Wb0 + gb + 4 + j)).hi ≤ (laneE 96 j thW : ℤ) - 2 ^ 89 := by
  have hc' := hc
  unfold Pilot.NodesPK.chkWordP at hc'
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at hc'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hgn⟩, hnr⟩, -⟩, -⟩ := hc'
  have hgn' : gb ≤ pP.nW := by omega
  have hWb : pP.Wb0 + gb + 2 ^ pP.h ≤ 2 ^ 25 :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left hgn' _) _) C.hWtop
  have hSt : ∀ c < xs.length, PagesU5.StOK (PagesPKCls.gS (GX p t xs c))
      (Pilot.NodesPK.stP pP t Xs R1s gb b (xs.getD c 0)) (pP.Wb0 + gb) :=
    fun c hc => stG C hrec hrec1 hl hb (hsl c hc) hgn'
  have hW := cls_list (pP := pP) (t := t) (Xs := Xs) (gb := gb) (nr := nr) (b := b) (xs := xs)
    (V := PagesPKChk.winK pP.L (2 ^ pP.h) xs.length (PagesPKChk.phiT (GX p t xs) nr (pP.Wb0 + gb)))
    (fun k h2 h7 => clsG C hl (hrec k h2 h7) h2 h7 hb hsl hgn hnr)
  have h1 : ∀ c < xs.length, ∀ l < nr, GX p t xs c 1 (pP.Wb0 + gb + l) = 0 := by
    intro c hc l _
    rw [GX_cnt C le_rfl (by norm_num)]
    have e := C.hW1
    exact hl.high1 _ (by rw [C.ht]; exact (hsl c hc).1) _ (by omega)
  have hD : ∀ c < xs.length, ∀ k l, l < nr → 6 * GX p t xs c k (pP.Wb0 + gb + l) ≤ 2 ^ 33 := by
    intro c hc k l hl'
    exact GX_le C hl (hsl c hc).1 (by omega)
  have h96 : 96 ≤ pP.L := by have e := C.pL; omega
  exact PagesPKChk.chkWordP_sound (G := GX p t xs) C.pS h96 C.ph3 C.ph16 hWb hSt hW h1 hD hc
end Ctx
structure ChkW where
  g : ℕ
  gb : ℕ
  nn : ℕ
  nr : ℕ
  b : ℕ
  xs : List ℕ
def ChkTrue (pP : Pilot.NodesPK.PlanP) (t : Pilot.NodesL.Tab) (Xs R1s : List ℕ) (P : CutSound.PagesQ9.Plan)
    (tlWf thWf : ℕ → ℕ) (w : ChkW) : Prop :=
  ∃ A B : ℕ, A = 96 * (w.gb - CutSound.PagesQ9.gBase P w.g) ∧ B = 96 * w.nn ∧
    Pilot.NodesPK.chkWordP pP t Xs R1s w.gb w.nn w.nr w.b w.xs (Pilot.CheckP.fldAt A B (tlWf w.g))
      (Pilot.CheckP.fldAt A B (thWf w.g)) = true
theorem chk_of {pP : Pilot.NodesPK.PlanP} {t : Pilot.NodesL.Tab} {Xs R1s : List ℕ} {P : CutSound.PagesQ9.Plan}
    {tlWf thWf : ℕ → ℕ} {g gb nn nr b A B : ℕ} {xs : List ℕ} (hA : A = 96 * (gb - CutSound.PagesQ9.gBase P g))
    (hB : B = 96 * nn)
    (h : Pilot.NodesPK.chkWordP pP t Xs R1s gb nn nr b xs (Pilot.CheckP.fldAt A B (tlWf g))
      (Pilot.CheckP.fldAt A B (thWf g)) = true) :
    ChkTrue pP t Xs R1s P tlWf thWf ⟨g, gb, nn, nr, b, xs⟩ :=
  ⟨A, B, hA, hB, h⟩
structure NdFacts (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab)
    (pP : Pilot.NodesPK.PlanP) (Xs R1s : List ℕ) (P : CutSound.PagesQ9.Plan) (tlWf thWf : ℕ → ℕ) (ws : List ChkW)
    (h' : ℕ) (S : ℕ → ℕ) : Prop where
  recs : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, CutSound.BridgeP.LanesOKP p (p.outs o) d →
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, RecP p o pP Xs k j
  rec1s : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, CutSound.BridgeP.LanesOKP p (p.outs o) d → ∀ j < t.J, REC1 p o t pP R1s j
  chks : ∀ w ∈ ws, ChkTrue pP t Xs R1s P tlWf thWf w
  slots : ∀ w ∈ ws, w.b < p.hs ∧ ∀ c < w.xs.length, w.xs.getD c 0 < t.nc ∧ p.slot.getD (w.xs.getD c 0) 0 = w.b
  cover : ∀ x < t.nc, ∀ g < P.G, ∀ s < S g, ∃ w ∈ ws, x ∈ w.xs ∧ w.g = g ∧ w.gb = P.st * g + h' * s ∧
    w.nn = min h' (min (P.st * (g + 1)) (P.N + 1) - (P.st * g + h' * s))
  hS : ∀ g < P.G, min (P.st * (g + 1)) (P.N + 1) ≤ P.st * g + h' * S g
  hh : 0 < h'
abbrev NodeOK (q : ℕ) (P : CutSound.PagesQ9.Plan) (M : ℕ) (tlWf thWf : ℕ → ℕ) (r ν g : ℕ) : Prop :=
  CutSound.PagesQ9.lane96 (tlWf g) (ν - CutSound.PagesQ9.gBase P g) ≤ (CutSound.Node.shortBox q P.R M r (CutSound.PagesQ9.J P ν)).lo ∧
    (CutSound.Node.shortBox q P.R M r (CutSound.PagesQ9.J P ν)).hi ≤ CutSound.PagesQ9.lane96 (thWf g) (ν - CutSound.PagesQ9.gBase P g)
section Node
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
  {Xs R1s : List ℕ} {tlWf thWf : ℕ → ℕ} {ws : List ChkW} {h' : ℕ} {S : ℕ → ℕ}
theorem gBase_le (C : NdCtx q p t pP P Kc KA) {g : ℕ} (hg : g < P.G) : CutSound.PagesQ9.gBase P g ≤ P.st * g := by
  unfold CutSound.PagesQ9.gBase
  split_ifs with h
  · exact le_refl _
  · have hg1 : g + 1 = P.G := by omega
    have e : P.st * P.G = P.st * g + P.st := by
      rw [← hg1]
      exact Nat.mul_succ _ _
    have e2 := C.hNG
    omega
theorem grp_rng (C : NdCtx q p t pP P Kc KA) {ν : ℕ} (hν : ν ≤ P.N) :
    P.st * CutSound.PagesQ9.gOf P ν ≤ ν ∧ ν < min (P.st * (CutSound.PagesQ9.gOf P ν + 1)) (P.N + 1) ∧ CutSound.PagesQ9.gOf P ν < P.G := by
  have hst := C.hst
  have hG := C.hG
  have hNG := C.hNG
  have hdm := Nat.div_add_mod ν P.st
  have hmod := Nat.mod_lt ν hst
  unfold CutSound.PagesQ9.gOf
  rcases le_total (ν / P.st) (P.G - 1) with hc | hc
  · rw [min_eq_left hc]
    have hs1 : P.st * (ν / P.st + 1) = P.st * (ν / P.st) + P.st := Nat.mul_succ _ _
    rw [hs1]
    refine ⟨by omega, by omega, by omega⟩
  · rw [min_eq_right hc]
    have hs1 : P.st * (P.G - 1 + 1) = P.st * P.G := by
      congr 1
      omega
    have hmul : P.st * (P.G - 1) ≤ P.st * (ν / P.st) := Nat.mul_le_mul_left _ hc
    rw [hs1]
    refine ⟨by omega, by omega, by omega⟩
theorem nodeW (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {w : ChkW} (hw : w ∈ ws) (hgb : CutSound.PagesQ9.gBase P w.g ≤ w.gb)
    {x : ℕ} (hx : x ∈ w.xs) :
    ∀ j < w.nn, NodeOK q P p.M tlWf thWf (t.res.getD x 0) (w.gb + j) w.g := by
  obtain ⟨c, hc, hcx⟩ := mem_getD _ _ hx
  obtain ⟨A, B, hA, hB, hok⟩ := F.chks w hw
  obtain ⟨hb, hsl⟩ := F.slots w hw
  have hs := wordG C (F.recs d hl) (F.rec1s d hl) hl hb hsl hok c hc
  intro j hj
  obtain ⟨h1, h2⟩ := hs j hj
  subst hA hB
  rw [NdRecG.laneE_fldAt hj] at h1
  rw [NdRecG.laneE_fldAt hj] at h2
  have e : w.gb - CutSound.PagesQ9.gBase P w.g + j = w.gb + j - CutSound.PagesQ9.gBase P w.g := by omega
  rw [e] at h1 h2
  unfold GX at h1 h2
  rw [hcx] at h1 h2
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).1] at h1
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).2] at h2
  rw [C.pq, ← C.hPR] at h1 h2
  have eJ : pP.Wb0 + w.gb + 4 + j = CutSound.PagesQ9.J P (w.gb + j) := by
    unfold CutSound.PagesQ9.J
    rw [C.hJ0]
    omega
  rw [eJ] at h1 h2
  exact ⟨h1, h2⟩
theorem node_cover (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {x : ℕ} (hx : x < t.nc) {ν : ℕ} (hν : ν ≤ P.N) :
    NodeOK q P p.M tlWf thWf (t.res.getD x 0) ν (CutSound.PagesQ9.gOf P ν) := by
  obtain ⟨hlo, hhi, hg⟩ := grp_rng C hν
  generalize CutSound.PagesQ9.gOf P ν = g at hlo hhi hg ⊢
  have hh := F.hh
  have hsS : (ν - P.st * g) / h' < S g := by
    by_contra hcon
    push Not at hcon
    have m1 : h' * S g ≤ h' * ((ν - P.st * g) / h') := Nat.mul_le_mul_left _ hcon
    have m2 : h' * ((ν - P.st * g) / h') ≤ ν - P.st * g := Nat.mul_div_le _ _
    have m3 := F.hS g hg
    omega
  have d1 := Nat.div_add_mod (ν - P.st * g) h'
  have d2 := Nat.mod_lt (ν - P.st * g) hh
  obtain ⟨w, hw, hxw, hwg, hwgb, hwnn⟩ := F.cover x hx g hg _ hsS
  have hgb : CutSound.PagesQ9.gBase P w.g ≤ w.gb := by
    rw [hwg, hwgb]
    exact le_trans (gBase_le C hg) (Nat.le_add_right _ _)
  have hj : ν - w.gb < w.nn := by
    rw [hwnn, hwgb]
    omega
  have H := nodeW C F hl hw hgb hxw (ν - w.gb) hj
  have e2 : w.gb + (ν - w.gb) = ν := by
    rw [hwgb]
    omega
  rw [e2, hwg] at H
  exact H
theorem o3 (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) : CutSound.PagesIfaceQ.O3box q P p.M tlWf thWf := by
  intro a ha hc i hi
  obtain ⟨x, hx, hxa⟩ := C.ress a ha hc
  have H0 := node_cover C F hl hx (ν := i) (by omega)
  have H1 := node_cover C F hl hx (ν := i + 1) (by omega)
  rw [hxa] at H0 H1
  obtain ⟨H0l, -⟩ := H0
  obtain ⟨-, H1h⟩ := H1
  unfold CutSound.PagesQ9.tlOf CutSound.PagesQ9.thOf
  exact ⟨H0l, H1h⟩
theorem nodeSound_of {X : ℕ} (C : NdCtx q p t pP P Kc KA) (F : NdFacts p o t pP Xs R1s P tlWf thWf ws h' S) {D : ℕ}
    (o1 : PrimeAP.PagesQ9.O1 X P) (o2 : PrimeAP.PagesIfaceQ.O2q q P D tlWf thWf) : PrimeAP.BridgeP.NodeSoundP X p o D := by
  intro _ d hl
  have h := PrimeAP.PagesIfaceQ.cellsOK_planQ q P p.M D tlWf thWf o1 o2 (o3 C F hl)
  rw [C.hPR, ← C.pq] at h
  exact h
end Node
end PrimeAP.NdG
end
end
section
noncomputable section
namespace PrimeAP.NdRec1G
open Finset CutSound.Word
theorem pair_lt {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) : x + (y <<< 128) < 2 ^ 256 :=
  calc x + (y <<< 128) < 2 ^ (128 + 128) := PagesU1.add_shl_lt hx hy
    _ = 2 ^ 256 := by norm_num
theorem catW_range_lt (hs : ℕ) (F : ℕ → ℕ) (hF : ∀ b < hs, F b < 2 ^ 256) :
    Pilot.NodesU.catW 256 ((List.range hs).map F) < 2 ^ (256 * hs) := by
  have h := PagesPKRec.catW_lt 256 ((List.range hs).map F) (by
    intro x hx
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
    rw [← e]
    exact hF b (List.mem_range.mp hb))
  rw [List.length_map, List.length_range] at h
  exact h
abbrev RB (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab) (j : ℕ) : ℕ :=
  Pilot.NodesPK.rec1 (p.lb.getD j 0) p.hs (p.w.getD j 0) p.n1 (t.biasA j) (p.pos1.getD j true)
    (((p.outs o).getD j []).getD 0 0)
theorem box_of {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab} {R1s : List ℕ}
    {i j1 j2 v W hs n1 lb1 w1 b1 lb2 w2 b2 A1 A2 : ℕ} {s1 s2 : Bool}
    (hv : v = Pilot.NodesU.catW W
      [Pilot.NodesPK.rec1 lb1 hs w1 n1 b1 s1 A1, Pilot.NodesPK.rec1 lb2 hs w2 n1 b2 s2 A2])
    (hRv : R1s.getD i 0 = v) (hW : 256 * p.hs = W) (hhs : p.hs = hs) (hn1 : p.n1 = n1)
    (hlb1 : p.lb.getD j1 0 = lb1) (hw1 : p.w.getD j1 0 = w1) (hb1 : t.biasA j1 = b1)
    (hs1 : p.pos1.getD j1 true = s1) (hA1 : ((p.outs o).getD j1 []).getD 0 0 = A1)
    (hlb2 : p.lb.getD j2 0 = lb2) (hw2 : p.w.getD j2 0 = w2) (hb2 : t.biasA j2 = b2)
    (hs2 : p.pos1.getD j2 true = s2) (hA2 : ((p.outs o).getD j2 []).getD 0 0 = A2) :
    R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2] := by
  rw [hRv, hv]
  unfold RB
  rw [hW, hhs, hn1, hlb1, hw1, hb1, hs1, hA1, hlb2, hw2, hb2, hs2, hA2]
section Ctx
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
set_option maxHeartbeats 1000000 in
theorem first_eq (C : NdG.NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j : ℕ} (hj : j < t.J) :
    RB p o t j = NdG.firstField p o t d j := by
  have hA := hl.one j (by rw [C.ht]; exact hj)
  unfold CutSound.BridgeP.vOne at hA
  have hw := C.hw j hj
  have hsm := fun b' : ℕ => NdRecG.dsum_lt (c := p.n1)
    (fun l => (d j 1 l b' + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat)
    (fun l => NdG.dig1_lt C hl hj l b') C.hn19 (by omega) hw.2
  have hr := PagesPKRec2.rec1_eq2 (lb := p.lb.getD j 0) (hs := p.hs) (w := p.w.getD j 0) (Kc := Kc) (n1 := p.n1)
    (bias := t.biasA j) (pos := p.pos1.getD j true)
    (A := ((p.outs o).getD j []).getD 0 0) (f := d j 1)
    (by omega) hs3 C.hhs (C.hlbw j hj) (fun l hl' b' hb' => NdG.dig1_ok C hl hj hl' hb') hA
    (fun b' _ => (hsm b').1) (fun b' _ => (hsm b').2.1)
  unfold NdG.firstField
  simp only [NdG.Dg_one]
  exact hr
theorem first_lt (C : NdG.NdCtx q p t pP P Kc KA) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    {j : ℕ} (hj : j < t.J) : NdG.firstField p o t d j < 2 ^ (256 * p.hs) := by
  have hw := C.hw j hj
  have hsm := fun b' : ℕ => NdRecG.dsum_lt (c := p.n1)
    (fun l => NdG.Dg p o t d b' 1 j l)
    (fun l => by rw [NdG.Dg_one]; exact NdG.dig1_lt C hl hj l b') C.hn19 (by omega) hw.2
  exact catW_range_lt p.hs _ (fun b _ => pair_lt (hsm b).2.2.1 (hsm b).2.2.2)
theorem rec1_lt (C : NdG.NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j : ℕ} (hj : j < t.J) :
    RB p o t j < 2 ^ (256 * p.hs) := by
  rw [first_eq C hs3 hl hj]
  exact first_lt C hl hj
theorem pair_of_fields (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ}
    {i j1 j2 v1 v2 : ℕ} (hj1 : j1 < t.J) (hj2 : j2 < t.J)
    (hs1 : pP.src1.getD j1 (0, 0) = (i, 0)) (hs2 : pP.src1.getD j2 (0, 0) = (i, 1)) (hpH : pP.hs = p.hs)
    (hR : R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [v1, v2])
    (h1 : ∀ d, CutSound.BridgeP.LanesOKP p (p.outs o) d → v1 = NdG.firstField p o t d j1)
    (h2 : ∀ d, CutSound.BridgeP.LanesOKP p (p.outs o) d → v2 = NdG.firstField p o t d j2) :
    NdG.REC1 p o t pP R1s j1 ∧ NdG.REC1 p o t pP R1s j2 := by
  have hx : ∀ x ∈ [v1, v2], x < 2 ^ (256 * p.hs) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [h1 d hl]; exact first_lt C hl hj1
    · rw [h2 d hl]; exact first_lt C hl hj2
  constructor
  · intro d' hl'
    rw [hs1, hpH]
    show Pilot.NodesU.fld (256 * p.hs) 0 (R1s.getD i 0) = _
    rw [hR, PagesU1.fld_catW (i := 0) hx (by simp), List.getD_cons_zero, h1 d' hl']
  · intro d' hl'
    rw [hs2, hpH]
    show Pilot.NodesU.fld (256 * p.hs) 1 (R1s.getD i 0) = _
    rw [hR, PagesU1.fld_catW (i := 1) hx (by simp), List.getD_cons_succ, List.getD_cons_zero, h2 d' hl']
theorem rec1_pair (C : NdG.NdCtx q p t pP P Kc KA) (hs3 : 3 ≤ p.hs)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ}
    {i j1 j2 : ℕ} (hj1 : j1 < t.J) (hj2 : j2 < t.J)
    (hs1 : pP.src1.getD j1 (0, 0) = (i, 0)) (hs2 : pP.src1.getD j2 (0, 0) = (i, 1)) (hpH : pP.hs = p.hs)
    (hR : R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2]) :
    NdG.REC1 p o t pP R1s j1 ∧ NdG.REC1 p o t pP R1s j2 :=
  pair_of_fields C hl hj1 hj2 hs1 hs2 hpH hR
    (fun _ h => first_eq C hs3 h hj1) (fun _ h => first_eq C hs3 h hj2)
end Ctx
end PrimeAP.NdRec1G
end
end
end

section
/-! Record interface for paired lanes, after wanyank's K15,
Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

noncomputable section
open CutSound
namespace PrimeAP.Wide

theorem fld_expand {lb L hs nW d nf X i : ℕ} (hi : i < nf) :
    Pilot.NodesU.fld (L*nW + 256*hs) i (expand lb L hs nW d nf X) =
      expandOne lb L hs nW d (Pilot.NodesU.fld (lb*nW + 256*hs) i X) := by
  unfold expand
  rw [PagesU1.fld_catW, PagesL1b.getD_map_range _ _ hi]
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact PagesU1.lane_lt _ _ _
  · rw [List.length_map, List.length_range]; exact hi

theorem folds_lt (lb hs w c Y : ℕ) : folds lb hs w c Y < 2^(256*hs) := by
  unfold folds
  refine lt_of_lt_of_eq (PagesPKRec.catW_lt _ _ ?_) ?_
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact PagesU1.lane_lt _ _ _
  · rw [List.length_map, List.length_range]

theorem recC_lt {lb hs w nW C c X : ℕ} (hb : X >>> (lb*c) < 2^(lb*nW)) :
    recC lb hs w nW C c X < 2^(lb*nW+256*hs) :=
  PagesU1.add_shl_lt hb (folds_lt _ _ _ _ _)

theorem extW_lt {lb hs w nW : ℕ} (_h3w : 3 * w ≤ 128) {cs Xs : List ℕ}
    (hb : ∀ j, j < cs.length → j < Xs.length → Xs.getD j 0 >>> (lb * cs.getD j 0) < 2^(lb * nW)) :
    extW lb hs w nW cs Xs < 2^((lb * nW + 256 * hs) * min cs.length Xs.length) := by
  unfold extW
  refine lt_of_lt_of_eq (PagesPKRec.catW_lt _ _ ?_) ?_
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (List.mem_range.mp hj)
    exact recC_lt (hb j h₁ h₂)
  · rw [List.length_map, List.length_range]

theorem fieldsX {v lb hs w nW n : ℕ} {CS L : List ℕ} (Xf : ℕ → ℕ) (_h3w : 3 * w ≤ 128) (hCS : CS.length = n)
    (hL : L.length = n)
    (hv : ∀ i < n, Pilot.NodesU.fld (lb * nW + 256 * hs) i v =
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (extW lb hs w nW CS L))
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := NdRecG.hb_of hCS hL hX htop
  intro i hi
  refine ⟨CS.getD i 0, le_rfl, ?_⟩
  rw [hv i hi, extW, hCS, hL, Nat.min_self, PagesU1.fld_catW, PagesL1b.getD_map_range _ _ hi, hX i hi]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    exact recC_lt (hb j (by omega) (by omega))
  · rw [List.length_map, List.length_range]; exact hi

theorem fieldsC {v E lb hs w nW n : ℕ} {ok : Bool} {CS L : List ℕ} (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.withChk E ok (extW lb hs w nW CS L))
    (hT : Pilot.CheckP.ckTop E v = true) (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128)
    (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hb := NdRecG.hb_of hCS hL hX htop
  have hx : extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨-, hv'⟩ := PagesPKRec.ckTop_withChk hT hv hx
  exact fieldsX Xf h3w hCS hL (fun i _ => congrArg _ hv') hX htop

end PrimeAP.Wide
end
end

section
/-!
# Checks of first moments with paired lanes

At each slot, separate the data at even and odd lane indices. Each
subsequence has a double-width accumulator, sufficient for the first
moment even with only one slot. Recombining the moments gives twice
their sum plus the mass at odd indices. The short window is then
expanded independently for checking residue pairs.

The final record and first-order interfaces are adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d, K14–K16 (Apache-2.0).
-/

noncomputable section
open CutSound CutSound.Word CutSound.PagesWord Finset
namespace PrimeAP.Wide

private def pad (c : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < c then f i else 0

private theorem sum_pad {c m : ℕ} (h : c ≤ m) (f : ℕ → ℕ) :
    ∑ l ∈ range m, pad c f l = ∑ l ∈ range c, f l := by
  unfold pad
  rw [← sum_filter]
  have he : (range m).filter (fun i => i < c) = range c := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]

private theorem sum_even_odd (f : ℕ → ℕ) (m : ℕ) :
    ∑ l ∈ range (2*m), f l =
      ∑ i ∈ range m, f (2*i) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

private theorem sum_pairs {c m : ℕ} (h : c ≤ 2*m) (f : ℕ → ℕ) :
    ∑ i ∈ range m, pad c f (2*i) + ∑ i ∈ range m, pad c f (2*i+1) = ∑ i ∈ range c, f i ∧
    2 * (∑ i ∈ range m, i * pad c f (2*i) + ∑ i ∈ range m, i * pad c f (2*i+1)) +
      ∑ i ∈ range m, pad c f (2*i+1) = ∑ i ∈ range c, i * f i := by
  constructor
  · rw [← sum_even_odd, sum_pad h]
  · have he : ∀ l, pad c (fun i => i * f i) l = l * pad c f l := by
      intro l; unfold pad; split <;> simp
    rw [← sum_pad h (fun i => i * f i), sum_even_odd]
    simp_rw [he]
    rw [← sum_add_distrib, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

private theorem low_lane {off w lb : ℕ} (ho : off+w ≤ lb) (x y : ℕ) :
    Nat.mod ((x + y * 2^lb) >>> off) (2^w) = Nat.mod (x >>> off) (2^w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ho
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show x + y * 2^(off+w+d) = x + (y*2^d*2^w)*2^off by rw [pow_add, pow_add]; ring,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos off)]
  exact Nat.add_mul_mod_self_right _ _ _

private theorem pair_lane_eq {lb off w m : ℕ} (h2 : 2*w ≤ lb) (hw : 25 ≤ w) (hw' : w ≤ 30)
    (hm : m ≤ 2^25) (ho : off + w ≤ 2*lb) {V f : ℕ → ℕ} (hV : Fits (2*lb) m V)
    (hf : ∀ l, f l < 2^w) (hd : ∀ l < m, Nat.mod (V l >>> off) (2^w) = f l) :
    pairLane lb w m off (packed (2*lb) m V) =
      (∑ i ∈ range m, f i, ∑ i ∈ range m, i * f i) := by
  obtain ⟨h0, h1, h0', h1'⟩ := NdRecG.dsum_lt f hf hm hw hw'
  have hbig : (2:ℕ)^(3*w) ≤ 2^(2*lb) - 1 := by
    have h : (2:ℕ)^(3*w) < 2^(2*lb) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [pairLane, PagesPKWin.planeL_packed (by omega) ho (le_refl m) V f hV hd,
    PagesPKCls.packed_pad (le_refl m), PagesU1b.foldPair_packed (by omega) f
      (h0.trans_le hbig) (h1.trans_le hbig), Pilot.NodesL.foldT,
    PagesU4.pair_fld0 h0', PagesU4.pair_fld1 h0' h1']

private theorem fld_zero {L X : ℕ} (h : X < 2^L) : Pilot.NodesU.fld L 0 X = X := by
  rw [Pilot.NodesU.fld, Nat.mul_zero, Nat.shiftRight_zero, Pilot.lowMask, Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

private theorem words_pair {c m lb : ℕ} (h : c ≤ 2*m) (W : ℕ → ℕ) :
    packed lb c W = packed (2*lb) m
      (fun j => pad c W (2*j) + pad c W (2*j+1) * 2^lb) := by
  rw [← PagesPKCls.packed_pad h W, two_mul lb]
  unfold packed
  rw [pow_add, PagesSpreadW.word_pairs]
  rfl

theorem fold_lane {lb w c off : ℕ} (h2 : 2*w ≤ lb) (hw : 25 ≤ w) (hw' : w ≤ 30)
    (hc : c ≤ 2^25) (ho : off+w ≤ lb) {W f : ℕ → ℕ} (hW : Fits lb c W)
    (hf : ∀ i, f i < 2^w) (hd : ∀ l < c, Nat.mod (W l >>> off) (2^w) = f l) :
    foldLane lb w c off (packed lb c W) =
      ∑ l ∈ range c, f l + ((∑ l ∈ range c, l * f l) <<< 128) := by
  let m := (c+1)/2
  have hcm : c ≤ 2*m := by unfold m; omega
  have hm : m ≤ 2^25 := by unfold m; omega
  have hwp (l : ℕ) : pad c W l < 2^lb := by
    unfold pad; split
    · exact hW l ‹l < c›
    · exact Nat.two_pow_pos _
  have hfp (l : ℕ) : pad c f l < 2^w := by
    unfold pad; split
    · exact hf _
    · exact Nat.two_pow_pos _
  have hdp (l : ℕ) : Nat.mod (pad c W l >>> off) (2^w) = pad c f l := by
    unfold pad; split
    · exact hd l ‹l < c›
    · rw [Nat.zero_shiftRight]; exact Nat.zero_mod _
  let V : ℕ → ℕ := fun i => pad c W (2*i) + pad c W (2*i+1)*2^lb
  have hV : Fits (2*lb) m V := by
    intro i _
    rw [two_mul]
    exact PagesPKRec.add_mul_lt (hwp _) (hwp _)
  have he := pair_lane_eq h2 hw hw' hm (off := off) (by omega) hV
    (f := fun i => pad c f (2*i)) (fun i => hfp _) (by
      intro i _
      unfold V
      rw [low_lane ho, hdp])
  have hodd := pair_lane_eq h2 hw hw' hm (off := lb+off) (by omega) hV
    (f := fun i => pad c f (2*i+1)) (fun i => hfp _) (by
      intro i _
      unfold V
      rw [Nat.shiftRight_add, PagesPKRec.lane_shr (hwp _), hdp])
  have hpair : packed lb c W = packed (2*lb) m V := words_pair hcm W
  obtain ⟨h₀, h₁⟩ := sum_pairs hcm f
  obtain ⟨_, _, h₀', h₁'⟩ := NdRecG.dsum_lt f hf hc hw hw'
  rw [hpair, foldLane]
  change Pilot.NodesU.fld 256 0
    ((pairLane lb w m off _).1 + (pairLane lb w m (lb+off) _).1 +
      ((2 * ((pairLane lb w m off _).2 + (pairLane lb w m (lb+off) _).2) +
        (pairLane lb w m (lb+off) _).1) <<< 128)) = _
  rw [he, hodd]
  exact (congrArg (Pilot.NodesU.fld 256 0)
    (congrArg₂ (· + ·) h₀ (congrArg (fun x : ℕ => x <<< 128) h₁))).trans
    (fld_zero (NdRec1G.pair_lt h₀' h₁'))

theorem folds_eq {lb hs w c : ℕ} (hhs : 0 < hs) (hw : 25 ≤ w) (hw' : w ≤ 30)
    (hc : c ≤ 2^25) (hlb : lb = 2*(hs*w)) {W : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (hW : Fits lb c W) (hf : ∀ l b, D l b < 2^w)
    (hd : ∀ l < c, ∀ b < hs, Nat.mod (W l >>> (hs*w+b*w)) (2^w) = D l b) :
    folds lb hs w c (packed lb c W) = Pilot.NodesU.catW 256
      ((List.range hs).map fun b => ∑ l ∈ range c, D l b + ((∑ l ∈ range c, l * D l b) <<< 128)) := by
  refine congrArg (Pilot.NodesU.catW 256) (List.map_congr_left fun b hb => ?_)
  have hb' := List.mem_range.mp hb
  have hm : (b+1)*w ≤ hs*w := Nat.mul_le_mul_right _ hb'
  have hm' : 1*w ≤ hs*w := Nat.mul_le_mul_right _ hhs
  rw [Nat.add_mul, one_mul] at hm
  rw [one_mul] at hm'
  rw [Nat.add_mul]
  exact fold_lane (by omega) hw hw' hc (by omega) hW (fun l => hf l b) (fun l hl => hd l hl b hb')

abbrev RB (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab) (j : ℕ) : ℕ :=
  rec1 (p.lb.getD j 0) p.hs (p.w.getD j 0) p.n1 (t.biasA j) (p.pos1.getD j true)
    (((p.outs o).getD j []).getD 0 0)
theorem box_of {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab} {R1s : List ℕ}
    {i j1 j2 v W hs n1 lb1 w1 b1 lb2 w2 b2 A1 A2 : ℕ} {s1 s2 : Bool}
    (hv : v = Pilot.NodesU.catW W
      [rec1 lb1 hs w1 n1 b1 s1 A1, rec1 lb2 hs w2 n1 b2 s2 A2])
    (hRv : R1s.getD i 0 = v) (hW : 256 * p.hs = W) (hhs : p.hs = hs) (hn1 : p.n1 = n1)
    (hlb1 : p.lb.getD j1 0 = lb1) (hw1 : p.w.getD j1 0 = w1) (hb1 : t.biasA j1 = b1)
    (hs1 : p.pos1.getD j1 true = s1) (hA1 : ((p.outs o).getD j1 []).getD 0 0 = A1)
    (hlb2 : p.lb.getD j2 0 = lb2) (hw2 : p.w.getD j2 0 = w2) (hb2 : t.biasA j2 = b2)
    (hs2 : p.pos1.getD j2 true = s2) (hA2 : ((p.outs o).getD j2 []).getD 0 0 = A2) :
    R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2] := by
  rw [hRv, hv]
  unfold RB
  rw [hW, hhs, hn1, hlb1, hw1, hb1, hs1, hA1, hlb2, hw2, hb2, hs2, hA2]
section Ctx
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
theorem first_eq (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j : ℕ} (hj : j < t.J) :
    RB p o t j = NdG.firstField p o t d j := by
  have hhs : 0 < p.hs := by have := C.hKc; have := C.hhs; omega
  have hA := hl.one j (by rw [C.ht]; exact hj)
  unfold CutSound.BridgeP.vOne at hA
  have hw := C.hw j hj
  have hlb := C.hlbw j hj
  have hlb0 : 0 < p.lb.getD j 0 := by
    rw [hlb]
    exact Nat.mul_pos (by decide) (Nat.mul_pos hhs (by omega))
  let w := p.w.getD j 0
  let lb := p.lb.getD j 0
  let Z := fun l b => NdG.Dg p o t d b 1 j l
  let W := fun l => packed w p.hs (Z l) * 2^(p.hs*w)
  have hZ (l b : ℕ) : Z l b < 2^w := by
    unfold Z
    rw [NdG.Dg_one]
    exact NdG.dig1_lt C hl hj l b
  have hW : Fits lb p.n1 W := by
    intro l _
    have hs : packed w p.hs (Z l) < 2^(p.hs*w) := by
      rw [Nat.mul_comm p.hs w]
      exact packed_lt w p.hs _ fun b _ => hZ l b
    have h := PagesPKRec.add_mul_lt (Nat.two_pow_pos (p.hs*w)) hs
    rw [Nat.zero_add, ← two_mul] at h
    unfold lb
    rw [hlb]
    exact h
  have hd : ∀ l < p.n1, ∀ b < p.hs, Nat.mod (W l >>> (p.hs*w+b*w)) (2^w) = Z l b := by
    intro l _ b hb
    have h := PagesPKWin.dig_data (D := Z l) rfl (Nat.two_pow_pos (p.hs*w))
      (fun a _ => hZ l a) hb
    rw [Nat.zero_add] at h
    exact h
  have e : (bif p.pos1.getD j true then
        (Pilot.ones lb p.n1 * Pilot.NodesPK.subC w p.hs (t.biasA j * (1 <<< (w-1)))) <<< (p.hs*w) +
          ((p.outs o).getD j []).getD 0 0
      else
        (Pilot.ones lb p.n1 * Pilot.NodesPK.subC w p.hs (t.biasA j * (1 <<< (w-1)))) <<< (p.hs*w) -
          ((p.outs o).getD j []).getD 0 0) = packed lb p.n1 W := by
    rw [Nat.one_shiftLeft, PagesPKRec.biasW_eq hlb0]
    exact PagesPKRec.sign_comb (p.pos1.getD j true)
      (PagesPKRec.bias_add (d j 1) (fun l h₁ b h₂ => (NdG.dig1_ok C hl hj h₁ h₂).1)) hA
  unfold RB rec1
  simp only [ChainUW.natStrict_eq]
  rw [e]
  exact folds_eq hhs hw.1 hw.2 C.hn19 hlb hW hZ hd

theorem rec1_pair (C : NdG.NdCtx q p t pP P Kc KA) (_hs3 : p.hs ≤ 3)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ}
    {i j1 j2 : ℕ} (hj1 : j1 < t.J) (hj2 : j2 < t.J)
    (hs1 : pP.src1.getD j1 (0, 0) = (i, 0)) (hs2 : pP.src1.getD j2 (0, 0) = (i, 1)) (hpH : pP.hs = p.hs)
    (hR : R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2]) :
    NdG.REC1 p o t pP R1s j1 ∧ NdG.REC1 p o t pP R1s j2 :=
  NdRec1G.pair_of_fields C hl hj1 hj2 hs1 hs2 hpH hR
    (fun _ h => first_eq C h hj1) (fun _ h => first_eq C h hj2)
end Ctx


private theorem spread_window {lb L nW d : ℕ} (hL : lb ≤ L) (hL0 : 0 < L) (hd : nW ≤ 2^d)
    (W : ℕ → ℕ) (hW : Fits lb nW W) :
    Pilot.NodesU.spreadW lb L d (packed lb nW W) = packed L nW W := by
  have hpad : Fits lb (2^d) (fun l => if l < nW then W l else 0) := by
    intro l _
    change (if l < nW then W l else 0) < 2^lb
    split
    · exact hW l ‹_›
    · exact Nat.two_pow_pos _
  rw [← PagesPKCls.packed_pad hd W, PagesSpreadW.spreadW_packed hL hL0 _ hpad,
    PagesPKCls.packed_pad hd]

private theorem expand_record {lb L hs nW d M : ℕ} (hL : lb ≤ L) (hL0 : 0 < L)
    (hd : nW ≤ 2^d) {W : ℕ → ℕ} (hW : Fits lb nW W) (hM : M < 2^(256*hs)) :
    expandOne lb L hs nW d (packed lb nW W + (M <<< (lb*nW))) =
      packed L nW W + (M <<< (L*nW)) := by
  have h : packed lb nW W < 2^(lb*nW) := packed_lt _ _ _ hW
  have hW' : Fits L nW W := fun i hi =>
    (hW i hi).trans_le (Nat.pow_le_pow_right (by decide) hL)
  have e : (packed lb nW W + (M <<< (lb*nW))) &&& Pilot.lowMask (lb*nW) = packed lb nW W := by
    rw [Pilot.lowMask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  rw [expandOne, e, PagesU1.shr_add_shl h, spread_window hL hL0 hd W hW]
  exact fld_zero (PagesU1.add_shl_lt (packed_lt _ _ _ hW') hM)

theorem rec_form {lb hs w nW c C X L dd : ℕ} (hhs : 0 < hs)
    (hlb : lb = 2 * (hs * w)) (hL : lb ≤ L) (hd : nW ≤ 2^dd)
    (hX : X < 2^(lb * (c + nW))) (hc : c ≤ 2^25) (hw1 : 25 ≤ w) (hw2 : w ≤ 30) :
    ∃ Wl : ℕ → ℕ, Fits L nW Wl ∧
      (∀ l < nW, ∀ b < hs, Nat.mod (Wl l >>> (hs * w + b * w)) (2^w) =
        NdRecG.dg lb hs w X (c + l) b) ∧
      expandOne lb L hs nW dd (recC lb hs w nW C c X) =
        packed L nW Wl + (Pilot.NodesU.catW 256 (NdRecG.fl lb hs w c X) <<< (L * nW)) := by
  let lo (l : ℕ) := packed w hs fun s => laneE w (2 * hs * l + s) X
  let D := NdRecG.dg lb hs w X
  let W (l : ℕ) := lo l + packed w hs (D l) * 2^(hs*w)
  have hw : 0 < w := by omega
  have hL0 : 0 < L := lt_of_lt_of_le (by rw [hlb]; exact Nat.mul_pos (by decide) (Nat.mul_pos hhs hw)) hL
  have hlow (l : ℕ) : lo l < 2^(hs*w) := by
    rw [Nat.mul_comm hs w]
    exact packed_lt w hs _ (fun _ _ => PagesU1.lane_lt _ _ _)
  have hD (l b : ℕ) : D l b < 2^w := NdRecG.dg_lt _ _ _ _ _ _
  have hW (l : ℕ) : W l < 2^lb := by
    rw [hlb]
    exact PagesPKRec.lane_fits (F := fun s => laneE w (2 * hs * l + s) X) (G := D l)
      (fun _ _ => PagesU1.lane_lt _ _ _) (fun _ _ => hD _ _)
  have dig (l b : ℕ) (hb : b < hs) : Nat.mod (W l >>> (hs*w+b*w)) (2^w) = D l b :=
    PagesPKWin.dig_data rfl (hlow l) (fun _ _ => hD _ _) hb
  refine ⟨fun l => W (c+l), fun l _ => (hW _).trans_le (Nat.pow_le_pow_right (by decide) hL),
    fun l _ b hb => dig _ _ hb, ?_⟩
  have hpack : X = packed lb (c+nW) W := PagesPKRec.top_slots hw hhs hlb hX
  have ewin : X >>> (lb*c) = packed lb nW (fun l => W (c+l)) := by
    exact (congrArg (fun x : ℕ => x >>> (lb*c)) hpack).trans
      (shr_packed _ _ _ _ fun i _ => hW i)
  have elo : X &&& Pilot.lowMask (lb*c) = packed lb c W :=
    (congrArg (fun x : ℕ => x &&& Pilot.lowMask (lb*c)) hpack).trans
      (mask_packed _ _ _ _ fun i _ => hW i)
  have efold : folds lb hs w c (packed lb c W) = Pilot.NodesU.catW 256 (NdRecG.fl lb hs w c X) :=
    folds_eq hhs hw1 hw2 hc hlb (fun i _ => hW i) hD (fun i _ b hb => dig i b hb)
  rw [recC, ewin, elo, ← efold]
  exact expand_record hL hL0 hd (fun i _ => hW (c+i)) (folds_lt _ _ _ _ _)

section Data

variable {q h nW lb w dd Kc KA : ℕ}
  {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {t : Pilot.NodesL.Tab} {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan}
  {d : ℕ → ℕ → ℕ → ℕ → ℤ} {Xs : List ℕ}

def entry (L h w nW : ℕ) (cs out : List ℕ) (i b v : ℕ) : Prop :=
  ∃ C, cs.getD i 0 ≤ C ∧
    Pilot.NodesU.fld (L * nW + 256 * h) b v = recC L h w nW C (cs.getD i 0) (out.getD i 0)

theorem rec_of (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) {j i b v A : ℕ} {out : List ℕ}
    (hj : j < t.J) (hi : i < 6) (hL : pP.L = 216)
    (hH : p.hs = h) (hn : pP.nW = nW) (hlb : p.lb.getD j 0 = lb) (hw : p.w.getD j 0 = w)
    (hlay : pP.lay.getD j (0, 0) = (p.hs * w, w)) (hwd : lb ≤ 216) (hdd : pP.nW ≤ 2^dd)
    (ho : (p.outs o).getD j [] = A :: out) (H : entry lb h w nW pP.cs out i b v)
    (he : Pilot.NodesPK.recK pP Xs (i+2) j =
      expandOne lb 216 h nW dd (Pilot.NodesU.fld (lb*nW+256*h) b v)) :
    NdG.RecP p o pP Xs (i+2) j := by
  have hhs : 0 < p.hs := by have := C.hKc; have := C.hhs; omega
  have hwid := C.hw j hj
  have hb := C.hlbw j hj
  rw [hw] at hwid hb
  rw [hlb] at hb
  have ht := NdG.topK C hl hj (i+2) (by omega) (by omega)
  rw [Nat.add_sub_cancel, hlb] at ht
  have hxo : NdG.Xo p o j (i+2) = out.getD i 0 := by
    rw [NdG.Xo, ho, show i + 2 - 1 = i + 1 by omega, List.getD_cons_succ]
  obtain ⟨Cc, _, hr⟩ := H
  rw [← hH, ← hn, ← hxo] at hr
  rw [← hH, ← hn, hr] at he
  have hc : pP.cs.getD i 0 ≤ 2^25 := le_trans (Nat.le_add_right _ _) (C.hcs19 i hi)
  obtain ⟨Wl, hWf, hWd, hR⟩ := rec_form (C := Cc) hhs hb hwd hdd ht hc hwid.1 hwid.2
  have hsl : ∀ X l b, CutSound.BridgeP.slotD p j X l b = NdRecG.dg lb p.hs w X l b := by
    intro X l b; rw [NdRecG.slotD_dg, hlb, hw]
  unfold NdG.RecP
  rw [hL, Nat.add_sub_cancel]
  refine ⟨Wl, hWf, ?_, ?_⟩
  · intro l hl' r hr'
    rw [hlay, hsl]
    exact hWd l hl' r hr'
  · simp only [hsl]
    exact he.trans hR

end Data
end PrimeAP.Wide
end
end
