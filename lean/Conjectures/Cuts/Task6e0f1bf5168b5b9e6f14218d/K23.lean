import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodesLU
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Th65
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69
section
noncomputable section
namespace CutSound.BridgeUN
open Finset CutSound.Word CutSound.BridgeU
theorem ordI (p : ParamsU) (i : ℕ) : baseU p (i + 2) = p.bss.getD i 0 ∧ lenU p (i + 2) = p.ms.getD i 0 ∧
    cU0 p (i + 2) = p.cs.getD i 0 ∧ nWU p (i + 2) = p.nW ∧
    ∀ j, srcU p (i + 2) j = (p.srcs.getD i []).getD j (0, 0, 0) := by
  have h : i + 2 ≠ 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, fun j => ?_⟩
  · unfold baseU
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold lenU
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold cU0
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold nWU
    rw [if_neg h]
  · unfold srcU
    rw [if_neg h, Nat.add_sub_cancel]
theorem biasT {p : ParamsU} (hP : PlanU p) {j : ℕ} (hj : j < p.t.J) (hb : p.t.biasA j = 0) : j = 0 := by
  by_contra h
  have := hP.hb1 j hj h
  omega
theorem tot_cast (p : ParamsU) (k L : ℕ) :
    ((totU p k L : ℕ) : ℤ) = ∑ x ∈ range p.t.nc, ((cU p x k (baseU p k + L) : ℕ) : ℤ) := by
  unfold totU
  exact Nat.cast_sum _ _
theorem dU_zero {p : ParamsU} (hP : PlanU p) (k L : ℕ) : dU p 0 k L = ((totU p k L : ℕ) : ℤ) := by
  rw [tot_cast]
  unfold dU
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hP.hch0 x (Finset.mem_range.mp hx), one_mul]
theorem dU_bnd {p : ParamsU} (hP : PlanU p) {j : ℕ} (hj : j < p.t.J) (k L : ℕ) :
    |dU p j k L| ≤ ((totU p k L : ℕ) : ℤ) := by
  rw [tot_cast]
  unfold dU
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := hP.hch1 j hj x (Finset.mem_range.mp hx)
    have hc : (0:ℤ) ≤ ((cU p x k (baseU p k + L) : ℕ) : ℤ) := Int.natCast_nonneg _
    nlinarith [h.1, h.2, hc]
  · refine Finset.sum_le_sum fun x hx => ?_
    have h := hP.hch1 j hj x (Finset.mem_range.mp hx)
    have hc : (0:ℤ) ≤ ((cU p x k (baseU p k + L) : ℕ) : ℤ) := Int.natCast_nonneg _
    nlinarith [h.1, h.2, hc]
theorem dgU_cast {p : ParamsU} (hP : PlanU p) {j k L : ℕ} (hj : j < p.t.J) (htot : totU p k L < 2^p.B) :
    ((dgU p j k L : ℕ) : ℤ) = dU p j k L + ((p.t.biasA j * p.beta : ℕ) : ℤ) := by
  unfold dgU
  apply Int.toNat_of_nonneg
  by_cases h0 : j = 0
  · subst h0
    rw [dU_zero hP, hP.hb0, Nat.zero_mul, Nat.cast_zero, add_zero]
    exact Int.natCast_nonneg _
  · rw [hP.hb1 j hj h0, Nat.one_mul]
    have hb := (abs_le.mp (dU_bnd hP hj k L)).1
    have hB : (2:ℕ)^p.B ≤ p.beta := by
      rw [hP.hbeta]
      exact Nat.pow_le_pow_right (by norm_num) (by have := hP.hB; omega)
    have ht : ((totU p k L : ℕ) : ℤ) < ((p.beta : ℕ) : ℤ) := by exact_mod_cast lt_of_lt_of_le htot hB
    linarith
theorem dgU_zero {p : ParamsU} (hP : PlanU p) (k L : ℕ) : dgU p 0 k L = totU p k L := by
  unfold dgU
  rw [dU_zero hP, hP.hb0, Nat.zero_mul, Nat.cast_zero, add_zero]
  simp
theorem dgU_ltT {p : ParamsU} (hP : PlanU p) {j k L : ℕ} (hj : j < p.t.J) (hb : p.t.biasA j = 0)
    (htot : totU p k L < 2^p.B) : dgU p j k L < 2^p.B := by
  rw [biasT hP hj hb, dgU_zero hP]
  exact htot
theorem dgU_lt {p : ParamsU} (hP : PlanU p) {j k L : ℕ} (hj : j < p.t.J) (htot : totU p k L < 2^p.B) :
    dgU p j k L < 2^p.w := by
  have hc := dgU_cast hP hj htot
  have hb := (abs_le.mp (dU_bnd hP hj k L)).2
  have hBw : (2:ℕ)^p.B ≤ 2^(p.w - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hP.hB; omega)
  have hbias : p.t.biasA j * p.beta ≤ 2^(p.w - 1) := by
    by_cases h0 : j = 0
    · subst h0
      rw [hP.hb0, Nat.zero_mul]
      exact Nat.zero_le _
    · rw [hP.hb1 j hj h0, Nat.one_mul, hP.hbeta]
  have hw : (2:ℕ)^p.w = 2^(p.w - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    have := hP.hw
    omega
  have h1 : ((dgU p j k L : ℕ) : ℤ) < ((2^(p.w - 1) * 2 : ℕ) : ℤ) := by
    rw [hc]
    have e1 : ((totU p k L : ℕ) : ℤ) < ((2^(p.w - 1) : ℕ) : ℤ) := by exact_mod_cast lt_of_lt_of_le htot hBw
    have e2 : ((p.t.biasA j * p.beta : ℕ) : ℤ) ≤ ((2^(p.w - 1) : ℕ) : ℤ) := by exact_mod_cast hbias
    push_cast at e1 e2 ⊢
    linarith
  rw [hw]
  exact_mod_cast h1
def RecK (p : ParamsU) (k j : ℕ) : Prop :=
  (p.t.biasA j = 0 → fldU p k j =
      Pilot.NodesU.recT p.TW (nWU p k) (cU0 p k) (packed p.TW (lenU p k) (dgU p j k))) ∧
    (p.t.biasA j ≠ 0 → ∃ V, fldU p k j = Pilot.NodesU.recC p.w (nWU p k) (cU0 p k) (lenU p k) V ∧
      Pilot.ChainU.decodeB p.w (lenU p k) V = packed p.w (lenU p k) (dgU p j k))
theorem tot_of {p : ParamsU} (hP : PlanU p) {k : ℕ} (hS : SrcOK p k 0) :
    ∀ L < lenU p k, totU p k L < 2^p.B := by
  obtain ⟨V, -, hL⟩ := hS
  exact (hL.T hP.hb0).2
theorem recK_of {p : ParamsU} (hP : PlanU p) {k j : ℕ} (hj : j < p.t.J)
    (hT : ∀ L < lenU p k, totU p k L < 2^p.B) (hS : SrcOK p k j) : RecK p k j := by
  obtain ⟨V, hV, hL⟩ := hS
  refine ⟨fun hb => ?_, fun hb => ⟨V, ?_, ?_⟩⟩
  · have hj0 := biasT hP hj hb
    subst hj0
    obtain ⟨e, -⟩ := hL.T hb
    have ef : dgU p 0 k = totU p k := funext fun L => dgU_zero hP k L
    rw [hV, ef]
    unfold recU
    rw [if_pos hb, e]
  · rw [hV]
    unfold recU
    rw [if_neg hb]
  · have hb1 : p.t.biasA j = 1 := hP.hb1 j hj (fun h => hb (by rw [h]; exact hP.hb0))
    have hrange : ∀ i < lenU p k, -(2:ℤ)^(p.w - 1) ≤ dU p j k i ∧ dU p j k i < 2^(p.w - 1) :=
      fun i hi => ChainUW.dec_range (w := p.w) (B := p.B) (T := totU p k i) (x := dU p j k i)
        (by have := hP.hB; omega) (dU_bnd hP hj k i) (by have := hT i hi; omega)
    have hbf : Signed.biased p.w (dU p j k) = dgU p j k := by
      funext L
      show (dU p j k L + 2^(p.w - 1)).toNat = (dU p j k L + ((p.t.biasA j * p.beta : ℕ) : ℤ)).toNat
      rw [hb1, Nat.one_mul, hP.hbeta]
      norm_num
    rw [ChainUW.decodeB_eq (by have := hP.hw; omega) (hL.C hb) hrange, hbf]
theorem prj_dU {p : ParamsU} (hP : PlanU p) (j k L b : ℕ) (hb : b = 0) :
    LaneG.prj (fun y : Fin p.t.nc => p.t.slA y.val) (fun y => p.t.chA j y.val)
      (fun (y : Fin p.t.nc) b' => cU p y.val k b') (baseU p k + L) b = dU p j k L := by
  show ∑ y ∈ Finset.univ.filter (fun y : Fin p.t.nc => p.t.slA y.val = b),
      p.t.chA j y.val * ((cU p y.val k (baseU p k + L) : ℕ) : ℤ) =
    ∑ x ∈ range p.t.nc, p.t.chA j x * ((cU p x k (baseU p k + L) : ℕ) : ℤ)
  rw [Finset.filter_true_of_mem (fun (y : Fin p.t.nc) _ => (hP.hsl0 y.val y.isLt).trans hb.symm)]
  exact Fin.sum_univ_eq_sum_range (fun y => p.t.chA j y * ((cU p y k (baseU p k + L) : ℕ) : ℤ)) p.t.nc
theorem laneW {p : ParamsU} (hP : PlanU p) {x k l : ℕ} (hx : x < p.t.nc)
    (hT : ∀ L < lenU p k, totU p k L < 2^p.B) (hl : l < lenU p k) :
    ((p.t.N * cU p x k (baseU p k + l) : ℕ) : ℤ) = LaneG.wval p.t.J (fun j => (p.t.kA j x).toNat)
      (fun j => (-(p.t.kA j x)).toNat) (fun j => dgU p j k l)
      (∑ j ∈ range p.t.J, (-(p.t.kA j x)).toNat * (p.t.biasA j * p.beta))
      (∑ j ∈ range p.t.J, (p.t.kA j x).toNat * (p.t.biasA j * p.beta)) := by
  have H : LaneG.LaneF (fun y : Fin p.t.nc => p.t.slA y.val) p.t.J p.t.N (fun j y => p.t.kA j y.val)
      (fun b => ((cU p x k b : ℕ) : ℤ)) ⟨x, hx⟩ (baseU p k) (lenU p k) (fun j L _ => dU p j k L) :=
    LaneG.lane_of (G := Fin p.t.nc) (sl := fun y => p.t.slA y.val) (J := p.t.J) (N := p.t.N)
      (ch := fun j y => p.t.chA j y.val) (k := fun j y => p.t.kA j y.val) (PagesL1b.orth_ofK hP.orth)
      (F := fun (y : Fin p.t.nc) b => cU p y.val k b) (cf := fun b => ((cU p x k b : ℕ) : ℤ))
      (x0 := ⟨x, hx⟩) (fun _ => rfl) (bs := baseU p k) (n := lenU p k) (X := fun j L _ => dU p j k L)
      (fun j _ L _ => (prj_dU hP j k L (p.t.slA x) (hP.hsl0 x hx)).symm)
  have e := PagesL2.wval_of_laneF H (d := fun j L => dgU p j k L) (beta := p.beta)
    (fun j hj L hL => dgU_cast hP hj (hT L hL)) hl
  rw [Nat.cast_mul]
  exact e.symm
theorem sums_lt {f : ℕ → ℕ} {n e E : ℕ} (hf : ∀ L < n, f L < 2^e) (hn : n ≤ 2^24) (hE : e + 49 ≤ E) :
    ∑ L ∈ range n, f L < 2^E - 1 ∧ ∑ L ∈ range n, L * f L < 2^E - 1 := by
  have s0 : ∑ L ∈ range n, f L ≤ ∑ L ∈ range n, 2^e :=
    Finset.sum_le_sum fun L hL => le_of_lt (hf L (Finset.mem_range.mp hL))
  have s1 : ∑ L ∈ range n, L * f L ≤ ∑ L ∈ range n, n * 2^e :=
    Finset.sum_le_sum fun L hL =>
      Nat.mul_le_mul (le_of_lt (Finset.mem_range.mp hL)) (le_of_lt (hf L (Finset.mem_range.mp hL)))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at s0 s1
  have a0 : n * 2^e ≤ 2^24 * 2^e := Nat.mul_le_mul_right _ hn
  have a1 : n * (n * 2^e) ≤ 2^24 * (2^24 * 2^e) := Nat.mul_le_mul hn a0
  have a2 : 2 * (2^24 * (2^24 * 2^e)) ≤ 2^E := by
    have h : 2 * (2^24 * (2^24 * 2^e)) = 2^(e + 49) := by ring
    rw [h]
    exact Nat.pow_le_pow_right (by norm_num) hE
  have a3 : 0 < 2^e := Nat.two_pow_pos e
  have h24 : (2:ℕ)^24 = 16777216 := by norm_num
  rw [h24] at a0 a1 a2
  constructor <;> omega
theorem A_ext {g : ℕ → ℕ → ℕ → ℕ} {k s N N' : ℕ} (hle : N ≤ N')
    (hz : ∀ b, N ≤ b → b < N' → g k b s = 0) :
    PagesU5.A0 g k s N = PagesU5.A0 g k s N' ∧ PagesU5.A1 g k s N = PagesU5.A1 g k s N' := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold PagesU5.A0 PagesU5.A1
  rw [Finset.sum_range_add (fun b => 6 * g k b s) N e, Finset.sum_range_add (fun b => b * (6 * g k b s)) N e]
  have z0 : ∑ i ∈ range e, 6 * g k (N + i) s = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simp [hz (N + i) (by omega) (by omega)]
  have z1 : ∑ i ∈ range e, (N + i) * (6 * g k (N + i) s) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simp [hz (N + i) (by omega) (by omega)]
  rw [z0, z1]
  exact ⟨rfl, rfl⟩
theorem cnt_le {p : ParamsU} (hP : PlanU p) (hC : CntOK p)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → ∀ L < lenU p k, totU p k L < 2^p.B) {x : ℕ} (hx : x < p.t.nc) (k : ℕ)
    {b : ℕ} (hb : b < p.Wb0 + p.nW) : 6 * cU p x k b ≤ 2^33 := by
  by_cases hk : 1 ≤ k ∧ k ≤ 7
  · by_cases hlo : b < baseU p k
    · rw [hC.low k hk.1 hk.2 x hx b hlo]
      norm_num
    · by_cases hin : b - baseU p k < lenU p k
      · have hL : baseU p k + (b - baseU p k) = b := by omega
        have h1 : cU p x k b ≤ totU p k (b - baseU p k) := by
          unfold totU
          rw [hL]
          exact Finset.single_le_sum (f := fun y => cU p y k b) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hx)
        have h2 := hT k hk.1 hk.2 _ hin
        have h3 : (2:ℕ)^p.B ≤ 2^30 := Nat.pow_le_pow_right (by norm_num) hP.hB.2
        have h4 : (2:ℕ)^33 = 8 * 2^30 := by norm_num
        omega
      · by_cases h1 : k = 1
        · subst h1
          have e1 : baseU p 1 = p.a0 := rfl
          have e2 : lenU p 1 = p.n1 := rfl
          rw [e1] at hlo hin
          rw [e2] at hin
          rw [hC.high1 x hx b (by omega)]
          norm_num
        · exfalso
          obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
          obtain ⟨hbs, hlen, -, -, -⟩ := ordI p i
          have hbc := hP.hbc i (by omega)
          have hcm := hP.hcm i (by omega)
          rw [hbs] at hlo hin
          rw [hlen] at hin
          omega
  · unfold cU PagesL4.gq
    rw [if_neg hk]
    norm_num
theorem compWin_src (TW w h nW gb : ℕ) (src : ℕ × ℕ × ℕ) :
    Pilot.NodesL.compWin TW w h nW gb src = if src.1 = 0 then
      Pilot.NodesU.spreadW TW 96 h (Pilot.NodesU.cut TW gb (2^h) (Pilot.NodesU.fld (TW * nW + 256) src.2.2 src.2.1))
    else Pilot.NodesU.spreadW w 96 h (Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) src.2.2 src.2.1)) := by
  unfold Pilot.NodesL.compWin
  rw [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  all_goals rfl
theorem win_i {p : ParamsU} (hP : PlanU p) {i j gb : ℕ} (hi : i < 6) (hj : j < p.t.J)
    (hT : ∀ L < lenU p (i + 2), totU p (i + 2) L < 2^p.B) (hR : RecK p (i + 2) j) (hg : gb + 2^p.h ≤ p.nW) :
    Pilot.NodesL.compWin p.TW p.w p.h p.nW gb ((p.srcs.getD i []).getD j (0, 0, 0)) =
      packed 96 (2^p.h) (fun L => dgU p j (i + 2) (p.cs.getD i 0 + (gb + L))) := by
  obtain ⟨-, hlen, hc0, hnw, hsrc⟩ := ordI p i
  have hkind := (hP.hsrc i hi).2 j hj
  have hcm := hP.hcm i hi
  rw [hlen] at hT
  obtain ⟨hRT, hRC⟩ := hR
  unfold fldU at hRT hRC
  rw [hsrc j, hnw, hc0, hlen, hkind] at hRT hRC
  rw [compWin_src, hkind]
  by_cases hb : p.t.biasA j = 0
  · rw [if_pos hb]
    have e := hRT hb
    rw [if_pos hb] at e
    have hf : Fits p.TW (p.ms.getD i 0) (dgU p j (i + 2)) := fun L hL =>
      lt_of_lt_of_le (dgU_ltT hP hj hb (hT L hL))
        (Nat.pow_le_pow_right (by norm_num) (by have := hP.hTW; omega))
    rw [e, PagesU3.recT_cut (c := p.cs.getD i 0) hf (by omega) hg]
    exact PagesSpreadW.spreadW_packed hP.hTW.2 (by norm_num) _ (fun L hL => hf _ (by omega))
  · rw [if_neg hb]
    obtain ⟨V, e, hdec⟩ := hRC hb
    rw [if_neg hb] at e
    have hf : Fits p.w (p.ms.getD i 0) (dgU p j (i + 2)) := fun L hL => dgU_lt hP hj (hT L hL)
    rw [e, PagesU3.recC_cut (c := p.cs.getD i 0) hdec hf (by omega) hg]
    exact PagesSpreadW.spreadW_packed (by have := hP.hw; omega) (by norm_num) _ (fun L hL => hf _ (by omega))
theorem fold_i {p : ParamsU} (hP : PlanU p) {i j gb : ℕ} (hi : i < 6) (hj : j < p.t.J)
    (hT : ∀ L < lenU p (i + 2), totU p (i + 2) L < 2^p.B) (hR : RecK p (i + 2) j) (hg : gb ≤ p.nW) :
    (Pilot.NodesL.foldsAt p.TW p.w p.nW (p.cs.getD i 0) gb (p.srcs.getD i [])).getD j (0, 0) =
      (∑ L ∈ range (p.cs.getD i 0 + gb), dgU p j (i + 2) L,
        ∑ L ∈ range (p.cs.getD i 0 + gb), L * dgU p j (i + 2) L) := by
  obtain ⟨-, hlen, hc0, hnw, hsrc⟩ := ordI p i
  have hkind := (hP.hsrc i hi).2 j hj
  have hlenS := (hP.hsrc i hi).1
  have hcm := hP.hcm i hi
  have hbc := hP.hbc i hi
  have htop := hP.htop
  have h24 : (2:ℕ)^24 = 16777216 := by norm_num
  rw [hlen] at hT
  obtain ⟨hRT, hRC⟩ := hR
  unfold fldU at hRT hRC
  rw [hsrc j, hnw, hc0, hlen, hkind] at hRT hRC
  rw [BridgeU.foldsAt_getD (by rw [hlenS]; exact hj), hkind]
  have hn : p.cs.getD i 0 + gb ≤ 2^24 := by omega
  by_cases hb : p.t.biasA j = 0
  · rw [if_pos hb]
    have e := hRT hb
    rw [if_pos hb] at e
    have hf : Fits p.TW (p.ms.getD i 0) (dgU p j (i + 2)) := fun L hL =>
      lt_of_lt_of_le (dgU_ltT hP hj hb (hT L hL))
        (Nat.pow_le_pow_right (by norm_num) (by have := hP.hTW; omega))
    obtain ⟨s0, s1⟩ := sums_lt (f := dgU p j (i + 2)) (fun L hL => dgU_ltT hP hj hb (hT L (by omega))) hn
      hP.hTW.1
    rw [e]
    exact PagesL5.foldAtT_eq (by have := hP.hTW; omega) (by have := hP.hTW; omega) hf (by omega) hg s0 s1
  · rw [if_neg hb]
    obtain ⟨V, e, hdec⟩ := hRC hb
    rw [if_neg hb] at e
    have hf : Fits p.w (p.ms.getD i 0) (dgU p j (i + 2)) := fun L hL => dgU_lt hP hj (hT L hL)
    obtain ⟨s0, s1⟩ := sums_lt (f := dgU p j (i + 2)) (E := 3 * p.w)
      (fun L hL => dgU_lt hP hj (hT L (by omega))) hn (by have := hP.hw; omega)
    rw [e]
    exact PagesL5.foldAtC_eq (by have := hP.hw; omega) (by have := hP.hw; omega) hdec hf (by omega) hg s0 s1
theorem fold_one {p : ParamsU} (hP : PlanU p) {j : ℕ} (hj : j < p.t.J)
    (hT : ∀ L < lenU p 1, totU p 1 L < 2^p.B) (hR : RecK p 1 j) :
    (Pilot.NodesL.foldsOf p.TW p.w 0 p.srcs1).getD j (0, 0) =
      (∑ L ∈ range p.n1, dgU p j 1 L, ∑ L ∈ range p.n1, L * dgU p j 1 L) := by
  have hkind := hP.hsrc1.2 j hj
  have h1W := hP.h1W
  have htop := hP.htop
  have h24 : (2:ℕ)^24 = 16777216 := by norm_num
  have hn1 : p.n1 ≤ 2^24 := by omega
  have hsrc : srcU p 1 j = p.srcs1.getD j (0, 0, 0) := rfl
  have hl1 : lenU p 1 = p.n1 := rfl
  have hc1 : cU0 p 1 = p.n1 := rfl
  have hw1 : nWU p 1 = 0 := rfl
  rw [hl1] at hT
  obtain ⟨hRT, hRC⟩ := hR
  unfold fldU at hRT hRC
  rw [hsrc, hw1, hc1, hl1, hkind] at hRT hRC
  rw [PagesL3.foldsOf_getD (by rw [hP.hsrc1.1]; exact hj), hkind]
  by_cases hb : p.t.biasA j = 0
  · rw [if_pos hb]
    have e := hRT hb
    rw [if_pos hb] at e
    have hf : Fits p.TW p.n1 (dgU p j 1) := fun L hL =>
      lt_of_lt_of_le (dgU_ltT hP hj hb (hT L hL))
        (Nat.pow_le_pow_right (by norm_num) (by have := hP.hTW; omega))
    obtain ⟨s0, s1⟩ := sums_lt (f := dgU p j 1) (fun L hL => dgU_ltT hP hj hb (hT L hL)) hn1 hP.hTW.1
    have hP128 : 2^p.TW - 1 ≤ 2^128 :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (by have := hP.hTW; omega))
    exact PagesL3.fold_T_of (by have := hP.hTW; omega) e hf le_rfl s0 s1 (lt_of_lt_of_le s0 hP128)
      (lt_of_lt_of_le s1 hP128)
  · rw [if_neg hb]
    obtain ⟨V, e, hdec⟩ := hRC hb
    rw [if_neg hb] at e
    have hf : Fits p.w p.n1 (dgU p j 1) := fun L hL => dgU_lt hP hj (hT L hL)
    obtain ⟨s0, s1⟩ := sums_lt (f := dgU p j 1) (E := 3 * p.w) (fun L hL => dgU_lt hP hj (hT L hL)) hn1
      (by have := hP.hw; omega)
    have hP128 : 2^(3 * p.w) - 1 ≤ 2^128 :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (by have := hP.hw; omega))
    have pb := PagesL5.phase_bounds s0 s1
    have pb' := PagesL5.phase_bounds (lt_of_lt_of_le s0 hP128) (lt_of_lt_of_le s1 hP128)
    exact PagesL3.fold_C_of (by have := hP.hw; omega) e hdec hf le_rfl (fun q hq => (pb q hq).1)
      (fun q hq => (pb q hq).2) pb'
def gW (p : ParamsU) (xs : List ℕ) : ℕ → ℕ → ℕ → ℕ := fun k b s => cU p (xs.getD s 0) k b
set_option maxHeartbeats 1000000 in
theorem stK {p : ParamsU} (hP : PlanU p) (hC : CntOK p)
    (hT : ∀ k, 1 ≤ k → k ≤ 7 → ∀ L < lenU p k, totU p k L < 2^p.B)
    (hR : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, RecK p k j) {gb : ℕ} (hgb : gb ≤ p.nW) {xs : List ℕ} {s : ℕ}
    (hx : xs.getD s 0 < p.t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    Pilot.NodesL.stFieldL (if k = 1 then p.n1 else p.cs.getD (k - 2) 0 + gb)
      (if k = 1 then p.a0 else p.bss.getD (k - 2) 0) p.beta p.t (xs.getD s 0)
      (if k = 1 then Pilot.NodesL.foldsOf p.TW p.w 0 p.srcs1
        else Pilot.NodesL.foldsAt p.TW p.w p.nW (p.cs.getD (k - 2) 0) gb (p.srcs.getD (k - 2) [])) =
      PagesU5.A0 (gW p xs) k s (p.Wb0 + gb) + (PagesU5.A1 (gW p xs) k s (p.Wb0 + gb) <<< 128) := by
  by_cases h1 : k = 1
  · subst h1
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    have hb1 : baseU p 1 = p.a0 := rfl
    have hl1 : lenU p 1 = p.n1 := rfl
    have e := PagesL3.stField_of (g := gW p xs) (k := 1) (s := s) (c := p.n1) (bs := p.a0) (beta := p.beta)
      (t := p.t) (x := xs.getD s 0) (fs := Pilot.NodesL.foldsOf p.TW p.w 0 p.srcs1)
      (d := fun j L => dgU p j 1 L) hP.hN
      (fun L hL => by
        have e1 := laneW hP hx (hT 1 le_rfl (by norm_num)) (l := L) (by rw [hl1]; exact hL)
        rw [hb1] at e1
        exact e1)
      (fun j hj => fold_one hP hj (hT 1 le_rfl (by norm_num)) (hR 1 le_rfl (by norm_num) j hj))
      (fun b hb => hC.low 1 le_rfl (by norm_num) _ hx b (by rw [hb1]; exact hb))
    obtain ⟨a0e, a1e⟩ := A_ext (g := gW p xs) (k := 1) (s := s) (N := p.a0 + p.n1) (N' := p.Wb0 + gb)
      (by have := hP.h1W; omega) (fun b hb _ => hC.high1 _ hx b hb)
    rw [e, a0e, a1e]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    have hi : i < 6 := by omega
    rw [if_neg h1, if_neg h1, if_neg h1, Nat.add_sub_cancel]
    obtain ⟨hbs, hlen, -, -, -⟩ := ordI p i
    have hbc := hP.hbc i hi
    have hcm := hP.hcm i hi
    have hTi := hT (i + 2) (by omega) (by omega)
    have e := PagesL3.stField_of (g := gW p xs) (k := i + 2) (s := s) (c := p.cs.getD i 0 + gb)
      (bs := p.bss.getD i 0) (beta := p.beta) (t := p.t) (x := xs.getD s 0)
      (fs := Pilot.NodesL.foldsAt p.TW p.w p.nW (p.cs.getD i 0) gb (p.srcs.getD i []))
      (d := fun j L => dgU p j (i + 2) L) hP.hN
      (fun L hL => by
        have e1 := laneW hP hx hTi (l := L) (by rw [hlen]; omega)
        rw [hbs] at e1
        exact e1)
      (fun j hj => fold_i hP hi hj hTi (hR (i + 2) (by omega) (by omega) j hj) hgb)
      (fun b hb => hC.low (i + 2) (by omega) (by omega) _ hx b (by rw [hbs]; exact hb))
    rw [e, show p.bss.getD i 0 + (p.cs.getD i 0 + gb) = p.Wb0 + gb by omega]
set_option maxHeartbeats 1000000 in
theorem chk_sound {p : ParamsU} (hP : PlanU p) (hS : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, SrcOK p k j)
    (hC : CntOK p) {w : ChkU} (hw : ChkOK p w) :
    ∀ s < 6, ∀ j < 2^p.h - 5,
      (laneE 96 j w.tlW : ℤ) - 2^89 ≤
        (Split.shortF (fun k i => (cU p (w.xs.getD s 0) k i : ℤ)) (p.Wb0 + w.gb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (cU p (w.xs.getD s 0) k i : ℤ)) (p.Wb0 + w.gb + 4 + j)).hi ≤
        (laneE 96 j w.thW : ℤ) - 2^89 := by
  have hT : ∀ k, 1 ≤ k → k ≤ 7 → ∀ L < lenU p k, totU p k L < 2^p.B :=
    fun k h1 h7 => tot_of hP (hS k h1 h7 0 hP.hJ1)
  have hR : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, RecK p k j :=
    fun k h1 h7 j hj => recK_of hP hj (hT k h1 h7) (hS k h1 h7 j hj)
  have hfit := hw.fit
  have hp2 : 0 < 2^p.h := Nat.two_pow_pos _
  have htop := hP.htop
  have hWb : p.Wb0 + w.gb + 2^p.h ≤ 2^24 := by omega
  have hgb : w.gb ≤ p.nW := by omega
  have hSt : PagesU5.StOK (gW p w.xs)
      (stG p.TW p.w p.nW p.a0 p.n1 p.beta p.t p.cs p.bss p.srcs1 p.srcs w.gb w.xs) (p.Wb0 + w.gb) := by
    unfold stG
    apply PagesL3.st0L_ok
    · intro k hk1 hk7 s hs
      rw [csG_getD _ _ _ hk1 hk7, bsG_getD _ _ hk1 hk7, foldsG_getD _ _ _ _ _ _ _ hk1 hk7]
      exact stK hP hC hT hR hgb (hw.sl s hs) hk1 hk7
    · intro k _ _ s hs
      exact PagesL4.A_lt (by omega) (fun b hb => cnt_le hP hC hT (hw.sl s hs) k (by omega))
  have hW : ∀ i < 6, ∀ j < p.t.J, Pilot.NodesU.fld (96 * 2^p.h) j
      (Pilot.NodesL.compWins p.TW p.w p.h p.nW w.gb (p.srcs.getD i [])) =
      packed 96 (2^p.h) (fun L => dgU p j (i + 2) (p.cs.getD i 0 + (w.gb + L))) := by
    intro i hi j hj
    have hlen := (hP.hsrc i hi).1
    have hcm := hP.hcm i hi
    obtain ⟨-, hlenU, -, -, -⟩ := ordI p i
    refine PagesL2.compWins_fld (d := fun j' L => dgU p j' (i + 2) (p.cs.getD i 0 + (w.gb + L))) ?_ ?_
      (by rw [hlen]; exact hj)
    · intro j' hj'
      rw [hlen] at hj'
      exact win_i hP hi hj' (hT (i + 2) (by omega) (by omega)) (hR (i + 2) (by omega) (by omega) j' hj') hfit
    · intro j' hj' L hL
      rw [hlen] at hj'
      have hl : p.cs.getD i 0 + (w.gb + L) < lenU p (i + 2) := by
        rw [hlenU]
        omega
      exact lt_of_lt_of_le (dgU_lt hP hj' (hT (i + 2) (by omega) (by omega) _ hl))
        (Nat.pow_le_pow_right (by norm_num) (by have := hP.hw; omega))
  have hF : ∀ i < 6, ∀ s < 6, ∀ L < 2^p.h,
      ((p.t.N * gW p w.xs (i + 2) (p.Wb0 + w.gb + L) s : ℕ) : ℤ) =
      LaneG.wval p.t.J (fun j => (p.t.kA j (w.xs.getD s 0)).toNat) (fun j => (-(p.t.kA j (w.xs.getD s 0))).toNat)
        (fun j => dgU p j (i + 2) (p.cs.getD i 0 + (w.gb + L)))
        (∑ j ∈ range p.t.J, (-(p.t.kA j (w.xs.getD s 0))).toNat * (p.t.biasA j * p.beta))
        (∑ j ∈ range p.t.J, (p.t.kA j (w.xs.getD s 0)).toNat * (p.t.biasA j * p.beta)) := by
    intro i hi s hs L hL
    obtain ⟨hbs, hlenU, -, -, -⟩ := ordI p i
    have hcm := hP.hcm i hi
    have hbc := hP.hbc i hi
    have hl : p.cs.getD i 0 + (w.gb + L) < lenU p (i + 2) := by
      rw [hlenU]
      omega
    have e := laneW hP (hw.sl s hs) (hT (i + 2) (by omega) (by omega)) hl
    rw [hbs, show p.bss.getD i 0 + (p.cs.getD i 0 + (w.gb + L)) = p.Wb0 + w.gb + L by omega] at e
    exact e
  have hD : ∀ i < 6, ∀ s < 6, ∀ L < 2^p.h, 6 * gW p w.xs (i + 2) (p.Wb0 + w.gb + L) s ≤ 2^33 :=
    fun i _ s hs L hL => cnt_le hP hC hT (hw.sl s hs) (i + 2) (by omega)
  have hcw := PagesL2.slice_win (h := p.h) (dd := p.dd) (beta := p.beta) (Wb := p.Wb0 + w.gb) (t := p.t)
    (xs := w.xs) (W := fun i => Pilot.NodesL.compWins p.TW p.w p.h p.nW w.gb (p.srcs.getD i []))
    (d := fun i j L => dgU p j (i + 2) (p.cs.getD i 0 + (w.gb + L))) (g := gW p w.xs) hP.hN hP.hJd hW hF hD
  have h1 : ∀ s < 6, ∀ L < 2^p.h, gW p w.xs 1 (p.Wb0 + w.gb + L) s = 0 :=
    fun s hs L _ => hC.high1 _ (hw.sl s hs) (p.Wb0 + w.gb + L) (by have := hP.h1W; omega)
  have hD' : ∀ s < 6, ∀ k L, L < 2^p.h → 6 * gW p w.xs k (p.Wb0 + w.gb + L) s ≤ 2^33 :=
    fun s hs k L hL => cnt_le hP hC hT (hw.sl s hs) k (by omega)
  have hc : Pilot.NodesU.checkGroup p.h (p.Wb0 + w.gb)
      (stG p.TW p.w p.nW p.a0 p.n1 p.beta p.t p.cs p.bss p.srcs1 p.srcs w.gb w.xs)
      (cwG p.TW p.w p.h p.dd p.beta p.nW p.t p.srcs w.gb w.xs) w.tlW w.thW = true := by
    have h := hw.ok
    rw [chkP_eq] at h
    exact h
  have H := PagesU6.checkGroup_sound (gW p w.xs) (h := p.h) (Wb := p.Wb0 + w.gb)
    (St := stG p.TW p.w p.nW p.a0 p.n1 p.beta p.t p.cs p.bss p.srcs1 p.srcs w.gb w.xs)
    (cw := cwG p.TW p.w p.h p.dd p.beta p.nW p.t p.srcs w.gb w.xs) (tlW := w.tlW) (thW := w.thW)
    hP.h3 hP.h16 hSt hcw h1 hD' hWb hc
  exact H
abbrev NodeU (p : ParamsU) (x ν : ℕ) : Prop :=
  PagesQ9.lane96 (p.tlW (PagesQ9.gOf p.P ν)) (ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν)) ≤
      (Split.shortF (fun k b => (cU p x k b : ℤ)) (PagesQ9.J p.P ν)).lo ∧
    (Split.shortF (fun k b => (cU p x k b : ℤ)) (PagesQ9.J p.P ν)).hi ≤
      PagesQ9.lane96 (p.thW (PagesQ9.gOf p.P ν)) (ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν))
theorem node_ok {p : ParamsU} {ws : List ChkU} (F : NdFactsU p ws)
    (hS : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, SrcOK p k j) (hC : CntOK p) {x ν : ℕ} (hx : x < p.t.nc)
    (hν : ν ≤ p.P.N) : NodeU p x ν := by
  have hP := F.plan
  obtain ⟨hg, hb, hj⟩ := PagesL4.node_lane_gen (h := 16) hP.hG hP.hst hP.hst5 hP.hcov hν
  have hstg : p.P.st * PagesQ9.gOf p.P ν ≤ ν := by
    have e1 : PagesQ9.gOf p.P ν ≤ ν / p.P.st := by
      unfold PagesQ9.gOf
      exact Nat.min_le_left _ _
    exact le_trans (Nat.mul_le_mul le_rfl e1) (Nat.mul_div_le ν p.P.st)
  have hcv : p.P.st * PagesQ9.gOf p.P ν ≤ PagesQ9.gBase p.P (PagesQ9.gOf p.P ν) +
      (ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν)) := by
    rw [Nat.add_sub_of_le hb]
    exact hstg
  obtain ⟨w, hwm, hwg, ⟨s, hs, hsx⟩, ho1, ho2⟩ := F.cover x hx _ hg _ hj hcv
  have hw := F.chks w hwm
  have hjw : ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν) - w.off < 2^p.h - 5 := by omega
  have hc := chk_sound hP hS hC hw s hs _ hjw
  rw [hw.tl _ hjw, hw.th _ hjw, hwg, hsx] at hc
  have hgb := hw.hgb
  rw [hwg] at hgb
  have hJ0 := hP.hJ0
  have e1 : w.off + (ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν) - w.off) =
      ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν) := by omega
  have e2 : p.Wb0 + w.gb + 4 + (ν - PagesQ9.gBase p.P (PagesQ9.gOf p.P ν) - w.off) = PagesQ9.J p.P ν := by
    unfold PagesQ9.J
    omega
  rw [e1, e2] at hc
  exact hc
theorem o3U {p : ParamsU} {ws : List ChkU} (F : NdFactsU p ws)
    (hS : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, SrcOK p k j) (hC : CntOK p) : NodeSoundU p := by
  unfold NodeSoundU PagesIfaceQ.O3box
  intro a ha hco i hi
  obtain ⟨x, hx, hxa⟩ := F.plan.ress a ha hco
  have h0 := (node_ok F hS hC hx (ν := i) (by omega)).1
  have h1 := (node_ok F hS hC hx (ν := i + 1) (by omega)).2
  have e : ∀ J, (Split.shortF (fun k b => ((cU p x k b : ℕ) : ℤ)) J).lo = (Node.shortBox p.q p.P.R p.M a J).lo ∧
      (Split.shortF (fun k b => ((cU p x k b : ℕ) : ℤ)) J).hi = (Node.shortBox p.q p.P.R p.M a J).hi := by
    intro J
    unfold cU
    rw [hxa]
    exact PagesL4.shortF_gq p.q p.P.R p.M a J
  rw [(e _).1] at h0
  rw [(e _).2] at h1
  exact ⟨h0, h1⟩
theorem lowCertU {p : ParamsU} {ws : List ChkU} {D : ℕ} (F : NdFactsU p ws)
    (hS : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p.t.J, SrcOK p k j) (hC : CntOK p) (hq : p.q ∈ LogShort.L25)
    (hR : 0 < p.P.R) (lc : LongCert p.q D) (h1 : PagesQ9.O1 p.P)
    (h2 : PagesIfaceQ.O2q p.q p.P D p.tlW p.thW) : LowCert p.q :=
  lowCert_of_o3 hq hR lc h1 h2 (o3U F hS hC)
end CutSound.BridgeUN
end
end
section
noncomputable section
namespace CutSound.UWord
open Finset CutSound.Word
theorem recT0_lt {TW : ℕ} (hTW : 0 < TW) (h128 : TW ≤ 128) (c T : ℕ) :
    Pilot.NodesU.recT TW 0 c T < 2^256 := by
  have h := PagesU3.recT_lt (nW := 0) hTW h128 c T
  rw [Nat.mul_zero, Nat.zero_add] at h
  exact h
theorem recC0_lt {w : ℕ} (hw : 0 < w) (h42 : 3 * w ≤ 128) (c m V : ℕ) :
    Pilot.NodesU.recC w 0 c m V < 2^768 := by
  have h := PagesU3.recC_lt (nW := 0) hw h42 c m V
  rw [Nat.mul_zero, Nat.zero_add] at h
  exact h
theorem fldLow_catW {A B a : ℕ} (xs : List ℕ) (hAB : A ≤ B) (ha : a < 2^A) :
    Pilot.NodesU.fld A 0 (Pilot.NodesU.catW B (a :: xs)) = a := by
  rw [PagesU1.fld_eq, PagesPKRec.laneE_div, PagesU1.catW_cons, Nat.shiftLeft_eq, Nat.mul_zero, pow_zero,
    Nat.div_one]
  have e : Pilot.NodesU.catW B xs * 2^B = Pilot.NodesU.catW B xs * 2^(B - A) * 2^A := by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hAB]
  rw [e, PagesU1.lmod_add_mul_right]
  exact Nat.mod_eq_of_lt ha
theorem fld256_catW {a : ℕ} (xs : List ℕ) (ha : a < 2^256) :
    Pilot.NodesU.fld 256 0 (Pilot.NodesU.catW 768 (a :: xs)) = a :=
  fldLow_catW (A := 256) (B := 768) xs (by norm_num) ha
theorem srcOK_oneT {p : BridgeU.ParamsU} (hP : BridgeU.PlanU p) {X V : ℕ} {xs : List ℕ}
    (hs : p.srcs1.getD 0 (0, 0, 0) = (0, X, 0))
    (hX : X = Pilot.NodesU.catW 768 (Pilot.NodesU.recT p.TW 0 p.n1 V :: xs))
    (hV : V = packed p.TW p.n1 (BridgeU.totU p 1)) (hlt : ∀ L < p.n1, BridgeU.totU p 1 L < 2^p.B) :
    BridgeU.SrcOK p 1 0 := by
  have hTW := hP.hTW
  have e1 : BridgeU.fldU p 1 0 = Pilot.NodesU.fld (p.TW * BridgeU.nWU p 1 + 256) 0 X := by
    unfold BridgeU.fldU
    rw [show BridgeU.srcU p 1 0 = (0, X, 0) from hs]
    try rfl
  have e0 : p.TW * BridgeU.nWU p 1 + 256 = 256 := by
    show p.TW * 0 + 256 = 256
    omega
  have e2 : BridgeU.recU p 1 0 V = Pilot.NodesU.recT p.TW 0 p.n1 V := by
    unfold BridgeU.recU
    rw [if_pos hP.hb0]
    try rfl
  refine ⟨V, ?_, fun _ => ⟨?_, hlt⟩, fun h => absurd hP.hb0 h⟩
  · rw [e1, e0, e2, hX]
    exact fld256_catW xs (recT0_lt (by omega) (by omega) _ _)
  · exact hV
theorem srcOK_oneC {p : BridgeU.ParamsU} {j X e V : ℕ} {xs : List ℕ}
    (hs : p.srcs1.getD j (0, 0, 0) = (1, X, e)) (hX : X = Pilot.NodesU.catW 768 xs)
    (hxs : ∀ x ∈ xs, x < 2^768) (he : e < xs.length)
    (hxe : xs.getD e 0 = Pilot.NodesU.recC p.w 0 p.n1 p.n1 V) (hb : p.t.biasA j ≠ 0)
    (hrep : ChainUW.Rep p.w p.n1 V (BridgeU.dU p j 1)) : BridgeU.SrcOK p 1 j := by
  have e1 : BridgeU.fldU p 1 j = Pilot.NodesU.fld (p.w * BridgeU.nWU p 1 + 768) e X := by
    unfold BridgeU.fldU
    rw [show BridgeU.srcU p 1 j = (1, X, e) from hs]
    try rfl
  have e0 : p.w * BridgeU.nWU p 1 + 768 = 768 := by
    show p.w * 0 + 768 = 768
    omega
  have e2 : BridgeU.recU p 1 j V = Pilot.NodesU.recC p.w 0 p.n1 p.n1 V := by
    unfold BridgeU.recU
    rw [if_neg hb]
    try rfl
  refine ⟨V, ?_, fun h => absurd h hb, fun _ => hrep⟩
  rw [e1, e0, e2, hX, PagesU1.fld_catW hxs he, hxe]
theorem rep_dU1 {p : BridgeU.ParamsU} [NeZero p.q] (hq : p.q ∣ LogShort.wheel)
    (hR : ClassQ.resB p.t p.q = true) {j K V : ℕ} (hK : p.n1 ≤ K)
    (h : ChainUW.Rep p.w K V
      (fun l => ULink.pj (ClassQ.chq p.t j) (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) (p.a0 + l))) :
    ChainUW.Rep p.w p.n1 V (BridgeU.dU p j 1) := by
  refine ChainUW.rep_congr (ChainUW.rep_mono hK h) fun L _ => ?_
  rw [ULink.dU_pj (k := 1) hq hR le_rfl (by norm_num)]
  rfl
def LaneZ (n : ℕ) (f : ℕ → ℕ) (a : ℕ → ℤ) : Prop := (∀ l, ((f l : ℕ) : ℤ) = a l) ∧ ∀ l, n ≤ l → f l = 0
def FacZ (n : ℕ) (f : ℕ → ℕ) (a : ℕ → ℤ) (L : ℕ) : Prop :=
  ∀ i ≤ L, (((if i < n then f i else 0 : ℕ)) : ℤ) = a i
theorem facZ_lane {n : ℕ} {f : ℕ → ℕ} {a : ℕ → ℤ} (h : LaneZ n f a) (L : ℕ) : FacZ n f a L := by
  intro i _
  by_cases hi : i < n
  · rw [if_pos hi]
    exact h.1 i
  · rw [if_neg hi, ← h.1 i, h.2 i (by omega)]
theorem facZ_lt {n L : ℕ} {f : ℕ → ℕ} {a : ℕ → ℤ} (hL : L < n) (h : ∀ i ≤ L, ((f i : ℕ) : ℤ) = a i) :
    FacZ n f a L := by
  intro i hi
  rw [if_pos (show i < n by omega)]
  exact h i hi
theorem conv_cast {n m L : ℕ} {f g : ℕ → ℕ} {a b : ℕ → ℤ} (hf : FacZ n f a L) (hg : FacZ m g b L) :
    ((CutSound.Word.conv n m f g L : ℕ) : ℤ) = ChainUW.cv a b L := by
  unfold CutSound.Word.conv ChainUW.cv
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v.1 + v.2 = L := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  rw [Nat.cast_mul, hf v.1 (by omega), hg v.2 (by omega)]
theorem lsT_lane {n : ℕ} {f : ℕ → ℕ} {a : ℕ → ℤ} (h : LaneZ n f a) :
    LaneZ (1 + n) (ChainT.lsT f) (ChainUW.lsZ a) := by
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · unfold ChainT.lsT ChainUW.lsZ
    by_cases h1 : 1 ≤ l
    · simp only [if_pos h1]
      exact h.1 _
    · simp only [if_neg h1, Nat.cast_zero]
  · unfold ChainT.lsT
    rw [if_pos (show 1 ≤ l by omega)]
    exact h.2 _ (by omega)
set_option maxHeartbeats 1000000 in
theorem tlink {I : ChainT.TIn} {m : ChainT.TLen} (hm : ChainUW.ULen m.m2 m.m3 m.m4 m.m5 m.m6 m.m7)
    {J : ChainBW.BIn} (l0 : LaneZ I.n0 I.f0 (J.u0 0)) (lw : LaneZ I.nw I.fw (J.uw 0))
    (lr : LaneZ I.nr I.fr (J.ur 0)) (la : LaneZ I.na I.fa (J.ua 0)) (lm : LaneZ I.nm I.fm (J.um 0)) :
    ∀ i < 6, ∀ L < [m.m2, m.m3, m.m4, m.m5, m.m6, m.m7].getD i 0,
      ((UBox.tlev I m (i + 2) L : ℕ) : ℤ) = UBox.lev 1 UBox.t1 J (i + 2) 0 L := by
  have t2 : ∀ L, ((ChainT.T2 I L : ℕ) : ℤ) = UBox.lv2 1 UBox.t1 J 0 L := by
    intro L
    show ((ChainT.T2 I L : ℕ) : ℤ) =
      UBox.tp 1 UBox.t1 J.u0 J.uw 0 L + ChainUW.lsZ (UBox.tp 1 UBox.t1 J.ur J.ur 0) L
    rw [UBox.tp1, UBox.tp1, ← UBox.cv_lsZ]
    unfold ChainT.T2
    rw [Nat.cast_add, conv_cast (facZ_lane l0 L) (facZ_lane lw L),
      conv_cast (facZ_lane lr L) (facZ_lane (lsT_lane lr) L)]
  have t3 : ∀ L < m.m3, ((ChainT.T3 I m L : ℕ) : ℤ) = UBox.tp 1 UBox.t1 (UBox.lv2 1 UBox.t1 J) J.um 0 L := by
    intro L hL
    have h32 := hm.o3
    show ((CutSound.Word.conv m.m2 I.nm (ChainT.T2 I) I.fm L : ℕ) : ℤ) = _
    rw [UBox.tp1]
    exact conv_cast (facZ_lt (by omega) fun i _ => t2 i) (facZ_lane lm L)
  have t4 : ∀ L < m.m4, ((ChainT.T4 I m L : ℕ) : ℤ) = UBox.lv4 1 UBox.t1 J 0 L := by
    intro L hL
    show ((CutSound.Word.conv m.m4 m.m4 (ChainT.T2 I) (ChainT.T2 I) L : ℕ) : ℤ) =
      UBox.tp 1 UBox.t1 (UBox.lv2 1 UBox.t1 J) (UBox.lv2 1 UBox.t1 J) 0 L
    rw [UBox.tp1]
    exact conv_cast (facZ_lt hL fun i _ => t2 i) (facZ_lt hL fun i _ => t2 i)
  have t5 : ∀ L < m.m5, ((ChainT.T5 I m L : ℕ) : ℤ) = UBox.lv5 1 UBox.t1 J 0 L := by
    intro L hL
    have h54 := hm.o5
    show ((CutSound.Word.conv m.m4 (1 + I.na) (ChainT.T4 I m) (ChainT.lsT I.fa) L : ℕ) : ℤ) =
      UBox.tp 1 UBox.t1 (UBox.lv4 1 UBox.t1 J) (ChainBW.lsB J.ua) 0 L
    rw [UBox.tp1]
    exact conv_cast (facZ_lt (by omega) fun i hi => t4 i (by omega)) (facZ_lane (lsT_lane la) L)
  have t6 : ∀ L < m.m6, ((ChainT.T6 I m L : ℕ) : ℤ) =
      UBox.tp 1 UBox.t1 (UBox.lv4 1 UBox.t1 J) (UBox.lv2 1 UBox.t1 J) 0 L := by
    intro L hL
    have h64 := hm.o6
    show ((CutSound.Word.conv m.m6 m.m6 (ChainT.T4 I m) (ChainT.T2 I) L : ℕ) : ℤ) = _
    rw [UBox.tp1]
    exact conv_cast (facZ_lt hL fun i hi => t4 i (by omega)) (facZ_lt hL fun i _ => t2 i)
  have t7 : ∀ L < m.m7, ((ChainT.T7 I m L : ℕ) : ℤ) =
      UBox.tp 1 UBox.t1 (UBox.lv5 1 UBox.t1 J) (UBox.lv2 1 UBox.t1 J) 0 L := by
    intro L hL
    have h75 := hm.o75
    show ((CutSound.Word.conv m.m7 m.m7 (ChainT.T5 I m) (ChainT.T2 I) L : ℕ) : ℤ) = _
    rw [UBox.tp1]
    exact conv_cast (facZ_lt hL fun i hi => t5 i (by omega)) (facZ_lt hL fun i _ => t2 i)
  intro i hi L hL
  interval_cases i
  · exact t2 L
  · exact t3 L hL
  · exact t4 L hL
  · exact t5 L hL
  · exact t6 L hL
  · exact t7 L hL
def totF {G : Type*} [Fintype G] (F : G → ℕ → ℕ) (a0 l : ℕ) : ℕ := ∑ x : G, F x (a0 + l)
theorem tot_slot0 {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (F : G → ℕ → ℕ) (a0 l : ℕ) :
    ChainLink.tot 1 (fun l s => ∑ x ∈ univ.filter (fun x : G => (ULink.slot0 G).sl x = s), F x (a0 + l)) l =
      totF F a0 l := by
  have e : univ.filter (fun x : G => (ULink.slot0 G).sl x = 0) = univ :=
    Finset.filter_true_of_mem fun y _ => rfl
  show ∑ s ∈ range 1, ∑ x ∈ univ.filter (fun x : G => (ULink.slot0 G).sl x = s), F x (a0 + l) =
    ∑ x : G, F x (a0 + l)
  rw [Finset.sum_range_one, e]
theorem laneZ_tot {p : BridgeU.ParamsU} [NeZero p.q] (hP : BridgeU.PlanU p) (hR : ClassQ.resB p.t p.q = true)
    {F : (ZMod p.q)ˣ → ℕ → ℕ} {n : ℕ} (hz : ∀ l, n ≤ l → ∀ x, F x (p.a0 + l) = 0) :
    LaneZ n (totF F p.a0) (fun l => ULink.pj (ULink.chiQ p 0 0) F (p.a0 + l)) := by
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · show ((totF F p.a0 l : ℕ) : ℤ) = ULink.pj (ULink.chiQ p 0 0) F (p.a0 + l)
    unfold totF ULink.pj
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show ULink.chiQ p 0 0 y = 1 from hP.hch0 _ (ClassQ.ix_spec hR y).1, one_mul]
  · unfold totF
    exact Finset.sum_eq_zero fun x _ => hz l hl x
def tIn (p : BridgeU.ParamsU) [NeZero p.q] : ChainT.TIn :=
  ⟨p.n1, p.n1 + 1, p.n1, p.n1, p.n1 + 1,
   totF (ChainLinkG.P0c (ClassQ.kq p.q) p.P.R Node.cap) p.a0,
   totF (ChainLinkG.Wc (ClassQ.kq p.q) p.P.R Node.cap) p.a0,
   totF (ChainLinkG.R1c (ClassQ.kq p.q) p.P.R Node.cap) p.a0,
   totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) p.a0,
   totF (ChainLinkG.Amc (ClassQ.kq p.q) p.P.R p.M Node.cap) p.a0⟩
theorem mulT_triv {p : BridgeU.ParamsU} [NeZero p.q] (hP : BridgeU.PlanU p) (hR : ClassQ.resB p.t p.q = true) :
    ULink.MulT 1 UBox.t1 (ULink.chiQ p 0) := by
  have h1 : ∀ u : (ZMod p.q)ˣ, ULink.chiQ p 0 0 u = 1 := fun u => hP.hch0 _ (ClassQ.ix_spec hR u).1
  intro c hc y z
  obtain rfl : c = 0 := by omega
  simp only [Finset.sum_range_one, h1, UBox.t1, mul_one]
theorem totU_totF {p : BridgeU.ParamsU} [NeZero p.q] (hP : BridgeU.PlanU p) (hq : p.q ∣ LogShort.wheel)
    (hR : ClassQ.resB p.t p.q = true) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (L : ℕ) :
    BridgeU.totU p k L =
      totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap k) (BridgeU.baseU p k) L := by
  have e1 := BridgeUN.dU_zero hP k L
  rw [ULink.dU_pj hq hR hk1 hk7] at e1
  have e2 : ULink.pj (ClassQ.chq p.t 0) (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap k)
      (BridgeU.baseU p k + L) =
      ((totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap k) (BridgeU.baseU p k) L : ℕ) : ℤ) := by
    unfold ULink.pj totF
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show ClassQ.chq p.t 0 y = 1 from hP.hch0 _ (ClassQ.ix_spec hR y).1, one_mul]
  rw [e2] at e1
  exact_mod_cast e1.symm
def TOutB (TW nW B : ℕ) (cs mk : List ℕ) (Tk : ℕ → ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ i < 6, Pilot.NodesU.fld (TW * nW + 256) i v =
      Pilot.NodesU.recT TW nW (cs.getD i 0) (packed TW (mk.getD i 0) (Tk (i + 2))) ∧
    ∀ l < mk.getD i 0, Tk (i + 2) l < 2^B
theorem tOutB_of {TW nW B : ℕ} {cs mk : List ℕ} {Tk : ℕ → ℕ → ℕ} {v : ℕ} (h : UBox.TOut TW nW B cs mk Tk v) :
    TOutB TW nW B cs mk Tk v := fun i hi =>
  ⟨(h i hi).1, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) ((h i hi).2 l hl)⟩
set_option maxHeartbeats 1000000 in
theorem srcOK_T {p : BridgeU.ParamsU} [NeZero p.q] (hP : BridgeU.PlanU p) (hq : p.q ∣ LogShort.wheel)
    (hR : ClassQ.resB p.t p.q = true) (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ULink.ub p.a0 (i + 2)) {m2 m3 m4 m5 m6 m7 : ℕ}
    (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) {X : ℕ} {cs : List ℕ}
    (hB : TOutB p.TW p.nW p.B cs [m2, m3, m4, m5, m6, m7] (UBox.tlev (tIn p) ⟨m2, m3, m4, m5, m6, m7⟩) X)
    (hcs : ∀ i < 6, cs.getD i 0 = p.cs.getD i 0)
    (hmk : ∀ i < 6, [m2, m3, m4, m5, m6, m7].getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, (p.srcs.getD i []).getD 0 (0, 0, 0) = (0, X, i)) :
    ∀ i < 6, BridgeU.SrcOK p (i + 2) 0 := by
  have Wn := OrdQD.owin_cov (κ := ClassQ.kq p.q) (M := p.M) hC
  have hL := ULink.levQ (p := p) (j0 := 0) (r := 1) (T := UBox.t1) hq hC ha0 (mulT_triv hP hR)
  have hT := tlink (I := tIn p) (m := ⟨m2, m3, m4, m5, m6, m7⟩) (J := ULink.oIQ p (ULink.chiQ p 0)) hm
    (laneZ_tot hP hR Wn.h0) (laneZ_tot hP hR Wn.hw) (laneZ_tot hP hR Wn.hr) (laneZ_tot hP hR Wn.ha)
    (laneZ_tot hP hR Wn.hm)
  intro i hi
  obtain ⟨hf, hpair⟩ := hB i hi
  obtain ⟨hbs', hlen, hc0, hnw, hsrcU⟩ := ULink.ordU p i
  have htot : ∀ L < p.ms.getD i 0,
      UBox.tlev (tIn p) ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2) L = BridgeU.totU p (i + 2) L := by
    intro L hLm
    have e1 := hT i hi L (by show L < [m2, m3, m4, m5, m6, m7].getD i 0; rw [hmk i hi]; exact hLm)
    rw [hL i hi 0 Nat.one_pos L] at e1
    try rw [Nat.add_zero] at e1
    have e2 := ULink.dU_pj (p := p) (j := 0) (k := i + 2) hq hR (by omega) (by omega) L
    rw [hbs', hbs i hi] at e2
    have e3 := BridgeUN.dU_zero hP (i + 2) L
    have e4 : ((UBox.tlev (tIn p) ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2) L : ℕ) : ℤ) =
        ((BridgeU.totU p (i + 2) L : ℕ) : ℤ) := by
      rw [e1, ← e3, e2]
    exact_mod_cast e4
  have e1 : BridgeU.fldU p (i + 2) 0 = Pilot.NodesU.fld (p.TW * p.nW + 256) i X := by
    unfold BridgeU.fldU
    rw [hsrcU 0, hsrc i hi, hnw]
    try rfl
  have e2 : BridgeU.recU p (i + 2) 0 (packed p.TW (p.ms.getD i 0) (BridgeU.totU p (i + 2))) =
      Pilot.NodesU.recT p.TW p.nW (p.cs.getD i 0) (packed p.TW (p.ms.getD i 0) (BridgeU.totU p (i + 2))) := by
    unfold BridgeU.recU
    rw [if_pos hP.hb0, hnw, hc0]
  refine ⟨packed p.TW (p.ms.getD i 0) (BridgeU.totU p (i + 2)), ?_, fun _ => ⟨?_, ?_⟩,
    fun h => absurd hP.hb0 h⟩
  · rw [e1, e2, hf, hcs i hi, hmk i hi,
      pack_congr p.TW (p.ms.getD i 0) (f := UBox.tlev (tIn p) ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2))
        (g := BridgeU.totU p (i + 2)) htot]
  · rw [hlen]
  · intro L hLm
    rw [hlen] at hLm
    rw [← htot L hLm]
    exact hpair L (by rw [hmk i hi]; exact hLm)
end CutSound.UWord
end
end
section
noncomputable section
namespace CutSound.UWordC
open Finset CutSound.Word
def ufw (w fs S : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := packed w S (fun l => packed fs 3 (fun r => g r l))
theorem phaseU {w fs S r : ℕ} (g : ℕ → ℕ → ℕ) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hr : r < 3)
    (hg : ∀ r' l, g r' l < 2 ^ fs) :
    Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs r (ufw w fs S g) = packed w S (g r) := by
  have hw : 0 < w := by omega
  have hYf : ∀ l < S, packed fs 3 (fun r' => g r' l) < 2 ^ w :=
    fun l _ => SegPSem.fit3 hw3 _ (fun r' _ => hg _ _)
  have hM : ∀ l < S, (fun _ : ℕ => (2 ^ fs - 1) * 2 ^ (fs * r)) l < 2 ^ w :=
    fun _ _ => PWordKind.mslot_lt hr hw3
  have hand : ufw w fs S g &&& packed w S (fun _ => (2 ^ fs - 1) * 2 ^ (fs * r)) =
      packed w S (fun l => g r l * 2 ^ (fs * r)) :=
    (word_and hw (fun l => packed fs 3 (fun r' => g r' l)) (fun _ => (2 ^ fs - 1) * 2 ^ (fs * r)) hYf hM).trans
      (pack_congr w S (fun l _ => PWordKind.field_and _ hr (fun r' _ => hg _ _)))
  have emask : Pilot.ones w S * Pilot.lowMask fs = packed w S (fun _ => 2 ^ fs - 1) := by
    rw [show Pilot.ones w S = ones w S from rfl, show Pilot.lowMask fs = lowMask fs from rfl,
      constant_eq w S _ hw, lowMask_eq]
  unfold Pilot.WordsP.phaseP
  rw [emask, PWordKind.shr_and, Nat.shiftLeft_eq, pack_scale w S (fun _ => 2 ^ fs - 1) (2 ^ (fs * r)), hand,
    ← pack_scale w S (g r) (2 ^ (fs * r)), Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem lsum1_sum : ∀ l : List ℕ, Pilot.WordsP.lsum1 l = l.sum
  | [] => rfl
  | [x] => by simp [Pilot.WordsP.lsum1]
  | x :: y :: l => by
    rw [show Pilot.WordsP.lsum1 (x :: y :: l) = x + Pilot.WordsP.lsum1 (y :: l) from rfl, lsum1_sum (y :: l)]
    try simp only [List.sum_cons]
theorem sum_packed {α : Type*} (w S : ℕ) (F : α → ℕ → ℕ) (gs : List α) :
    (gs.map (fun g => packed w S (F g))).sum = packed w S (fun l => (gs.map (fun g => F g l)).sum) := by
  induction gs with
  | nil => simp [packed, word]
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, ih, pack_add]
    simp only [List.map_cons, List.sum_cons]
theorem map_phase {w fs S r : ℕ} (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hr : r < 3) :
    ∀ gs : List (ℕ → ℕ → ℕ), (∀ g ∈ gs, ∀ r' l, g r' l < 2 ^ fs) →
      (gs.map (ufw w fs S)).map (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs r) =
        gs.map (fun g => packed w S (g r))
  | [], _ => rfl
  | g :: gs, hg => by
    simp only [List.map_cons]
    rw [phaseU g hw3 hfs hr (hg g List.mem_cons_self),
      map_phase hw3 hfs hr gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))]
def sg (gs : List (ℕ → ℕ → ℕ)) (r l : ℕ) : ℕ := (gs.map (fun g => g r l)).sum
theorem lsum_phase {w fs S r : ℕ} (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hr : r < 3) (gs : List (ℕ → ℕ → ℕ))
    (hg : ∀ g ∈ gs, ∀ r' l, g r' l < 2 ^ fs) :
    Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs r)) =
      packed w S (sg gs r) := by
  rw [lsum1_sum, map_phase hw3 hfs hr gs hg, sum_packed w S (fun g => g r) gs]
  try rfl
def zA (n : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℤ := if i < n then ((a i : ℕ) : ℤ) else 0
theorem rep_packed {w K n : ℕ} (hn : n ≤ K) (f : ℕ → ℕ) : ChainUW.Rep w K (packed w n f) (zA n f) := by
  unfold ChainUW.Rep
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : ((packed w n f : ℕ) : ℤ) = Signed.gword ((2:ℤ) ^ w) (n + e) (zA n f) := by
    unfold packed word Signed.gword zA
    rw [Finset.sum_range_add, Nat.cast_sum]
    have z : ∑ x ∈ range e, (if n + x < n then ((f (n + x) : ℕ) : ℤ) else 0) * ((2:ℤ) ^ w) ^ (n + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), zero_mul]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_range.mp hi)]
    push_cast
    try ring
  rw [h1]
  try exact Int.ModEq.refl _
theorem rep_sub {w K e1 e2 : ℕ} {a b : ℕ → ℤ} (h : e2 ≤ e1) (ha : ChainUW.Rep w K e1 a)
    (hb : ChainUW.Rep w K e2 b) : ChainUW.Rep w K (e1 - e2) (fun L => a L - b L) := by
  unfold ChainUW.Rep at *
  rw [Nat.cast_sub h, ChainUW.gword_sub]
  exact Int.ModEq.sub ha hb
def kArr (S lm k : ℕ) (a : ℕ → ℕ → ℕ) : ℕ → ℤ :=
  match k with
  | 0 => zA S (a 0)
  | 1 => fun L => zA S (a 0) L + (zA S (a 1) L + zA S (a 1) L) +
      (ChainUW.lsZ (zA S (a 2)) L + ChainUW.lsZ (zA S (a 2)) L)
  | 2 => fun L => zA S (a 1) L + zA S (a 2) L
  | 3 => fun L => zA S (a 0) L + zA S (a 1) L + zA S (a 2) L
  | _ => fun L => zA S (a 0) L + zA S (a 1) L + zA lm (a 2) L +
      ChainUW.lsZ (fun L' => zA S (a 2) L' - zA lm (a 2) L') L
set_option maxHeartbeats 1000000 in
theorem kindU {w fs S lm K k : ℕ} (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hSK : S ≤ K) (hlm : lm ≤ S) (hk : k < 5)
    (gs : List (ℕ → ℕ → ℕ)) (hg : ∀ g ∈ gs, ∀ r' l, g r' l < 2 ^ fs) (hfit : ∀ l < S, sg gs 2 l < 2 ^ w) :
    ChainUW.Rep w K (Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k (gs.map (ufw w fs S)))
      (kArr S lm k (sg gs)) := by
  have p0 := lsum_phase (S := S) hw3 hfs (show 0 < 3 by norm_num) gs hg
  have p1 := lsum_phase (S := S) hw3 hfs (show 1 < 3 by norm_num) gs hg
  have p2 := lsum_phase (S := S) hw3 hfs (show 2 < 3 by norm_num) gs hg
  have r0 := rep_packed (w := w) hSK (sg gs 0)
  have r1 := rep_packed (w := w) hSK (sg gs 1)
  have r2 := rep_packed (w := w) hSK (sg gs 2)
  interval_cases k
  · show ChainUW.Rep w K (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
      (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) (zA S (sg gs 0))
    rw [p0]
    exact r0
  · show ChainUW.Rep w K
      (Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       q0 + 2 * q1 + 2 * (q2 <<< w)) (kArr S lm 1 (sg gs))
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2, two_mul, two_mul]
    exact ChainUW.rep_add (ChainUW.rep_add r0 (ChainUW.rep_add r1 r1))
      (ChainUW.rep_add (ChainUW.rep_shl r2) (ChainUW.rep_shl r2))
  · show ChainUW.Rep w K
      (Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 => q1 + q2) (kArr S lm 2 (sg gs))
    rw [PWordKind.nS, PWordKind.nS, p1, p2]
    exact ChainUW.rep_add r1 r2
  · show ChainUW.Rep w K
      (Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       q0 + q1 + q2) (kArr S lm 3 (sg gs))
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2]
    exact ChainUW.rep_add (ChainUW.rep_add r0 r1) r2
  · show ChainUW.Rep w K
      (Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       q0 + q1 + (q2 &&& Pilot.lowMask (w * lm)) + ((q2 - (q2 &&& Pilot.lowMask (w * lm))) <<< w))
      (kArr S lm 4 (sg gs))
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2]
    have hmask : Pilot.lowMask (w * lm) = ChainT.lmk w lm := by
      unfold ChainT.lmk Pilot.lowMask
      rw [Nat.mul_comm w lm]
    have hlow : packed w S (sg gs 2) &&& Pilot.lowMask (w * lm) = packed w lm (sg gs 2) := by
      rw [hmask]
      exact ChainT.trunc_low w S lm (sg gs 2) hlm (fun i hi => hfit i (by omega))
    have rlow : ChainUW.Rep w K (packed w S (sg gs 2) &&& Pilot.lowMask (w * lm)) (zA lm (sg gs 2)) := by
      rw [hlow]
      exact rep_packed (le_trans hlm hSK) (sg gs 2)
    exact ChainUW.rep_add (ChainUW.rep_add (ChainUW.rep_add r0 r1) rlow)
      (ChainUW.rep_shl (rep_sub Nat.and_le_left r2 rlow))
theorem charU_rep {K w fs S lm k : ℕ} {Ps Ns : List ℕ} {a b : ℕ → ℤ} (hNs : Ns ≠ [])
    (hP : ChainUW.Rep w K (Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k Ps) a)
    (hN : ChainUW.Rep w K (Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k Ns) b)
    (hNlt : Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k Ns < 2 ^ (w * K)) :
    ChainUW.Rep w K (Pilot.WordsP.charU K w fs S lm k Ps Ns) (fun l => a l - b l) := by
  obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_ne_nil hNs
  have e : Pilot.WordsP.charU K w fs S lm k Ps (n :: ns) =
      ((Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k Ps + 2 ^ (w * K)) -
        Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k (n :: ns)) &&& (2 ^ (w * K) - 1) := by
    unfold Pilot.WordsP.charU
    simp only [PWordKind.nS, Pilot.lowMask, Nat.one_shiftLeft]
    try rfl
  rw [e]
  exact ChainBW.rep_and rfl rfl (ChainUW.rep_subp rfl hNlt hP hN)
end CutSound.UWordC
end
end
section
noncomputable section
namespace CutSound.UWordF
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg
def gU (D : ℕ → ℕ) (lo hi a0 r l : ℕ) : ℕ := PArr.winF D lo hi a0 (3 * l + r)
theorem nlQ_ge (h : ℕ) : 2 ^ h + 2 ≤ 3 * nlQ h := by
  unfold nlQ
  omega
theorem segU_shift {q R cap h j0 a0 s rho S w fs a : ℕ} (hsr : j0 = 3 * a0 + 3 * s + rho) (hrho : rho < 3)
    (hS : j0 + (2 ^ h - 1) ≤ 3 * a0 + 3 * S) :
    triW h w fs rho (bcnt q R cap h j0) a * 2 ^ (w * s) =
      UWordC.ufw w fs S (gU (fcntQ q R cap a) j0 (j0 + (2 ^ h - 1)) a0) := by
  have hn := nlQ_ge h
  have c1 : ∀ i, i < s + nlQ h →
      (if s ≤ i then packed fs 3 (fun r => gB h (bcnt q R cap h j0) rho a (3 * (i - s) + r)) else 0) =
        packed fs 3 (fun r => gU (fcntQ q R cap a) j0 (j0 + (2 ^ h - 1)) a0 r i) := by
    intro i _
    by_cases hi : s ≤ i
    · rw [if_pos hi]
      apply pack_congr
      intro r _
      unfold gB bcnt gU PArr.winF
      by_cases hw : j0 ≤ 3 * a0 + (3 * i + r) ∧ 3 * a0 + (3 * i + r) < j0 + (2 ^ h - 1)
      · rw [if_pos hw, if_pos (show rho ≤ 3 * (i - s) + r ∧ 3 * (i - s) + r - rho < 2 ^ h by omega),
          if_pos (show 3 * (i - s) + r - rho < 2 ^ h - 1 by omega),
          show j0 + (3 * (i - s) + r - rho) = 3 * a0 + (3 * i + r) by omega]
      · rw [if_neg hw]
        by_cases hg : rho ≤ 3 * (i - s) + r ∧ 3 * (i - s) + r - rho < 2 ^ h
        · rw [if_pos hg, if_neg (show ¬ (3 * (i - s) + r - rho < 2 ^ h - 1) by omega)]
        · rw [if_neg hg]
    · rw [if_neg hi]
      symm
      apply packed_zero_of
      intro r _
      unfold gU PArr.winF
      rw [if_neg (show ¬ (j0 ≤ 3 * a0 + (3 * i + r) ∧ 3 * a0 + (3 * i + r) < j0 + (2 ^ h - 1)) by omega)]
  have c2 : ∀ i, s + nlQ h ≤ i →
      packed fs 3 (fun r => gU (fcntQ q R cap a) j0 (j0 + (2 ^ h - 1)) a0 r i) = 0 := by
    intro i hi
    apply packed_zero_of
    intro r _
    unfold gU PArr.winF
    rw [if_neg (show ¬ (j0 ≤ 3 * a0 + (3 * i + r) ∧ 3 * a0 + (3 * i + r) < j0 + (2 ^ h - 1)) by omega)]
  have c3 : ∀ i, S ≤ i →
      packed fs 3 (fun r => gU (fcntQ q R cap a) j0 (j0 + (2 ^ h - 1)) a0 r i) = 0 := by
    intro i hi
    apply packed_zero_of
    intro r _
    unfold gU PArr.winF
    rw [if_neg (show ¬ (j0 ≤ 3 * a0 + (3 * i + r) ∧ 3 * a0 + (3 * i + r) < j0 + (2 ^ h - 1)) by omega)]
  unfold triW UWordC.ufw
  rw [packed_shift w (nlQ h) s, pack_congr w (s + nlQ h) c1]
  rcases le_total (s + nlQ h) S with hle | hle
  · exact (SegPSem.packed_trunc w hle _ (fun k hk _ => c2 k hk)).symm
  · exact SegPSem.packed_trunc w hle _ (fun k hk _ => c3 k hk)
section Segs
variable {α : Type*}
theorem leavesP_cons (a0 pre L j h v : ℕ) (hl vs : List ℕ) :
    Pilot.WordsP.leavesP a0 pre L j (h :: hl) (v :: vs) =
      ((j - 3 * a0) / 3, (v >>> (Pilot.SegP.nl h * pre)) &&& Pilot.lowMask (Pilot.SegP.nl h * L)) ::
        Pilot.WordsP.leavesP a0 pre L (j + (1 <<< h) - 1) hl vs := rfl
theorem leavesP_len (a0 pre L : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesP a0 pre L j (sl.map hh) (sl.map vv)).length = sl.length
  | [], _ => rfl
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesP_cons, List.length_cons, List.length_cons,
      leavesP_len a0 pre L hh vv r]
theorem leavesP_ge (a0 pre L : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ) (y : ℕ × ℕ),
    y ∈ Pilot.WordsP.leavesP a0 pre L j (sl.map hh) (sl.map vv) → (j - 3 * a0) / 3 ≤ y.1
  | [], j, y, hy => by
    have e : Pilot.WordsP.leavesP a0 pre L j (([] : List α).map hh) (([] : List α).map vv) = [] := rfl
    rw [e] at hy
    simp at hy
  | x :: r, j, y, hy => by
    rw [List.map_cons, List.map_cons, leavesP_cons, List.mem_cons] at hy
    rcases hy with hy | hy
    · subst hy
      exact le_refl _
    · have ih := leavesP_ge a0 pre L hh vv r (j + (1 <<< hh x) - 1) y hy
      rw [Nat.one_shiftLeft] at ih
      have hp := Nat.two_pow_pos (hh x)
      omega
theorem leavesP_pw (a0 pre L : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesP a0 pre L j (sl.map hh) (sl.map vv)).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesP_cons]
    refine List.Pairwise.cons ?_ (leavesP_pw a0 pre L hh vv r _)
    intro y hy
    have ih := leavesP_ge a0 pre L hh vv r (j + (1 <<< hh x) - 1) y hy
    rw [Nat.one_shiftLeft] at ih
    have hp := Nat.two_pow_pos (hh x)
    show (j - 3 * a0) / 3 ≤ y.1
    omega
theorem fineU_cval (hh jj vv : α → ℕ) {q R cap a0 pre w fs S a : ℕ} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, (vv x >>> (Pilot.SegP.nl (hh x) * pre)) &&& Pilot.lowMask (Pilot.SegP.nl (hh x) * w) =
        triW (hh x) w fs (Nat.mod (jj x - 3 * a0) 3) (bcnt q R cap (hh x) (jj x)) a) →
      3 * a0 ≤ j → endJ hh j sl ≤ 3 * a0 + 3 * S →
      PWordCat.cval w (Pilot.WordsP.leavesP a0 pre w j (sl.map hh) (sl.map vv)) =
        UWordC.ufw w fs S (gU (fcntQ q R cap a) j (endJ hh j sl) a0)
  | [], j, _, _, _, _ => by
    show 0 = UWordC.ufw w fs S (gU (fcntQ q R cap a) j j a0)
    symm
    unfold UWordC.ufw
    apply packed_zero_of
    intro l _
    apply packed_zero_of
    intro r _
    unfold gU PArr.winF
    rw [if_neg (show ¬ (j ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < j) by omega)]
  | x :: rest, j, hc, hP, ha, hS => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    have hPr : ∀ y ∈ rest, (vv y >>> (Pilot.SegP.nl (hh y) * pre)) &&& Pilot.lowMask (Pilot.SegP.nl (hh y) * w) =
        triW (hh y) w fs (Nat.mod (jj y - 3 * a0) 3) (bcnt q R cap (hh y) (jj y)) a :=
      fun y hy => hP y (List.mem_cons_of_mem _ hy)
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at hS
    rw [e2] at hc'
    have hge := endJ_ge hh (j + (2 ^ hh x - 1)) rest
    have ih := fineU_cval hh jj vv rest (j + (2 ^ hh x - 1)) hc' hPr (by omega) hS
    have hmod : Nat.mod (j - 3 * a0) 3 + 3 * ((j - 3 * a0) / 3) = j - 3 * a0 := Nat.mod_add_div _ 3
    have hmlt : Nat.mod (j - 3 * a0) 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [List.map_cons, List.map_cons, leavesP_cons, cval_cons, endJ_cons, e2, ih, hPx,
      segU_shift (q := q) (R := R) (cap := cap) (h := hh x) (j0 := j) (a0 := a0) (s := (j - 3 * a0) / 3)
        (S := S) (w := w) (fs := fs) (a := a) (by omega) hmlt (by omega)]
    unfold UWordC.ufw
    rw [pack_add]
    apply pack_congr
    intro l _
    rw [pack_add]
    apply pack_congr
    intro r _
    exact PWordT.winF_add (fcntQ q R cap a) a0 (by omega) hge (3 * l + r)
theorem fineU_word (hh jj vv : α → ℕ) {q R cap a0 pre w fs S K a : ℕ} (sl : List α) (j : ℕ)
    (hc : contig hh jj j sl = true)
    (hP : ∀ x ∈ sl, (vv x >>> (Pilot.SegP.nl (hh x) * pre)) &&& Pilot.lowMask (Pilot.SegP.nl (hh x) * w) =
      triW (hh x) w fs (Nat.mod (jj x - 3 * a0) 3) (bcnt q R cap (hh x) (jj x)) a)
    (ha : 3 * a0 ≤ j) (hS : endJ hh j sl ≤ 3 * a0 + 3 * S) (hK : sl.length ≤ 2 ^ K) :
    Pilot.WordsP.catS w K (Pilot.WordsP.leavesP a0 pre w j (sl.map hh) (sl.map vv)) =
      UWordC.ufw w fs S (gU (fcntQ q R cap a) j (endJ hh j sl) a0) := by
  rw [PWordCat.catS_val w K _ (leavesP_pw a0 pre w hh vv sl j)
    (by rw [leavesP_len a0 pre w hh vv sl j]; exact hK)]
  exact fineU_cval hh jj vv sl j hc hP ha hS
theorem fineTU_cval (hh jj vv : α → ℕ) {q R cap a0 lw ft N : ℕ} {us : List ℕ} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, (vv x >>> (Pilot.SegP.nl (hh x) * lw)) &&& Pilot.lowMask ((1 <<< hh x) * ft) =
        tslW (hh x) ft us (bcnt q R cap (hh x) (jj x))) → 3 * a0 ≤ j →
      endJ hh j sl ≤ 3 * a0 + N →
      PWordCat.cval ft (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)) =
        packed ft N (PArr.winF (PArr.dT q R cap us) j (endJ hh j sl) a0)
  | [], j, _, _, _, _ => by
    have hz : ∀ p, p < N → PArr.winF (PArr.dT q R cap us) j j a0 p = 0 := fun p _ => by
      unfold PArr.winF
      rw [if_neg (show ¬ (j ≤ 3 * a0 + p ∧ 3 * a0 + p < j) by omega)]
    show 0 = packed ft N (PArr.winF (PArr.dT q R cap us) j j a0)
    rw [packed_zero_of ft N _ hz]
  | x :: rest, j, hc, hP, ha, hS => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    have hPr : ∀ y ∈ rest, (vv y >>> (Pilot.SegP.nl (hh y) * lw)) &&& Pilot.lowMask ((1 <<< hh y) * ft) =
        tslW (hh y) ft us (bcnt q R cap (hh y) (jj y)) := fun y hy => hP y (List.mem_cons_of_mem _ hy)
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at hS
    rw [e2] at hc'
    have hge := endJ_ge hh (j + (2 ^ hh x - 1)) rest
    have ih := fineTU_cval hh jj vv rest (j + (2 ^ hh x - 1)) hc' hPr (by omega) hS
    rw [List.map_cons, List.map_cons, PWordT.leavesT_cons, cval_cons, endJ_cons, e2, ih, hPx,
      PWordT.tsl_shift (q := q) (R := R) (cap := cap) (ft := ft) us (show j = 3 * a0 + (j - 3 * a0) by omega)
        (show j + (2 ^ hh x - 1) ≤ 3 * a0 + N by omega), pack_add]
    apply pack_congr
    intro p _
    exact PWordT.winF_add (PArr.dT q R cap us) a0 (by omega) hge p
theorem fineTU_word (hh jj vv : α → ℕ) {q R cap a0 lw ft N K : ℕ} {us : List ℕ} (sl : List α) (j : ℕ)
    (hc : contig hh jj j sl = true)
    (hP : ∀ x ∈ sl, (vv x >>> (Pilot.SegP.nl (hh x) * lw)) &&& Pilot.lowMask ((1 <<< hh x) * ft) =
      tslW (hh x) ft us (bcnt q R cap (hh x) (jj x)))
    (ha : 3 * a0 ≤ j) (hS : endJ hh j sl ≤ 3 * a0 + N) (hK : sl.length ≤ 2 ^ K) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)) =
      packed ft N (PArr.winF (PArr.dT q R cap us) j (endJ hh j sl) a0) := by
  rw [PWordCat.catS_val ft K _ (PWordT.leavesT_pw a0 lw ft hh vv sl j)
    (by rw [PWordT.leavesT_len a0 lw ft hh vv sl j]; exact hK)]
  exact fineTU_cval hh jj vv sl j hc hP ha hS
theorem win128 (hh jj : α → ℕ) {q R cap : ℕ} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, ∀ a < q, ∀ i < 2 ^ hh x, bcnt q R cap (hh x) (jj x) a i < 128) →
      ∀ J, j ≤ J → J < endJ hh j sl → ∀ a < q, fcntQ q R cap a J < 128
  | [], j, _, _, J, h1, h2 => by
    have e : endJ hh j ([] : List α) = j := rfl
    omega
  | x :: rest, j, hc, hP, J, h1, h2 => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at h2
    rw [e2] at hc'
    by_cases hj : J < j + (2 ^ hh x - 1)
    · intro a ha
      have hi : J - j < 2 ^ hh x - 1 := by omega
      have e : fcntQ q R cap a J = bcnt q R cap (hh x) j a (J - j) := by
        unfold bcnt
        rw [if_pos hi, show j + (J - j) = J by omega]
      rw [e]
      exact hPx a ha (J - j) (by omega)
    · exact win128 hh jj rest (j + (2 ^ hh x - 1)) hc' (fun y hy => hP y (List.mem_cons_of_mem _ hy)) J
        (by omega) h2
end Segs
theorem dT_lt {q R cap ft J : ℕ} {us : List ℕ} (hus : ∀ a ∈ us, a < q) (hlen : us.length * 127 < 2 ^ ft)
    (hc : ∀ a < q, fcntQ q R cap a J < 128) : PArr.dT q R cap us J < 2 ^ ft := by
  have hb := PWordT.lsum_le (fun a => fcntQ q R cap a J) 127 us (fun a ha => by
    have := hc a (hus a ha)
    omega)
  unfold PArr.dT
  omega
theorem getD_mem : ∀ (l : List ℕ) (c : ℕ), c < l.length → l.getD c 0 ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: r, 0, _ => by
    rw [List.getD_cons_zero]
    exact List.mem_cons_self
  | a :: r, c + 1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem r c (by simp only [List.length_cons] at h; omega))
section Glue
variable {α : Type*}
structure FineU (hh jj vv : α → ℕ) (q R3 cap a0 lo hi n K w fs ft : ℕ) (us : List ℕ) (segs : List α)
    (hl ls : List ℕ) : Prop where
  cls : ∀ x ∈ segs, ∀ c < us.length, (vv x >>> (Pilot.SegP.nl (hh x) * (w * c))) &&&
      Pilot.lowMask (Pilot.SegP.nl (hh x) * w) =
    triW (hh x) w fs (Nat.mod (jj x - 3 * a0) 3) (bcnt q R3 cap (hh x) (jj x)) (us.getD c 0)
  tsl : ∀ x ∈ segs, (vv x >>> (Pilot.SegP.nl (hh x) * (w * us.length))) &&& Pilot.lowMask ((1 <<< hh x) * ft) =
    tslW (hh x) ft us (bcnt q R3 cap (hh x) (jj x))
  c128 : ∀ x ∈ segs, ∀ a < q, ∀ i < 2 ^ hh x, bcnt q R3 cap (hh x) (jj x) a i < 128
  hc : contig hh jj lo segs = true
  hend : endJ hh lo segs = hi
  len : segs.length ≤ 2 ^ K
  ha : 3 * a0 ≤ lo
  hS : hi ≤ 3 * a0 + 3 * n
  ehl : hl = segs.map hh
  els : ls = segs.map vv
variable {hh jj vv : α → ℕ} {q R3 cap a0 lo hi n K w fs ft : ℕ} {us : List ℕ} {segs : List α} {hl ls : List ℕ}
theorem fineU_of (C : FineU hh jj vv q R3 cap a0 lo hi n K w fs ft us segs hl ls) {c pre : ℕ}
    (hc : c < us.length) (hpre : w * c = pre) :
    Pilot.WordsP.catS w K (Pilot.WordsP.leavesP a0 pre w lo hl ls) =
      UWordC.ufw w fs n (gU (fcntQ q R3 cap (us.getD c 0)) lo hi a0) := by
  subst hpre
  rw [C.ehl, C.els]
  have H := fineU_word hh jj vv (q := q) (R := R3) (cap := cap) (S := n) (K := K) (a := us.getD c 0) segs lo C.hc
    (fun x hx => C.cls x hx c hc) C.ha (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H
theorem fineTU_of (C : FineU hh jj vv q R3 cap a0 lo hi n K w fs ft us segs hl ls) {lw : ℕ}
    (hlw : w * us.length = lw) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls) =
      packed ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  subst hlw
  rw [C.ehl, C.els]
  have H := fineTU_word hh jj vv (q := q) (R := R3) (cap := cap) (a0 := a0) (N := 3 * n) (K := K) (us := us) segs
    lo C.hc C.tsl C.ha (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H
theorem fitTU_of (C : FineU hh jj vv q R3 cap a0 lo hi n K w fs ft us segs hl ls) (hus : ∀ a ∈ us, a < q)
    (hlen : us.length * 127 < 2 ^ ft) :
    Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  intro p _
  unfold PArr.winF
  split_ifs with hw
  · exact dT_lt hus hlen (win128 hh jj segs lo C.hc C.c128 _ hw.1 (by rw [C.hend]; exact hw.2))
  · exact Nat.two_pow_pos _
theorem cnt128_of (C : FineU hh jj vv q R3 cap a0 lo hi n K w fs ft us segs hl ls) (hus : ∀ a ∈ us, a < q)
    {c : ℕ} (hc : c < us.length) {J : ℕ} (h1 : lo ≤ J) (h2 : J < hi) :
    fcntQ q R3 cap (us.getD c 0) J < 128 :=
  win128 hh jj segs lo C.hc C.c128 J h1 (by rw [C.hend]; exact h2) _ (hus _ (getD_mem us c hc))
end Glue
def gC (q R3 cap lo hi a0 : ℕ) (us : List ℕ) (x : ℕ) : ℕ → ℕ → ℕ := gU (fcntQ q R3 cap (us.getD x 0)) lo hi a0
def fC (w fs n q R3 cap lo hi a0 : ℕ) (us : List ℕ) (x : ℕ) : ℕ := UWordC.ufw w fs n (gC q R3 cap lo hi a0 us x)
def sgnB (t : Pilot.NodesL.Tab) (j : ℕ) (P N : List ℕ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun x => decide (t.chA j x = (if x ∈ P then 1 else 0) - (if x ∈ N then 1 else 0))) &&
    decide P.Nodup && decide N.Nodup && P.all (fun x => decide (x < t.nc)) && N.all (fun x => decide (x < t.nc))
theorem sgnB_spec {t : Pilot.NodesL.Tab} {j : ℕ} {P N : List ℕ} (h : sgnB t j P N = true) :
    (∀ x < t.nc, t.chA j x = (if x ∈ P then 1 else 0) - (if x ∈ N then 1 else 0)) ∧ P.Nodup ∧ N.Nodup ∧
      (∀ x ∈ P, x < t.nc) ∧ (∀ x ∈ N, x < t.nc) := by
  unfold sgnB at h
  simp only [Bool.and_eq_true, ClassQ.allBelow_iff, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem len_le {P : List ℕ} {n : ℕ} (hP : P.Nodup) (hPn : ∀ x ∈ P, x < n) : P.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hP]
  calc P.toFinset.card ≤ (range n).card := Finset.card_le_card (by
        intro x hx
        exact Finset.mem_range.mpr (hPn x (List.mem_toFinset.mp hx)))
    _ = n := Finset.card_range n
theorem sum_sign {n : ℕ} {P : List ℕ} (hP : P.Nodup) (hPn : ∀ x ∈ P, x < n) (v : ℕ → ℤ) :
    ∑ x ∈ range n, (if x ∈ P then v x else 0) = (P.map v).sum := by
  rw [← List.sum_toFinset v hP, ← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨hPn x h, h⟩⟩
theorem sg_map (g : ℕ → ℕ → ℕ → ℕ) (r L : ℕ) : ∀ P : List ℕ,
    UWordC.sg (P.map g) r L = (P.map (fun x => g x r L)).sum
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, List.map_cons, List.sum_cons, ← sg_map g r L rest]
    rfl
theorem cast_sum_map (f : ℕ → ℕ) : ∀ l : List ℕ,
    (((l.map f).sum : ℕ) : ℤ) = (l.map (fun x => ((f x : ℕ) : ℤ))).sum
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, cast_sum_map f rest]
theorem map_fC (w fs n q R3 cap lo hi a0 : ℕ) (us : List ℕ) : ∀ P : List ℕ,
    P.map (fC w fs n q R3 cap lo hi a0 us) = (P.map (gC q R3 cap lo hi a0 us)).map (UWordC.ufw w fs n)
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, List.map_cons, List.map_cons, map_fC w fs n q R3 cap lo hi a0 us rest]
    try rfl
def kZ (lm k : ℕ) (u0 u1 u2 : ℕ → ℤ) (L : ℕ) : ℤ :=
  match k with
  | 0 => u0 L
  | 1 => u0 L + 2 * u1 L + 2 * (if 1 ≤ L then u2 (L - 1) else 0)
  | 2 => u1 L + u2 L
  | 3 => u0 L + u1 L + u2 L
  | _ => u0 L + u1 L + (if L < lm then u2 L else 0) + (if lm + 1 ≤ L then u2 (L - 1) else 0)
theorem kArr_kZ {S lm k : ℕ} (hlm : lm ≤ S) (hk : k < 5) (a : ℕ → ℕ → ℕ) (L : ℕ) :
    UWordC.kArr S lm k a L = kZ lm k (UWordC.zA S (a 0)) (UWordC.zA S (a 1)) (UWordC.zA S (a 2)) L := by
  interval_cases k
  · rfl
  · show UWordC.zA S (a 0) L + (UWordC.zA S (a 1) L + UWordC.zA S (a 1) L) +
        (ChainUW.lsZ (UWordC.zA S (a 2)) L + ChainUW.lsZ (UWordC.zA S (a 2)) L) =
      UWordC.zA S (a 0) L + 2 * UWordC.zA S (a 1) L + 2 * (if 1 ≤ L then UWordC.zA S (a 2) (L - 1) else 0)
    unfold ChainUW.lsZ
    ring
  · rfl
  · rfl
  · show UWordC.zA S (a 0) L + UWordC.zA S (a 1) L + UWordC.zA lm (a 2) L +
        ChainUW.lsZ (fun L' => UWordC.zA S (a 2) L' - UWordC.zA lm (a 2) L') L =
      UWordC.zA S (a 0) L + UWordC.zA S (a 1) L + (if L < lm then UWordC.zA S (a 2) L else 0) +
        (if lm + 1 ≤ L then UWordC.zA S (a 2) (L - 1) else 0)
    unfold ChainUW.lsZ UWordC.zA
    by_cases c1 : L < S <;> by_cases c2 : L < lm <;> by_cases c3 : 1 ≤ L <;> by_cases c4 : lm + 1 ≤ L <;>
      by_cases c5 : L - 1 < S <;> by_cases c6 : L - 1 < lm <;>
      simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte] <;> first | omega | ring1
theorem kZ_sub {lm k : ℕ} (hk : k < 5) {u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℕ → ℤ}
    (h0 : ∀ L, w0 L = u0 L - v0 L) (h1 : ∀ L, w1 L = u1 L - v1 L) (h2 : ∀ L, w2 L = u2 L - v2 L) (L : ℕ) :
    kZ lm k u0 u1 u2 L - kZ lm k v0 v1 v2 L = kZ lm k w0 w1 w2 L := by
  interval_cases k
  · show u0 L - v0 L = w0 L
    rw [h0]
  · show u0 L + 2 * u1 L + 2 * (if 1 ≤ L then u2 (L - 1) else 0) -
        (v0 L + 2 * v1 L + 2 * (if 1 ≤ L then v2 (L - 1) else 0)) =
      w0 L + 2 * w1 L + 2 * (if 1 ≤ L then w2 (L - 1) else 0)
    rw [h0, h1, h2]
    split_ifs <;> ring
  · show u1 L + u2 L - (v1 L + v2 L) = w1 L + w2 L
    rw [h1, h2]
    ring
  · show u0 L + u1 L + u2 L - (v0 L + v1 L + v2 L) = w0 L + w1 L + w2 L
    rw [h0, h1, h2]
    ring
  · show u0 L + u1 L + (if L < lm then u2 L else 0) + (if lm + 1 ≤ L then u2 (L - 1) else 0) -
        (v0 L + v1 L + (if L < lm then v2 L else 0) + (if lm + 1 ≤ L then v2 (L - 1) else 0)) =
      w0 L + w1 L + (if L < lm then w2 L else 0) + (if lm + 1 ≤ L then w2 (L - 1) else 0)
    rw [h0, h1, h2, h2]
    split_ifs <;> ring
section GenK
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
def phU (c : G → ℤ) (κ : ℕ → G) (R B a0 r L : ℕ) : ℤ := ULink.pj c (PairTree.Pa κ R B r) (a0 + L)
theorem pj_lin3 (c : G → ℤ) (K F0 F1 F2 : G → ℕ → ℕ) (b b0 b1 b2 : ℕ) (x0 x1 x2 : ℤ)
    (h : ∀ y, ((K y b : ℕ) : ℤ) = x0 * F0 y b0 + x1 * F1 y b1 + x2 * F2 y b2) :
    ULink.pj c K b = x0 * ULink.pj c F0 b0 + x1 * ULink.pj c F1 b1 + x2 * ULink.pj c F2 b2 := by
  unfold ULink.pj
  have e : ∀ y, c y * ((K y b : ℕ) : ℤ) =
      x0 * (c y * (F0 y b0 : ℤ)) + x1 * (c y * (F1 y b1 : ℤ)) + x2 * (c y * (F2 y b2 : ℤ)) := by
    intro y
    rw [h y]
    ring
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
theorem pj_p0 (c : G → ℤ) (κ : ℕ → G) (R B a0 lm L : ℕ) :
    ULink.pj c (ChainLinkG.P0c κ R B) (a0 + L) =
      kZ lm 0 (phU c κ R B a0 0) (phU c κ R B a0 1) (phU c κ R B a0 2) L := rfl
theorem pj_wc (c : G → ℤ) (κ : ℕ → G) {R B a0 : ℕ} (lm : ℕ) (ha0 : 1 ≤ a0)
    (hz : ∀ y, PairTree.Pa κ R B 2 y (a0 - 1) = 0) (L : ℕ) :
    ULink.pj c (ChainLinkG.Wc κ R B) (a0 + L) =
      kZ lm 1 (phU c κ R B a0 0) (phU c κ R B a0 1) (phU c κ R B a0 2) L := by
  show _ = phU c κ R B a0 0 L + 2 * phU c κ R B a0 1 L + 2 * (if 1 ≤ L then phU c κ R B a0 2 (L - 1) else 0)
  unfold phU
  rw [pj_lin3 c (ChainLinkG.Wc κ R B) (PairTree.Pa κ R B 0) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2)
    (a0 + L) (a0 + L) (a0 + L) (a0 + (L - 1)) 1 2 (if 1 ≤ L then 2 else 0) ?_]
  · split_ifs <;> ring
  · intro y
    show ((PairTree.Pa κ R B 0 y (a0 + L) + 2 * PairTree.Pa κ R B 1 y (a0 + L) +
        2 * PairTree.lshift (PairTree.Pa κ R B 2) y (a0 + L) : ℕ) : ℤ) = _
    unfold PairTree.lshift
    rw [if_pos (show 1 ≤ a0 + L by omega)]
    by_cases hL : 1 ≤ L
    · rw [if_pos hL, show a0 + L - 1 = a0 + (L - 1) by omega]
      (try push_cast) <;> ring
    · rw [if_neg hL, show a0 + L - 1 = a0 - 1 by omega, hz y]
      (try push_cast) <;> ring
theorem pj_r1 (c : G → ℤ) (κ : ℕ → G) (R B a0 lm L : ℕ) :
    ULink.pj c (ChainLinkG.R1c κ R B) (a0 + L) =
      kZ lm 2 (phU c κ R B a0 0) (phU c κ R B a0 1) (phU c κ R B a0 2) L := by
  show _ = phU c κ R B a0 1 L + phU c κ R B a0 2 L
  unfold phU
  rw [pj_lin3 c (ChainLinkG.R1c κ R B) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2) (PairTree.Pa κ R B 0)
    (a0 + L) (a0 + L) (a0 + L) (a0 + L) 1 1 0 (fun y => by
      show ((PairTree.Pa κ R B 1 y (a0 + L) + PairTree.Pa κ R B 2 y (a0 + L) : ℕ) : ℤ) = _
      (try push_cast) <;> ring)]
  ring
theorem pj_fk1 (c : G → ℤ) (κ : ℕ → G) (R M B a0 lm L : ℕ) :
    ULink.pj c (ChainLinkG.Fk κ R M B 1) (a0 + L) =
      kZ lm 3 (phU c κ R B a0 0) (phU c κ R B a0 1) (phU c κ R B a0 2) L := by
  show _ = phU c κ R B a0 0 L + phU c κ R B a0 1 L + phU c κ R B a0 2 L
  unfold phU
  rw [pj_lin3 c (ChainLinkG.Fk κ R M B 1) (PairTree.Pa κ R B 0) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2)
    (a0 + L) (a0 + L) (a0 + L) (a0 + L) 1 1 1 (fun y => by
      rw [PArr.fk1_pa κ R M B y (a0 + L)]
      (try push_cast) <;> ring)]
  ring
theorem pj_amc (c : G → ℤ) (κ : ℕ → G) {R M B a0 lm : ℕ} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M) (hhi : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2)) (L : ℕ) :
    ULink.pj c (ChainLinkG.Amc κ R M B) (a0 + L) =
      kZ lm 4 (phU c κ R B a0 0) (phU c κ R B a0 1) (phU c κ R B a0 2) L := by
  show _ = phU c κ R B a0 0 L + phU c κ R B a0 1 L + (if L < lm then phU c κ R B a0 2 L else 0) +
    (if lm + 1 ≤ L then phU c κ R B a0 2 (L - 1) else 0)
  unfold phU
  by_cases h1 : L < lm
  · rw [if_pos h1, if_neg (show ¬ (lm + 1 ≤ L) by omega),
      pj_lin3 c (ChainLinkG.Amc κ R M B) (PairTree.Pa κ R B 0) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2)
        (a0 + L) (a0 + L) (a0 + L) (a0 + L) 1 1 1 (fun y => by
          rw [PArr.amc_pa κ hR0 hlo hhi y (a0 + L), if_pos (show a0 + L < a0 + lm by omega),
            if_neg (show ¬ (a0 + lm + 1 ≤ a0 + L) by omega)]
          (try push_cast) <;> ring)]
    ring
  · by_cases h2 : lm + 1 ≤ L
    · rw [if_neg h1, if_pos h2,
        pj_lin3 c (ChainLinkG.Amc κ R M B) (PairTree.Pa κ R B 0) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2)
          (a0 + L) (a0 + L) (a0 + L) (a0 + (L - 1)) 1 1 1 (fun y => by
            rw [PArr.amc_pa κ hR0 hlo hhi y (a0 + L), if_neg (show ¬ (a0 + L < a0 + lm) by omega),
              if_pos (show a0 + lm + 1 ≤ a0 + L by omega), show a0 + L - 1 = a0 + (L - 1) by omega]
            (try push_cast) <;> ring)]
      ring
    · rw [if_neg h1, if_neg h2,
        pj_lin3 c (ChainLinkG.Amc κ R M B) (PairTree.Pa κ R B 0) (PairTree.Pa κ R B 1) (PairTree.Pa κ R B 2)
          (a0 + L) (a0 + L) (a0 + L) (a0 + L) 1 1 0 (fun y => by
            rw [PArr.amc_pa κ hR0 hlo hhi y (a0 + L), if_neg (show ¬ (a0 + L < a0 + lm) by omega),
              if_neg (show ¬ (a0 + lm + 1 ≤ a0 + L) by omega)]
            (try push_cast) <;> ring)]
      ring
end GenK
theorem kindS_kindOf {w fs S lm k : ℕ} (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hk : k < 5) (gs : List (ℕ → ℕ → ℕ))
    (hg : ∀ g ∈ gs, ∀ r' l, g r' l < 2 ^ fs) :
    Pilot.WordsP.kindS w S (Pilot.lowMask fs) fs lm k (gs.map (UWordC.ufw w fs S)) =
      Pilot.WordsP.kindOf w lm k (packed w S (UWordC.sg gs 0)) (packed w S (UWordC.sg gs 1))
        (packed w S (UWordC.sg gs 2)) := by
  have p0 := UWordC.lsum_phase (S := S) hw3 hfs (show 0 < 3 by norm_num) gs hg
  have p1 := UWordC.lsum_phase (S := S) hw3 hfs (show 1 < 3 by norm_num) gs hg
  have p2 := UWordC.lsum_phase (S := S) hw3 hfs (show 2 < 3 by norm_num) gs hg
  interval_cases k
  · exact p0
  · show Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) (fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       Pilot.WordsP.kindOf w lm 1 q0 q1 q2) = _
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2]
  · show Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) (fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 => q1 + q2) = _
    rw [PWordKind.nS, PWordKind.nS, p1, p2]
    try rfl
  · show Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) (fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       Pilot.WordsP.kindOf w lm 3 q0 q1 q2) = _
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2]
  · show Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 0))) (fun q0 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 1))) fun q1 =>
       Pilot.natStrict (Pilot.WordsP.lsum1 ((gs.map (UWordC.ufw w fs S)).map
        (Pilot.WordsP.phaseP w S (Pilot.lowMask fs) fs 2))) fun q2 =>
       Pilot.WordsP.kindOf w lm 4 q0 q1 q2) = _
    rw [PWordKind.nS, PWordKind.nS, PWordKind.nS, p0, p1, p2]
theorem kindOf_le {L lm k : ℕ} (hk : k < 5) (p0 p1 p2 : ℕ) :
    Pilot.WordsP.kindOf L lm k p0 p1 p2 ≤ p0 + 2 * p1 + 2 * p2 + 2 * (p2 * 2 ^ L) := by
  interval_cases k
  · show p0 ≤ _
    omega
  · show p0 + 2 * p1 + 2 * (p2 <<< L) ≤ _
    rw [Nat.shiftLeft_eq]
    omega
  · show p1 + p2 ≤ _
    omega
  · show p0 + p1 + p2 ≤ _
    omega
  · show p0 + p1 + (p2 &&& Pilot.lowMask (L * lm)) + ((p2 - (p2 &&& Pilot.lowMask (L * lm))) <<< L) ≤ _
    rw [Nat.shiftLeft_eq]
    have h1 : p2 &&& Pilot.lowMask (L * lm) ≤ p2 := Nat.and_le_left
    have h2 : (p2 - (p2 &&& Pilot.lowMask (L * lm))) * 2 ^ L ≤ p2 * 2 ^ L :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
theorem kind_lt {w S K : ℕ} (hw : 3 ≤ w) (hSK : S + 2 ≤ K) {X0 X1 X2 : ℕ} (h0 : X0 < 2 ^ (w * S))
    (h1 : X1 < 2 ^ (w * S)) (h2 : X2 < 2 ^ (w * S)) :
    X0 + 2 * X1 + 2 * X2 + 2 * (X2 * 2 ^ w) < 2 ^ (w * K) := by
  have hB : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hB8 : 8 ≤ 2 ^ w := by
    have e : (2:ℕ) ^ 3 = 8 := by norm_num
    omega
  have h2' : X2 + 1 ≤ 2 ^ (w * S) := h2
  have hXB := Nat.mul_le_mul_right (2 ^ w) h2'
  rw [Nat.add_mul, Nat.one_mul] at hXB
  have hw1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hA : 2 ^ (w * S) * 1 ≤ 2 ^ (w * S) * 2 ^ w := Nat.mul_le_mul_left _ hw1
  have hm : w * S + w + w ≤ w * K := by
    have h := Nat.mul_le_mul_left w hSK
    rw [Nat.mul_add, Nat.mul_two] at h
    omega
  have hT : 2 ^ (w * S) * 2 ^ w * 2 ^ w ≤ 2 ^ (w * K) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hm
  have h8 : 2 ^ (w * S) * 2 ^ w * 8 ≤ 2 ^ (w * S) * 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ hB8
  omega
section Link
variable {q : ℕ} [NeZero q]
theorem rowQ_res {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {x : ℕ} (hx : x < t.nc) :
    S1CntQ.rowQ q (ClassQ.kq q (t.res.getD x 0)) = S1DigQ.rowI q (t.res.getD x 0) := by
  obtain ⟨hlt, hco, -⟩ := (ClassQ.resB_spec hR).2 x hx
  show S1DigQ.rowI q ((ClassQ.kq q (t.res.getD x 0) : (ZMod q)ˣ) : ZMod q).val = S1DigQ.rowI q (t.res.getD x 0)
  rw [ClassQ.kq_val hco, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
theorem pa_win (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R B lo hi a0 : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B)
    (hlo1 : 1 ≤ lo) (hlo : Edge.ideal (3 * R) lo ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {r : ℕ} (hr : r < 3)
    (u : (ZMod q)ˣ) (l : ℕ) :
    PairTree.Pa (ClassQ.kq q) R B r u (a0 + l) =
      gU (fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q u)) lo hi a0 r l := by
  unfold gU PArr.winF
  by_cases hw : lo ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < hi
  · rw [if_pos hw, S1CntQ.pa_fcnt hq hq2 hR0 hB hr u (show 1 ≤ 3 * (a0 + l) + r by omega),
      show 3 * (a0 + l) + r = 3 * a0 + (3 * l + r) by omega]
  · rw [if_neg hw]
    exact PArr.pa_zero_win hR0 hlo hhi hr (by omega) u
theorem gU_pa {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (hq : q ∣ LogShort.wheel)
    (hq2 : Nat.mod q 2 = 1) {us : List ℕ} (hus : ∀ x < t.nc, S1DigQ.rowI q (t.res.getD x 0) = us.getD x 0)
    {R B lo hi a0 : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) (hlo1 : 1 ≤ lo) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {x : ℕ} (hx : x < t.nc) {r : ℕ} (hr : r < 3) (l : ℕ) :
    gC q (3 * R) (B + 1) lo hi a0 us x r l =
      PairTree.Pa (ClassQ.kq q) R B r (ClassQ.kq q (t.res.getD x 0)) (a0 + l) := by
  rw [pa_win hq hq2 hR0 hB hlo1 hlo hhi hr, rowQ_res hR hx, hus x hx]
  rfl
theorem pj_split {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {j : ℕ} {P N : List ℕ}
    (hS : sgnB t j P N = true) (F : (ZMod q)ˣ → ℕ → ℕ) (b : ℕ) :
    ULink.pj (ClassQ.chq t j) F b =
      (P.map (fun x => ((F (ClassQ.kq q (t.res.getD x 0)) b : ℕ) : ℤ))).sum -
        (N.map (fun x => ((F (ClassQ.kq q (t.res.getD x 0)) b : ℕ) : ℤ))).sum := by
  obtain ⟨hs, hPd, hNd, hPn, hNn⟩ := sgnB_spec hS
  unfold ULink.pj
  rw [ULink.sum_units hR]
  have e : ∀ x ∈ range t.nc, ClassQ.chq t j (ClassQ.kq q (t.res.getD x 0)) *
      ((F (ClassQ.kq q (t.res.getD x 0)) b : ℕ) : ℤ) =
      (if x ∈ P then ((F (ClassQ.kq q (t.res.getD x 0)) b : ℕ) : ℤ) else 0) -
        (if x ∈ N then ((F (ClassQ.kq q (t.res.getD x 0)) b : ℕ) : ℤ) else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold ClassQ.chq
    rw [ClassQ.ix_res hR hx', hs x hx']
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_sign hPd hPn, sum_sign hNd hNn]
theorem phase_pj {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (hq : q ∣ LogShort.wheel)
    (hq2 : Nat.mod q 2 = 1) {us : List ℕ} (hus : ∀ x < t.nc, S1DigQ.rowI q (t.res.getD x 0) = us.getD x 0)
    {R B lo hi a0 n : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) (hlo1 : 1 ≤ lo) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) (hC : OrdQD.Cov R B a0 n) {j : ℕ} {P N : List ℕ}
    (hS : sgnB t j P N = true) {r : ℕ} (hr : r < 3) (L : ℕ) :
    UWordC.zA n (UWordC.sg (P.map (gC q (3 * R) (B + 1) lo hi a0 us)) r) L -
      UWordC.zA n (UWordC.sg (N.map (gC q (3 * R) (B + 1) lo hi a0 us)) r) L =
      ULink.pj (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B r) (a0 + L) := by
  obtain ⟨-, -, -, hPn, hNn⟩ := sgnB_spec hS
  unfold UWordC.zA
  by_cases hL : L < n
  · have eP : P.map (fun x => ((gC q (3 * R) (B + 1) lo hi a0 us x r L : ℕ) : ℤ)) =
        P.map (fun x => ((PairTree.Pa (ClassQ.kq q) R B r (ClassQ.kq q (t.res.getD x 0)) (a0 + L) : ℕ) : ℤ)) :=
      List.map_congr_left (fun x hx =>
        congrArg (fun v : ℕ => (v : ℤ)) (gU_pa hR hq hq2 hus hR0 hB hlo1 hlo hhi (hPn x hx) hr L))
    have eN : N.map (fun x => ((gC q (3 * R) (B + 1) lo hi a0 us x r L : ℕ) : ℤ)) =
        N.map (fun x => ((PairTree.Pa (ClassQ.kq q) R B r (ClassQ.kq q (t.res.getD x 0)) (a0 + L) : ℕ) : ℤ)) :=
      List.map_congr_left (fun x hx =>
        congrArg (fun v : ℕ => (v : ℤ)) (gU_pa hR hq hq2 hus hR0 hB hlo1 hlo hhi (hNn x hx) hr L))
    rw [if_pos hL, if_pos hL, pj_split hR hS, sg_map, sg_map, cast_sum_map, cast_sum_map, eP, eN]
  · rw [if_neg hL, if_neg hL, sub_zero]
    symm
    exact ULink.pj_zero (fun y => OrdQD.pa_out hC r (Or.inr (by omega)) y)
theorem repK {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (hq : q ∣ LogShort.wheel)
    (hq2 : Nat.mod q 2 = 1) {us : List ℕ} (hus : ∀ x < t.nc, S1DigQ.rowI q (t.res.getD x 0) = us.getD x 0)
    {R B lo hi a0 n lm w fs K R3 cap : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) (hlo1 : 1 ≤ lo)
    (hlo : Edge.ideal (3 * R) lo ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) (hC : OrdQD.Cov R B a0 n)
    (hlm : lm ≤ n) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hnK : n + 2 ≤ K) (h128 : 128 ≤ 2 ^ fs)
    (hncw : t.nc * 128 ≤ 2 ^ w) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    (hc128 : ∀ x < t.nc, ∀ J, lo ≤ J → J < hi → fcntQ q R3 cap (us.getD x 0) J < 128)
    {j : ℕ} {P N : List ℕ} (hS : sgnB t j P N = true) (hN : N ≠ []) {k : ℕ} (hk : k < 5) :
    ChainUW.Rep w K (Pilot.WordsP.charU K w fs n lm k (P.map (fC w fs n q R3 cap lo hi a0 us))
        (N.map (fC w fs n q R3 cap lo hi a0 us)))
      (fun L => kZ lm k (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 0) (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 1)
        (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 2) L) := by
  subst hR3 hcap
  obtain ⟨-, hPd, hNd, hPn, hNn⟩ := sgnB_spec hS
  have hPl : P.length ≤ t.nc := len_le hPd hPn
  have hNl : N.length ≤ t.nc := len_le hNd hNn
  have hw : 3 ≤ w := by omega
  have hdig : ∀ x < t.nc, ∀ r l, gC q (3 * R) (B + 1) lo hi a0 us x r l ≤ 127 := by
    intro x hx r l
    unfold gC gU PArr.winF
    split_ifs with hwin
    · have := hc128 x hx _ hwin.1 hwin.2
      omega
    · omega
  have hg : ∀ (Q : List ℕ), (∀ x ∈ Q, x < t.nc) →
      ∀ g ∈ Q.map (gC q (3 * R) (B + 1) lo hi a0 us), ∀ r' l, g r' l < 2 ^ fs := by
    intro Q hQ g hgm r' l
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hgm
    have := hdig x (hQ x hx) r' l
    omega
  have hfit : ∀ (Q : List ℕ), (∀ x ∈ Q, x < t.nc) → Q.length ≤ t.nc →
      ∀ r, ∀ l < n, UWordC.sg (Q.map (gC q (3 * R) (B + 1) lo hi a0 us)) r l < 2 ^ w := by
    intro Q hQ hQl r l _
    rw [sg_map]
    have hb := PWordT.lsum_le (fun x => gC q (3 * R) (B + 1) lo hi a0 us x r l) 127 Q
      (fun x hx => hdig x (hQ x hx) r l)
    have hp := Nat.two_pow_pos w
    omega
  have kP := UWordC.kindU (K := K) (lm := lm) (k := k) hw3 hfs (show n ≤ K by omega) hlm hk
    (P.map (gC q (3 * R) (B + 1) lo hi a0 us)) (hg P hPn) (hfit P hPn hPl 2)
  have kN := UWordC.kindU (K := K) (lm := lm) (k := k) hw3 hfs (show n ≤ K by omega) hlm hk
    (N.map (gC q (3 * R) (B + 1) lo hi a0 us)) (hg N hNn) (hfit N hNn hNl 2)
  have hNe : (N.map (gC q (3 * R) (B + 1) lo hi a0 us)).map (UWordC.ufw w fs n) ≠ [] := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hN
    simp
  have hlt : Pilot.WordsP.kindS w n (Pilot.lowMask fs) fs lm k
      ((N.map (gC q (3 * R) (B + 1) lo hi a0 us)).map (UWordC.ufw w fs n)) < 2 ^ (w * K) := by
    rw [kindS_kindOf hw3 hfs hk _ (hg N hNn)]
    exact lt_of_le_of_lt (kindOf_le hk _ _ _)
      (kind_lt hw hnK (packed_lt w n _ (hfit N hNn hNl 0)) (packed_lt w n _ (hfit N hNn hNl 1))
        (packed_lt w n _ (hfit N hNn hNl 2)))
  have hc := UWordC.charU_rep hNe kP kN hlt
  rw [map_fC, map_fC]
  refine ChainUW.rep_congr hc (fun L _ => ?_)
  rw [kArr_kZ hlm hk, kArr_kZ hlm hk]
  have hCov := hC
  exact kZ_sub hk
    (fun L => (phase_pj hR hq hq2 hus hR0 hB hlo1 hlo hhi hCov hS (show 0 < 3 by norm_num) L).symm)
    (fun L => (phase_pj hR hq hq2 hus hR0 hB hlo1 hlo hhi hCov hS (show 1 < 3 by norm_num) L).symm)
    (fun L => (phase_pj hR hq hq2 hus hR0 hB hlo1 hlo hhi hCov hS (show 2 < 3 by norm_num) L).symm) L
end Link
def cwr (K w fs S lm : ℕ) (Ps Ns : List ℕ) : Pilot.Check95.WR :=
  ⟨Pilot.WordsP.charU K w fs S lm 0 Ps Ns, Pilot.WordsP.charU K w fs S lm 1 Ps Ns,
   Pilot.WordsP.charU K w fs S lm 2 Ps Ns, Pilot.WordsP.charU K w fs S lm 3 Ps Ns,
   Pilot.WordsP.charU K w fs S lm 4 Ps Ns⟩
def RepC5 (q : ℕ) [NeZero q] (t : Pilot.NodesL.Tab) (R M B a0 w K : ℕ) (V : Pilot.Check95.WR) (j : ℕ) : Prop :=
  ChainUW.Rep w K V.P0 (fun L => ULink.pj (ClassQ.chq t j) (ChainLinkG.P0c (ClassQ.kq q) R B) (a0 + L)) ∧
  ChainUW.Rep w K V.W (fun L => ULink.pj (ClassQ.chq t j) (ChainLinkG.Wc (ClassQ.kq q) R B) (a0 + L)) ∧
  ChainUW.Rep w K V.R1 (fun L => ULink.pj (ClassQ.chq t j) (ChainLinkG.R1c (ClassQ.kq q) R B) (a0 + L)) ∧
  ChainUW.Rep w K V.A (fun L => ULink.pj (ClassQ.chq t j) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (a0 + L)) ∧
  ChainUW.Rep w K V.Am (fun L => ULink.pj (ClassQ.chq t j) (ChainLinkG.Amc (ClassQ.kq q) R M B) (a0 + L))
theorem repC5 {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (hq : q ∣ LogShort.wheel)
    (hq2 : Nat.mod q 2 = 1) {us : List ℕ} (hus : ∀ x < t.nc, S1DigQ.rowI q (t.res.getD x 0) = us.getD x 0)
    {R M B a0 n lm p0 rt lo hi R3 cap w fs K : ℕ} (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi)
    (hR3 : 3 * R = R3) (hcap : B + 1 = cap) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hnK : n + 2 ≤ K)
    (h128 : 128 ≤ 2 ^ fs) (hncw : t.nc * 128 ≤ 2 ^ w)
    (hc128 : ∀ x < t.nc, ∀ J, lo ≤ J → J < hi → fcntQ q R3 cap (us.getD x 0) J < 128)
    {j : ℕ} {P N : List ℕ} (hS : sgnB t j P N = true) (hN : N ≠ []) :
    RepC5 q t R M B a0 w K (cwr K w fs n lm (P.map (fC w fs n q R3 cap lo hi a0 us))
      (N.map (fC w fs n q R3 cap lo hi a0 us))) j := by
  have cov := WC.cov
  have hloM := WC.mlo
  have hhiM := WC.mhi
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  have hz : ∀ y : (ZMod q)ˣ, PairTree.Pa (ClassQ.kq q) R B 2 y (a0 - 1) = 0 :=
    fun y => OrdQD.pa_out cov 2 (Or.inl (by omega)) y
  have rk : ∀ k, k < 5 → ChainUW.Rep w K (Pilot.WordsP.charU K w fs n lm k
      (P.map (fC w fs n q R3 cap lo hi a0 us)) (N.map (fC w fs n q R3 cap lo hi a0 us)))
      (fun L => kZ lm k (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 0) (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 1)
        (phU (ClassQ.chq t j) (ClassQ.kq q) R B a0 2) L) :=
    fun k hk => repK hR hq hq2 hus R0 B1 (by omega) elo ehi cov lmn hw3 hfs hnK h128 hncw hR3 hcap hc128 hS hN hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ChainUW.rep_congr (rk 0 (by norm_num)) (fun L _ => (pj_p0 _ _ R B a0 lm L).symm)
  · exact ChainUW.rep_congr (rk 1 (by norm_num)) (fun L _ => (pj_wc _ _ lm a01 hz L).symm)
  · exact ChainUW.rep_congr (rk 2 (by norm_num)) (fun L _ => (pj_r1 _ _ R B a0 lm L).symm)
  · exact ChainUW.rep_congr (rk 3 (by norm_num)) (fun L _ => (pj_fk1 _ _ R M B a0 lm L).symm)
  · exact ChainUW.rep_congr (rk 4 (by norm_num)) (fun L _ => (pj_amc _ _ R0 hloM hhiM L).symm)
def FWL (F : ℕ → ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | v :: vs, c :: cs => v = F c ∧ FWL F vs cs
  | _, _ => False
theorem fwl_map (F : ℕ → ℕ) : ∀ (vs cs : List ℕ), FWL F vs cs → vs = cs.map F
  | [], [], _ => rfl
  | v :: vs, c :: cs, h => by
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, h1, fwl_map F vs cs h2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
theorem repW {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {R M B a0 w K fs S lm j : ℕ} {F : ℕ → ℕ}
    {P N Ps Ns : List ℕ} {V : Pilot.Check95.WR}
    (h : RepC5 q t R M B a0 w K (cwr K w fs S lm (P.map F) (N.map F)) j)
    (hV : V = cwr K w fs S lm Ps Ns) (hP : FWL F Ps P) (hN : FWL F Ns N) : RepC5 q t R M B a0 w K V j := by
  obtain rfl := fwl_map F Ps P hP
  obtain rfl := fwl_map F Ns N hN
  subst hV
  exact h
def twr (f n lm FT : ℕ) : Pilot.Check95.WR :=
  ⟨Pilot.Words9.kind f n lm 0 FT, Pilot.Words9.kind f n lm 1 FT, Pilot.Words9.kind f n lm 2 FT,
   Pilot.Words9.kind f n lm 3 FT, Pilot.Words9.kind f n lm 4 FT⟩
theorem tWords {p : BridgeU.ParamsU} [NeZero p.q] (hR : ClassQ.resB p.t p.q = true) {us : List ℕ}
    (hp : ((List.range p.t.nc).map (fun x => S1DigQ.rowI p.q (p.t.res.getD x 0))).Perm us)
    (hq : p.q ∣ LogShort.wheel) (hq2 : Nat.mod p.q 2 = 1) {lm p0 rt lo hi R3 cap : ℕ}
    (WC : PWordG.WinCtx p.P.R p.M Node.cap p.a0 p.n1 lm p0 rt lo hi) (hR3 : 3 * p.P.R = R3)
    (hcap : Node.cap + 1 = cap) {ft : ℕ} (hTW : 3 * ft = p.TW) (hft : 0 < ft)
    (fit : Fits ft (3 * p.n1) (PArr.winF (PArr.dT p.q R3 cap us) lo hi p.a0)) {FT : ℕ}
    (hFT : FT = packed ft (3 * p.n1) (PArr.winF (PArr.dT p.q R3 cap us) lo hi p.a0)) :
    (twr ft p.n1 lm FT).P0 = packed p.TW (UWord.tIn p).n0 (UWord.tIn p).f0 ∧
    (twr ft p.n1 lm FT).W = packed p.TW (UWord.tIn p).nw (UWord.tIn p).fw ∧
    (twr ft p.n1 lm FT).R1 = packed p.TW (UWord.tIn p).nr (UWord.tIn p).fr ∧
    (twr ft p.n1 lm FT).A = packed p.TW (UWord.tIn p).na (UWord.tIn p).fa ∧
    (twr ft p.n1 lm FT).Am = packed p.TW (UWord.tIn p).nm (UWord.tIn p).fm := by
  obtain ⟨t0, tw, tr, ta, tm⟩ := PWordG.tinsG (ULink.slot0 (ZMod p.q)ˣ) hR hp hq hq2 WC hR3 hcap hTW hft fit hFT
  refine ⟨t0.trans (pack_congr _ _ fun l _ => PWordT.gq_p0 _ _ _ _ _ _ _ _ l),
    tw.trans (pack_congr _ _ fun l _ => PWordT.gq_wv _ _ _ _ _ _ _ _ l),
    tr.trans (pack_congr _ _ fun l _ => PWordT.gq_r1 _ _ _ _ _ _ _ _ l),
    ta.trans (pack_congr _ _ fun l _ => PWordT.gq_av _ _ _ _ _ _ _ _ l),
    tm.trans (pack_congr _ _ fun l _ => PWordT.gq_am _ _ _ _ _ _ _ _ l)⟩
theorem tBounds {p : BridgeU.ParamsU} [NeZero p.q] (hR : ClassQ.resB p.t p.q = true) {us : List ℕ}
    (hp : ((List.range p.t.nc).map (fun x => S1DigQ.rowI p.q (p.t.res.getD x 0))).Perm us)
    (hq : p.q ∣ LogShort.wheel) (hq2 : Nat.mod p.q 2 = 1) {lm p0 rt lo hi R3 cap : ℕ}
    (WC : PWordG.WinCtx p.P.R p.M Node.cap p.a0 p.n1 lm p0 rt lo hi) (hR3 : 3 * p.P.R = R3)
    (hcap : Node.cap + 1 = cap) {ft : ℕ}
    (fit : Fits ft (3 * p.n1) (PArr.winF (PArr.dT p.q R3 cap us) lo hi p.a0)) (h3 : ft + 3 ≤ p.TW - 1) :
    (∀ i < (UWord.tIn p).n0, (UWord.tIn p).f0 i < 2 ^ (p.TW - 1)) ∧
    (∀ i < (UWord.tIn p).nw, (UWord.tIn p).fw i < 2 ^ (p.TW - 1)) ∧
    (∀ i < (UWord.tIn p).nr, (UWord.tIn p).fr i < 2 ^ (p.TW - 1)) ∧
    (∀ i < (UWord.tIn p).na, (UWord.tIn p).fa i < 2 ^ (p.TW - 1)) ∧
    (∀ i < (UWord.tIn p).nm, (UWord.tIn p).fm i < 2 ^ (p.TW - 1)) ∧
    (∀ i, UWord.totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) p.a0 i < 2 ^ (ft + 2)) := by
  have hloM := WC.mlo
  have hhiM := WC.mhi
  have hT : ∀ r < 3, ∀ i, PArr.TPa (ClassQ.kq p.q) p.P.R Node.cap r i < 2 ^ ft :=
    fun r hr i => PWordG.tpaG hR hp hq hq2 WC hR3 hcap fit hr i
  have R0 := WC.R0
  have h8 : 2 ^ ft * 8 ≤ 2 ^ (p.TW - 1) := by
    have e : 2 ^ ft * 8 = 2 ^ (ft + 3) := by
      rw [pow_add]
      norm_num
    rw [e]
    exact Nat.pow_le_pow_right (by norm_num) h3
  have h4 : 2 ^ (ft + 2) = 2 ^ ft * 4 := by
    rw [pow_add]
    norm_num
  refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i => ?_⟩
  · have a := hT 0 (by norm_num) (p.a0 + i)
    show PArr.TPa (ClassQ.kq p.q) p.P.R Node.cap 0 (p.a0 + i) < _
    omega
  · show ∑ x : (ZMod p.q)ˣ, ChainLinkG.Wc (ClassQ.kq p.q) p.P.R Node.cap x (p.a0 + i) < _
    rw [PArr.tot_wc]
    have a0' := hT 0 (by norm_num) (p.a0 + i)
    have a1' := hT 1 (by norm_num) (p.a0 + i)
    have a2' : (if 1 ≤ p.a0 + i then PArr.TPa (ClassQ.kq p.q) p.P.R Node.cap 2 (p.a0 + i - 1) else 0) < 2 ^ ft := by
      split_ifs
      · exact hT 2 (by norm_num) _
      · exact Nat.two_pow_pos _
    omega
  · show ∑ x : (ZMod p.q)ˣ, ChainLinkG.R1c (ClassQ.kq p.q) p.P.R Node.cap x (p.a0 + i) < _
    rw [PArr.tot_r1]
    have a1' := hT 1 (by norm_num) (p.a0 + i)
    have a2' := hT 2 (by norm_num) (p.a0 + i)
    omega
  · show ∑ x : (ZMod p.q)ˣ, ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1 x (p.a0 + i) < _
    rw [PArr.tot_fk1]
    have a0' := hT 0 (by norm_num) (p.a0 + i)
    have a1' := hT 1 (by norm_num) (p.a0 + i)
    have a2' := hT 2 (by norm_num) (p.a0 + i)
    omega
  · show ∑ x : (ZMod p.q)ˣ, ChainLinkG.Amc (ClassQ.kq p.q) p.P.R p.M Node.cap x (p.a0 + i) < _
    rw [PArr.tot_amc (ClassQ.kq p.q) R0 hloM hhiM]
    have a0' := hT 0 (by norm_num) (p.a0 + i)
    have a1' := hT 1 (by norm_num) (p.a0 + i)
    have a2' : (if p.a0 + i < p.a0 + lm then PArr.TPa (ClassQ.kq p.q) p.P.R Node.cap 2 (p.a0 + i) else 0) <
        2 ^ ft := by
      split_ifs
      · exact hT 2 (by norm_num) _
      · exact Nat.two_pow_pos _
    have a3' : (if p.a0 + lm + 1 ≤ p.a0 + i then PArr.TPa (ClassQ.kq p.q) p.P.R Node.cap 2 (p.a0 + i - 1)
        else 0) < 2 ^ ft := by
      split_ifs
      · exact hT 2 (by norm_num) _
      · exact Nat.two_pow_pos _
    omega
  · show ∑ x : (ZMod p.q)ˣ, ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1 x (p.a0 + i) < _
    rw [PArr.tot_fk1]
    have a0' := hT 0 (by norm_num) (p.a0 + i)
    have a1' := hT 1 (by norm_num) (p.a0 + i)
    have a2' := hT 2 (by norm_num) (p.a0 + i)
    omega
end CutSound.UWordF
end
end
section
noncomputable section
namespace CutSound.UBoxT3
open Finset CutSound.Word CutSound.ChainT
structure TOK3 (TW B : ℕ) (I : TIn) (m : TLen) : Prop where
  hB : 1 ≤ B
  hTW : B + 1 ≤ TW
  o3 : m.m3 ≤ m.m2
  o4 : m.m4 ≤ m.m2
  o5 : m.m5 ≤ m.m2
  o6 : m.m6 ≤ m.m4
  o7 : m.m7 ≤ m.m6
  o75 : m.m7 ≤ m.m5
  hN : 2 * (m.m2 * ((2^B - 1) * (2^B - 1))) < 2^(TW - 1)
  b0 : ∀ i < I.n0, I.f0 i < 2^(TW - 1)
  bw : ∀ i < I.nw, I.fw i < 2^(TW - 1)
  br : ∀ i < I.nr, I.fr i < 2^(TW - 1)
  ba : ∀ i < I.na, I.fa i < 2^(TW - 1)
  bm : ∀ i < I.nm, I.fm i < 2^(TW - 1)
  c0 : tchk TW (thiW TW B m.m2) (packed TW I.n0 I.f0) = 0
  cw : tchk TW (thiW TW B m.m2) (packed TW I.nw I.fw) = 0
  cr : tchk TW (thiW TW B m.m2) (packed TW I.nr I.fr) = 0
  ca : tchk TW (thiW TW B m.m2) (packed TW I.na I.fa) = 0
  cm : tchk TW (thiW TW B m.m2) (packed TW I.nm I.fm) = 0
  c2 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t2 = 0
  c4 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t4 = 0
  c5 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t5 = 0
  c6 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t6 = 0
  c7 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t7 = 0
theorem chainT_sound3 (TW B : ℕ) (I : TIn) (m : TLen) (ok : TOK3 TW B I m) :
    let ws := words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0) (packed TW I.nw I.fw)
      (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)
    ws.t2 = packed TW m.m2 (T2 I) ∧ ws.t3 = packed TW m.m3 (T3 I m) ∧
    ws.t4 = packed TW m.m4 (T4 I m) ∧ ws.t5 = packed TW m.m5 (T5 I m) ∧
    ws.t6 = packed TW m.m6 (T6 I m) ∧ ws.t7 = packed TW m.m7 (T7 I m) ∧
    Pair B m.m2 (T2 I) ∧ (∀ l < m.m3, T3 I m l < 2^(TW - 1)) ∧ Pair B m.m4 (T4 I m) ∧ Pair B m.m5 (T5 I m) ∧
    Pair B m.m6 (T6 I m) ∧ Pair B m.m7 (T7 I m) := by
  intro ws
  have hB := ok.hB
  have hTW := ok.hTW
  have o3 := ok.o3
  have o4 := ok.o4
  have o5 := ok.o5
  have o6 := ok.o6
  have o7 := ok.o7
  have o75 := ok.o75
  have hN := ok.hN
  have hM : (2:ℕ)^(TW - 1) ≤ 2^TW := Nat.pow_le_pow_right (by norm_num) (by omega)
  have i0 := in_bound hB hTW I.f0 ok.b0 ok.c0
  have iw := in_bound hB hTW I.fw ok.bw ok.cw
  have ir := in_bound hB hTW I.fr ok.br ok.cr
  have ia := in_bound hB hTW I.fa ok.ba ok.ca
  have im := in_bound hB hTW I.fm ok.bm ok.cm
  have irs : ∀ j < m.m2, j < 1 + I.nr → lsT I.fr j ≤ 2^B - 1 := by
    intro j hj hjn
    unfold lsT
    by_cases h : 1 ≤ j
    · rw [ite_eq_left h]; exact ir (j - 1) (by omega) (by omega)
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have ias : ∀ j < m.m2, j < 1 + I.na → lsT I.fa j ≤ 2^B - 1 := by
    intro j hj hjn
    unfold lsT
    by_cases h : 1 ≤ j
    · rw [ite_eq_left h]; exact ia (j - 1) (by omega) (by omega)
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have e2 : ws.t2 = packed TW m.m2 (T2 I) := by
    show (packed TW I.n0 I.f0 * packed TW I.nw I.fw +
        packed TW I.nr I.fr * (packed TW I.nr I.fr <<< TW)) &&& lmk TW m.m2 = _
    rw [shl_packed]
    exact prod2_low (M := 2^B - 1) I.f0 I.fw I.fr (lsT I.fr) i0 iw ir irs (by omega)
  have b2 : ∀ l < m.m2, T2 I l < 2^(TW - 1) := by
    intro l hl
    have x1 := conv_le_tr (n := I.n0) (m := I.nw) (N := m.m2) (M := 2^B - 1) I.f0 I.fw i0 iw hl
    have x2 := conv_le_tr (n := I.nr) (m := 1 + I.nr) (N := m.m2) (M := 2^B - 1) I.fr (lsT I.fr) ir irs hl
    show conv I.n0 I.nw I.f0 I.fw l + conv I.nr (1 + I.nr) I.fr (lsT I.fr) l < 2^(TW - 1)
    omega
  have p2 : Pair B m.m2 (T2 I) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m2 (T2 I)) = 0 := by
      rw [← e2]
      exact ok.c2
    exact out_pair hB hTW (le_refl _) (T2 I) b2 hc
  have q2 := pair_le p2
  have e24 : ws.t24 = packed TW m.m4 (T2 I) := by
    show ws.t2 &&& lmk TW m.m4 = _
    rw [e2]
    exact trunc_low TW m.m2 m.m4 (T2 I) o4 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)
  have e3 : ws.t3 = packed TW m.m3 (T3 I m) := by
    show ((ws.t2 &&& lmk TW m.m3) * packed TW I.nm I.fm) &&& lmk TW m.m3 = _
    have ht := trunc_low TW m.m2 m.m3 (T2 I) o3 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)
    have hmul : m.m3 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o3
    have hp := prod_low (w := TW) (n := m.m3) (m := I.nm) (N := m.m3) (M := 2^B - 1) (T2 I) I.fm
      (fun i hi _ => q2 i (by omega)) (fun j hj hj2 => im j (by omega) hj2) (by omega)
    rw [e2, ht, hp]
    exact pack_congr TW m.m3 (fun k hk => conv_len_l (T2 I) I.fm hk (by omega))
  have b3 : ∀ l < m.m3, T3 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m2) (m := I.nm) (N := m.m3) (M := 2^B - 1) (T2 I) I.fm (fun i hi hi2 => q2 i hi2)
      (fun j hj hj2 => im j (by omega) hj2) hl
    have hmul : m.m3 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o3
    show conv m.m2 I.nm (T2 I) I.fm l < 2^(TW - 1)
    omega
  have e4 : ws.t4 = packed TW m.m4 (T4 I m) := by
    show (ws.t24 * ws.t24) &&& lmk TW m.m4 = _
    rw [e24]
    exact prod_low (M := 2^B - 1) (T2 I) (T2 I) (fun i hi hi2 => q2 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m4 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ o4
        omega)
  have b4 : ∀ l < m.m4, T4 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m4) (m := m.m4) (N := m.m4) (M := 2^B - 1) (T2 I) (T2 I)
      (fun i hi hi2 => q2 i (by omega)) (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m4 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o4
    show conv m.m4 m.m4 (T2 I) (T2 I) l < 2^(TW - 1)
    omega
  have p4 : Pair B m.m4 (T4 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m4 (T4 I m)) = 0 := by
      rw [← e4]
      exact ok.c4
    exact out_pair hB hTW o4 (T4 I m) b4 hc
  have q4 := pair_le p4
  have e5 : ws.t5 = packed TW m.m5 (T5 I m) := by
    show (ws.t4 * (packed TW I.na I.fa <<< TW)) &&& lmk TW m.m5 = _
    rw [e4, shl_packed]
    exact prod_low (M := 2^B - 1) (T4 I m) (lsT I.fa) (fun i hi hi2 => q4 i hi2)
      (fun j hj hj2 => ias j (by omega) hj2) (by
        have : m.m5 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ o5
        omega)
  have b5 : ∀ l < m.m5, T5 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m4) (m := 1 + I.na) (N := m.m5) (M := 2^B - 1) (T4 I m) (lsT I.fa)
      (fun i hi hi2 => q4 i hi2) (fun j hj hj2 => ias j (by omega) hj2) hl
    have hmul : m.m5 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o5
    show conv m.m4 (1 + I.na) (T4 I m) (lsT I.fa) l < 2^(TW - 1)
    omega
  have p5 : Pair B m.m5 (T5 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m5 (T5 I m)) = 0 := by
      rw [← e5]
      exact ok.c5
    exact out_pair hB hTW o5 (T5 I m) b5 hc
  have q5 := pair_le p5
  have e6 : ws.t6 = packed TW m.m6 (T6 I m) := by
    show ((ws.t4 &&& lmk TW m.m6) * (ws.t24 &&& lmk TW m.m6)) &&& lmk TW m.m6 = _
    rw [e4, e24, trunc_low TW m.m4 m.m6 (T4 I m) o6 (fun i hi => lt_of_lt_of_le (b4 i (by omega)) hM),
      trunc_low TW m.m4 m.m6 (T2 I) o6 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)]
    exact prod_low (M := 2^B - 1) (T4 I m) (T2 I) (fun i hi hi2 => q4 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m6 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  have b6 : ∀ l < m.m6, T6 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m6) (m := m.m6) (N := m.m6) (M := 2^B - 1) (T4 I m) (T2 I)
      (fun i hi hi2 => q4 i (by omega)) (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m6 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    show conv m.m6 m.m6 (T4 I m) (T2 I) l < 2^(TW - 1)
    omega
  have p6 : Pair B m.m6 (T6 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m6 (T6 I m)) = 0 := by
      rw [← e6]
      exact ok.c6
    exact out_pair hB hTW (by omega) (T6 I m) b6 hc
  have e7 : ws.t7 = packed TW m.m7 (T7 I m) := by
    show ((ws.t5 &&& lmk TW m.m7) * (ws.t24 &&& lmk TW m.m7)) &&& lmk TW m.m7 = _
    rw [e5, e24, trunc_low TW m.m5 m.m7 (T5 I m) o75 (fun i hi => lt_of_lt_of_le (b5 i (by omega)) hM),
      trunc_low TW m.m4 m.m7 (T2 I) (by omega) (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)]
    exact prod_low (M := 2^B - 1) (T5 I m) (T2 I) (fun i hi hi2 => q5 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m7 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  have b7 : ∀ l < m.m7, T7 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m7) (m := m.m7) (N := m.m7) (M := 2^B - 1) (T5 I m) (T2 I)
      (fun i hi hi2 => q5 i (by omega)) (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m7 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    show conv m.m7 m.m7 (T5 I m) (T2 I) l < 2^(TW - 1)
    omega
  have p7 : Pair B m.m7 (T7 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m7 (T7 I m)) = 0 := by
      rw [← e7]
      exact ok.c7
    exact out_pair hB hTW (by omega) (T7 I m) b7 hc
  exact ⟨e2, e3, e4, e5, e6, e7, p2, b3, p4, p5, p6, p7⟩
theorem all11 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].all (fun d => d == 0) = true) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 ∧ a8 = 0 ∧ a9 = 0 ∧ a10 = 0 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h
theorem boxT3 {v E TW B nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs : List ℕ}
    (hv : v = Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun Ts D =>
      Pilot.CheckP.withChk E ((D.set 6 0).all (fun d => d == 0) &&
        Pilot.NodesU.lanesBelow TW m3 B (Ts.getD 1 0)) (Pilot.NodesU.extT TW nW cs Ts))
    (hk : Pilot.CheckP.ckTop E v = true) :
    [tchk TW (thiW TW B m2) P0, tchk TW (thiW TW B m2) W, tchk TW (thiW TW B m2) R1,
      tchk TW (thiW TW B m2) A, tchk TW (thiW TW B m2) Am,
      tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t2, 0,
      tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t4,
      tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t5,
      tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t6,
      tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t7].all (fun d => d == 0) = true ∧
    Pilot.NodesU.lanesBelow TW m3 B (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t3 = true ∧
    v = Pilot.NodesU.extT TW nW cs (UBox.tL TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am) := by
  obtain ⟨hok, hv'⟩ := UBox.ok_box hk (hv.trans (UBox.chainT_cps TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am _))
  rw [Bool.and_eq_true] at hok
  exact ⟨hok.1, hok.2, hv'⟩
set_option maxHeartbeats 1000000 in
theorem boxT3_out {v E TW B nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs : List ℕ} {I : TIn}
    (hv : v = Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun Ts D =>
      Pilot.CheckP.withChk E ((D.set 6 0).all (fun d => d == 0) &&
        Pilot.NodesU.lanesBelow TW m3 B (Ts.getD 1 0)) (Pilot.NodesU.extT TW nW cs Ts))
    (hk : Pilot.CheckP.ckTop E v = true)
    (e0 : P0 = packed TW I.n0 I.f0) (ew : W = packed TW I.nw I.fw) (er : R1 = packed TW I.nr I.fr)
    (ea : A = packed TW I.na I.fa) (em : Am = packed TW I.nm I.fm)
    (hB : 1 ≤ B) (hTW : B + 1 ≤ TW) (h128 : TW ≤ 128) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7)
    (hN : 2 * (m2 * ((2^B - 1) * (2^B - 1))) < 2^(TW - 1))
    (b0 : ∀ i < I.n0, I.f0 i < 2^(TW - 1)) (bw : ∀ i < I.nw, I.fw i < 2^(TW - 1))
    (br : ∀ i < I.nr, I.fr i < 2^(TW - 1)) (ba : ∀ i < I.na, I.fa i < 2^(TW - 1))
    (bm : ∀ i < I.nm, I.fm i < 2^(TW - 1)) (hcs : cs.length = 6) :
    UWord.TOutB TW nW B cs [m2, m3, m4, m5, m6, m7] (UBox.tlev I ⟨m2, m3, m4, m5, m6, m7⟩) v := by
  subst e0 ew er ea em
  obtain ⟨hd, hlb, hv'⟩ := boxT3 hv hk
  obtain ⟨c0, cw, cr, ca, cm, c2, -, c4, c5, c6, c7⟩ := all11 hd
  have ok : TOK3 TW B I ⟨m2, m3, m4, m5, m6, m7⟩ :=
    ⟨hB, hTW, hm.o3, hm.o4, le_trans hm.o5 hm.o4, hm.o6, hm.o7, hm.o75, hN, b0, bw, br, ba, bm, c0, cw, cr, ca,
      cm, c2, c4, c5, c6, c7⟩
  obtain ⟨e2, e3, e4, e5, e6, e7, p2, b3, p4, p5, p6, p7⟩ := chainT_sound3 TW B I ⟨m2, m3, m4, m5, m6, m7⟩ ok
  have hfit3 : Fits TW m3 (T3 I ⟨m2, m3, m4, m5, m6, m7⟩) := fun j hj =>
    lt_of_lt_of_le (b3 j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have l3 : ∀ l < m3, T3 I ⟨m2, m3, m4, m5, m6, m7⟩ l < 2^B := by
    have e3' : (words TW m2 m3 m4 m5 m6 m7 (packed TW I.n0 I.f0) (packed TW I.nw I.fw) (packed TW I.nr I.fr)
        (packed TW I.na I.fa) (packed TW I.nm I.fm)).t3 = packed TW m3 (T3 I ⟨m2, m3, m4, m5, m6, m7⟩) := e3
    have hs := PagesU1.lanesBelow_spec (w := TW) (n := m3) (e := B) (by omega) (by omega) hlb
    rw [e3'] at hs
    intro l hl
    have h1 := hs.2 l hl
    rw [← PagesU1.fld_eq, PagesU1.fld_packed hfit3 hl] at h1
    exact h1
  intro i hi
  have hT : (UBox.tL TW m2 m3 m4 m5 m6 m7 (packed TW I.n0 I.f0) (packed TW I.nw I.fw) (packed TW I.nr I.fr)
      (packed TW I.na I.fa) (packed TW I.nm I.fm)).getD i 0 =
        packed TW ([m2, m3, m4, m5, m6, m7].getD i 0) (UBox.tlev I ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2)) ∧
      ∀ l < [m2, m3, m4, m5, m6, m7].getD i 0, UBox.tlev I ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2) l < 2^B := by
    interval_cases i
    · exact ⟨e2, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (p2 l hl)⟩
    · exact ⟨e3, l3⟩
    · exact ⟨e4, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (p4 l hl)⟩
    · exact ⟨e5, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (p5 l hl)⟩
    · exact ⟨e6, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (p6 l hl)⟩
    · exact ⟨e7, fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (p7 l hl)⟩
  refine ⟨?_, hT.2⟩
  exact (UBox.fldT hv' (by omega) h128 (by rw [hcs]; exact hi) (by rw [UBox.tL_length]; exact hi)).trans
    (congrArg (Pilot.NodesU.recT TW nW (cs.getD i 0)) hT.1)
end CutSound.UBoxT3
end
end
section
noncomputable section
namespace CutSound.UNd
open Finset CutSound.Word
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
def mkW (p : BridgeU.ParamsU) (g off : ℕ) (xs : List ℕ) : BridgeU.ChkU :=
  ⟨g, off, PagesQ9.gBase p.P g + off, xs, Pilot.CheckP.fldAt (96 * off) (96 * (2^p.h - 5)) (p.tlW g),
    Pilot.CheckP.fldAt (96 * off) (96 * (2^p.h - 5)) (p.thW g)⟩
theorem chkOK_mkW (p : BridgeU.ParamsU) {g off : ℕ} {xs : List ℕ}
    (hok : Pilot.NodesLU.chkG p.TW p.w p.h p.dd p.beta p.nW p.Wb0 p.a0 p.n1 p.t p.cs p.bss p.srcs1 p.srcs
      (PagesQ9.gBase p.P g + off) xs (Pilot.CheckP.fldAt (96 * off) (96 * (2^p.h - 5)) (p.tlW g))
      (Pilot.CheckP.fldAt (96 * off) (96 * (2^p.h - 5)) (p.thW g)) = true)
    (hg : g < p.P.G) (fit : PagesQ9.gBase p.P g + off + 2^p.h ≤ p.nW) (sl : ∀ s < 6, xs.getD s 0 < p.t.nc) :
    BridgeU.ChkOK p (mkW p g off xs) :=
  ⟨hok, hg, rfl, fit, sl, fun _ hj => laneE_fldAt hj, fun _ hj => laneE_fldAt hj⟩
def cvB (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi ≤ lo)
  | o :: os, lo, hi => decide (o ≤ lo) && cvB n os (max lo (o + n)) hi
theorem cvB_spec {n : ℕ} : ∀ (offs : List ℕ) (lo hi : ℕ), cvB n offs lo hi = true →
    ∀ j, lo ≤ j → j < hi → ∃ o ∈ offs, o ≤ j ∧ j < o + n
  | [], lo, hi, h, j, h1, h2 => by
    simp only [cvB, decide_eq_true_eq] at h
    exact absurd h2 (by omega)
  | o :: os, lo, hi, h, j, h1, h2 => by
    simp only [cvB, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hj : j < o + n
    · exact ⟨o, List.mem_cons_self, by omega, hj⟩
    · obtain ⟨o', ho', h3, h4⟩ := cvB_spec os (max lo (o + n)) hi h.2 j (by omega) h2
      exact ⟨o', List.mem_cons_of_mem _ ho', h3, h4⟩
theorem cover_of_cv {p : BridgeU.ParamsU} {ws : List BridgeU.ChkU} (offs : ℕ → List ℕ) (sls : List (List ℕ))
    (hcv : ∀ g < p.P.G, cvB (2^p.h - 5) (offs g) (p.P.st * g - PagesQ9.gBase p.P g) (2^16 - 5) = true)
    (hsl : ∀ x < p.t.nc, ∃ xs ∈ sls, ∃ s < 6, xs.getD s 0 = x)
    (hws : ∀ g < p.P.G, ∀ o ∈ offs g, ∀ xs ∈ sls, ∃ w ∈ ws, w.g = g ∧ w.off = o ∧ w.xs = xs) :
    ∀ x < p.t.nc, ∀ g < p.P.G, ∀ j < 2^16 - 5, p.P.st * g ≤ PagesQ9.gBase p.P g + j →
      ∃ w ∈ ws, w.g = g ∧ (∃ s < 6, w.xs.getD s 0 = x) ∧ w.off ≤ j ∧ j < w.off + (2^p.h - 5) := by
  intro x hx g hg j hj hst
  obtain ⟨o, ho, h1, h2⟩ := cvB_spec (offs g) _ _ (hcv g hg) j (by omega) hj
  obtain ⟨xs, hxs, s, hs, hsx⟩ := hsl x hx
  obtain ⟨w, hw, hwg, hwo, hwx⟩ := hws g hg o ho xs hxs
  refine ⟨w, hw, hwg, ⟨s, hs, ?_⟩, ?_, ?_⟩
  · rw [hwx]
    exact hsx
  · rw [hwo]
    exact h1
  · rw [hwo]
    exact h2
end CutSound.UNd
end
end
section
noncomputable section
namespace CutSound.Glue65
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig65 : contig (fun x : Pilot.SegBox Pilot.Q65.sg => x.1) (fun x => x.2.2.2.1) 383642 S1G65.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end65 : endJ (fun x : Pilot.SegBox Pilot.Q65.sg => x.1) 383642 S1G65.segs = 2113780 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len65 : S1G65.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo65w : Edge.edgeOk Pilot.Q65.seed 383642 43 = true := by
  decide +kernel
theorem hi65w : Edge.edgeOk Pilot.Q65.seed 2113774 1000008673 = true := by
  decide +kernel
theorem mx65w : Edge.edgeOk Pilot.Q65.seed 1443503 1400011 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 34000) 383642 ≤ 43 := by
  rw [show (3:ℕ) * 34000 = 102000 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G65.cover (by norm_num) lo65w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 34000) 2113774 := by
  rw [show (3:ℕ) * 34000 = 102000 by norm_num, ← Edge.edgeOk_sound S1G65.cover (by norm_num) hi65w]
  decide
theorem e_mx : 1400011 = Edge.ideal (3 * 34000) (3 * (127880 + 353287) + 2) := by
  rw [show (3:ℕ) * 34000 = 102000 by norm_num, show 3 * (127880 + 353287) + 2 = 1443503 by norm_num]
  exact Edge.edgeOk_sound S1G65.cover (by norm_num) mx65w
theorem WC65 : PWordG.WinCtx 34000 1400011 Node.cap 127880 576712 353287 2 0 383642 2113774 where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := e_lo
  ehi := e_hi
  emx := e_mx
theorem ha65 : 3 * 127880 ≤ 383642 := by decide
theorem hS65 : 2113774 ≤ 3 * 127880 + 3 * 576712 := by decide
theorem h2 {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ S1G65.segs) : 2 ≤ x.1 := by
  obtain ⟨-, -, -, h3, -⟩ := S1G65.elem hx
  omega
theorem c128 {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ S1G65.segs) :
    ∀ a < 65, ∀ i < 2 ^ x.1, bcnt 65 102000 1000000001 x.1 x.2.2.2.1 a i < 128 := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G65.elem hx
  have hok := S1G65.okU hx
  obtain ⟨hY, hc⟩ := SegPBatch.dataU S1G65.cover hj ⟨hb1, hb2⟩ h3 h17 S1G65.hodd S1G65.hq3 S1G65.hqL
    S1G65.hcap hok
  obtain ⟨-, hm⟩ := SegPSem.okSegP_condU hok
  have hq128 : 65 ≤ 128 := by norm_num
  refine SegPSem.mask_smallU h3 hq128 _ hc ?_
  rw [← hY]
  exact beq_iff_eq.mp hm
end CutSound.Glue65
end
end
section
noncomputable section
namespace CutSound.ThrQ65
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨34000, 939454, 78289, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q65_r34000
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th65.c P.N (Pilot.Th65.tlWf (Pilot.Th65.sg k)) (Pilot.Th65.thWf (Pilot.Th65.sg k))
    (gBase P (Pilot.Th65.sg k)) (Pilot.Th65.sA k) (Pilot.Th65.sB k) (Pilot.Th65.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th65.chk0
  · exact Pilot.Th65.chk1
  · exact Pilot.Th65.chk2
  · exact Pilot.Th65.chk3
  · exact Pilot.Th65.chk4
  · exact Pilot.Th65.chk5
  · exact Pilot.Th65.chk6
  · exact Pilot.Th65.chk7
  · exact Pilot.Th65.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q65_r34000 1021839 11280404658034 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th65.c.R (Pilot.Th65.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q65_r34000 (by norm_num) topOk
  show Edge.ideal 34000 1021839 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th65.c.R) 1 (Edge.unit Pilot.Th65.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th65.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th65.c.R) (n := 12) (s := Pilot.Th65.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th65.c.f = Node.fac 65 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 65 = 48 by decide]
  rfl
theorem o2 : O2q 65 P 280 Pilot.Th65.tlWf Pilot.Th65.thWf :=
  ThrGen.o2_gen 65 P Pilot.Th65.c 280 Pilot.Th65.tlWf Pilot.Th65.thWf 9 Pilot.Th65.sg Pilot.Th65.sA Pilot.Th65.sB Pilot.Th65.sp Pilot.Th65.pagesAll Pilot.Th65.s3 Pilot.Th65.jb Pilot.Th65.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th65.jbOk Pilot.Th65.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th65.sp)) chks
end CutSound.ThrQ65
end
end
section
namespace Pilot.Nd69
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 638 572 11 29 84742 17 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 638 572 11 29 84742 17 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 638 572 11 29 84742 17 1 (fldAt 0 54068212 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 638 572 11 29 84742 17 1 (fldAt 0 54068212 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 638 572 11 29 84742 17 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L4v : {v : Nat // v = fldAt 0 48475240 xR1L4.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L5v : {v : Nat // v = fldAt 0 48475240 xR1L5.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L4v : {v : Nat // v = fldAt 0 48475240 xR2L4.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L5v : {v : Nat // v = fldAt 0 48475240 xR2L5.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L4v : {v : Nat // v = fldAt 0 48475240 xR3L4.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L5v : {v : Nat // v = fldAt 0 48475240 xR3L5.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 2816
      [Pilot.NodesPK.rec1 638 11 29 624205 0 true (Pilot.Q69.wr 1).A,
       Pilot.NodesPK.rec1 572 11 26 624205 1 false (Pilot.Q69.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 2816
      [Pilot.NodesPK.rec1 572 11 26 624205 1 true (Pilot.Q69.wr 2).A,
       Pilot.NodesPK.rec1 572 11 26 624205 1 false (Pilot.Q69.wr 3).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val, xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val, xR2L2x.val, xR2L3.val, xR2L4v.val, xR2L5v.val, xR2L67.val, xR3L2x.val, xR3L3.val, xR3L4v.val, xR3L5v.val, xR3L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 572, S := 96, hs := 11, h := 14, nW := 84742, E1 := 48475240, beta := 33554432, n1 := 624205,
    a0 := 138412, Wb0 := 1016817,
    bs := [276823, 415234, 553645, 692055, 830467, 968877],
    cs := [739994, 601583, 463172, 324762, 186350, 47940],
    lay := [(0, 29), (286, 26), (286, 26), (286, 26)],
    src := [[(0, 0), (15, 0), (5, 0), (10, 0)], [(1, 0), (16, 0), (6, 0), (11, 0)], [(2, 0), (17, 0), (7, 0), (12, 0)], [(3, 0), (18, 0), (8, 0), (13, 0)], [(4, 0), (19, 0), (9, 0), (14, 0)], [(4, 1), (19, 1), (9, 1), (14, 1)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1)] }
end Pilot.Nd69
end
section
noncomputable section
namespace CutSound.ThrQ69
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨36800, 1016821, 84736, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q69_r36800
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th69.c P.N (Pilot.Th69.tlWf (Pilot.Th69.sg k)) (Pilot.Th69.thWf (Pilot.Th69.sg k))
    (gBase P (Pilot.Th69.sg k)) (Pilot.Th69.sA k) (Pilot.Th69.sB k) (Pilot.Th69.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th69.chk0
  · exact Pilot.Th69.chk1
  · exact Pilot.Th69.chk2
  · exact Pilot.Th69.chk3
  · exact Pilot.Th69.chk4
  · exact Pilot.Th69.chk5
  · exact Pilot.Th69.chk6
  · exact Pilot.Th69.chk7
  · exact Pilot.Th69.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q69_r36800 1105653 11177438895081 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th69.c.R (Pilot.Th69.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q69_r36800 (by norm_num) topOk
  show Edge.ideal 36800 1105653 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th69.c.R) 1 (Edge.unit Pilot.Th69.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th69.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th69.c.R) (n := 12) (s := Pilot.Th69.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th69.c.f = Node.fac 69 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 69 = 44 by decide]
  rfl
theorem o2 : O2q 69 P 236 Pilot.Th69.tlWf Pilot.Th69.thWf :=
  ThrGen.o2_gen 69 P Pilot.Th69.c 236 Pilot.Th69.tlWf Pilot.Th69.thWf 9 Pilot.Th69.sg Pilot.Th69.sA Pilot.Th69.sB Pilot.Th69.sp Pilot.Th69.pagesAll Pilot.Th69.s3 Pilot.Th69.jb Pilot.Th69.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th69.jbOk Pilot.Th69.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th69.sp)) chks
end CutSound.ThrQ69
end
end
