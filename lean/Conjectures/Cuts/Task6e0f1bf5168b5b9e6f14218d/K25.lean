import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd65
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd85
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
section
noncomputable section
namespace CutSound.UWordF2
open CutSound.Word CutSound.SegQ
theorem pack_shrink {w n n' : ℕ} {f : ℕ → ℕ} (hn : n ≤ n') (hz : ∀ i, n ≤ i → i < n' → f i = 0) :
    packed w n' f = packed w n f := by
  obtain ⟨m, rfl⟩ : ∃ m, n' = n + m := ⟨n' - n, by omega⟩
  rw [packed_extend w n m f]
  apply pack_congr
  intro i hi
  show f i = if i < n then f i else 0
  split_ifs with h
  · rfl
  · exact hz i (by omega) hi
theorem winF_shrink {D : ℕ → ℕ} {lo hi he a0 : ℕ} (hz : ∀ J, hi ≤ J → J < he → D J = 0) (hhe : hi ≤ he)
    (p : ℕ) : PArr.winF D lo he a0 p = PArr.winF D lo hi a0 p := by
  unfold PArr.winF
  by_cases h1 : lo ≤ 3 * a0 + p ∧ 3 * a0 + p < hi
  · rw [if_pos h1, if_pos (⟨h1.1, lt_of_lt_of_le h1.2 hhe⟩ : lo ≤ 3 * a0 + p ∧ 3 * a0 + p < he)]
  · rw [if_neg h1]
    by_cases h2 : lo ≤ 3 * a0 + p ∧ 3 * a0 + p < he
    · rw [if_pos h2]
      have h3 : hi ≤ 3 * a0 + p := by
        by_contra hc
        exact h1 ⟨h2.1, by omega⟩
      exact hz _ h3 h2.2
    · rw [if_neg h2]
theorem ufw_shrink {w fs n n' lo hi he a0 : ℕ} {D : ℕ → ℕ} (hn : n ≤ n') (hS : hi ≤ 3 * a0 + 3 * n)
    (hhe : hi ≤ he) (hz : ∀ J, hi ≤ J → J < he → D J = 0) :
    UWordC.ufw w fs n' (UWordF.gU D lo he a0) = UWordC.ufw w fs n (UWordF.gU D lo hi a0) := by
  have e : ∀ l, packed fs 3 (fun r => UWordF.gU D lo he a0 r l) =
      packed fs 3 (fun r => UWordF.gU D lo hi a0 r l) :=
    fun l => pack_congr fs 3 fun r _ => winF_shrink hz hhe (3 * l + r)
  unfold UWordC.ufw
  exact (pack_congr w n' (f := fun l => packed fs 3 (fun r => UWordF.gU D lo he a0 r l))
    (g := fun l => packed fs 3 (fun r => UWordF.gU D lo hi a0 r l)) fun l _ => e l).trans
    (pack_shrink hn fun l hl _ => PWordSeg.packed_zero_of fs 3 _ fun r _ => by
      show PArr.winF D lo hi a0 (3 * l + r) = 0
      unfold PArr.winF
      rw [if_neg (show ¬ (lo ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < hi) from fun hc => by
        have := hc.2
        omega)])
theorem packT_shrink {ft N N' lo hi he a0 : ℕ} {D : ℕ → ℕ} (hN : N ≤ N') (hS : hi ≤ 3 * a0 + N)
    (hhe : hi ≤ he) (hz : ∀ J, hi ≤ J → J < he → D J = 0) :
    packed ft N' (PArr.winF D lo he a0) = packed ft N (PArr.winF D lo hi a0) :=
  (pack_congr ft N' (f := PArr.winF D lo he a0) (g := PArr.winF D lo hi a0)
    fun p _ => winF_shrink hz hhe p).trans
    (pack_shrink hN fun p _ _ => by
      unfold PArr.winF
      rw [if_neg (show ¬ (lo ≤ 3 * a0 + p ∧ 3 * a0 + p < hi) from fun hc => by
        have := hc.2
        omega)])
theorem fcnt_zero_hi {q R cap a hi J : ℕ} (hcap : cap ≤ Edge.ideal R hi) (hJ : hi ≤ J) :
    fcntQ q R cap a J = 0 := by
  have e1 : edgeQ R cap J = cap := min_eq_right (le_trans hcap (PArr.ideal_mono hJ))
  have e2 : edgeQ R cap (J + 1) = cap := min_eq_right (le_trans hcap (PArr.ideal_mono (by omega)))
  unfold fcntQ
  rw [e1, e2, HistCount.cntI_self]
theorem lsum_zero : ∀ (us : List ℕ) (F : ℕ → ℕ), (∀ a, F a = 0) → (us.map F).sum = 0
  | [], _, _ => rfl
  | a :: r, F, h => by
    rw [List.map_cons, List.sum_cons, h a, lsum_zero r F h, Nat.add_zero]
theorem dT_zero_hi {q R cap hi J : ℕ} {us : List ℕ} (hcap : cap ≤ Edge.ideal R hi) (hJ : hi ≤ J) :
    PArr.dT q R cap us J = 0 := by
  unfold PArr.dT
  exact lsum_zero us (fun a => fcntQ q R cap a J) fun a => fcnt_zero_hi hcap hJ
section Glue
variable {α : Type*} {hh jj vv : α → ℕ} {q R3 cap a0 lo he n' K w fs ft : ℕ} {us : List ℕ} {segs : List α}
  {hl ls : List ℕ}
theorem fineU_of2 (C : UWordF.FineU hh jj vv q R3 cap a0 lo he n' K w fs ft us segs hl ls) {c pre n hi : ℕ}
    (hc : c < us.length) (hpre : w * c = pre) (hn : n ≤ n') (hS : hi ≤ 3 * a0 + 3 * n) (hhe : hi ≤ he)
    (hcap : cap ≤ Edge.ideal R3 hi) :
    Pilot.WordsP.catS w K (Pilot.WordsP.leavesP a0 pre w lo hl ls) =
      UWordC.ufw w fs n (UWordF.gU (fcntQ q R3 cap (us.getD c 0)) lo hi a0) :=
  (UWordF.fineU_of C hc hpre).trans
    (ufw_shrink (D := fcntQ q R3 cap (us.getD c 0)) hn hS hhe fun _ h1 _ => fcnt_zero_hi hcap h1)
theorem fineTU_of2 (C : UWordF.FineU hh jj vv q R3 cap a0 lo he n' K w fs ft us segs hl ls) {lw N hi : ℕ}
    (hlw : w * us.length = lw) (hN : N ≤ 3 * n') (hS : hi ≤ 3 * a0 + N) (hhe : hi ≤ he)
    (hcap : cap ≤ Edge.ideal R3 hi) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls) =
      packed ft N (PArr.winF (PArr.dT q R3 cap us) lo hi a0) :=
  (UWordF.fineTU_of C hlw).trans
    (packT_shrink (D := PArr.dT q R3 cap us) hN hS hhe fun _ h1 _ => dT_zero_hi hcap h1)
theorem fitTU_of2 (C : UWordF.FineU hh jj vv q R3 cap a0 lo he n' K w fs ft us segs hl ls)
    (hus : ∀ a ∈ us, a < q) (hlen : us.length * 127 < 2 ^ ft) {N hi : ℕ} (hN : N ≤ 3 * n') (hhe : hi ≤ he)
    (hcap : cap ≤ Edge.ideal R3 hi) : Fits ft N (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  intro p hp
  rw [← winF_shrink (D := PArr.dT q R3 cap us) (fun _ h1 _ => dT_zero_hi hcap h1) hhe p]
  exact UWordF.fitTU_of C hus hlen p (by omega)
end Glue
theorem repJg {p : BridgeU.ParamsU} [NeZero p.q] {w K j0 c j : ℕ} (hj : j0 + c = j) {V : Pilot.Check95.WR}
    (h : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 w K V j) :
    ChainUW.Rep w K V.P0 ((ULink.oIQ p (ULink.chiQ p j0)).u0 c) ∧
    ChainUW.Rep w K V.W ((ULink.oIQ p (ULink.chiQ p j0)).uw c) ∧
    ChainUW.Rep w K V.R1 ((ULink.oIQ p (ULink.chiQ p j0)).ur c) ∧
    ChainUW.Rep w K V.A ((ULink.oIQ p (ULink.chiQ p j0)).ua c) ∧
    ChainUW.Rep w K V.Am ((ULink.oIQ p (ULink.chiQ p j0)).um c) := by
  subst hj
  exact h
theorem repL2 {w K x y : ℕ} {a : ℕ → ℕ → ℤ} (h0 : ChainUW.Rep w K x (a 0)) (h1 : ChainUW.Rep w K y (a 1)) :
    ChainBW.RepL w K [x, y] a := by
  intro i hi
  have hi2 : i < 2 := hi
  interval_cases i
  · exact h0
  · exact h1
theorem repL4 {w K x0 x1 x2 x3 : ℕ} {a : ℕ → ℕ → ℤ} (h0 : ChainUW.Rep w K x0 (a 0))
    (h1 : ChainUW.Rep w K x1 (a 1)) (h2 : ChainUW.Rep w K x2 (a 2)) (h3 : ChainUW.Rep w K x3 (a 3)) :
    ChainBW.RepL w K [x0, x1, x2, x3] a := by
  intro i hi
  have hi4 : i < 4 := hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
section Box
variable {p : BridgeU.ParamsU} [NeZero p.q]
theorem srcZg (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true)
    (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ULink.ub p.a0 (i + 2)) {j0 X K : ℕ} {V : Pilot.Check95.WR}
    {cs ms mk : List ℕ}
    (H : ChainUW.Rep p.w K V.P0 ((ULink.oIQ p (ULink.chiQ p j0)).u0 0) →
      ChainUW.Rep p.w K V.W ((ULink.oIQ p (ULink.chiQ p j0)).uw 0) →
      ChainUW.Rep p.w K V.R1 ((ULink.oIQ p (ULink.chiQ p j0)).ur 0) →
      ChainUW.Rep p.w K V.A ((ULink.oIQ p (ULink.chiQ p j0)).ua 0) →
      ChainUW.Rep p.w K V.Am ((ULink.oIQ p (ULink.chiQ p j0)).um 0) →
      UBox.BoxOut p.w p.nW 1 UBox.t1 cs ms mk (ULink.oIQ p (ULink.chiQ p j0)) X)
    (r0 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V j0)
    (hM : ULink.mulTB p.t p.q j0 1 UBox.t1 = true)
    (hcs : ∀ i < 6, ∀ c < 1, cs.getD (1 * i + c) 0 = p.cs.getD i 0)
    (hms : ∀ i < 6, ∀ c < 1, ms.getD (1 * i + c) 0 = p.ms.getD i 0)
    (hmk : ∀ i < 6, mk.getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, ∀ c < 1, (p.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 1 * i + c))
    (hb : ∀ c < 1, p.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p (i + 2) (j0 + c) := by
  obtain ⟨h0, hw, hr, ha, hm⟩ := repJg (p := p) (Nat.add_zero j0) r0
  exact ULink.srcOK_box hq hR hC ha0 hbs (ULink.mulT_of hR hM) (H h0 hw hr ha hm) hcs hms hmk hsrc hb
theorem srcEg (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true)
    (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ULink.ub p.a0 (i + 2)) {j0 X K : ℕ} {V0 V1 : Pilot.Check95.WR}
    {cs ms mk : List ℕ}
    (H : ChainUW.Rep p.w K V0.P0 ((ULink.oIQ p (ULink.chiQ p j0)).u0 0) →
      ChainUW.Rep p.w K V1.P0 ((ULink.oIQ p (ULink.chiQ p j0)).u0 1) →
      ChainUW.Rep p.w K V0.W ((ULink.oIQ p (ULink.chiQ p j0)).uw 0) →
      ChainUW.Rep p.w K V1.W ((ULink.oIQ p (ULink.chiQ p j0)).uw 1) →
      ChainUW.Rep p.w K V0.R1 ((ULink.oIQ p (ULink.chiQ p j0)).ur 0) →
      ChainUW.Rep p.w K V1.R1 ((ULink.oIQ p (ULink.chiQ p j0)).ur 1) →
      ChainUW.Rep p.w K V0.A ((ULink.oIQ p (ULink.chiQ p j0)).ua 0) →
      ChainUW.Rep p.w K V1.A ((ULink.oIQ p (ULink.chiQ p j0)).ua 1) →
      ChainUW.Rep p.w K V0.Am ((ULink.oIQ p (ULink.chiQ p j0)).um 0) →
      ChainUW.Rep p.w K V1.Am ((ULink.oIQ p (ULink.chiQ p j0)).um 1) →
      UBox.BoxOut p.w p.nW 2 UBox.tE cs ms mk (ULink.oIQ p (ULink.chiQ p j0)) X)
    (r0 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V0 j0)
    (r1 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V1 (j0 + 1))
    (hM : ULink.mulTB p.t p.q j0 2 UBox.tE = true)
    (hcs : ∀ i < 6, ∀ c < 2, cs.getD (2 * i + c) 0 = p.cs.getD i 0)
    (hms : ∀ i < 6, ∀ c < 2, ms.getD (2 * i + c) 0 = p.ms.getD i 0)
    (hmk : ∀ i < 6, mk.getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, ∀ c < 2, (p.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 2 * i + c))
    (hb : ∀ c < 2, p.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p (i + 2) (j0 + c) := by
  obtain ⟨a0, aw, ar, aa, am⟩ := repJg (p := p) (Nat.add_zero j0) r0
  obtain ⟨b0, bw, br, ba, bm⟩ := repJg (p := p) (j0 := j0) (c := 1) rfl r1
  exact ULink.srcOK_box hq hR hC ha0 hbs (ULink.mulT_of hR hM) (H a0 b0 aw bw ar br aa ba am bm) hcs hms hmk hsrc hb
theorem srcB2 (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true)
    (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ULink.ub p.a0 (i + 2)) {j0 X K : ℕ} {V0 V1 : Pilot.Check95.WR}
    {T : ℕ → ℕ → ℕ → ℤ} {cs ms mk : List ℕ}
    (H : ChainBW.RepL p.w K [V0.P0, V1.P0] (ULink.oIQ p (ULink.chiQ p j0)).u0 → 2 ≤ [V0.P0, V1.P0].length →
      ChainBW.RepL p.w K [V0.W, V1.W] (ULink.oIQ p (ULink.chiQ p j0)).uw → 2 ≤ [V0.W, V1.W].length →
      ChainBW.RepL p.w K [V0.R1, V1.R1] (ULink.oIQ p (ULink.chiQ p j0)).ur → 2 ≤ [V0.R1, V1.R1].length →
      ChainBW.RepL p.w K [V0.A, V1.A] (ULink.oIQ p (ULink.chiQ p j0)).ua → 2 ≤ [V0.A, V1.A].length →
      ChainBW.RepL p.w K [V0.Am, V1.Am] (ULink.oIQ p (ULink.chiQ p j0)).um → 2 ≤ [V0.Am, V1.Am].length →
      UBox.BoxOut p.w p.nW 2 T cs ms mk (ULink.oIQ p (ULink.chiQ p j0)) X)
    (r0 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V0 j0)
    (r1 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V1 (j0 + 1))
    (hM : ULink.mulTB p.t p.q j0 2 T = true)
    (hcs : ∀ i < 6, ∀ c < 2, cs.getD (2 * i + c) 0 = p.cs.getD i 0)
    (hms : ∀ i < 6, ∀ c < 2, ms.getD (2 * i + c) 0 = p.ms.getD i 0)
    (hmk : ∀ i < 6, mk.getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, ∀ c < 2, (p.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 2 * i + c))
    (hb : ∀ c < 2, p.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p (i + 2) (j0 + c) := by
  obtain ⟨a0, aw, ar, aa, am⟩ := repJg (p := p) (Nat.add_zero j0) r0
  obtain ⟨b0, bw, br, ba, bm⟩ := repJg (p := p) (j0 := j0) (c := 1) rfl r1
  exact ULink.srcOK_box hq hR hC ha0 hbs (ULink.mulT_of hR hM)
    (H (repL2 a0 b0) le_rfl (repL2 aw bw) le_rfl (repL2 ar br) le_rfl (repL2 aa ba) le_rfl (repL2 am bm) le_rfl)
    hcs hms hmk hsrc hb
theorem srcB4 (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true)
    (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ULink.ub p.a0 (i + 2)) {j0 X K : ℕ} {V0 V1 V2 V3 : Pilot.Check95.WR}
    {T : ℕ → ℕ → ℕ → ℤ} {cs ms mk : List ℕ}
    (H : ChainBW.RepL p.w K [V0.P0, V1.P0, V2.P0, V3.P0] (ULink.oIQ p (ULink.chiQ p j0)).u0 →
      4 ≤ [V0.P0, V1.P0, V2.P0, V3.P0].length →
      ChainBW.RepL p.w K [V0.W, V1.W, V2.W, V3.W] (ULink.oIQ p (ULink.chiQ p j0)).uw →
      4 ≤ [V0.W, V1.W, V2.W, V3.W].length →
      ChainBW.RepL p.w K [V0.R1, V1.R1, V2.R1, V3.R1] (ULink.oIQ p (ULink.chiQ p j0)).ur →
      4 ≤ [V0.R1, V1.R1, V2.R1, V3.R1].length →
      ChainBW.RepL p.w K [V0.A, V1.A, V2.A, V3.A] (ULink.oIQ p (ULink.chiQ p j0)).ua →
      4 ≤ [V0.A, V1.A, V2.A, V3.A].length →
      ChainBW.RepL p.w K [V0.Am, V1.Am, V2.Am, V3.Am] (ULink.oIQ p (ULink.chiQ p j0)).um →
      4 ≤ [V0.Am, V1.Am, V2.Am, V3.Am].length →
      UBox.BoxOut p.w p.nW 4 T cs ms mk (ULink.oIQ p (ULink.chiQ p j0)) X)
    (r0 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V0 j0)
    (r1 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V1 (j0 + 1))
    (r2 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V2 (j0 + 2))
    (r3 : UWordF.RepC5 p.q p.t p.P.R p.M Node.cap p.a0 p.w K V3 (j0 + 3))
    (hM : ULink.mulTB p.t p.q j0 4 T = true)
    (hcs : ∀ i < 6, ∀ c < 4, cs.getD (4 * i + c) 0 = p.cs.getD i 0)
    (hms : ∀ i < 6, ∀ c < 4, ms.getD (4 * i + c) 0 = p.ms.getD i 0)
    (hmk : ∀ i < 6, mk.getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, ∀ c < 4, (p.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 4 * i + c))
    (hb : ∀ c < 4, p.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p (i + 2) (j0 + c) := by
  obtain ⟨a0, aw, ar, aa, am⟩ := repJg (p := p) (Nat.add_zero j0) r0
  obtain ⟨b0, bw, br, ba, bm⟩ := repJg (p := p) (j0 := j0) (c := 1) rfl r1
  obtain ⟨c0, cw, cr, ca, cm⟩ := repJg (p := p) (j0 := j0) (c := 2) rfl r2
  obtain ⟨d0, dw, dr, da, dm⟩ := repJg (p := p) (j0 := j0) (c := 3) rfl r3
  exact ULink.srcOK_box hq hR hC ha0 hbs (ULink.mulT_of hR hM)
    (H (repL4 a0 b0 c0 d0) le_rfl (repL4 aw bw cw dw) le_rfl (repL4 ar br cr dr) le_rfl (repL4 aa ba ca da) le_rfl
      (repL4 am bm cm dm) le_rfl)
    hcs hms hmk hsrc hb
end Box
def tG (i i2 c : ℕ) : ℤ :=
  if c = 0 then (if i = 0 ∧ i2 = 0 then 1 else if i = 1 ∧ i2 = 1 then -1 else 0)
  else if c = 1 then (if i + i2 = 1 then 1 else 0) else 0
def tC12 (i i2 c : ℕ) : ℤ :=
  if i + i2 < 4 then (if c = i + i2 then 1 else 0)
  else if i + i2 = 4 then (if c = 0 then -1 else if c = 2 then 1 else 0)
  else if i + i2 = 5 then (if c = 1 then -1 else if c = 3 then 1 else 0)
  else if i + i2 = 6 then (if c = 0 then -1 else 0) else 0
end CutSound.UWordF2
end
end
section
noncomputable section
namespace CutSound.LowU63
open CutSound.Word
def p63 : BridgeU.ParamsU :=
  ⟨63, 1399991, ThrQ63.P, 78, 29, 28, 12, 6, 268435456, 107422, 1288983, 175459, 791282, Pilot.LinT.t63,
   Pilot.Nd63.cs, Pilot.Nd63.bss, Pilot.Nd63.ms, Pilot.Nd63.src1, Pilot.Nd63.srcs, Pilot.Th63.tlWf, Pilot.Th63.thWf⟩
instance nz63 : NeZero p63.q := ⟨by decide⟩
theorem hq63 : p63.q ∣ LogShort.wheel := UW63.dvd63
theorem hR63 : ClassQ.resB p63.t p63.q = true := UW63.res63
theorem hC63 : OrdQD.Cov p63.P.R Node.cap p63.a0 p63.n1 := Glue63.WC63.cov
theorem ha063 : 1 ≤ p63.a0 := by decide
theorem hbs63 : ∀ i < 6, p63.bss.getD i 0 = ULink.ub p63.a0 (i + 2) := by decide +kernel
theorem hm63 : ChainUW.ULen 1045487 870028 694569 519111 343651 168193 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hmk63 : ∀ i < 6, [1045487, 870028, 694569, 519111, 343651, 168193].getD i 0 = p63.ms.getD i 0 := by
  decide +kernel
theorem plan63 : BridgeU.PlanU p63 where
  hJ0 := by decide +kernel
  hG := by decide +kernel
  hst := by decide +kernel
  hst5 := by decide +kernel
  hcov := by decide +kernel
  hmono := by decide +kernel
  htop := by decide +kernel
  h3 := by decide +kernel
  h16 := by decide +kernel
  hTW := by decide +kernel
  hw := by decide +kernel
  hB := by decide +kernel
  hbeta := by decide +kernel
  hbc := by decide +kernel
  hcm := by decide +kernel
  h1W := by decide +kernel
  hN := by decide +kernel
  hJ1 := by decide +kernel
  hJd := by decide +kernel
  orth := by decide +kernel
  hsl0 := by decide +kernel
  hb0 := by decide +kernel
  hb1 := by decide +kernel
  hch0 := by decide +kernel
  hch1 := by decide +kernel
  hsrc := by decide +kernel
  hsrc1 := by decide +kernel
  ress := by decide +kernel
def sideB (g off gb : ℕ) (xs : List ℕ) : Bool :=
  decide (g < 2) && decide (PagesQ9.gBase ThrQ63.P g + off = gb) &&
    decide (PagesQ9.gBase ThrQ63.P g + off + 4096 ≤ 107422) && decide (xs.length = 6) &&
    xs.all (fun x => decide (x < 36))
theorem ck (g off : ℕ) {gb : ℕ} {xs : List ℕ}
    (hok : Pilot.NodesLU.chkG 78 29 12 6 268435456 107422 1288983 175459 791282 Pilot.LinT.t63 Pilot.Nd63.cs
      Pilot.Nd63.bss Pilot.Nd63.src1 Pilot.Nd63.srcs gb xs (Pilot.CheckP.fldAt (96 * off) 392736 (p63.tlW g))
      (Pilot.CheckP.fldAt (96 * off) 392736 (p63.thW g)) = true)
    (hs : sideB g off gb xs = true) : BridgeU.ChkOK p63 (UNd.mkW p63 g off xs) := by
  simp only [sideB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hg, hgb⟩, hfit⟩, hlen⟩, hx⟩ := hs
  subst hgb
  have hnc : p63.t.nc = 36 := by decide +kernel
  exact UNd.chkOK_mkW p63 hok hg hfit fun s hs6 => by
    rw [hnc]
    exact hx _ (UWordF.getD_mem xs s (by rw [hlen]; exact hs6))
def s0 : List ℕ := [0, 1, 2, 3, 4, 5]
def s1 : List ℕ := [6, 7, 8, 9, 10, 11]
def s2 : List ℕ := [12, 13, 14, 15, 16, 17]
def s3 : List ℕ := [18, 19, 20, 21, 22, 23]
def s4 : List ℕ := [24, 25, 26, 27, 28, 29]
def s5 : List ℕ := [30, 31, 32, 33, 34, 35]
def sls : List (List ℕ) := [s0, s1, s2, s3, s4, s5]
def offs : ℕ → List ℕ
  | 0 => [0, 4091, 8182, 12273, 16364, 20455, 24546, 28637, 32728, 36819, 40910, 45001, 49092, 53183, 57274,
      61365, 61440]
  | 1 => [23645, 27736, 31827, 35918, 40009, 44100, 48191, 52282, 56373, 60464, 61440]
  | _ => []
abbrev mw (g off : ℕ) (xs : List ℕ) : BridgeU.ChkU := UNd.mkW p63 g off xs
def wsA : List BridgeU.ChkU :=
  [mw 0 0 s0, mw 0 0 s1, mw 0 0 s2, mw 0 0 s3, mw 0 0 s4, mw 0 0 s5,
   mw 0 4091 s0, mw 0 4091 s1, mw 0 4091 s2, mw 0 4091 s3, mw 0 4091 s4, mw 0 4091 s5,
   mw 0 8182 s0, mw 0 8182 s1, mw 0 8182 s2, mw 0 8182 s3, mw 0 8182 s4, mw 0 8182 s5,
   mw 0 12273 s0, mw 0 12273 s1, mw 0 12273 s2, mw 0 12273 s3, mw 0 12273 s4, mw 0 12273 s5,
   mw 0 16364 s0, mw 0 16364 s1, mw 0 16364 s2, mw 0 16364 s3, mw 0 16364 s4, mw 0 16364 s5,
   mw 0 20455 s0, mw 0 20455 s1, mw 0 20455 s2, mw 0 20455 s3, mw 0 20455 s4, mw 0 20455 s5,
   mw 0 24546 s0, mw 0 24546 s1, mw 0 24546 s2, mw 0 24546 s3, mw 0 24546 s4, mw 0 24546 s5]
def wsB : List BridgeU.ChkU :=
  [mw 0 28637 s0, mw 0 28637 s1, mw 0 28637 s2, mw 0 28637 s3, mw 0 28637 s4, mw 0 28637 s5,
   mw 0 32728 s0, mw 0 32728 s1, mw 0 32728 s2, mw 0 32728 s3, mw 0 32728 s4, mw 0 32728 s5,
   mw 0 36819 s0, mw 0 36819 s1, mw 0 36819 s2, mw 0 36819 s3, mw 0 36819 s4, mw 0 36819 s5,
   mw 0 40910 s0, mw 0 40910 s1, mw 0 40910 s2, mw 0 40910 s3, mw 0 40910 s4, mw 0 40910 s5,
   mw 0 45001 s0, mw 0 45001 s1, mw 0 45001 s2, mw 0 45001 s3, mw 0 45001 s4, mw 0 45001 s5,
   mw 0 49092 s0, mw 0 49092 s1, mw 0 49092 s2, mw 0 49092 s3, mw 0 49092 s4, mw 0 49092 s5,
   mw 0 53183 s0, mw 0 53183 s1, mw 0 53183 s2, mw 0 53183 s3, mw 0 53183 s4, mw 0 53183 s5]
def wsC : List BridgeU.ChkU :=
  [mw 0 57274 s0, mw 0 57274 s1, mw 0 57274 s2, mw 0 57274 s3, mw 0 57274 s4, mw 0 57274 s5,
   mw 0 61365 s0, mw 0 61365 s1, mw 0 61365 s2, mw 0 61365 s3, mw 0 61365 s4, mw 0 61365 s5,
   mw 0 61440 s0, mw 0 61440 s1, mw 0 61440 s2, mw 0 61440 s3, mw 0 61440 s4, mw 0 61440 s5,
   mw 1 23645 s0, mw 1 23645 s1, mw 1 23645 s2, mw 1 23645 s3, mw 1 23645 s4, mw 1 23645 s5,
   mw 1 27736 s0, mw 1 27736 s1, mw 1 27736 s2, mw 1 27736 s3, mw 1 27736 s4, mw 1 27736 s5,
   mw 1 31827 s0, mw 1 31827 s1, mw 1 31827 s2, mw 1 31827 s3, mw 1 31827 s4, mw 1 31827 s5,
   mw 1 35918 s0, mw 1 35918 s1, mw 1 35918 s2, mw 1 35918 s3, mw 1 35918 s4, mw 1 35918 s5]
def wsD : List BridgeU.ChkU :=
  [mw 1 40009 s0, mw 1 40009 s1, mw 1 40009 s2, mw 1 40009 s3, mw 1 40009 s4, mw 1 40009 s5,
   mw 1 44100 s0, mw 1 44100 s1, mw 1 44100 s2, mw 1 44100 s3, mw 1 44100 s4, mw 1 44100 s5,
   mw 1 48191 s0, mw 1 48191 s1, mw 1 48191 s2, mw 1 48191 s3, mw 1 48191 s4, mw 1 48191 s5,
   mw 1 52282 s0, mw 1 52282 s1, mw 1 52282 s2, mw 1 52282 s3, mw 1 52282 s4, mw 1 52282 s5,
   mw 1 56373 s0, mw 1 56373 s1, mw 1 56373 s2, mw 1 56373 s3, mw 1 56373 s4, mw 1 56373 s5,
   mw 1 60464 s0, mw 1 60464 s1, mw 1 60464 s2, mw 1 60464 s3, mw 1 60464 s4, mw 1 60464 s5,
   mw 1 61440 s0, mw 1 61440 s1, mw 1 61440 s2, mw 1 61440 s3, mw 1 61440 s4, mw 1 61440 s5]
def ws63 : List BridgeU.ChkU := wsA ++ wsB ++ wsC ++ wsD
theorem fa2 {l1 l2 : List BridgeU.ChkU} (h1 : ∀ w ∈ l1, BridgeU.ChkOK p63 w) (h2 : ∀ w ∈ l2, BridgeU.ChkOK p63 w) :
    ∀ w ∈ l1 ++ l2, BridgeU.ChkOK p63 w :=
  fun w hw => (List.mem_append.mp hw).elim (h1 w) (h2 w)
set_option maxRecDepth 8192 in
theorem chksA : ∀ w ∈ wsA, BridgeU.ChkOK p63 w := by
  simp only [wsA, List.forall_mem_cons]
  exact ⟨ck 0 0 Pilot.Nd63.chkU0_0_0 (by decide), ck 0 0 Pilot.Nd63.chkU0_0_1 (by decide),
    ck 0 0 Pilot.Nd63.chkU0_0_2 (by decide), ck 0 0 Pilot.Nd63.chkU0_0_3 (by decide),
    ck 0 0 Pilot.Nd63.chkU0_0_4 (by decide), ck 0 0 Pilot.Nd63.chkU0_0_5 (by decide),
    ck 0 4091 Pilot.Nd63.chkU0_1_0 (by decide), ck 0 4091 Pilot.Nd63.chkU0_1_1 (by decide),
    ck 0 4091 Pilot.Nd63.chkU0_1_2 (by decide), ck 0 4091 Pilot.Nd63.chkU0_1_3 (by decide),
    ck 0 4091 Pilot.Nd63.chkU0_1_4 (by decide), ck 0 4091 Pilot.Nd63.chkU0_1_5 (by decide),
    ck 0 8182 Pilot.Nd63.chkU0_2_0 (by decide), ck 0 8182 Pilot.Nd63.chkU0_2_1 (by decide),
    ck 0 8182 Pilot.Nd63.chkU0_2_2 (by decide), ck 0 8182 Pilot.Nd63.chkU0_2_3 (by decide),
    ck 0 8182 Pilot.Nd63.chkU0_2_4 (by decide), ck 0 8182 Pilot.Nd63.chkU0_2_5 (by decide),
    ck 0 12273 Pilot.Nd63.chkU0_3_0 (by decide), ck 0 12273 Pilot.Nd63.chkU0_3_1 (by decide),
    ck 0 12273 Pilot.Nd63.chkU0_3_2 (by decide), ck 0 12273 Pilot.Nd63.chkU0_3_3 (by decide),
    ck 0 12273 Pilot.Nd63.chkU0_3_4 (by decide), ck 0 12273 Pilot.Nd63.chkU0_3_5 (by decide),
    ck 0 16364 Pilot.Nd63.chkU0_4_0 (by decide), ck 0 16364 Pilot.Nd63.chkU0_4_1 (by decide),
    ck 0 16364 Pilot.Nd63.chkU0_4_2 (by decide), ck 0 16364 Pilot.Nd63.chkU0_4_3 (by decide),
    ck 0 16364 Pilot.Nd63.chkU0_4_4 (by decide), ck 0 16364 Pilot.Nd63.chkU0_4_5 (by decide),
    ck 0 20455 Pilot.Nd63.chkU0_5_0 (by decide), ck 0 20455 Pilot.Nd63.chkU0_5_1 (by decide),
    ck 0 20455 Pilot.Nd63.chkU0_5_2 (by decide), ck 0 20455 Pilot.Nd63.chkU0_5_3 (by decide),
    ck 0 20455 Pilot.Nd63.chkU0_5_4 (by decide), ck 0 20455 Pilot.Nd63.chkU0_5_5 (by decide),
    ck 0 24546 Pilot.Nd63.chkU0_6_0 (by decide), ck 0 24546 Pilot.Nd63.chkU0_6_1 (by decide),
    ck 0 24546 Pilot.Nd63.chkU0_6_2 (by decide), ck 0 24546 Pilot.Nd63.chkU0_6_3 (by decide),
    ck 0 24546 Pilot.Nd63.chkU0_6_4 (by decide), ck 0 24546 Pilot.Nd63.chkU0_6_5 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksB : ∀ w ∈ wsB, BridgeU.ChkOK p63 w := by
  simp only [wsB, List.forall_mem_cons]
  exact ⟨ck 0 28637 Pilot.Nd63.chkU0_7_0 (by decide), ck 0 28637 Pilot.Nd63.chkU0_7_1 (by decide),
    ck 0 28637 Pilot.Nd63.chkU0_7_2 (by decide), ck 0 28637 Pilot.Nd63.chkU0_7_3 (by decide),
    ck 0 28637 Pilot.Nd63.chkU0_7_4 (by decide), ck 0 28637 Pilot.Nd63.chkU0_7_5 (by decide),
    ck 0 32728 Pilot.Nd63.chkU0_8_0 (by decide), ck 0 32728 Pilot.Nd63.chkU0_8_1 (by decide),
    ck 0 32728 Pilot.Nd63.chkU0_8_2 (by decide), ck 0 32728 Pilot.Nd63.chkU0_8_3 (by decide),
    ck 0 32728 Pilot.Nd63.chkU0_8_4 (by decide), ck 0 32728 Pilot.Nd63.chkU0_8_5 (by decide),
    ck 0 36819 Pilot.Nd63.chkU0_9_0 (by decide), ck 0 36819 Pilot.Nd63.chkU0_9_1 (by decide),
    ck 0 36819 Pilot.Nd63.chkU0_9_2 (by decide), ck 0 36819 Pilot.Nd63.chkU0_9_3 (by decide),
    ck 0 36819 Pilot.Nd63.chkU0_9_4 (by decide), ck 0 36819 Pilot.Nd63.chkU0_9_5 (by decide),
    ck 0 40910 Pilot.Nd63.chkU0_10_0 (by decide), ck 0 40910 Pilot.Nd63.chkU0_10_1 (by decide),
    ck 0 40910 Pilot.Nd63.chkU0_10_2 (by decide), ck 0 40910 Pilot.Nd63.chkU0_10_3 (by decide),
    ck 0 40910 Pilot.Nd63.chkU0_10_4 (by decide), ck 0 40910 Pilot.Nd63.chkU0_10_5 (by decide),
    ck 0 45001 Pilot.Nd63.chkU0_11_0 (by decide), ck 0 45001 Pilot.Nd63.chkU0_11_1 (by decide),
    ck 0 45001 Pilot.Nd63.chkU0_11_2 (by decide), ck 0 45001 Pilot.Nd63.chkU0_11_3 (by decide),
    ck 0 45001 Pilot.Nd63.chkU0_11_4 (by decide), ck 0 45001 Pilot.Nd63.chkU0_11_5 (by decide),
    ck 0 49092 Pilot.Nd63.chkU0_12_0 (by decide), ck 0 49092 Pilot.Nd63.chkU0_12_1 (by decide),
    ck 0 49092 Pilot.Nd63.chkU0_12_2 (by decide), ck 0 49092 Pilot.Nd63.chkU0_12_3 (by decide),
    ck 0 49092 Pilot.Nd63.chkU0_12_4 (by decide), ck 0 49092 Pilot.Nd63.chkU0_12_5 (by decide),
    ck 0 53183 Pilot.Nd63.chkU0_13_0 (by decide), ck 0 53183 Pilot.Nd63.chkU0_13_1 (by decide),
    ck 0 53183 Pilot.Nd63.chkU0_13_2 (by decide), ck 0 53183 Pilot.Nd63.chkU0_13_3 (by decide),
    ck 0 53183 Pilot.Nd63.chkU0_13_4 (by decide), ck 0 53183 Pilot.Nd63.chkU0_13_5 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksC : ∀ w ∈ wsC, BridgeU.ChkOK p63 w := by
  simp only [wsC, List.forall_mem_cons]
  exact ⟨ck 0 57274 Pilot.Nd63.chkU0_14_0 (by decide), ck 0 57274 Pilot.Nd63.chkU0_14_1 (by decide),
    ck 0 57274 Pilot.Nd63.chkU0_14_2 (by decide), ck 0 57274 Pilot.Nd63.chkU0_14_3 (by decide),
    ck 0 57274 Pilot.Nd63.chkU0_14_4 (by decide), ck 0 57274 Pilot.Nd63.chkU0_14_5 (by decide),
    ck 0 61365 Pilot.Nd63.chkU0_15_0 (by decide), ck 0 61365 Pilot.Nd63.chkU0_15_1 (by decide),
    ck 0 61365 Pilot.Nd63.chkU0_15_2 (by decide), ck 0 61365 Pilot.Nd63.chkU0_15_3 (by decide),
    ck 0 61365 Pilot.Nd63.chkU0_15_4 (by decide), ck 0 61365 Pilot.Nd63.chkU0_15_5 (by decide),
    ck 0 61440 Pilot.Nd63.chkU0_16_0 (by decide), ck 0 61440 Pilot.Nd63.chkU0_16_1 (by decide),
    ck 0 61440 Pilot.Nd63.chkU0_16_2 (by decide), ck 0 61440 Pilot.Nd63.chkU0_16_3 (by decide),
    ck 0 61440 Pilot.Nd63.chkU0_16_4 (by decide), ck 0 61440 Pilot.Nd63.chkU0_16_5 (by decide),
    ck 1 23645 Pilot.Nd63.chkU1_0_0 (by decide), ck 1 23645 Pilot.Nd63.chkU1_0_1 (by decide),
    ck 1 23645 Pilot.Nd63.chkU1_0_2 (by decide), ck 1 23645 Pilot.Nd63.chkU1_0_3 (by decide),
    ck 1 23645 Pilot.Nd63.chkU1_0_4 (by decide), ck 1 23645 Pilot.Nd63.chkU1_0_5 (by decide),
    ck 1 27736 Pilot.Nd63.chkU1_1_0 (by decide), ck 1 27736 Pilot.Nd63.chkU1_1_1 (by decide),
    ck 1 27736 Pilot.Nd63.chkU1_1_2 (by decide), ck 1 27736 Pilot.Nd63.chkU1_1_3 (by decide),
    ck 1 27736 Pilot.Nd63.chkU1_1_4 (by decide), ck 1 27736 Pilot.Nd63.chkU1_1_5 (by decide),
    ck 1 31827 Pilot.Nd63.chkU1_2_0 (by decide), ck 1 31827 Pilot.Nd63.chkU1_2_1 (by decide),
    ck 1 31827 Pilot.Nd63.chkU1_2_2 (by decide), ck 1 31827 Pilot.Nd63.chkU1_2_3 (by decide),
    ck 1 31827 Pilot.Nd63.chkU1_2_4 (by decide), ck 1 31827 Pilot.Nd63.chkU1_2_5 (by decide),
    ck 1 35918 Pilot.Nd63.chkU1_3_0 (by decide), ck 1 35918 Pilot.Nd63.chkU1_3_1 (by decide),
    ck 1 35918 Pilot.Nd63.chkU1_3_2 (by decide), ck 1 35918 Pilot.Nd63.chkU1_3_3 (by decide),
    ck 1 35918 Pilot.Nd63.chkU1_3_4 (by decide), ck 1 35918 Pilot.Nd63.chkU1_3_5 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksD : ∀ w ∈ wsD, BridgeU.ChkOK p63 w := by
  simp only [wsD, List.forall_mem_cons]
  exact ⟨ck 1 40009 Pilot.Nd63.chkU1_4_0 (by decide), ck 1 40009 Pilot.Nd63.chkU1_4_1 (by decide),
    ck 1 40009 Pilot.Nd63.chkU1_4_2 (by decide), ck 1 40009 Pilot.Nd63.chkU1_4_3 (by decide),
    ck 1 40009 Pilot.Nd63.chkU1_4_4 (by decide), ck 1 40009 Pilot.Nd63.chkU1_4_5 (by decide),
    ck 1 44100 Pilot.Nd63.chkU1_5_0 (by decide), ck 1 44100 Pilot.Nd63.chkU1_5_1 (by decide),
    ck 1 44100 Pilot.Nd63.chkU1_5_2 (by decide), ck 1 44100 Pilot.Nd63.chkU1_5_3 (by decide),
    ck 1 44100 Pilot.Nd63.chkU1_5_4 (by decide), ck 1 44100 Pilot.Nd63.chkU1_5_5 (by decide),
    ck 1 48191 Pilot.Nd63.chkU1_6_0 (by decide), ck 1 48191 Pilot.Nd63.chkU1_6_1 (by decide),
    ck 1 48191 Pilot.Nd63.chkU1_6_2 (by decide), ck 1 48191 Pilot.Nd63.chkU1_6_3 (by decide),
    ck 1 48191 Pilot.Nd63.chkU1_6_4 (by decide), ck 1 48191 Pilot.Nd63.chkU1_6_5 (by decide),
    ck 1 52282 Pilot.Nd63.chkU1_7_0 (by decide), ck 1 52282 Pilot.Nd63.chkU1_7_1 (by decide),
    ck 1 52282 Pilot.Nd63.chkU1_7_2 (by decide), ck 1 52282 Pilot.Nd63.chkU1_7_3 (by decide),
    ck 1 52282 Pilot.Nd63.chkU1_7_4 (by decide), ck 1 52282 Pilot.Nd63.chkU1_7_5 (by decide),
    ck 1 56373 Pilot.Nd63.chkU1_8_0 (by decide), ck 1 56373 Pilot.Nd63.chkU1_8_1 (by decide),
    ck 1 56373 Pilot.Nd63.chkU1_8_2 (by decide), ck 1 56373 Pilot.Nd63.chkU1_8_3 (by decide),
    ck 1 56373 Pilot.Nd63.chkU1_8_4 (by decide), ck 1 56373 Pilot.Nd63.chkU1_8_5 (by decide),
    ck 1 60464 Pilot.Nd63.chkU1_9_0 (by decide), ck 1 60464 Pilot.Nd63.chkU1_9_1 (by decide),
    ck 1 60464 Pilot.Nd63.chkU1_9_2 (by decide), ck 1 60464 Pilot.Nd63.chkU1_9_3 (by decide),
    ck 1 60464 Pilot.Nd63.chkU1_9_4 (by decide), ck 1 60464 Pilot.Nd63.chkU1_9_5 (by decide),
    ck 1 61440 Pilot.Nd63.chkU1_10_0 (by decide), ck 1 61440 Pilot.Nd63.chkU1_10_1 (by decide),
    ck 1 61440 Pilot.Nd63.chkU1_10_2 (by decide), ck 1 61440 Pilot.Nd63.chkU1_10_3 (by decide),
    ck 1 61440 Pilot.Nd63.chkU1_10_4 (by decide), ck 1 61440 Pilot.Nd63.chkU1_10_5 (by decide),
    fun _ h => by simp at h⟩
theorem chks63 : ∀ w ∈ ws63, BridgeU.ChkOK p63 w := by
  unfold ws63
  exact fa2 (fa2 (fa2 chksA chksB) chksC) chksD
theorem nd63 : BridgeU.NdFactsU p63 ws63 :=
  ⟨plan63, chks63, UNd.cover_of_cv offs sls (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem lc (V : ℕ) : Pilot.NodesU.recC 29 0 791282 791282 V < 2 ^ 768 :=
  UWord.recC0_lt (by norm_num) (by norm_num) _ _ _
theorem lT (V : ℕ) : Pilot.NodesU.recT 78 0 791282 V < 2 ^ 768 :=
  lt_of_lt_of_le (UWord.recT0_lt (by norm_num) (by norm_num) _ _) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
theorem lt8 {a b c d e f g h : ℕ} (ha : a < 2 ^ 768) (hb : b < 2 ^ 768) (hc : c < 2 ^ 768) (hd : d < 2 ^ 768)
    (he : e < 2 ^ 768) (hf : f < 2 ^ 768) (hg : g < 2 ^ 768) (hh : h < 2 ^ 768) :
    ∀ x ∈ [a, b, c, d, e, f, g, h], x < 2 ^ 768 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
theorem lt4 {a b c d : ℕ} (ha : a < 2 ^ 768) (hb : b < 2 ^ 768) (hc : c < 2 ^ 768) (hd : d < 2 ^ 768) :
    ∀ x ∈ [a, b, c, d], x < 2 ^ 768 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption
theorem gd0 {a0 : ℕ} {l : List ℕ} : (a0 :: l).getD 0 0 = a0 := rfl
theorem gd1 {a0 a1 : ℕ} {l : List ℕ} : (a0 :: a1 :: l).getD 1 0 = a1 := rfl
theorem gd2 {a0 a1 a2 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: l).getD 2 0 = a2 := rfl
theorem gd3 {a0 a1 a2 a3 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: l).getD 3 0 = a3 := rfl
theorem gd4 {a0 a1 a2 a3 a4 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: a4 :: l).getD 4 0 = a4 := rfl
theorem gd5 {a0 a1 a2 a3 a4 a5 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).getD 5 0 = a5 := rfl
theorem gd6 {a0 a1 a2 a3 a4 a5 a6 : ℕ} {l : List ℕ} :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).getD 6 0 = a6 := rfl
theorem gd7 {a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} {l : List ℕ} :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).getD 7 0 = a7 := rfl
theorem oneC {j e X : ℕ} {xs : List ℕ} (hs : p63.srcs1.getD j (0, 0, 0) = (1, X, e))
    (hX : X = Pilot.NodesU.catW 768 xs) (hxs : ∀ x ∈ xs, x < 2 ^ 768) (he : e < xs.length)
    (hxe : xs.getD e 0 = Pilot.NodesU.recC 29 0 791282 791282 (Pilot.Q63.wr j).A) (hb : p63.t.biasA j ≠ 0)
    (r : UWordF.RepC5 p63.q p63.t p63.P.R p63.M Node.cap p63.a0 29 1045487 (Pilot.Q63.wr j) j) :
    BridgeU.SrcOK p63 1 j := by
  obtain ⟨-, -, -, ha, -⟩ := r
  exact UWord.srcOK_oneC (p := p63) hs hX hxs he hxe hb
    (UWord.rep_dU1 (p := p63) hq63 hR63 (K := 1045487) (by decide) ha)
theorem tB63 : UWord.TOutB p63.TW p63.nW p63.B [938065, 762606, 587147, 411689, 236229, 60771]
    [1045487, 870028, 694569, 519111, 343651, 168193]
    (UBox.tlev (UWord.tIn p63) ⟨1045487, 870028, 694569, 519111, 343651, 168193⟩) Pilot.Nd63.xT.val := by
  obtain ⟨t0, tw, tr, ta, tm⟩ := UWordF.tWords (p := p63) hR63 UW63.hp63 hq63 (by decide) Glue63.WC63
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW63.fit63 UW63.hFT63
  obtain ⟨b0, bw, br, ba, bm, -⟩ := UWordF.tBounds (p := p63) hR63 UW63.hp63 hq63 (by decide) Glue63.WC63
    (by decide) (by decide +kernel) UW63.fit63 (by decide)
  have w0 := congrArg Pilot.Check95.WR.P0 UW63.wr0
  have ww := congrArg Pilot.Check95.WR.W UW63.wr0
  have wr' := congrArg Pilot.Check95.WR.R1 UW63.wr0
  have wa := congrArg Pilot.Check95.WR.A UW63.wr0
  have wm := congrArg Pilot.Check95.WR.Am UW63.wr0
  exact UBoxT3.boxT3_out (I := UWord.tIn p63) Pilot.Nd63.xT.property Pilot.Nd63.kT (w0.trans t0) (ww.trans tw)
    (wr'.trans tr) (wa.trans ta) (wm.trans tm) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm63
    (by decide +kernel) b0 bw br ba bm rfl
theorem tIn_na (p : BridgeU.ParamsU) [NeZero p.q] : (UWord.tIn p).na = p.n1 := rfl
theorem tIn_fa (p : BridgeU.ParamsU) [NeZero p.q] :
    (UWord.tIn p).fa = UWord.totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) p.a0 := rfl
theorem hVA : (Pilot.Q63.wr 0).A = packed p63.TW p63.n1 (BridgeU.totU p63 1) := by
  obtain ⟨-, -, -, ta, -⟩ := UWordF.tWords (p := p63) hR63 UW63.hp63 hq63 (by decide) Glue63.WC63
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW63.fit63 UW63.hFT63
  rw [tIn_na, tIn_fa] at ta
  refine ((congrArg Pilot.Check95.WR.A UW63.wr0).trans ta).trans
    (pack_congr p63.TW p63.n1 (f := UWord.totF (ChainLinkG.Fk (ClassQ.kq p63.q) p63.P.R p63.M Node.cap 1) p63.a0)
      (g := BridgeU.totU p63 1) fun L _ => ?_)
  exact (UWord.totU_totF plan63 hq63 hR63 le_rfl (by norm_num) L).symm
theorem hlt1 : ∀ L < p63.n1, BridgeU.totU p63 1 L < 2 ^ p63.B := by
  obtain ⟨-, -, -, -, -, hA⟩ := UWordF.tBounds (p := p63) hR63 UW63.hp63 hq63 (by decide) Glue63.WC63
    (by decide) (by decide +kernel) UW63.fit63 (by decide)
  intro L _
  rw [UWord.totU_totF plan63 hq63 hR63 le_rfl (by norm_num) L]
  exact hA L
theorem o0 : BridgeU.SrcOK p63 1 0 :=
  UWord.srcOK_oneT plan63 (X := Pilot.Nd63.x1_0.val) rfl Pilot.Nd63.x1_0.property hVA hlt1
theorem o1 : BridgeU.SrcOK p63 1 1 := oneC (j := 1) (e := 1) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd1
  (by decide +kernel) UW63.rc1
theorem o2 : BridgeU.SrcOK p63 1 2 := oneC (j := 2) (e := 2) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd2
  (by decide +kernel) UW63.rc2
theorem o3 : BridgeU.SrcOK p63 1 3 := oneC (j := 3) (e := 3) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd3
  (by decide +kernel) UW63.rc3
theorem o4 : BridgeU.SrcOK p63 1 4 := oneC (j := 4) (e := 4) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd4
  (by decide +kernel) UW63.rc4
theorem o5 : BridgeU.SrcOK p63 1 5 := oneC (j := 5) (e := 5) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd5
  (by decide +kernel) UW63.rc5
theorem o6 : BridgeU.SrcOK p63 1 6 := oneC (j := 6) (e := 6) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd6
  (by decide +kernel) UW63.rc6
theorem o7 : BridgeU.SrcOK p63 1 7 := oneC (j := 7) (e := 7) (X := Pilot.Nd63.x1_0.val) rfl
  Pilot.Nd63.x1_0.property (lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd7
  (by decide +kernel) UW63.rc7
theorem o8 : BridgeU.SrcOK p63 1 8 := oneC (j := 8) (e := 0) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd0
  (by decide +kernel) UW63.rc8
theorem o9 : BridgeU.SrcOK p63 1 9 := oneC (j := 9) (e := 1) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd1
  (by decide +kernel) UW63.rc9
theorem o10 : BridgeU.SrcOK p63 1 10 := oneC (j := 10) (e := 2) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd2
  (by decide +kernel) UW63.rc10
theorem o11 : BridgeU.SrcOK p63 1 11 := oneC (j := 11) (e := 3) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd3
  (by decide +kernel) UW63.rc11
theorem o12 : BridgeU.SrcOK p63 1 12 := oneC (j := 12) (e := 4) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd4
  (by decide +kernel) UW63.rc12
theorem o13 : BridgeU.SrcOK p63 1 13 := oneC (j := 13) (e := 5) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd5
  (by decide +kernel) UW63.rc13
theorem o14 : BridgeU.SrcOK p63 1 14 := oneC (j := 14) (e := 6) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd6
  (by decide +kernel) UW63.rc14
theorem o15 : BridgeU.SrcOK p63 1 15 := oneC (j := 15) (e := 7) (X := Pilot.Nd63.x1_1.val) rfl
  Pilot.Nd63.x1_1.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd7
  (by decide +kernel) UW63.rc15
theorem o16 : BridgeU.SrcOK p63 1 16 := oneC (j := 16) (e := 0) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd0
  (by decide +kernel) UW63.rc16
theorem o17 : BridgeU.SrcOK p63 1 17 := oneC (j := 17) (e := 1) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd1
  (by decide +kernel) UW63.rc17
theorem o18 : BridgeU.SrcOK p63 1 18 := oneC (j := 18) (e := 2) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd2
  (by decide +kernel) UW63.rc18
theorem o19 : BridgeU.SrcOK p63 1 19 := oneC (j := 19) (e := 3) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd3
  (by decide +kernel) UW63.rc19
theorem o20 : BridgeU.SrcOK p63 1 20 := oneC (j := 20) (e := 4) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd4
  (by decide +kernel) UW63.rc20
theorem o21 : BridgeU.SrcOK p63 1 21 := oneC (j := 21) (e := 5) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd5
  (by decide +kernel) UW63.rc21
theorem o22 : BridgeU.SrcOK p63 1 22 := oneC (j := 22) (e := 6) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd6
  (by decide +kernel) UW63.rc22
theorem o23 : BridgeU.SrcOK p63 1 23 := oneC (j := 23) (e := 7) (X := Pilot.Nd63.x1_2.val) rfl
  Pilot.Nd63.x1_2.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd7
  (by decide +kernel) UW63.rc23
theorem o24 : BridgeU.SrcOK p63 1 24 := oneC (j := 24) (e := 0) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd0
  (by decide +kernel) UW63.rc24
theorem o25 : BridgeU.SrcOK p63 1 25 := oneC (j := 25) (e := 1) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd1
  (by decide +kernel) UW63.rc25
theorem o26 : BridgeU.SrcOK p63 1 26 := oneC (j := 26) (e := 2) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd2
  (by decide +kernel) UW63.rc26
theorem o27 : BridgeU.SrcOK p63 1 27 := oneC (j := 27) (e := 3) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd3
  (by decide +kernel) UW63.rc27
theorem o28 : BridgeU.SrcOK p63 1 28 := oneC (j := 28) (e := 4) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd4
  (by decide +kernel) UW63.rc28
theorem o29 : BridgeU.SrcOK p63 1 29 := oneC (j := 29) (e := 5) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd5
  (by decide +kernel) UW63.rc29
theorem o30 : BridgeU.SrcOK p63 1 30 := oneC (j := 30) (e := 6) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd6
  (by decide +kernel) UW63.rc30
theorem o31 : BridgeU.SrcOK p63 1 31 := oneC (j := 31) (e := 7) (X := Pilot.Nd63.x1_3.val) rfl
  Pilot.Nd63.x1_3.property (lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)) (by decide) gd7
  (by decide +kernel) UW63.rc31
theorem o32 : BridgeU.SrcOK p63 1 32 := oneC (j := 32) (e := 0) (X := Pilot.Nd63.x1_4.val) rfl
  Pilot.Nd63.x1_4.property (lt4 (lc _) (lc _) (lc _) (lc _)) (by decide) gd0 (by decide +kernel) UW63.rc32
theorem o33 : BridgeU.SrcOK p63 1 33 := oneC (j := 33) (e := 1) (X := Pilot.Nd63.x1_4.val) rfl
  Pilot.Nd63.x1_4.property (lt4 (lc _) (lc _) (lc _) (lc _)) (by decide) gd1 (by decide +kernel) UW63.rc33
theorem o34 : BridgeU.SrcOK p63 1 34 := oneC (j := 34) (e := 2) (X := Pilot.Nd63.x1_4.val) rfl
  Pilot.Nd63.x1_4.property (lt4 (lc _) (lc _) (lc _) (lc _)) (by decide) gd2 (by decide +kernel) UW63.rc34
theorem o35 : BridgeU.SrcOK p63 1 35 := oneC (j := 35) (e := 3) (X := Pilot.Nd63.x1_4.val) rfl
  Pilot.Nd63.x1_4.property (lt4 (lc _) (lc _) (lc _) (lc _)) (by decide) gd3 (by decide +kernel) UW63.rc35
theorem one63 : ∀ j < 36, BridgeU.SrcOK p63 1 j := by
  intro j hj
  interval_cases j
  exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21,
    o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35]
theorem hsT : ∀ i < 6, (p63.srcs.getD i []).getD 0 (0, 0, 0) = (0, Pilot.Nd63.xT.val, i) := by
  intro i hi
  interval_cases i <;> rfl
theorem sT : ∀ i < 6, BridgeU.SrcOK p63 (i + 2) 0 :=
  UWord.srcOK_T plan63 hq63 hR63 hC63 ha063 hbs63 hm63 tB63 (by decide +kernel) hmk63 hsT
theorem repJ {j0 c j : ℕ} (hj : j0 + c = j) {V : Pilot.Check95.WR}
    (h : UWordF.RepC5 p63.q p63.t p63.P.R p63.M Node.cap p63.a0 29 1045487 V j) :
    ChainUW.Rep 29 1045487 V.P0 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).u0 c) ∧
    ChainUW.Rep 29 1045487 V.W ((ULink.oIQ p63 (ULink.chiQ p63 j0)).uw c) ∧
    ChainUW.Rep 29 1045487 V.R1 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ur c) ∧
    ChainUW.Rep 29 1045487 V.A ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ua c) ∧
    ChainUW.Rep 29 1045487 V.Am ((ULink.oIQ p63 (ULink.chiQ p63 j0)).um c) :=
  UWordF2.repJg (p := p63) (w := 29) (K := 1045487) (j0 := j0) (c := c) (j := j) hj (V := V) h
theorem srcE (j0 : ℕ) {X : ℕ}
    (H : ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).P0 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).u0 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr (j0 + 1)).P0 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).u0 1) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).W ((ULink.oIQ p63 (ULink.chiQ p63 j0)).uw 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr (j0 + 1)).W ((ULink.oIQ p63 (ULink.chiQ p63 j0)).uw 1) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).R1 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ur 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr (j0 + 1)).R1 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ur 1) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).A ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ua 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr (j0 + 1)).A ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ua 1) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).Am ((ULink.oIQ p63 (ULink.chiQ p63 j0)).um 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr (j0 + 1)).Am ((ULink.oIQ p63 (ULink.chiQ p63 j0)).um 1) →
      UBox.BoxOut 29 107422 2 UBox.tE
        [938065, 938065, 762606, 762606, 587147, 587147, 411689, 411689, 236229, 236229, 60771, 60771]
        [1045487, 1045487, 870028, 870028, 694569, 694569, 519111, 519111, 343651, 343651, 168193, 168193]
        [1045487, 870028, 694569, 519111, 343651, 168193] (ULink.oIQ p63 (ULink.chiQ p63 j0)) X)
    (r0 : UWordF.RepC5 p63.q p63.t p63.P.R p63.M Node.cap p63.a0 29 1045487 (Pilot.Q63.wr j0) j0)
    (r1 : UWordF.RepC5 p63.q p63.t p63.P.R p63.M Node.cap p63.a0 29 1045487 (Pilot.Q63.wr (j0 + 1)) (j0 + 1))
    (hsrc : ∀ i < 6, ∀ c < 2, (p63.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 2 * i + c))
    (hM : ULink.mulTB p63.t p63.q j0 2 UBox.tE = true) (hb : ∀ c < 2, p63.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (j0 + c) := by
  obtain ⟨h0a, hwa, hra, haa, hma⟩ := repJ (Nat.add_zero j0) r0
  obtain ⟨h0b, hwb, hrb, hab, hmb⟩ := repJ (j0 := j0) (c := 1) rfl r1
  exact ULink.srcOK_box hq63 hR63 hC63 ha063 hbs63 (ULink.mulT_of hR63 hM)
    (H h0a h0b hwa hwb hra hrb haa hab hma hmb) (by decide +kernel) (by decide +kernel) hmk63 hsrc hb
theorem srcZ (j0 : ℕ) {X : ℕ}
    (H : ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).P0 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).u0 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).W ((ULink.oIQ p63 (ULink.chiQ p63 j0)).uw 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).R1 ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ur 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).A ((ULink.oIQ p63 (ULink.chiQ p63 j0)).ua 0) →
      ChainUW.Rep 29 1045487 (Pilot.Q63.wr j0).Am ((ULink.oIQ p63 (ULink.chiQ p63 j0)).um 0) →
      UBox.BoxOut 29 107422 1 UBox.t1 [938065, 762606, 587147, 411689, 236229, 60771]
        [1045487, 870028, 694569, 519111, 343651, 168193] [1045487, 870028, 694569, 519111, 343651, 168193]
        (ULink.oIQ p63 (ULink.chiQ p63 j0)) X)
    (r0 : UWordF.RepC5 p63.q p63.t p63.P.R p63.M Node.cap p63.a0 29 1045487 (Pilot.Q63.wr j0) j0)
    (hsrc : ∀ i < 6, ∀ c < 1, (p63.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, 1 * i + c))
    (hM : ULink.mulTB p63.t p63.q j0 1 UBox.t1 = true) (hb : ∀ c < 1, p63.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p63 (i + 2) (j0 + c) := by
  obtain ⟨h0a, hwa, hra, haa, hma⟩ := repJ (Nat.add_zero j0) r0
  exact ULink.srcOK_box hq63 hR63 hC63 ha063 hbs63 (ULink.mulT_of hR63 hM)
    (H h0a hwa hra haa hma) (by decide +kernel) (by decide +kernel) hmk63 hsrc hb
theorem e1 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (1 + c) :=
  srcE 1 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 1)) Pilot.Nd63.xU5.property Pilot.Nd63.kU5 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc1 UW63.rc2
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e3 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (3 + c) :=
  srcE 3 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 3)) Pilot.Nd63.xU6.property Pilot.Nd63.kU6 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc3 UW63.rc4
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e5 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (5 + c) :=
  srcE 5 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 5)) Pilot.Nd63.xU4.property Pilot.Nd63.kU4 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc5 UW63.rc6
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e7 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (7 + c) :=
  srcE 7 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 7)) Pilot.Nd63.xU8.property Pilot.Nd63.kU8 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc7 UW63.rc8
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e9 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (9 + c) :=
  srcE 9 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 9)) Pilot.Nd63.xU18.property Pilot.Nd63.kU18 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc9 UW63.rc10
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e11 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (11 + c) :=
  srcE 11 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 11)) Pilot.Nd63.xU14.property Pilot.Nd63.kU14 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc11 UW63.rc12
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e13 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (13 + c) :=
  srcE 13 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 13)) Pilot.Nd63.xU16.property Pilot.Nd63.kU16 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc13 UW63.rc14
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e15 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (15 + c) :=
  srcE 15 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 15)) Pilot.Nd63.xU11.property Pilot.Nd63.kU11 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc15 UW63.rc16
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e17 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (17 + c) :=
  srcE 17 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 17)) Pilot.Nd63.xU7.property Pilot.Nd63.kU7 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc17 UW63.rc18
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e19 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (19 + c) :=
  srcE 19 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 19)) Pilot.Nd63.xU13.property Pilot.Nd63.kU13 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc19 UW63.rc20
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e21 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (21 + c) :=
  srcE 21 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 21)) Pilot.Nd63.xU19.property Pilot.Nd63.kU19 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc21 UW63.rc22
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e23 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (23 + c) :=
  srcE 23 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 23)) Pilot.Nd63.xU17.property Pilot.Nd63.kU17 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc23 UW63.rc24
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e25 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (25 + c) :=
  srcE 25 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 25)) Pilot.Nd63.xU15.property Pilot.Nd63.kU15 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc25 UW63.rc26
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e27 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (27 + c) :=
  srcE 27 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 27)) Pilot.Nd63.xU9.property Pilot.Nd63.kU9 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc27 UW63.rc28
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e29 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (29 + c) :=
  srcE 29 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 29)) Pilot.Nd63.xU12.property Pilot.Nd63.kU12 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc29 UW63.rc30
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem e31 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p63 (i + 2) (31 + c) :=
  srcE 31 (UBox.boxE_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 31)) Pilot.Nd63.xU10.property Pilot.Nd63.kU10 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc31 UW63.rc32
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem z33 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p63 (i + 2) (33 + c) :=
  srcZ 33 (UBox.boxZ_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 33)) Pilot.Nd63.xU1.property Pilot.Nd63.kU1 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc33
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem z34 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p63 (i + 2) (34 + c) :=
  srcZ 34 (UBox.boxZ_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 34)) Pilot.Nd63.xU2.property Pilot.Nd63.kU2 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc34
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem z35 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p63 (i + 2) (35 + c) :=
  srcZ 35 (UBox.boxZ_outJ (J := ULink.oIQ p63 (ULink.chiQ p63 35)) Pilot.Nd63.xU3.property Pilot.Nd63.kU3 hm63
    (by norm_num) (by norm_num) rfl rfl) UW63.rc35
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel) (by decide +kernel)
theorem high63 : ∀ i < 6, ∀ j < 36, BridgeU.SrcOK p63 (i + 2) j := by
  intro i hi j hj
  interval_cases j
  exacts [sT i hi, e1 i hi 0 (by norm_num), e1 i hi 1 (by norm_num), e3 i hi 0 (by norm_num),
    e3 i hi 1 (by norm_num), e5 i hi 0 (by norm_num), e5 i hi 1 (by norm_num), e7 i hi 0 (by norm_num),
    e7 i hi 1 (by norm_num), e9 i hi 0 (by norm_num), e9 i hi 1 (by norm_num), e11 i hi 0 (by norm_num),
    e11 i hi 1 (by norm_num), e13 i hi 0 (by norm_num), e13 i hi 1 (by norm_num), e15 i hi 0 (by norm_num),
    e15 i hi 1 (by norm_num), e17 i hi 0 (by norm_num), e17 i hi 1 (by norm_num), e19 i hi 0 (by norm_num),
    e19 i hi 1 (by norm_num), e21 i hi 0 (by norm_num), e21 i hi 1 (by norm_num), e23 i hi 0 (by norm_num),
    e23 i hi 1 (by norm_num), e25 i hi 0 (by norm_num), e25 i hi 1 (by norm_num), e27 i hi 0 (by norm_num),
    e27 i hi 1 (by norm_num), e29 i hi 0 (by norm_num), e29 i hi 1 (by norm_num), e31 i hi 0 (by norm_num),
    e31 i hi 1 (by norm_num), z33 i hi 0 (by norm_num), z34 i hi 0 (by norm_num), z35 i hi 0 (by norm_num)]
theorem hS63 : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p63.t.J, BridgeU.SrcOK p63 k j := by
  have hJ : p63.t.J = 36 := by decide +kernel
  intro k hk1 hk7 j hj
  rw [hJ] at hj
  by_cases hk : k = 1
  · subst hk
    exact one63 j hj
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    exact high63 i (by omega) j hj
theorem cnt63 : BridgeU.CntOK p63 := ULink.cntOK_of hq63 hR63 hC63 hbs63
theorem lowCert63 : LowCert 63 :=
  BridgeUN.lowCertU (p := p63) (D := 333) nd63 hS63 cnt63 (by decide) (by decide) LongQ63.longCert ThrQ63.o1
    ThrQ63.o2
end CutSound.LowU63
end
end
section
noncomputable section
namespace CutSound.UW65
open CutSound.Word Pilot.Fw65
theorem dvd65 : 65 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
theorem res65 : ClassQ.resB Pilot.LinT.t65 65 = true := by decide +kernel
theorem hus65 : ∀ x < Pilot.LinT.t65.nc, S1DigQ.rowI 65 (Pilot.LinT.t65.res.getD x 0) = Pilot.Q65.us.getD x 0 := by
  have h : Pilot.NodesL.allBelow Pilot.LinT.t65.nc
      (fun x => decide (S1DigQ.rowI 65 (Pilot.LinT.t65.res.getD x 0) = Pilot.Q65.us.getD x 0)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true ((ClassQ.allBelow_iff _ _).mp h x hx)
theorem hp65 : ((List.range Pilot.LinT.t65.nc).map
    (fun x => S1DigQ.rowI 65 (Pilot.LinT.t65.res.getD x 0))).Perm Pilot.Q65.us := by
  have e : (List.range Pilot.LinT.t65.nc).map (fun x => S1DigQ.rowI 65 (Pilot.LinT.t65.res.getD x 0)) =
      Pilot.Q65.us := by
    decide +kernel
  exact (congrArg (fun l => l.Perm Pilot.Q65.us) e).mpr (List.Perm.refl _)
theorem hnc65 : Pilot.LinT.t65.nc = Pilot.Q65.us.length := by decide +kernel
theorem husq : ∀ a ∈ Pilot.Q65.us, a < 65 := (SegPSem.uOk_dec S1G65.uOk).2.2.2.1
theorem hlen65 : Pilot.Q65.us.length * 127 < 2 ^ 26 := (SegPSem.uOk_dec S1G65.uOk).2.2.2.2
theorem FU65 : UWordF.FineU (fun x : Pilot.SegBox Pilot.Q65.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 65 102000 1000000001 127880 383642 2113780 576714 20 29 9 26 Pilot.Q65.us S1G65.segs
    (Pilot.WordsP.hsOf Pilot.Q65.rs) (Pilot.S65.l21 ++ Pilot.S65.l22) where
  cls := fun x hx c hc => S1G65.cls hx hc
  tsl := fun x hx => S1G65.tslice hx
  c128 := fun x hx => Glue65.c128 hx
  hc := Glue65.contig65
  hend := Glue65.end65
  len := Glue65.len65
  ha := Glue65.ha65
  hS := by norm_num
  ehl := S1G65.hl
  els := S1G65.lval
abbrev F65 : ℕ → ℕ := UWordF.fC 29 9 576712 65 102000 1000000001 383642 2113774 127880 Pilot.Q65.us
theorem hn65 : 576712 ≤ 576714 := by norm_num
theorem hs65 : 2113774 ≤ 3 * 127880 + 3 * 576712 := by norm_num
theorem he65 : 2113774 ≤ 2113780 := by norm_num
theorem hk65 : 1000000001 ≤ Edge.ideal 102000 2113774 := by
  have h := Glue65.e_hi
  rw [show (3:ℕ) * 34000 = 102000 by norm_num] at h
  exact h
theorem hN65 : 3 * 576712 ≤ 3 * 576714 := by norm_num
theorem hsT65 : 2113774 ≤ 3 * 127880 + 3 * 576712 := by norm_num
theorem hf0 : f0.val = F65 0 := f0.property.trans (UWordF2.fineU_of2 FU65 (c := 0) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf1 : f1.val = F65 1 := f1.property.trans (UWordF2.fineU_of2 FU65 (c := 1) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf2 : f2.val = F65 2 := f2.property.trans (UWordF2.fineU_of2 FU65 (c := 2) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf3 : f3.val = F65 3 := f3.property.trans (UWordF2.fineU_of2 FU65 (c := 3) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf4 : f4.val = F65 4 := f4.property.trans (UWordF2.fineU_of2 FU65 (c := 4) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf5 : f5.val = F65 5 := f5.property.trans (UWordF2.fineU_of2 FU65 (c := 5) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf6 : f6.val = F65 6 := f6.property.trans (UWordF2.fineU_of2 FU65 (c := 6) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf7 : f7.val = F65 7 := f7.property.trans (UWordF2.fineU_of2 FU65 (c := 7) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf8 : f8.val = F65 8 := f8.property.trans (UWordF2.fineU_of2 FU65 (c := 8) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf9 : f9.val = F65 9 := f9.property.trans (UWordF2.fineU_of2 FU65 (c := 9) (n := 576712) (hi := 2113774)
  (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf10 : f10.val = F65 10 := f10.property.trans (UWordF2.fineU_of2 FU65 (c := 10) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf11 : f11.val = F65 11 := f11.property.trans (UWordF2.fineU_of2 FU65 (c := 11) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf12 : f12.val = F65 12 := f12.property.trans (UWordF2.fineU_of2 FU65 (c := 12) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf13 : f13.val = F65 13 := f13.property.trans (UWordF2.fineU_of2 FU65 (c := 13) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf14 : f14.val = F65 14 := f14.property.trans (UWordF2.fineU_of2 FU65 (c := 14) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf15 : f15.val = F65 15 := f15.property.trans (UWordF2.fineU_of2 FU65 (c := 15) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf16 : f16.val = F65 16 := f16.property.trans (UWordF2.fineU_of2 FU65 (c := 16) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf17 : f17.val = F65 17 := f17.property.trans (UWordF2.fineU_of2 FU65 (c := 17) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf18 : f18.val = F65 18 := f18.property.trans (UWordF2.fineU_of2 FU65 (c := 18) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf19 : f19.val = F65 19 := f19.property.trans (UWordF2.fineU_of2 FU65 (c := 19) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf20 : f20.val = F65 20 := f20.property.trans (UWordF2.fineU_of2 FU65 (c := 20) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf21 : f21.val = F65 21 := f21.property.trans (UWordF2.fineU_of2 FU65 (c := 21) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf22 : f22.val = F65 22 := f22.property.trans (UWordF2.fineU_of2 FU65 (c := 22) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf23 : f23.val = F65 23 := f23.property.trans (UWordF2.fineU_of2 FU65 (c := 23) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf24 : f24.val = F65 24 := f24.property.trans (UWordF2.fineU_of2 FU65 (c := 24) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf25 : f25.val = F65 25 := f25.property.trans (UWordF2.fineU_of2 FU65 (c := 25) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf26 : f26.val = F65 26 := f26.property.trans (UWordF2.fineU_of2 FU65 (c := 26) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf27 : f27.val = F65 27 := f27.property.trans (UWordF2.fineU_of2 FU65 (c := 27) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf28 : f28.val = F65 28 := f28.property.trans (UWordF2.fineU_of2 FU65 (c := 28) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf29 : f29.val = F65 29 := f29.property.trans (UWordF2.fineU_of2 FU65 (c := 29) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf30 : f30.val = F65 30 := f30.property.trans (UWordF2.fineU_of2 FU65 (c := 30) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf31 : f31.val = F65 31 := f31.property.trans (UWordF2.fineU_of2 FU65 (c := 31) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf32 : f32.val = F65 32 := f32.property.trans (UWordF2.fineU_of2 FU65 (c := 32) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf33 : f33.val = F65 33 := f33.property.trans (UWordF2.fineU_of2 FU65 (c := 33) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf34 : f34.val = F65 34 := f34.property.trans (UWordF2.fineU_of2 FU65 (c := 34) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf35 : f35.val = F65 35 := f35.property.trans (UWordF2.fineU_of2 FU65 (c := 35) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf36 : f36.val = F65 36 := f36.property.trans (UWordF2.fineU_of2 FU65 (c := 36) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf37 : f37.val = F65 37 := f37.property.trans (UWordF2.fineU_of2 FU65 (c := 37) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf38 : f38.val = F65 38 := f38.property.trans (UWordF2.fineU_of2 FU65 (c := 38) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf39 : f39.val = F65 39 := f39.property.trans (UWordF2.fineU_of2 FU65 (c := 39) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf40 : f40.val = F65 40 := f40.property.trans (UWordF2.fineU_of2 FU65 (c := 40) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf41 : f41.val = F65 41 := f41.property.trans (UWordF2.fineU_of2 FU65 (c := 41) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf42 : f42.val = F65 42 := f42.property.trans (UWordF2.fineU_of2 FU65 (c := 42) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf43 : f43.val = F65 43 := f43.property.trans (UWordF2.fineU_of2 FU65 (c := 43) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf44 : f44.val = F65 44 := f44.property.trans (UWordF2.fineU_of2 FU65 (c := 44) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf45 : f45.val = F65 45 := f45.property.trans (UWordF2.fineU_of2 FU65 (c := 45) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf46 : f46.val = F65 46 := f46.property.trans (UWordF2.fineU_of2 FU65 (c := 46) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hf47 : f47.val = F65 47 := f47.property.trans (UWordF2.fineU_of2 FU65 (c := 47) (n := 576712)
  (hi := 2113774) (by decide) (by norm_num) hn65 hs65 he65 hk65)
theorem hc65 : ∀ x < Pilot.LinT.t65.nc, ∀ J, 383642 ≤ J → J < 2113774 →
    SegQ.fcntQ 65 102000 1000000001 (Pilot.Q65.us.getD x 0) J < 128 :=
  fun x hx _ h1 h2 => UWordF.cnt128_of FU65 husq (by rw [← hnc65]; exact hx) h1 (lt_of_lt_of_le h2 he65)
theorem rcG {j : ℕ} {P N : List ℕ} (hS : UWordF.sgnB Pilot.LinT.t65 j P N = true) (hN : N ≠ []) :
    UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985
      (UWordF.cwr 761985 29 9 576712 353287 (P.map F65) (N.map F65)) j :=
  UWordF.repC5 res65 dvd65 (by decide) hus65 Glue65.WC65 (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) hc65 hS hN
theorem wr0 : Pilot.Q65.wr 0 = UWordF.twr 26 576712 353287 fT.val := rfl
theorem wr1 : Pilot.Q65.wr 1 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f10.val, f17.val, f19.val, f26.val, f36.val, f38.val, f45.val]
    [f2.val, f9.val, f11.val, f21.val, f28.val, f30.val, f37.val, f47.val] := rfl
theorem wr2 : Pilot.Q65.wr 2 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f5.val, f20.val, f24.val, f29.val, f33.val, f39.val, f43.val]
    [f4.val, f8.val, f14.val, f18.val, f23.val, f27.val, f42.val, f46.val] := rfl
theorem wr3 : Pilot.Q65.wr 3 = UWordF.cwr 761985 29 9 576712 353287
    [f2.val, f3.val, f11.val, f12.val, f21.val, f30.val, f31.val, f40.val]
    [f7.val, f16.val, f17.val, f26.val, f35.val, f36.val, f44.val, f45.val] := rfl
theorem wr4 : Pilot.Q65.wr 4 = UWordF.cwr 761985 29 9 576712 353287
    [f4.val, f6.val, f14.val, f15.val, f23.val, f25.val, f34.val, f42.val]
    [f5.val, f13.val, f22.val, f24.val, f32.val, f33.val, f41.val, f43.val] := rfl
theorem wr5 : Pilot.Q65.wr 5 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f8.val, f21.val, f25.val, f29.val, f32.val, f36.val, f37.val]
    [f10.val, f11.val, f15.val, f18.val, f22.val, f26.val, f39.val, f47.val] := rfl
theorem wr6 : Pilot.Q65.wr 6 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f2.val, f12.val, f16.val, f17.val, f24.val, f27.val, f42.val]
    [f5.val, f20.val, f23.val, f30.val, f31.val, f35.val, f45.val, f46.val] := rfl
theorem wr7 : Pilot.Q65.wr 7 = UWordF.cwr 761985 29 9 576712 353287
    [f3.val, f4.val, f7.val, f11.val, f18.val, f26.val, f33.val, f39.val]
    [f8.val, f14.val, f21.val, f29.val, f36.val, f40.val, f43.val, f44.val] := rfl
theorem wr8 : Pilot.Q65.wr 8 = UWordF.cwr 761985 29 9 576712 353287
    [f5.val, f6.val, f9.val, f13.val, f19.val, f23.val, f31.val, f35.val]
    [f12.val, f16.val, f24.val, f28.val, f34.val, f38.val, f41.val, f42.val] := rfl
theorem wr9 : Pilot.Q65.wr 9 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f15.val, f18.val, f21.val, f22.val, f36.val, f37.val, f39.val]
    [f8.val, f10.val, f11.val, f25.val, f26.val, f29.val, f32.val, f47.val] := rfl
theorem wr10 : Pilot.Q65.wr 10 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f24.val, f27.val, f30.val, f31.val, f35.val, f42.val, f45.val]
    [f2.val, f5.val, f12.val, f16.val, f17.val, f20.val, f23.val, f46.val] := rfl
theorem wr11 : Pilot.Q65.wr 11 = UWordF.cwr 761985 29 9 576712 353287
    [f3.val, f7.val, f8.val, f11.val, f14.val, f26.val, f29.val, f43.val]
    [f4.val, f18.val, f21.val, f33.val, f36.val, f39.val, f40.val, f44.val] := rfl
theorem wr12 : Pilot.Q65.wr 12 = UWordF.cwr 761985 29 9 576712 353287
    [f5.val, f6.val, f12.val, f13.val, f16.val, f23.val, f28.val, f38.val]
    [f9.val, f19.val, f24.val, f31.val, f34.val, f35.val, f41.val, f42.val] := rfl
theorem wr13 : Pilot.Q65.wr 13 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f4.val, f5.val, f9.val, f10.val, f14.val, f19.val, f23.val, f24.val, f28.val, f33.val, f37.val, f38.val,
      f42.val, f43.val, f47.val]
    [f3.val, f6.val, f7.val, f12.val, f13.val, f15.val, f16.val, f22.val, f25.val, f31.val, f32.val, f34.val, f35.val,
      f40.val, f41.val, f44.val] := rfl
theorem wr14 : Pilot.Q65.wr 14 = UWordF.cwr 761985 29 9 576712 353287
    [f2.val, f4.val, f5.val, f11.val, f14.val, f17.val, f21.val, f23.val, f24.val, f26.val, f30.val, f33.val, f36.val,
      f42.val, f43.val, f45.val]
    [f1.val, f3.val, f7.val, f8.val, f12.val, f16.val, f18.val, f20.val, f27.val, f29.val, f31.val, f35.val, f39.val,
      f40.val, f44.val, f46.val] := rfl
theorem wr15 : Pilot.Q65.wr 15 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f7.val, f9.val, f10.val, f11.val, f12.val, f17.val, f21.val, f28.val, f31.val, f44.val, f45.val]
    [f2.val, f3.val, f16.val, f19.val, f26.val, f30.val, f35.val, f36.val, f37.val, f38.val, f40.val, f47.val] := rfl
theorem wr16 : Pilot.Q65.wr 16 = UWordF.cwr 761985 29 9 576712 353287
    [f4.val, f5.val, f6.val, f14.val, f22.val, f24.val, f27.val, f29.val, f32.val, f34.val, f39.val, f46.val]
    [f1.val, f8.val, f13.val, f15.val, f18.val, f20.val, f23.val, f25.val, f33.val, f41.val, f42.val, f43.val] := rfl
theorem wr17 : Pilot.Q65.wr 17 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f4.val, f8.val, f11.val, f15.val, f22.val, f26.val, f29.val, f33.val, f37.val, f40.val, f44.val]
    [f3.val, f7.val, f10.val, f14.val, f18.val, f21.val, f25.val, f32.val, f36.val, f39.val, f43.val, f47.val] := rfl
theorem wr18 : Pilot.Q65.wr 18 = UWordF.cwr 761985 29 9 576712 353287
    [f2.val, f6.val, f13.val, f17.val, f20.val, f24.val, f28.val, f31.val, f35.val, f38.val, f42.val, f46.val]
    [f1.val, f5.val, f9.val, f12.val, f16.val, f19.val, f23.val, f27.val, f30.val, f34.val, f41.val, f45.val] := rfl
theorem wr19 : Pilot.Q65.wr 19 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f2.val, f7.val, f10.val, f11.val, f16.val, f19.val, f21.val, f30.val, f35.val, f38.val, f44.val]
    [f3.val, f9.val, f12.val, f17.val, f26.val, f28.val, f31.val, f36.val, f37.val, f40.val, f45.val, f47.val] := rfl
theorem wr20 : Pilot.Q65.wr 20 = UWordF.cwr 761985 29 9 576712 353287
    [f5.val, f6.val, f8.val, f15.val, f18.val, f24.val, f25.val, f27.val, f33.val, f34.val, f43.val, f46.val]
    [f1.val, f4.val, f13.val, f14.val, f20.val, f22.val, f23.val, f29.val, f32.val, f39.val, f41.val, f42.val] := rfl
theorem wr21 : Pilot.Q65.wr 21 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f3.val, f4.val, f7.val, f8.val, f10.val, f11.val, f14.val, f15.val, f18.val, f21.val, f22.val, f25.val,
      f26.val, f29.val, f32.val, f33.val, f36.val, f37.val, f39.val, f40.val, f43.val, f44.val, f47.val]
    [f1.val, f2.val, f5.val, f6.val, f9.val, f12.val, f13.val, f16.val, f17.val, f19.val, f20.val, f23.val, f24.val,
      f27.val, f28.val, f30.val, f31.val, f34.val, f35.val, f38.val, f41.val, f42.val, f45.val, f46.val] := rfl
theorem wr22 : Pilot.Q65.wr 22 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f1.val, f3.val, f5.val, f6.val, f7.val, f10.val, f11.val, f13.val, f20.val, f21.val, f23.val, f24.val,
      f26.val, f27.val, f34.val, f36.val, f37.val, f40.val, f41.val, f42.val, f44.val, f46.val, f47.val]
    [f2.val, f4.val, f8.val, f9.val, f12.val, f14.val, f15.val, f16.val, f17.val, f18.val, f19.val, f22.val, f25.val,
      f28.val, f29.val, f30.val, f31.val, f32.val, f33.val, f35.val, f38.val, f39.val, f43.val, f45.val] := rfl
theorem wr23 : Pilot.Q65.wr 23 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f2.val, f3.val, f7.val, f9.val, f10.val, f11.val, f12.val, f16.val, f17.val, f19.val, f21.val, f26.val,
      f28.val, f30.val, f31.val, f35.val, f36.val, f37.val, f38.val, f40.val, f44.val, f45.val, f47.val]
    [f1.val, f4.val, f5.val, f6.val, f8.val, f13.val, f14.val, f15.val, f18.val, f20.val, f22.val, f23.val, f24.val,
      f25.val, f27.val, f29.val, f32.val, f33.val, f34.val, f39.val, f41.val, f42.val, f43.val, f46.val] := rfl
theorem wr24 : Pilot.Q65.wr 24 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f1.val, f13.val, f21.val, f26.val, f34.val, f46.val, f47.val]
    [f6.val, f10.val, f11.val, f20.val, f27.val, f36.val, f37.val, f41.val] := rfl
theorem wr25 : Pilot.Q65.wr 25 = UWordF.cwr 761985 29 9 576712 353287
    [f12.val, f14.val, f17.val, f18.val, f29.val, f30.val, f33.val, f35.val]
    [f2.val, f4.val, f8.val, f16.val, f31.val, f39.val, f43.val, f45.val] := rfl
theorem wr26 : Pilot.Q65.wr 26 = UWordF.cwr 761985 29 9 576712 353287
    [f7.val, f11.val, f20.val, f23.val, f24.val, f27.val, f36.val, f40.val]
    [f1.val, f3.val, f5.val, f21.val, f26.val, f42.val, f44.val, f46.val] := rfl
theorem wr27 : Pilot.Q65.wr 27 = UWordF.cwr 761985 29 9 576712 353287
    [f4.val, f9.val, f15.val, f16.val, f31.val, f32.val, f38.val, f43.val]
    [f12.val, f14.val, f19.val, f22.val, f25.val, f28.val, f33.val, f35.val] := rfl
theorem wr28 : Pilot.Q65.wr 28 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f6.val, f20.val, f21.val, f26.val, f27.val, f41.val, f47.val]
    [f1.val, f10.val, f11.val, f13.val, f34.val, f36.val, f37.val, f46.val] := rfl
theorem wr29 : Pilot.Q65.wr 29 = UWordF.cwr 761985 29 9 576712 353287
    [f4.val, f8.val, f12.val, f17.val, f30.val, f35.val, f39.val, f43.val]
    [f2.val, f14.val, f16.val, f18.val, f29.val, f31.val, f33.val, f45.val] := rfl
theorem wr30 : Pilot.Q65.wr 30 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f5.val, f7.val, f11.val, f36.val, f40.val, f42.val, f46.val]
    [f3.val, f20.val, f21.val, f23.val, f24.val, f26.val, f27.val, f44.val] := rfl
theorem wr31 : Pilot.Q65.wr 31 = UWordF.cwr 761985 29 9 576712 353287
    [f9.val, f14.val, f16.val, f22.val, f25.val, f31.val, f33.val, f38.val]
    [f4.val, f12.val, f15.val, f19.val, f28.val, f32.val, f35.val, f43.val] := rfl
theorem wr32 : Pilot.Q65.wr 32 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f2.val, f9.val, f10.val, f26.val, f28.val, f30.val, f36.val]
    [f11.val, f17.val, f19.val, f21.val, f37.val, f38.val, f45.val, f47.val] := rfl
theorem wr33 : Pilot.Q65.wr 33 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f4.val, f5.val, f8.val, f14.val, f18.val, f20.val, f24.val]
    [f23.val, f27.val, f29.val, f33.val, f39.val, f42.val, f43.val, f46.val] := rfl
theorem wr34 : Pilot.Q65.wr 34 = UWordF.cwr 761985 29 9 576712 353287
    [f3.val, f11.val, f16.val, f17.val, f21.val, f35.val, f40.val, f45.val]
    [f2.val, f7.val, f12.val, f26.val, f30.val, f31.val, f36.val, f44.val] := rfl
theorem wr35 : Pilot.Q65.wr 35 = UWordF.cwr 761985 29 9 576712 353287
    [f6.val, f22.val, f23.val, f32.val, f33.val, f34.val, f42.val, f43.val]
    [f4.val, f5.val, f13.val, f14.val, f15.val, f24.val, f25.val, f41.val] := rfl
theorem wr36 : Pilot.Q65.wr 36 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f6.val, f9.val, f10.val, f13.val, f15.val, f19.val, f22.val, f25.val, f28.val, f32.val, f34.val, f37.val,
      f38.val, f41.val, f47.val]
    [f3.val, f4.val, f5.val, f7.val, f12.val, f14.val, f16.val, f23.val, f24.val, f31.val, f33.val, f35.val, f40.val,
      f42.val, f43.val, f44.val] := rfl
theorem wr37 : Pilot.Q65.wr 37 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f2.val, f8.val, f11.val, f17.val, f18.val, f20.val, f21.val, f26.val, f27.val, f29.val, f30.val, f36.val,
      f39.val, f45.val, f46.val]
    [f3.val, f4.val, f5.val, f7.val, f12.val, f14.val, f16.val, f23.val, f24.val, f31.val, f33.val, f35.val, f40.val,
      f42.val, f43.val, f44.val] := rfl
theorem wr38 : Pilot.Q65.wr 38 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f4.val, f6.val, f10.val, f12.val, f13.val, f14.val, f16.val, f31.val, f33.val, f34.val, f35.val, f37.val,
      f41.val, f43.val, f47.val]
    [f3.val, f5.val, f7.val, f9.val, f15.val, f19.val, f22.val, f23.val, f24.val, f25.val, f28.val, f32.val, f38.val,
      f40.val, f42.val, f44.val] := rfl
theorem wr39 : Pilot.Q65.wr 39 = UWordF.cwr 761985 29 9 576712 353287
    [f1.val, f4.val, f11.val, f12.val, f14.val, f16.val, f20.val, f21.val, f26.val, f27.val, f31.val, f33.val, f35.val,
      f36.val, f43.val, f46.val]
    [f2.val, f3.val, f5.val, f7.val, f8.val, f17.val, f18.val, f23.val, f24.val, f29.val, f30.val, f39.val, f40.val,
      f42.val, f44.val, f45.val] := rfl
theorem wr40 : Pilot.Q65.wr 40 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f5.val, f10.val, f12.val, f15.val, f16.val, f22.val, f23.val, f24.val, f25.val, f31.val, f32.val, f35.val,
      f37.val, f42.val, f47.val]
    [f3.val, f4.val, f6.val, f7.val, f9.val, f13.val, f14.val, f19.val, f28.val, f33.val, f34.val, f38.val, f40.val,
      f41.val, f43.val, f44.val] := rfl
theorem wr41 : Pilot.Q65.wr 41 = UWordF.cwr 761985 29 9 576712 353287
    [f5.val, f8.val, f11.val, f12.val, f16.val, f18.val, f21.val, f23.val, f24.val, f26.val, f29.val, f31.val, f35.val,
      f36.val, f39.val, f42.val]
    [f1.val, f2.val, f3.val, f4.val, f7.val, f14.val, f17.val, f20.val, f27.val, f30.val, f33.val, f40.val, f43.val,
      f44.val, f45.val, f46.val] := rfl
theorem wr42 : Pilot.Q65.wr 42 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f11.val, f14.val, f18.val, f25.val, f26.val, f32.val, f37.val, f39.val, f40.val, f43.val, f44.val]
    [f3.val, f4.val, f7.val, f8.val, f10.val, f15.val, f21.val, f22.val, f29.val, f33.val, f36.val, f47.val] := rfl
theorem wr43 : Pilot.Q65.wr 43 = UWordF.cwr 761985 29 9 576712 353287
    [f6.val, f9.val, f12.val, f13.val, f16.val, f19.val, f20.val, f24.val, f30.val, f42.val, f45.val, f46.val]
    [f1.val, f2.val, f5.val, f17.val, f23.val, f27.val, f28.val, f31.val, f34.val, f35.val, f38.val, f41.val] := rfl
theorem wr44 : Pilot.Q65.wr 44 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f1.val, f3.val, f6.val, f11.val, f23.val, f24.val, f36.val, f41.val, f44.val, f46.val, f47.val]
    [f5.val, f7.val, f10.val, f13.val, f20.val, f21.val, f26.val, f27.val, f34.val, f37.val, f40.val, f42.val] := rfl
theorem wr45 : Pilot.Q65.wr 45 = UWordF.cwr 761985 29 9 576712 353287
    [f2.val, f4.val, f9.val, f12.val, f18.val, f22.val, f25.val, f29.val, f35.val, f38.val, f43.val, f45.val]
    [f8.val, f14.val, f15.val, f16.val, f17.val, f19.val, f28.val, f30.val, f31.val, f32.val, f33.val, f39.val] := rfl
theorem wr46 : Pilot.Q65.wr 46 = UWordF.cwr 761985 29 9 576712 353287
    [f0.val, f3.val, f5.val, f11.val, f13.val, f20.val, f27.val, f34.val, f36.val, f42.val, f44.val, f47.val]
    [f1.val, f6.val, f7.val, f10.val, f21.val, f23.val, f24.val, f26.val, f37.val, f40.val, f41.val, f46.val] := rfl
theorem wr47 : Pilot.Q65.wr 47 = UWordF.cwr 761985 29 9 576712 353287
    [f2.val, f8.val, f9.val, f12.val, f14.val, f15.val, f32.val, f33.val, f35.val, f38.val, f39.val, f45.val]
    [f4.val, f16.val, f17.val, f18.val, f19.val, f22.val, f25.val, f28.val, f29.val, f30.val, f31.val, f43.val] := rfl
theorem sg1 : UWordF.sgnB Pilot.LinT.t65 1 [0, 10, 17, 19, 26, 36, 38, 45] [2, 9, 11, 21, 28, 30, 37, 47] = true := by
  decide +kernel
theorem sg2 : UWordF.sgnB Pilot.LinT.t65 2 [1, 5, 20, 24, 29, 33, 39, 43] [4, 8, 14, 18, 23, 27, 42, 46] = true := by
  decide +kernel
theorem sg3 : UWordF.sgnB Pilot.LinT.t65 3 [2, 3, 11, 12, 21, 30, 31, 40] [7, 16, 17, 26, 35, 36, 44, 45] = true := by
  decide +kernel
theorem sg4 : UWordF.sgnB Pilot.LinT.t65 4 [4, 6, 14, 15, 23, 25, 34, 42] [5, 13, 22, 24, 32, 33, 41, 43] = true := by
  decide +kernel
theorem sg5 : UWordF.sgnB Pilot.LinT.t65 5 [0, 8, 21, 25, 29, 32, 36, 37] [10, 11, 15, 18, 22, 26, 39, 47] = true := by
  decide +kernel
theorem sg6 : UWordF.sgnB Pilot.LinT.t65 6 [1, 2, 12, 16, 17, 24, 27, 42] [5, 20, 23, 30, 31, 35, 45, 46] = true := by
  decide +kernel
theorem sg7 : UWordF.sgnB Pilot.LinT.t65 7 [3, 4, 7, 11, 18, 26, 33, 39] [8, 14, 21, 29, 36, 40, 43, 44] = true := by
  decide +kernel
theorem sg8 : UWordF.sgnB Pilot.LinT.t65 8 [5, 6, 9, 13, 19, 23, 31, 35] [12, 16, 24, 28, 34, 38, 41, 42] = true := by
  decide +kernel
theorem sg9 : UWordF.sgnB Pilot.LinT.t65 9 [0, 15, 18, 21, 22, 36, 37, 39] [8, 10, 11, 25, 26, 29, 32, 47] = true := by
  decide +kernel
theorem sg10 : UWordF.sgnB Pilot.LinT.t65 10 [1, 24, 27, 30, 31, 35, 42, 45] [2, 5, 12, 16, 17, 20, 23, 46] = true := by
  decide +kernel
theorem sg11 : UWordF.sgnB Pilot.LinT.t65 11 [3, 7, 8, 11, 14, 26, 29, 43] [4, 18, 21, 33, 36, 39, 40, 44] = true := by
  decide +kernel
theorem sg12 : UWordF.sgnB Pilot.LinT.t65 12 [5, 6, 12, 13, 16, 23, 28, 38] [9, 19, 24, 31, 34, 35, 41, 42] = true := by
  decide +kernel
theorem sg13 : UWordF.sgnB Pilot.LinT.t65 13 [0, 4, 5, 9, 10, 14, 19, 23, 24, 28, 33, 37, 38, 42, 43, 47]
    [3, 6, 7, 12, 13, 15, 16, 22, 25, 31, 32, 34, 35, 40, 41, 44] = true := by decide +kernel
theorem sg14 : UWordF.sgnB Pilot.LinT.t65 14 [2, 4, 5, 11, 14, 17, 21, 23, 24, 26, 30, 33, 36, 42, 43, 45]
    [1, 3, 7, 8, 12, 16, 18, 20, 27, 29, 31, 35, 39, 40, 44, 46] = true := by decide +kernel
theorem sg15 : UWordF.sgnB Pilot.LinT.t65 15 [0, 7, 9, 10, 11, 12, 17, 21, 28, 31, 44, 45]
    [2, 3, 16, 19, 26, 30, 35, 36, 37, 38, 40, 47] = true := by decide +kernel
theorem sg16 : UWordF.sgnB Pilot.LinT.t65 16 [4, 5, 6, 14, 22, 24, 27, 29, 32, 34, 39, 46]
    [1, 8, 13, 15, 18, 20, 23, 25, 33, 41, 42, 43] = true := by decide +kernel
theorem sg17 : UWordF.sgnB Pilot.LinT.t65 17 [0, 4, 8, 11, 15, 22, 26, 29, 33, 37, 40, 44]
    [3, 7, 10, 14, 18, 21, 25, 32, 36, 39, 43, 47] = true := by decide +kernel
theorem sg18 : UWordF.sgnB Pilot.LinT.t65 18 [2, 6, 13, 17, 20, 24, 28, 31, 35, 38, 42, 46]
    [1, 5, 9, 12, 16, 19, 23, 27, 30, 34, 41, 45] = true := by decide +kernel
theorem sg19 : UWordF.sgnB Pilot.LinT.t65 19 [0, 2, 7, 10, 11, 16, 19, 21, 30, 35, 38, 44]
    [3, 9, 12, 17, 26, 28, 31, 36, 37, 40, 45, 47] = true := by decide +kernel
theorem sg20 : UWordF.sgnB Pilot.LinT.t65 20 [5, 6, 8, 15, 18, 24, 25, 27, 33, 34, 43, 46]
    [1, 4, 13, 14, 20, 22, 23, 29, 32, 39, 41, 42] = true := by decide +kernel
theorem sg21 : UWordF.sgnB Pilot.LinT.t65 21
    [0, 3, 4, 7, 8, 10, 11, 14, 15, 18, 21, 22, 25, 26, 29, 32, 33, 36, 37, 39, 40, 43, 44, 47]
    [1, 2, 5, 6, 9, 12, 13, 16, 17, 19, 20, 23, 24, 27, 28, 30, 31, 34, 35, 38, 41, 42, 45, 46] = true := by
  decide +kernel
theorem sg22 : UWordF.sgnB Pilot.LinT.t65 22
    [0, 1, 3, 5, 6, 7, 10, 11, 13, 20, 21, 23, 24, 26, 27, 34, 36, 37, 40, 41, 42, 44, 46, 47]
    [2, 4, 8, 9, 12, 14, 15, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 32, 33, 35, 38, 39, 43, 45] = true := by
  decide +kernel
theorem sg23 : UWordF.sgnB Pilot.LinT.t65 23
    [0, 2, 3, 7, 9, 10, 11, 12, 16, 17, 19, 21, 26, 28, 30, 31, 35, 36, 37, 38, 40, 44, 45, 47]
    [1, 4, 5, 6, 8, 13, 14, 15, 18, 20, 22, 23, 24, 25, 27, 29, 32, 33, 34, 39, 41, 42, 43, 46] = true := by
  decide +kernel
theorem sg24 : UWordF.sgnB Pilot.LinT.t65 24 [0, 1, 13, 21, 26, 34, 46, 47] [6, 10, 11, 20, 27, 36, 37, 41] = true := by
  decide +kernel
theorem sg25 : UWordF.sgnB Pilot.LinT.t65 25 [12, 14, 17, 18, 29, 30, 33, 35] [2, 4, 8, 16, 31, 39, 43, 45] = true := by
  decide +kernel
theorem sg26 : UWordF.sgnB Pilot.LinT.t65 26 [7, 11, 20, 23, 24, 27, 36, 40] [1, 3, 5, 21, 26, 42, 44, 46] = true := by
  decide +kernel
theorem sg27 : UWordF.sgnB Pilot.LinT.t65 27 [4, 9, 15, 16, 31, 32, 38, 43] [12, 14, 19, 22, 25, 28, 33, 35] = true := by
  decide +kernel
theorem sg28 : UWordF.sgnB Pilot.LinT.t65 28 [0, 6, 20, 21, 26, 27, 41, 47] [1, 10, 11, 13, 34, 36, 37, 46] = true := by
  decide +kernel
theorem sg29 : UWordF.sgnB Pilot.LinT.t65 29 [4, 8, 12, 17, 30, 35, 39, 43] [2, 14, 16, 18, 29, 31, 33, 45] = true := by
  decide +kernel
theorem sg30 : UWordF.sgnB Pilot.LinT.t65 30 [1, 5, 7, 11, 36, 40, 42, 46] [3, 20, 21, 23, 24, 26, 27, 44] = true := by
  decide +kernel
theorem sg31 : UWordF.sgnB Pilot.LinT.t65 31 [9, 14, 16, 22, 25, 31, 33, 38] [4, 12, 15, 19, 28, 32, 35, 43] = true := by
  decide +kernel
theorem sg32 : UWordF.sgnB Pilot.LinT.t65 32 [0, 2, 9, 10, 26, 28, 30, 36] [11, 17, 19, 21, 37, 38, 45, 47] = true := by
  decide +kernel
theorem sg33 : UWordF.sgnB Pilot.LinT.t65 33 [1, 4, 5, 8, 14, 18, 20, 24] [23, 27, 29, 33, 39, 42, 43, 46] = true := by
  decide +kernel
theorem sg34 : UWordF.sgnB Pilot.LinT.t65 34 [3, 11, 16, 17, 21, 35, 40, 45] [2, 7, 12, 26, 30, 31, 36, 44] = true := by
  decide +kernel
theorem sg35 : UWordF.sgnB Pilot.LinT.t65 35 [6, 22, 23, 32, 33, 34, 42, 43] [4, 5, 13, 14, 15, 24, 25, 41] = true := by
  decide +kernel
theorem sg36 : UWordF.sgnB Pilot.LinT.t65 36 [0, 6, 9, 10, 13, 15, 19, 22, 25, 28, 32, 34, 37, 38, 41, 47]
    [3, 4, 5, 7, 12, 14, 16, 23, 24, 31, 33, 35, 40, 42, 43, 44] = true := by decide +kernel
theorem sg37 : UWordF.sgnB Pilot.LinT.t65 37 [1, 2, 8, 11, 17, 18, 20, 21, 26, 27, 29, 30, 36, 39, 45, 46]
    [3, 4, 5, 7, 12, 14, 16, 23, 24, 31, 33, 35, 40, 42, 43, 44] = true := by decide +kernel
theorem sg38 : UWordF.sgnB Pilot.LinT.t65 38 [0, 4, 6, 10, 12, 13, 14, 16, 31, 33, 34, 35, 37, 41, 43, 47]
    [3, 5, 7, 9, 15, 19, 22, 23, 24, 25, 28, 32, 38, 40, 42, 44] = true := by decide +kernel
theorem sg39 : UWordF.sgnB Pilot.LinT.t65 39 [1, 4, 11, 12, 14, 16, 20, 21, 26, 27, 31, 33, 35, 36, 43, 46]
    [2, 3, 5, 7, 8, 17, 18, 23, 24, 29, 30, 39, 40, 42, 44, 45] = true := by decide +kernel
theorem sg40 : UWordF.sgnB Pilot.LinT.t65 40 [0, 5, 10, 12, 15, 16, 22, 23, 24, 25, 31, 32, 35, 37, 42, 47]
    [3, 4, 6, 7, 9, 13, 14, 19, 28, 33, 34, 38, 40, 41, 43, 44] = true := by decide +kernel
theorem sg41 : UWordF.sgnB Pilot.LinT.t65 41 [5, 8, 11, 12, 16, 18, 21, 23, 24, 26, 29, 31, 35, 36, 39, 42]
    [1, 2, 3, 4, 7, 14, 17, 20, 27, 30, 33, 40, 43, 44, 45, 46] = true := by decide +kernel
theorem sg42 : UWordF.sgnB Pilot.LinT.t65 42 [0, 11, 14, 18, 25, 26, 32, 37, 39, 40, 43, 44]
    [3, 4, 7, 8, 10, 15, 21, 22, 29, 33, 36, 47] = true := by decide +kernel
theorem sg43 : UWordF.sgnB Pilot.LinT.t65 43 [6, 9, 12, 13, 16, 19, 20, 24, 30, 42, 45, 46]
    [1, 2, 5, 17, 23, 27, 28, 31, 34, 35, 38, 41] = true := by decide +kernel
theorem sg44 : UWordF.sgnB Pilot.LinT.t65 44 [0, 1, 3, 6, 11, 23, 24, 36, 41, 44, 46, 47]
    [5, 7, 10, 13, 20, 21, 26, 27, 34, 37, 40, 42] = true := by decide +kernel
theorem sg45 : UWordF.sgnB Pilot.LinT.t65 45 [2, 4, 9, 12, 18, 22, 25, 29, 35, 38, 43, 45]
    [8, 14, 15, 16, 17, 19, 28, 30, 31, 32, 33, 39] = true := by decide +kernel
theorem sg46 : UWordF.sgnB Pilot.LinT.t65 46 [0, 3, 5, 11, 13, 20, 27, 34, 36, 42, 44, 47]
    [1, 6, 7, 10, 21, 23, 24, 26, 37, 40, 41, 46] = true := by decide +kernel
theorem sg47 : UWordF.sgnB Pilot.LinT.t65 47 [2, 8, 9, 12, 14, 15, 32, 33, 35, 38, 39, 45]
    [4, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 43] = true := by decide +kernel
theorem rc1 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 1) 1 :=
  UWordF.repW (rcG sg1 (by decide)) wr1
    ⟨hf0, hf10, hf17, hf19, hf26, hf36, hf38, hf45, trivial⟩
    ⟨hf2, hf9, hf11, hf21, hf28, hf30, hf37, hf47, trivial⟩
theorem rc2 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 2) 2 :=
  UWordF.repW (rcG sg2 (by decide)) wr2
    ⟨hf1, hf5, hf20, hf24, hf29, hf33, hf39, hf43, trivial⟩
    ⟨hf4, hf8, hf14, hf18, hf23, hf27, hf42, hf46, trivial⟩
theorem rc3 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 3) 3 :=
  UWordF.repW (rcG sg3 (by decide)) wr3
    ⟨hf2, hf3, hf11, hf12, hf21, hf30, hf31, hf40, trivial⟩
    ⟨hf7, hf16, hf17, hf26, hf35, hf36, hf44, hf45, trivial⟩
theorem rc4 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 4) 4 :=
  UWordF.repW (rcG sg4 (by decide)) wr4
    ⟨hf4, hf6, hf14, hf15, hf23, hf25, hf34, hf42, trivial⟩
    ⟨hf5, hf13, hf22, hf24, hf32, hf33, hf41, hf43, trivial⟩
theorem rc5 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 5) 5 :=
  UWordF.repW (rcG sg5 (by decide)) wr5
    ⟨hf0, hf8, hf21, hf25, hf29, hf32, hf36, hf37, trivial⟩
    ⟨hf10, hf11, hf15, hf18, hf22, hf26, hf39, hf47, trivial⟩
theorem rc6 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 6) 6 :=
  UWordF.repW (rcG sg6 (by decide)) wr6
    ⟨hf1, hf2, hf12, hf16, hf17, hf24, hf27, hf42, trivial⟩
    ⟨hf5, hf20, hf23, hf30, hf31, hf35, hf45, hf46, trivial⟩
theorem rc7 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 7) 7 :=
  UWordF.repW (rcG sg7 (by decide)) wr7
    ⟨hf3, hf4, hf7, hf11, hf18, hf26, hf33, hf39, trivial⟩
    ⟨hf8, hf14, hf21, hf29, hf36, hf40, hf43, hf44, trivial⟩
theorem rc8 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 8) 8 :=
  UWordF.repW (rcG sg8 (by decide)) wr8
    ⟨hf5, hf6, hf9, hf13, hf19, hf23, hf31, hf35, trivial⟩
    ⟨hf12, hf16, hf24, hf28, hf34, hf38, hf41, hf42, trivial⟩
theorem rc9 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 9) 9 :=
  UWordF.repW (rcG sg9 (by decide)) wr9
    ⟨hf0, hf15, hf18, hf21, hf22, hf36, hf37, hf39, trivial⟩
    ⟨hf8, hf10, hf11, hf25, hf26, hf29, hf32, hf47, trivial⟩
theorem rc10 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 10) 10 :=
  UWordF.repW (rcG sg10 (by decide)) wr10
    ⟨hf1, hf24, hf27, hf30, hf31, hf35, hf42, hf45, trivial⟩
    ⟨hf2, hf5, hf12, hf16, hf17, hf20, hf23, hf46, trivial⟩
theorem rc11 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 11) 11 :=
  UWordF.repW (rcG sg11 (by decide)) wr11
    ⟨hf3, hf7, hf8, hf11, hf14, hf26, hf29, hf43, trivial⟩
    ⟨hf4, hf18, hf21, hf33, hf36, hf39, hf40, hf44, trivial⟩
theorem rc12 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 12) 12 :=
  UWordF.repW (rcG sg12 (by decide)) wr12
    ⟨hf5, hf6, hf12, hf13, hf16, hf23, hf28, hf38, trivial⟩
    ⟨hf9, hf19, hf24, hf31, hf34, hf35, hf41, hf42, trivial⟩
theorem rc13 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 13) 13 :=
  UWordF.repW (rcG sg13 (by decide)) wr13
    ⟨hf0, hf4, hf5, hf9, hf10, hf14, hf19, hf23, hf24, hf28, hf33, hf37, hf38, hf42, hf43, hf47, trivial⟩
    ⟨hf3, hf6, hf7, hf12, hf13, hf15, hf16, hf22, hf25, hf31, hf32, hf34, hf35, hf40, hf41, hf44, trivial⟩
theorem rc14 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 14) 14 :=
  UWordF.repW (rcG sg14 (by decide)) wr14
    ⟨hf2, hf4, hf5, hf11, hf14, hf17, hf21, hf23, hf24, hf26, hf30, hf33, hf36, hf42, hf43, hf45, trivial⟩
    ⟨hf1, hf3, hf7, hf8, hf12, hf16, hf18, hf20, hf27, hf29, hf31, hf35, hf39, hf40, hf44, hf46, trivial⟩
theorem rc15 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 15) 15 :=
  UWordF.repW (rcG sg15 (by decide)) wr15
    ⟨hf0, hf7, hf9, hf10, hf11, hf12, hf17, hf21, hf28, hf31, hf44, hf45, trivial⟩
    ⟨hf2, hf3, hf16, hf19, hf26, hf30, hf35, hf36, hf37, hf38, hf40, hf47, trivial⟩
theorem rc16 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 16) 16 :=
  UWordF.repW (rcG sg16 (by decide)) wr16
    ⟨hf4, hf5, hf6, hf14, hf22, hf24, hf27, hf29, hf32, hf34, hf39, hf46, trivial⟩
    ⟨hf1, hf8, hf13, hf15, hf18, hf20, hf23, hf25, hf33, hf41, hf42, hf43, trivial⟩
theorem rc17 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 17) 17 :=
  UWordF.repW (rcG sg17 (by decide)) wr17
    ⟨hf0, hf4, hf8, hf11, hf15, hf22, hf26, hf29, hf33, hf37, hf40, hf44, trivial⟩
    ⟨hf3, hf7, hf10, hf14, hf18, hf21, hf25, hf32, hf36, hf39, hf43, hf47, trivial⟩
theorem rc18 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 18) 18 :=
  UWordF.repW (rcG sg18 (by decide)) wr18
    ⟨hf2, hf6, hf13, hf17, hf20, hf24, hf28, hf31, hf35, hf38, hf42, hf46, trivial⟩
    ⟨hf1, hf5, hf9, hf12, hf16, hf19, hf23, hf27, hf30, hf34, hf41, hf45, trivial⟩
theorem rc19 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 19) 19 :=
  UWordF.repW (rcG sg19 (by decide)) wr19
    ⟨hf0, hf2, hf7, hf10, hf11, hf16, hf19, hf21, hf30, hf35, hf38, hf44, trivial⟩
    ⟨hf3, hf9, hf12, hf17, hf26, hf28, hf31, hf36, hf37, hf40, hf45, hf47, trivial⟩
theorem rc20 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 20) 20 :=
  UWordF.repW (rcG sg20 (by decide)) wr20
    ⟨hf5, hf6, hf8, hf15, hf18, hf24, hf25, hf27, hf33, hf34, hf43, hf46, trivial⟩
    ⟨hf1, hf4, hf13, hf14, hf20, hf22, hf23, hf29, hf32, hf39, hf41, hf42, trivial⟩
theorem rc21 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 21) 21 :=
  UWordF.repW (rcG sg21 (by decide)) wr21
    ⟨hf0, hf3, hf4, hf7, hf8, hf10, hf11, hf14, hf15, hf18, hf21, hf22, hf25, hf26, hf29, hf32, hf33, hf36, hf37,
      hf39, hf40, hf43, hf44, hf47, trivial⟩
    ⟨hf1, hf2, hf5, hf6, hf9, hf12, hf13, hf16, hf17, hf19, hf20, hf23, hf24, hf27, hf28, hf30, hf31, hf34, hf35,
      hf38, hf41, hf42, hf45, hf46, trivial⟩
theorem rc22 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 22) 22 :=
  UWordF.repW (rcG sg22 (by decide)) wr22
    ⟨hf0, hf1, hf3, hf5, hf6, hf7, hf10, hf11, hf13, hf20, hf21, hf23, hf24, hf26, hf27, hf34, hf36, hf37, hf40,
      hf41, hf42, hf44, hf46, hf47, trivial⟩
    ⟨hf2, hf4, hf8, hf9, hf12, hf14, hf15, hf16, hf17, hf18, hf19, hf22, hf25, hf28, hf29, hf30, hf31, hf32, hf33,
      hf35, hf38, hf39, hf43, hf45, trivial⟩
theorem rc23 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 23) 23 :=
  UWordF.repW (rcG sg23 (by decide)) wr23
    ⟨hf0, hf2, hf3, hf7, hf9, hf10, hf11, hf12, hf16, hf17, hf19, hf21, hf26, hf28, hf30, hf31, hf35, hf36, hf37,
      hf38, hf40, hf44, hf45, hf47, trivial⟩
    ⟨hf1, hf4, hf5, hf6, hf8, hf13, hf14, hf15, hf18, hf20, hf22, hf23, hf24, hf25, hf27, hf29, hf32, hf33, hf34,
      hf39, hf41, hf42, hf43, hf46, trivial⟩
theorem rc24 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 24) 24 :=
  UWordF.repW (rcG sg24 (by decide)) wr24
    ⟨hf0, hf1, hf13, hf21, hf26, hf34, hf46, hf47, trivial⟩
    ⟨hf6, hf10, hf11, hf20, hf27, hf36, hf37, hf41, trivial⟩
theorem rc25 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 25) 25 :=
  UWordF.repW (rcG sg25 (by decide)) wr25
    ⟨hf12, hf14, hf17, hf18, hf29, hf30, hf33, hf35, trivial⟩
    ⟨hf2, hf4, hf8, hf16, hf31, hf39, hf43, hf45, trivial⟩
theorem rc26 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 26) 26 :=
  UWordF.repW (rcG sg26 (by decide)) wr26
    ⟨hf7, hf11, hf20, hf23, hf24, hf27, hf36, hf40, trivial⟩
    ⟨hf1, hf3, hf5, hf21, hf26, hf42, hf44, hf46, trivial⟩
theorem rc27 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 27) 27 :=
  UWordF.repW (rcG sg27 (by decide)) wr27
    ⟨hf4, hf9, hf15, hf16, hf31, hf32, hf38, hf43, trivial⟩
    ⟨hf12, hf14, hf19, hf22, hf25, hf28, hf33, hf35, trivial⟩
theorem rc28 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 28) 28 :=
  UWordF.repW (rcG sg28 (by decide)) wr28
    ⟨hf0, hf6, hf20, hf21, hf26, hf27, hf41, hf47, trivial⟩
    ⟨hf1, hf10, hf11, hf13, hf34, hf36, hf37, hf46, trivial⟩
theorem rc29 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 29) 29 :=
  UWordF.repW (rcG sg29 (by decide)) wr29
    ⟨hf4, hf8, hf12, hf17, hf30, hf35, hf39, hf43, trivial⟩
    ⟨hf2, hf14, hf16, hf18, hf29, hf31, hf33, hf45, trivial⟩
theorem rc30 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 30) 30 :=
  UWordF.repW (rcG sg30 (by decide)) wr30
    ⟨hf1, hf5, hf7, hf11, hf36, hf40, hf42, hf46, trivial⟩
    ⟨hf3, hf20, hf21, hf23, hf24, hf26, hf27, hf44, trivial⟩
theorem rc31 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 31) 31 :=
  UWordF.repW (rcG sg31 (by decide)) wr31
    ⟨hf9, hf14, hf16, hf22, hf25, hf31, hf33, hf38, trivial⟩
    ⟨hf4, hf12, hf15, hf19, hf28, hf32, hf35, hf43, trivial⟩
theorem rc32 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 32) 32 :=
  UWordF.repW (rcG sg32 (by decide)) wr32
    ⟨hf0, hf2, hf9, hf10, hf26, hf28, hf30, hf36, trivial⟩
    ⟨hf11, hf17, hf19, hf21, hf37, hf38, hf45, hf47, trivial⟩
theorem rc33 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 33) 33 :=
  UWordF.repW (rcG sg33 (by decide)) wr33
    ⟨hf1, hf4, hf5, hf8, hf14, hf18, hf20, hf24, trivial⟩
    ⟨hf23, hf27, hf29, hf33, hf39, hf42, hf43, hf46, trivial⟩
theorem rc34 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 34) 34 :=
  UWordF.repW (rcG sg34 (by decide)) wr34
    ⟨hf3, hf11, hf16, hf17, hf21, hf35, hf40, hf45, trivial⟩
    ⟨hf2, hf7, hf12, hf26, hf30, hf31, hf36, hf44, trivial⟩
theorem rc35 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 35) 35 :=
  UWordF.repW (rcG sg35 (by decide)) wr35
    ⟨hf6, hf22, hf23, hf32, hf33, hf34, hf42, hf43, trivial⟩
    ⟨hf4, hf5, hf13, hf14, hf15, hf24, hf25, hf41, trivial⟩
theorem rc36 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 36) 36 :=
  UWordF.repW (rcG sg36 (by decide)) wr36
    ⟨hf0, hf6, hf9, hf10, hf13, hf15, hf19, hf22, hf25, hf28, hf32, hf34, hf37, hf38, hf41, hf47, trivial⟩
    ⟨hf3, hf4, hf5, hf7, hf12, hf14, hf16, hf23, hf24, hf31, hf33, hf35, hf40, hf42, hf43, hf44, trivial⟩
theorem rc37 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 37) 37 :=
  UWordF.repW (rcG sg37 (by decide)) wr37
    ⟨hf1, hf2, hf8, hf11, hf17, hf18, hf20, hf21, hf26, hf27, hf29, hf30, hf36, hf39, hf45, hf46, trivial⟩
    ⟨hf3, hf4, hf5, hf7, hf12, hf14, hf16, hf23, hf24, hf31, hf33, hf35, hf40, hf42, hf43, hf44, trivial⟩
theorem rc38 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 38) 38 :=
  UWordF.repW (rcG sg38 (by decide)) wr38
    ⟨hf0, hf4, hf6, hf10, hf12, hf13, hf14, hf16, hf31, hf33, hf34, hf35, hf37, hf41, hf43, hf47, trivial⟩
    ⟨hf3, hf5, hf7, hf9, hf15, hf19, hf22, hf23, hf24, hf25, hf28, hf32, hf38, hf40, hf42, hf44, trivial⟩
theorem rc39 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 39) 39 :=
  UWordF.repW (rcG sg39 (by decide)) wr39
    ⟨hf1, hf4, hf11, hf12, hf14, hf16, hf20, hf21, hf26, hf27, hf31, hf33, hf35, hf36, hf43, hf46, trivial⟩
    ⟨hf2, hf3, hf5, hf7, hf8, hf17, hf18, hf23, hf24, hf29, hf30, hf39, hf40, hf42, hf44, hf45, trivial⟩
theorem rc40 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 40) 40 :=
  UWordF.repW (rcG sg40 (by decide)) wr40
    ⟨hf0, hf5, hf10, hf12, hf15, hf16, hf22, hf23, hf24, hf25, hf31, hf32, hf35, hf37, hf42, hf47, trivial⟩
    ⟨hf3, hf4, hf6, hf7, hf9, hf13, hf14, hf19, hf28, hf33, hf34, hf38, hf40, hf41, hf43, hf44, trivial⟩
theorem rc41 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 41) 41 :=
  UWordF.repW (rcG sg41 (by decide)) wr41
    ⟨hf5, hf8, hf11, hf12, hf16, hf18, hf21, hf23, hf24, hf26, hf29, hf31, hf35, hf36, hf39, hf42, trivial⟩
    ⟨hf1, hf2, hf3, hf4, hf7, hf14, hf17, hf20, hf27, hf30, hf33, hf40, hf43, hf44, hf45, hf46, trivial⟩
theorem rc42 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 42) 42 :=
  UWordF.repW (rcG sg42 (by decide)) wr42
    ⟨hf0, hf11, hf14, hf18, hf25, hf26, hf32, hf37, hf39, hf40, hf43, hf44, trivial⟩
    ⟨hf3, hf4, hf7, hf8, hf10, hf15, hf21, hf22, hf29, hf33, hf36, hf47, trivial⟩
theorem rc43 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 43) 43 :=
  UWordF.repW (rcG sg43 (by decide)) wr43
    ⟨hf6, hf9, hf12, hf13, hf16, hf19, hf20, hf24, hf30, hf42, hf45, hf46, trivial⟩
    ⟨hf1, hf2, hf5, hf17, hf23, hf27, hf28, hf31, hf34, hf35, hf38, hf41, trivial⟩
theorem rc44 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 44) 44 :=
  UWordF.repW (rcG sg44 (by decide)) wr44
    ⟨hf0, hf1, hf3, hf6, hf11, hf23, hf24, hf36, hf41, hf44, hf46, hf47, trivial⟩
    ⟨hf5, hf7, hf10, hf13, hf20, hf21, hf26, hf27, hf34, hf37, hf40, hf42, trivial⟩
theorem rc45 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 45) 45 :=
  UWordF.repW (rcG sg45 (by decide)) wr45
    ⟨hf2, hf4, hf9, hf12, hf18, hf22, hf25, hf29, hf35, hf38, hf43, hf45, trivial⟩
    ⟨hf8, hf14, hf15, hf16, hf17, hf19, hf28, hf30, hf31, hf32, hf33, hf39, trivial⟩
theorem rc46 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 46) 46 :=
  UWordF.repW (rcG sg46 (by decide)) wr46
    ⟨hf0, hf3, hf5, hf11, hf13, hf20, hf27, hf34, hf36, hf42, hf44, hf47, trivial⟩
    ⟨hf1, hf6, hf7, hf10, hf21, hf23, hf24, hf26, hf37, hf40, hf41, hf46, trivial⟩
theorem rc47 : UWordF.RepC5 65 Pilot.LinT.t65 34000 1400011 Node.cap 127880 29 761985 (Pilot.Q65.wr 47) 47 :=
  UWordF.repW (rcG sg47 (by decide)) wr47
    ⟨hf2, hf8, hf9, hf12, hf14, hf15, hf32, hf33, hf35, hf38, hf39, hf45, trivial⟩
    ⟨hf4, hf16, hf17, hf18, hf19, hf22, hf25, hf28, hf29, hf30, hf31, hf43, trivial⟩
theorem hFT65 : fT.val = packed 26 (3 * 576712)
    (PArr.winF (PArr.dT 65 102000 1000000001 Pilot.Q65.us) 383642 2113774 127880) :=
  fT.property.trans (UWordF2.fineTU_of2 FU65 (N := 3 * 576712) (hi := 2113774) (by decide) hN65 hsT65 he65 hk65)
theorem fit65 : Fits 26 (3 * 576712) (PArr.winF (PArr.dT 65 102000 1000000001 Pilot.Q65.us) 383642 2113774 127880) :=
  UWordF2.fitTU_of2 FU65 husq hlen65 (N := 3 * 576712) (hi := 2113774) hN65 he65 hk65
end CutSound.UW65
end
end
section
namespace CutSound.LongQ65
open Density Rank Period
def ps : List ℕ := [2, 3, 7, 19, 29, 41]
set_option maxHeartbeats 0 in
theorem profile : Bounds 948822 241920 4491774 4733694 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 41 1 (step 2 29 1 (step 2 19 1 (step 2 7 1 (step 2 3 1 (rank0 2))))))
theorem rbase : RankCorrect 2 948822 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 65 LogShort.wheel (rho 65) ((57729792 : ℝ) / 293683) := by
  have t := base_of_bounds (q:=65) (by decide) (by decide) (by decide) profile
    (origins (e:=378851760) (z:=613085) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 65 = 48 by decide] at z ⊢
  exact z
def rankq := (step 65 41 46 (step 65 37 58 (step 65 31 21 (step 65 29 9 (step 65 23 17 (step 65 19 24 (step 65 17 23 (step 65 11 6 (step 65 7 28 (step 65 3 22 (step 65 2 33 (rank0 65))))))))))))
theorem correct : RankCorrect 65 304250263527210 rankq := by
  have h0 := initial (q:=65) (by decide)
  have h1 := extend (p:=2) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 65 LogShort.wheel (rho 65) 1000000000 (endpointError 65 259952095008476640) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 65 280 := by
  refine ⟨(57729792 : ℝ) / 293683, endpointError 65 259952095008476640, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 65 = 48 by decide]
end CutSound.LongQ65
namespace CutSound.LongQ75
open Density Rank Period
def ps : List ℕ := [2, 7, 11, 13, 23, 37]
set_option maxHeartbeats 0 in
theorem profile : Bounds 1703702 570240 9658506 10228746 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 37 1 (step 2 23 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (rank0 2))))))
theorem rbase : RankCorrect 2 1703702 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 75 LogShort.wheel (rho 75) ((94215776 : ℝ) / 387205) := by
  have t := base_of_bounds (q:=75) (by decide) (by decide) (by decide) profile
    (origins (e:=971600190) (z:=840493) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 75 = 40 by decide] at z ⊢
  exact z
def rankq := (step 75 41 11 (step 75 37 73 (step 75 31 46 (step 75 29 44 (step 75 23 62 (step 75 19 4 (step 75 17 53 (step 75 13 52 (step 75 11 41 (step 75 7 43 (step 75 2 38 (rank0 75))))))))))))
theorem correct : RankCorrect 75 1521251317636050 rankq := by
  have h0 := initial (q:=75) (by decide)
  have h1 := extend (p:=2) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=7) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=52) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 75 LogShort.wheel (rho 75) 1000000000 (endpointError 75 216140057060558400) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 75 343 := by
  refine ⟨(94215776 : ℝ) / 387205, endpointError 75 216140057060558400, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 75 = 40 by decide]
end CutSound.LongQ75
namespace CutSound.LongQ81
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 13, 17, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3913910 1013760 28743000 29756760 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3913910 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 81 LogShort.wheel (rho 81) ((106373408 : ℝ) / 320229) := by
  have t := base_of_bounds (q:=81) (by decide) (by decide) (by decide) profile
    (origins (e:=3290927310) (z:=3527351) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 81 = 54 by decide] at z ⊢
  exact z
def rankq := (step 81 41 2 (step 81 37 46 (step 81 31 34 (step 81 29 14 (step 81 23 74 (step 81 19 64 (step 81 17 62 (step 81 13 25 (step 81 11 59 (step 81 7 58 (step 81 5 65 (step 81 2 41 (rank0 81)))))))))))))
theorem correct : RankCorrect 81 8214757115234670 rankq := by
  have h0 := initial (q:=81) (by decide)
  have h1 := extend (p:=2) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=64) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=74) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 81 LogShort.wheel (rho 81) 1000000000 (endpointError 81 292811123469415320) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 81 461 := by
  refine ⟨(106373408 : ℝ) / 320229, endpointError 81 292811123469415320, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 81 = 54 by decide]
end CutSound.LongQ81
end
section
noncomputable section
namespace CutSound.SchemeT
open Finset CutSound.ChainBW
def zst (phi v : List ℤ) : List ℤ := List.zipWith (fun a b => a - v.getD (phi.length - 1) 0 * b) (0 :: v) phi
def PowTab (phi : List ℤ) (tab : List (List ℤ)) : Prop :=
  0 < phi.length ∧ 2 * phi.length - 1 ≤ tab.length ∧ tab.getD 0 [] = 1 :: List.replicate (phi.length - 1) 0 ∧
    (∀ k < tab.length, (tab.getD k []).length = phi.length) ∧
    ∀ k < tab.length - 1, tab.getD (k + 1) [] = zst phi (tab.getD k [])
def Tl (tab : List (List ℤ)) (i i2 c : ℕ) : ℤ := (tab.getD (i + i2) []).getD c 0
theorem getD_zipWithZ (F : ℤ → ℤ → ℤ) (A B : List ℤ) (j : ℕ) (hA : j < A.length) (hB : j < B.length) :
    (List.zipWith F A B).getD j 0 = F (A.getD j 0) (B.getD j 0) := by
  induction A generalizing B j with
  | nil => exact absurd hA (by simp)
  | cons x xs ih =>
    cases B with
    | nil => exact absurd hB (by simp)
    | cons y ys =>
      cases j with
      | zero => rfl
      | succ j => exact ih ys j (by simp at hA; omega) (by simp at hB; omega)
theorem getD_rep0 (n c : ℕ) : (List.replicate n (0:ℤ)).getD c 0 = 0 := by
  induction n generalizing c with
  | zero =>
    first
    | rfl
    | simp
  | succ n ih =>
    cases c with
    | zero => rfl
    | succ c => exact ih c
theorem sum_shift {R : Type*} [CommRing R] (n : ℕ) (v : List ℤ) (z : R) :
    ∑ c ∈ range (n + 1), (((0 :: v).getD c 0 : ℤ) : R) * z ^ c =
      ∑ c ∈ range n, ((v.getD c 0 : ℤ) : R) * z ^ (c + 1) := by
  rw [Finset.sum_range_succ']
  have e0 : (((0 :: v).getD 0 0 : ℤ) : R) * z ^ 0 = 0 := by
    have q : (0 :: v).getD 0 0 = 0 := rfl
    rw [q]
    simp
  rw [e0, add_zero]
  first
  | rfl
  | simp only [List.getD_cons_succ]
theorem zst_eval {R : Type*} [CommRing R] (phi v : List ℤ) (n : ℕ) (hn : phi.length = n + 1)
    (hv : v.length = n + 1) (z : R)
    (hz : z ^ (n + 1) = -∑ c ∈ range (n + 1), ((phi.getD c 0 : ℤ) : R) * z ^ c) :
    z * ∑ c ∈ range (n + 1), ((v.getD c 0 : ℤ) : R) * z ^ c =
      ∑ c ∈ range (n + 1), (((zst phi v).getD c 0 : ℤ) : R) * z ^ c := by
  have e1 : ∀ c ∈ range (n + 1), (((zst phi v).getD c 0 : ℤ) : R) * z ^ c =
      (((0 :: v).getD c 0 : ℤ) : R) * z ^ c - ((v.getD n 0 : ℤ) : R) * (((phi.getD c 0 : ℤ) : R) * z ^ c) := by
    intro c hc
    have hc' : c < n + 1 := Finset.mem_range.mp hc
    have e : (zst phi v).getD c 0 = (0 :: v).getD c 0 - v.getD n 0 * phi.getD c 0 := by
      unfold zst
      rw [getD_zipWithZ (fun a b => a - v.getD (phi.length - 1) 0 * b) (0 :: v) phi c
        (by simp only [List.length_cons]; omega) (by omega), hn, Nat.add_sub_cancel]
    rw [e]
    push_cast
    ring
  have hz' : ∑ c ∈ range (n + 1), ((phi.getD c 0 : ℤ) : R) * z ^ c = -z ^ (n + 1) := by
    rw [hz]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_shift, hz', Finset.mul_sum,
    Finset.sum_range_succ]
  have e2 : ∀ c ∈ range n, z * (((v.getD c 0 : ℤ) : R) * z ^ c) = ((v.getD c 0 : ℤ) : R) * z ^ (c + 1) := by
    intro c _
    ring
  rw [Finset.sum_congr rfl e2]
  ring
theorem pow_eval {R : Type*} [CommRing R] (phi : List ℤ) (tab : List (List ℤ)) (hT : PowTab phi tab) (z : R)
    (hz : z ^ phi.length = -∑ c ∈ range phi.length, ((phi.getD c 0 : ℤ) : R) * z ^ c) :
    ∀ k < tab.length, z ^ k = ∑ c ∈ range phi.length, (((tab.getD k []).getD c 0 : ℤ) : R) * z ^ c := by
  obtain ⟨hr, _, h0, hlen, hstep⟩ := hT
  obtain ⟨n, hn⟩ : ∃ n, phi.length = n + 1 := ⟨phi.length - 1, by omega⟩
  rw [hn] at hz
  rw [hn]
  intro k
  induction k with
  | zero =>
    intro _
    rw [h0, hn, Nat.add_sub_cancel, Finset.sum_range_succ']
    simp [getD_rep0]
  | succ k ih =>
    intro hk
    rw [hstep k (by omega), pow_succ, mul_comm (z ^ k) z, ih (by omega)]
    exact zst_eval phi (tab.getD k []) n hn (by rw [hlen k (by omega), hn]) z hz
theorem tl_mul {R : Type*} [CommRing R] (phi : List ℤ) (tab : List (List ℤ)) (hT : PowTab phi tab) (z : R)
    (hz : z ^ phi.length = -∑ c ∈ range phi.length, ((phi.getD c 0 : ℤ) : R) * z ^ c) (i i2 : ℕ)
    (hi : i + i2 < tab.length) :
    z ^ i * z ^ i2 = ∑ c ∈ range phi.length, ((Tl tab i i2 c : ℤ) : R) * z ^ c := by
  rw [← pow_add]
  exact pow_eval phi tab hT z hz (i + i2) hi
def phi4 : List ℤ := [1, 0]
def pw4 : List (List ℤ) :=
  [[1, 0],
    [0, 1],
    [-1, 0]]
def pwok4 : PowTab phi4 pw4 := by
  unfold PowTab
  decide +kernel
def okGauss : SchOK Pilot.ChainB.sGauss 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idGauss : SchId Pilot.ChainB.sGauss 2 (Tl pw4) := by
  unfold SchId
  decide +kernel
def phi5 : List ℤ := [1, 1, 1, 1]
def pw5 : List (List ℤ) :=
  [[1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [-1, -1, -1, -1],
    [1, 0, 0, 0],
    [0, 1, 0, 0]]
def pwok5 : PowTab phi5 pw5 := by
  unfold PowTab
  decide +kernel
def okCyc5 : SchOK Pilot.ChainB.sCyc5 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc5 : SchId Pilot.ChainB.sCyc5 4 (Tl pw5) := by
  unfold SchId
  decide +kernel
def phi10 : List ℤ := [1, -1, 1, -1]
def pw10 : List (List ℤ) :=
  [[1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [-1, 1, -1, 1],
    [-1, 0, 0, 0],
    [0, -1, 0, 0]]
def pwok10 : PowTab phi10 pw10 := by
  unfold PowTab
  decide +kernel
def okCyc10 : SchOK Pilot.ChainB.sCyc10 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc10 : SchId Pilot.ChainB.sCyc10 4 (Tl pw10) := by
  unfold SchId
  decide +kernel
def phi12 : List ℤ := [1, 0, -1, 0]
def pw12 : List (List ℤ) :=
  [[1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [-1, 0, 1, 0],
    [0, -1, 0, 1],
    [-1, 0, 0, 0]]
def pwok12 : PowTab phi12 pw12 := by
  unfold PowTab
  decide +kernel
def okCyc12 : SchOK Pilot.ChainB.sCyc12 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc12 : SchId Pilot.ChainB.sCyc12 4 (Tl pw12) := by
  unfold SchId
  decide +kernel
def phi20 : List ℤ := [1, 0, -1, 0, 1, 0, -1, 0]
def pw20 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [-1, 0, 1, 0, -1, 0, 1, 0],
    [0, -1, 0, 1, 0, -1, 0, 1],
    [-1, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0]]
def pwok20 : PowTab phi20 pw20 := by
  unfold PowTab
  decide +kernel
def okCyc20 : SchOK Pilot.ChainB.sCyc20 8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc20 : SchId Pilot.ChainB.sCyc20 8 (Tl pw20) := by
  unfold SchId
  decide +kernel
def phi9 : List ℤ := [1, 0, 0, 1, 0, 0]
def pw9 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1],
    [-1, 0, 0, -1, 0, 0],
    [0, -1, 0, 0, -1, 0],
    [0, 0, -1, 0, 0, -1],
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0]]
def pwok9 : PowTab phi9 pw9 := by
  unfold PowTab
  decide +kernel
def okCyc9 : SchOK Pilot.ChainB.sCyc9 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc9 : SchId Pilot.ChainB.sCyc9 6 (Tl pw9) := by
  unfold SchId
  decide +kernel
def phi18 : List ℤ := [1, 0, 0, -1, 0, 0]
def pw18 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1],
    [-1, 0, 0, 1, 0, 0],
    [0, -1, 0, 0, 1, 0],
    [0, 0, -1, 0, 0, 1],
    [-1, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0]]
def pwok18 : PowTab phi18 pw18 := by
  unfold PowTab
  decide +kernel
def okCyc18 : SchOK Pilot.ChainB.sCyc18 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def idCyc18 : SchId Pilot.ChainB.sCyc18 6 (Tl pw18) := by
  unfold SchId
  decide +kernel
end CutSound.SchemeT
end
end
section
noncomputable section
namespace CutSound.ThrQ85
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨25300, 699064, 58257, 65531, 1⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q85_r25300
theorem chks : ∀ k < 8, Pilot.Thr.groupOk Pilot.Th85.c P.N (Pilot.Th85.tlWf (Pilot.Th85.sg k)) (Pilot.Th85.thWf (Pilot.Th85.sg k))
    (gBase P (Pilot.Th85.sg k)) (Pilot.Th85.sA k) (Pilot.Th85.sB k) (Pilot.Th85.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th85.chk0
  · exact Pilot.Th85.chk1
  · exact Pilot.Th85.chk2
  · exact Pilot.Th85.chk3
  · exact Pilot.Th85.chk4
  · exact Pilot.Th85.chk5
  · exact Pilot.Th85.chk6
  · exact Pilot.Th85.chk7
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q85_r25300 761417 11757748627575 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th85.c.R (Pilot.Th85.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q85_r25300 (by norm_num) topOk
  show Edge.ideal 25300 761417 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th85.c.R) 1 (Edge.unit Pilot.Th85.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th85.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th85.c.R) (n := 12) (s := Pilot.Th85.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th85.c.f = Node.fac 85 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 85 = 64 by decide]
  rfl
theorem o2 : O2q 85 P 249 Pilot.Th85.tlWf Pilot.Th85.thWf :=
  ThrGen.o2_gen 85 P Pilot.Th85.c 249 Pilot.Th85.tlWf Pilot.Th85.thWf 8 Pilot.Th85.sg Pilot.Th85.sA Pilot.Th85.sB Pilot.Th85.sp Pilot.Th85.pagesAll Pilot.Th85.s3 Pilot.Th85.jb Pilot.Th85.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th85.jbOk Pilot.Th85.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := Pilot.Th85.sp)) chks
end CutSound.ThrQ85
end
end
section
namespace CutSound.LinQG93
def kd : List ℕ := [0, 3, 2, 0, 3, 2]
def gs : List ℕ := [7, 1]
def pa : List ℕ := [30, 0, 1, 31, 32, 2, 3, 0, 34, 4, 5, 35, 36, 6, 7, 37, 38, 8, 7, 18, 10, 11, 40, 41, 12, 19, 42, 43, 14, 15, 44, 45, 16, 17, 46, 47, 18, 19, 48, 49, 20, 50, 51, 25, 22, 52, 53, 23, 24, 54, 55, 25, 26, 56, 57, 27, 28, 58, 59, 29]
def pg : List ℕ := [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def dp : List ℕ := [9, 0, 1, 10, 9, 2, 11, 0, 7, 10, 3, 12, 3, 12, 1, 4, 7, 8, 1, 2, 4, 13, 6, 9, 4, 3, 6, 5, 2, 5, 8, 9, 8, 9, 6, 11, 2, 3, 6, 11, 5, 8, 5, 4, 7, 8, 5, 10, 5, 10, 7, 4, 7, 4, 9, 6, 3, 8, 7, 6]
def dvd : 93 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t93 93 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t93 93 10 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t93 93 10 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t93.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t93 kd = true := by decide +kernel
end CutSound.LinQG93
end
