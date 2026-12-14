import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K06
import Mathlib.Tactic.Linarith
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
noncomputable section
namespace CutSound.ChainLinkTA
open Finset CutSound.Signed CutSound.Layout PairTree LinkG LinkGT ChainLinkG ChainLinkCG ChainLinkT
structure Cf where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
theorem rmulT_zero (h La Lb : ℕ) (a1 a2 a3 b1 b2 b3 : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (s : ℕ) :
    rmulT h La Lb a1 a2 a3 b1 b2 b3 ar ai br bi 0 s = 0 := by
  unfold rmulT
  rw [if_neg (show ¬ 1 ≤ 0 by omega)]
structure ATChain (h : ℕ) (kr ki : Cf) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) (X : PLev) : Prop where
  r2 : ∀ l s, X.r2 l s = rmulT h n0 nw kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.P0re T.P0im T.Wre T.Wim l s +
    rmulT h nr (1 + nr) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  i2 : ∀ l s, X.i2 l s = rmulT h n0 nw ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.P0re T.P0im T.Wre T.Wim l s +
    rmulT h nr (1 + nr) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  r3 : ∀ l s, X.r3 l s = rmulT h m.m2 nm kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 X.r2 X.i2 T.Amre T.Amim l s
  i3 : ∀ l s, X.i3 l s = rmulT h m.m2 nm ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 X.r2 X.i2 T.Amre T.Amim l s
  r4 : ∀ l s, X.r4 l s = rmulT h m.m4 m.m4 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 X.r2 X.i2 X.r2 X.i2 l s
  i4 : ∀ l s, X.i4 l s = rmulT h m.m4 m.m4 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 X.r2 X.i2 X.r2 X.i2 l s
  r5 : ∀ l s, X.r5 l s =
    rmulT h m.m4 (1 + na) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 X.r4 X.i4 (lsh T.Are) (lsh T.Aim) l s
  i5 : ∀ l s, X.i5 l s =
    rmulT h m.m4 (1 + na) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 X.r4 X.i4 (lsh T.Are) (lsh T.Aim) l s
  r6 : ∀ l s, X.r6 l s = rmulT h m.m6 m.m6 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 X.r4 X.i4 X.r2 X.i2 l s
  i6 : ∀ l s, X.i6 l s = rmulT h m.m6 m.m6 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 X.r4 X.i4 X.r2 X.i2 l s
  r7 : ∀ l s, X.r7 l s = rmulT h m.m7 m.m7 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 X.r5 X.i5 X.r2 X.i2 l s
  i7 : ∀ l s, X.i7 l s = rmulT h m.m7 m.m7 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 X.r5 X.i5 X.r2 X.i2 l s
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
theorem rep_pfoldT {kr ki : Cf} {cr ci : G → ℤ} (hr : RuleT S kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 cr ci cr)
    (hi : RuleT S ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 cr ci ci) {F H K : G → ℕ → ℕ} {bF bH B : ℕ}
    (hK : ∀ x i, K x i = cconv F H x i) (hB : B + 1 = bF + bH) (lF : Low F bF) (lH : Low H bH)
    {ar ai br bi : ℕ → ℕ → ℤ} {La Lb m : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s) (hmA : m ≤ La + 1)
    (tH : ∀ l, Lb ≤ l → l + 2 ≤ m → ∀ x, H x (bH + l) = 0) :
    (∀ l < m, ∀ s < h,
        rmulT h La Lb kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 ar ai br bi l s = prjc S cr K (B + l) s) ∧
      (∀ l < m, ∀ s < h,
        rmulT h La Lb ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 ar ai br bi l s = prjc S ci K (B + l) s) :=
  ⟨rep_rfoldT hr hK hB lF lH rar rai rbr rbi hmA tH, rep_rfoldT hi hK hB lF lH rar rai rbr rbi hmA tH⟩
theorem atchain_rep {kr ki : Cf} {cr ci : G → ℤ} (hr : RuleT S kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 cr ci cr)
    (hi : RuleT S ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 cr ci ci) {a0 : ℕ} (ha0 : 1 ≤ a0)
    {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7)
    {n0 nw nr na nm : ℕ} {m : ChainG.Len} {Tt : SokC.CT} {X : PLev}
    (Ch : ATChain h kr ki n0 nw nr na nm m Tt X)
    (Wn : OWin a0 P0 W R1 A Am n0 nw nr na nm) (O : ORepP S cr ci a0 P0 W R1 A Am n0 nw nr na nm Tt)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o75 : m.m7 ≤ m.m5) :
    LevRep S cr a0 m F2 F3 F4 F5 F6 F7 X.r2 X.r3 X.r4 X.r5 X.r6 X.r7 ∧
      LevRep S ci a0 m F2 F3 F4 F5 F6 F7 X.i2 X.i3 X.i4 X.i5 X.i6 X.i7 := by
  obtain ⟨lF2, lF4, lF5⟩ := tree_lows T Wn
  have e2r : ∀ l < m.m2, ∀ s < h, X.r2 l s = prjc S cr F2 (2 * a0 - 1 + l) s := by
    refine rep_succ (X := X.r2) (low_mono lF2 (by omega)) ?_ ?_
    · intro s _
      rw [Ch.r2, rmulT_zero, rmulT_zero, add_zero]
    · intro L _ s hs
      rw [Ch.r2, show 2 * a0 - 1 + 1 + L = a0 + a0 + L by omega]
      exact lev2_ruleT hr T.t2 Wn.l0 Wn.lw Wn.lr Wn.h0 Wn.hw Wn.hr O.p0r O.p0i O.wr O.wi O.rr O.ri L hs
  have e2i : ∀ l < m.m2, ∀ s < h, X.i2 l s = prjc S ci F2 (2 * a0 - 1 + l) s := by
    refine rep_succ (X := X.i2) (low_mono lF2 (by omega)) ?_ ?_
    · intro s _
      rw [Ch.i2, rmulT_zero, rmulT_zero, add_zero]
    · intro L _ s hs
      rw [Ch.i2, show 2 * a0 - 1 + 1 + L = a0 + a0 + L by omega]
      exact lev2_ruleT hi T.t2 Wn.l0 Wn.lw Wn.lr Wn.h0 Wn.hw Wn.hr O.p0r O.p0i O.wr O.wi O.rr O.ri L hs
  have g3 := rep_pfoldT (F := F2) (H := Am) (K := F3) (bF := 2 * a0 - 1) (bH := a0) (B := 3 * a0 - 2)
    (La := m.m2) (Lb := nm) (m := m.m3) hr hi T.t3 (by omega) (low_mono lF2 (by omega)) Wn.lm e2r e2i
    O.mr O.mi (by omega) (fun l h1 _ x => Wn.hm l h1 x)
  have g4 := rep_pfoldT (F := F2) (H := F2) (K := F4) (bF := 2 * a0 - 1) (bH := 2 * a0 - 1) (B := 4 * a0 - 3)
    (La := m.m4) (Lb := m.m4) (m := m.m4) hr hi T.t4 (by omega) (low_mono lF2 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  have c4r : ∀ l < m.m4, ∀ s < h, X.r4 l s = prjc S cr F4 (4 * a0 - 3 + l) s := by
    intro l hl s hs
    rw [Ch.r4]
    exact g4.1 l hl s hs
  have c4i : ∀ l < m.m4, ∀ s < h, X.i4 l s = prjc S ci F4 (4 * a0 - 3 + l) s := by
    intro l hl s hs
    rw [Ch.i4]
    exact g4.2 l hl s hs
  have g5 := rep_pfoldT (F := F4) (H := A) (K := F5) (bF := 4 * a0 - 3) (bH := a0 - 1) (B := 5 * a0 - 5)
    (La := m.m4) (Lb := 1 + na) (m := m.m5) hr hi T.t5 (by omega) (low_mono lF4 (by omega))
    (low_mono Wn.la (by omega)) c4r c4i (rep_lsh_base ha0 Wn.la O.ar) (rep_lsh_base ha0 Wn.la O.ai) (by omega)
    (fun l h1 _ x => by
      rw [show a0 - 1 + l = a0 + (l - 1) by omega]
      exact Wn.ha (l - 1) (by omega) x)
  have c5r : ∀ l < m.m5, ∀ s < h, X.r5 l s = prjc S cr F5 (5 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.r5]
    exact g5.1 l hl s hs
  have c5i : ∀ l < m.m5, ∀ s < h, X.i5 l s = prjc S ci F5 (5 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.i5]
    exact g5.2 l hl s hs
  have g6 := rep_pfoldT (F := F4) (H := F2) (K := F6) (bF := 4 * a0 - 3) (bH := 2 * a0 - 1) (B := 6 * a0 - 5)
    (La := m.m6) (Lb := m.m6) (m := m.m6) hr hi T.t6 (by omega) (low_mono lF4 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => c4r l (by omega) s hs) (fun l hl s hs => c4i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  have g7 := rep_pfoldT (F := F5) (H := F2) (K := F7) (bF := 5 * a0 - 5) (bH := 2 * a0 - 1) (B := 7 * a0 - 7)
    (La := m.m7) (Lb := m.m7) (m := m.m7) hr hi T.t7 (by omega) (low_mono lF5 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => c5r l (by omega) s hs) (fun l hl s hs => c5i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  refine ⟨⟨e2r, fun l hl s hs => ?_, c4r, c5r, fun l hl s hs => ?_, fun l hl s hs => ?_⟩,
    ⟨e2i, fun l hl s hs => ?_, c4i, c5i, fun l hl s hs => ?_, fun l hl s hs => ?_⟩⟩
  · rw [Ch.r3]
    exact g3.1 l hl s hs
  · rw [Ch.r6]
    exact g6.1 l hl s hs
  · rw [Ch.r7]
    exact g7.1 l hl s hs
  · rw [Ch.i3]
    exact g3.2 l hl s hs
  · rw [Ch.i6]
    exact g6.2 l hl s hs
  · rw [Ch.i7]
    exact g7.2 l hl s hs
end Gen
end CutSound.ChainLinkTA
end
end
section
noncomputable section
namespace CutSound.LaneQT
open Finset CutSound.Signed CutSound.Layout PairTree LinkG SokG ChainLinkG ChainLinkCG ChainLinkT ChainLinkTA
  ClassQ LaneQ
abbrev RuleTP (e : ℕ) (w : Prop) [Decidable w] (t0 t1 ar ai br bi cr ci : ℤ) : Prop :=
  (e ≠ 0 ∨ cr = ar * br) ∧ (e ≠ 5 ∨ cr = (if w then t0 else 1) * (ar * br)) ∧
  (e ≠ 1 ∨ (cr = (if w then t0 * (ar * br - ai * bi) - t1 * (ar * bi + ai * br) else ar * br - ai * bi) ∧
    ci = (if w then t0 * (ar * bi + ai * br) + t1 * (ar * br - ai * bi) else ar * bi + ai * br))) ∧
  (e ≠ 3 ∨ (cr = (if w then t0 * (ar * br - ai * bi) - t1 * (ar * bi + ai * br - ai * bi)
      else ar * br - ai * bi) ∧
    ci = (if w then t0 * (ar * bi + ai * br - ai * bi) + t1 * (ar * br - ai * bi) - t1 * (ar * bi + ai * br - ai * bi)
      else ar * bi + ai * br - ai * bi)))
def mulBT (t : Pilot.NodesL.Tab) (q h : ℕ) (kd : List ℕ) (tr ti : List ℤ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun a => decide (t.slA a < h) && Pilot.NodesL.allBelow t.nc (fun b =>
    decide (t.slA (mulIx t q a b) = Nat.mod (t.slA a + t.slA b) h) &&
    Pilot.NodesL.allBelow t.J (fun j => decide (RuleTP (kd.getD j 0) (h ≤ t.slA a + t.slA b) (tr.getD j 1)
      (ti.getD j 0) (t.chA j a) (t.chA (j + 1) a) (t.chA j b) (t.chA (j + 1) b) (t.chA j (mulIx t q a b))
      (t.chA (j + 1) (mulIx t q a b))))))
theorem mulBT_spec {t : Pilot.NodesL.Tab} {q h : ℕ} {kd : List ℕ} {tr ti : List ℤ}
    (hM : mulBT t q h kd tr ti = true) {a b : ℕ} (ha : a < t.nc) (hb : b < t.nc) :
    t.slA a < h ∧ t.slA (mulIx t q a b) = Nat.mod (t.slA a + t.slA b) h ∧
      ∀ j < t.J, RuleTP (kd.getD j 0) (h ≤ t.slA a + t.slA b) (tr.getD j 1) (ti.getD j 0) (t.chA j a)
        (t.chA (j + 1) a) (t.chA j b) (t.chA (j + 1) b) (t.chA j (mulIx t q a b))
        (t.chA (j + 1) (mulIx t q a b)) := by
  unfold mulBT at hM
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hM
  obtain ⟨h1, h2⟩ := hM a ha
  obtain ⟨h3, h4⟩ := h2 b hb
  exact ⟨h1, h3, h4⟩
def slotQT (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (tr ti : List ℤ) (hR : resB t q = true)
    (hM : mulBT t q h kd tr ti = true) : Slot (ZMod q)ˣ h :=
  ⟨slq t, fun u => (mulBT_spec hM (ix_spec hR u).1 (ix_spec hR u).1).1, fun x y => by
    show t.slA (ixq t (x * y)) = Nat.mod (t.slA (ixq t x) + t.slA (ixq t y)) h
    rw [ix_mul hR x y]
    exact (mulBT_spec hM (ix_spec hR x).1 (ix_spec hR y).1).2.1⟩
section Units
variable {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab}
theorem ruleQT {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} (hR : resB t q = true) (hM : mulBT t q h kd tr ti = true)
    {j : ℕ} (hj : j < t.J) (x y : (ZMod q)ˣ) :
    RuleTP (kd.getD j 0) (h ≤ slq t x + slq t y) (tr.getD j 1) (ti.getD j 0) (chq t j x) (chq t (j + 1) x)
      (chq t j y) (chq t (j + 1) y) (chq t j (x * y)) (chq t (j + 1) (x * y)) := by
  rw [chq_mul hR j x y, chq_mul hR (j + 1) x y]
  exact (mulBT_spec hM (ix_spec hR x).1 (ix_spec hR y).1).2.2 j hj
end Units
def cfr (e : ℕ) (t0 t1 : ℤ) : Cf :=
  if e = 1 then ⟨1, 0, -1, t0, -t1, -t0⟩ else if e = 3 then ⟨1, 0, -1, t0, -t1, -t0 + t1⟩ else ⟨1, 0, 0, t0, 0, 0⟩
def cfi (e : ℕ) (t0 t1 : ℤ) : Cf :=
  if e = 1 then ⟨0, 1, 0, t1, t0, -t1⟩ else if e = 3 then ⟨0, 1, -1, t1, t0 - t1, -t0⟩ else ⟨0, 0, 0, 0, 0, 0⟩
theorem cfr_1 (t0 t1 : ℤ) : cfr 1 t0 t1 = ⟨1, 0, -1, t0, -t1, -t0⟩ := by
  unfold cfr
  rw [if_pos (rfl : (1 : ℕ) = 1)]
theorem cfr_3 (t0 t1 : ℤ) : cfr 3 t0 t1 = ⟨1, 0, -1, t0, -t1, -t0 + t1⟩ := by
  unfold cfr
  rw [if_neg (show ¬ (3 : ℕ) = 1 by omega), if_pos (rfl : (3 : ℕ) = 3)]
theorem cfr_5 (t0 t1 : ℤ) : cfr 5 t0 t1 = ⟨1, 0, 0, t0, 0, 0⟩ := by
  unfold cfr
  rw [if_neg (show ¬ (5 : ℕ) = 1 by omega), if_neg (show ¬ (5 : ℕ) = 3 by omega)]
theorem cfi_1 (t0 t1 : ℤ) : cfi 1 t0 t1 = ⟨0, 1, 0, t1, t0, -t1⟩ := by
  unfold cfi
  rw [if_pos (rfl : (1 : ℕ) = 1)]
theorem cfi_3 (t0 t1 : ℤ) : cfi 3 t0 t1 = ⟨0, 1, -1, t1, t0 - t1, -t0⟩ := by
  unfold cfi
  rw [if_neg (show ¬ (3 : ℕ) = 1 by omega), if_pos (rfl : (3 : ℕ) = 3)]
theorem cfi_5 (t0 t1 : ℤ) : cfi 5 t0 t1 = ⟨0, 0, 0, 0, 0, 0⟩ := by
  unfold cfi
  rw [if_neg (show ¬ (5 : ℕ) = 1 by omega), if_neg (show ¬ (5 : ℕ) = 3 by omega)]
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
def chi (kd : List ℕ) (ch : ℕ → G → ℤ) (j : ℕ) : G → ℤ := if kd.getD j 0 = 5 then fun _ => 0 else ch (j + 1)
theorem chi_ne5 {kd : List ℕ} {ch : ℕ → G → ℤ} {j : ℕ} (hk : ¬ kd.getD j 0 = 5) : chi kd ch j = ch (j + 1) := by
  unfold chi
  rw [if_neg hk]
theorem chi_5 {kd : List ℕ} {ch : ℕ → G → ℤ} {j : ℕ} (hk : kd.getD j 0 = 5) : chi kd ch j = fun _ => 0 := by
  unfold chi
  rw [if_pos hk]
theorem ruleT_re1 {cr ci : G → ℤ} {t0 t1 : ℤ}
    (H : ∀ y z, cr (y * z) = if h ≤ S.sl y + S.sl z then
      t0 * (cr y * cr z - ci y * ci z) - t1 * (cr y * ci z + ci y * cr z) else cr y * cr z - ci y * ci z) :
    RuleT S 1 0 (-1) t0 (-t1) (-t0) cr ci cr := by
  intro y z
  rw [H y z]
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw, if_neg (show ¬ h ≤ S.sl y + S.sl z by omega)]
    ring
  · rw [if_neg hw, if_pos (show h ≤ S.sl y + S.sl z by omega)]
    ring
theorem ruleT_im1 {cr ci : G → ℤ} {t0 t1 : ℤ}
    (H : ∀ y z, ci (y * z) = if h ≤ S.sl y + S.sl z then
      t0 * (cr y * ci z + ci y * cr z) + t1 * (cr y * cr z - ci y * ci z) else cr y * ci z + ci y * cr z) :
    RuleT S 0 1 0 t1 t0 (-t1) cr ci ci := by
  intro y z
  rw [H y z]
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw, if_neg (show ¬ h ≤ S.sl y + S.sl z by omega)]
    ring
  · rw [if_neg hw, if_pos (show h ≤ S.sl y + S.sl z by omega)]
    ring
theorem ruleT_re3 {cr ci : G → ℤ} {t0 t1 : ℤ}
    (H : ∀ y z, cr (y * z) = if h ≤ S.sl y + S.sl z then
      t0 * (cr y * cr z - ci y * ci z) - t1 * (cr y * ci z + ci y * cr z - ci y * ci z)
      else cr y * cr z - ci y * ci z) :
    RuleT S 1 0 (-1) t0 (-t1) (-t0 + t1) cr ci cr := by
  intro y z
  rw [H y z]
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw, if_neg (show ¬ h ≤ S.sl y + S.sl z by omega)]
    ring
  · rw [if_neg hw, if_pos (show h ≤ S.sl y + S.sl z by omega)]
    ring
theorem ruleT_im3 {cr ci : G → ℤ} {t0 t1 : ℤ}
    (H : ∀ y z, ci (y * z) = if h ≤ S.sl y + S.sl z then
      t0 * (cr y * ci z + ci y * cr z - ci y * ci z) + t1 * (cr y * cr z - ci y * ci z) -
        t1 * (cr y * ci z + ci y * cr z - ci y * ci z)
      else cr y * ci z + ci y * cr z - ci y * ci z) :
    RuleT S 0 1 (-1) t1 (t0 - t1) (-t0) cr ci ci := by
  intro y z
  rw [H y z]
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw, if_neg (show ¬ h ≤ S.sl y + S.sl z by omega)]
    ring
  · rw [if_neg hw, if_pos (show h ≤ S.sl y + S.sl z by omega)]
    ring
theorem ruleT_r5 {cr ci : G → ℤ} {t0 : ℤ}
    (H : ∀ y z, cr (y * z) = (if h ≤ S.sl y + S.sl z then t0 else 1) * (cr y * cr z)) :
    RuleT S 1 0 0 t0 0 0 cr ci cr := by
  intro y z
  rw [H y z]
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw, if_neg (show ¬ h ≤ S.sl y + S.sl z by omega)]
    ring
  · rw [if_neg hw, if_pos (show h ≤ S.sl y + S.sl z by omega)]
    ring
theorem ruleT_i5 {cr : G → ℤ} : RuleT S 0 0 0 0 0 0 cr (fun _ => 0) (fun _ => 0) := by
  intro y z
  show (0 : ℤ) = _
  by_cases hw : S.sl y + S.sl z < h
  · rw [if_pos hw]
    ring
  · rw [if_neg hw]
    ring
structure RulesQT (S : Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (J : ℕ) : Prop where
  real : ∀ j < J, kd.getD j 0 = 0 → ∀ y z, ch j (y * z) = ch j y * ch j z
  pr : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
    RuleT S (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a1 (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a2
      (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a3 (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b1
      (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b2 (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b3
      (ch j) (chi kd ch j) (ch j)
  pi : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
    RuleT S (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a1 (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a2
      (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).a3 (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b1
      (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b2 (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)).b3
      (ch j) (chi kd ch j) (chi kd ch j)
  shape : ∀ j < J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))
structure OrdQT (S : Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (J a0 n0 nw nr na nm : ℕ)
    (m : ChainG.Len) (P0 W R1 A Am : G → ℕ → ℕ) (IR : ℕ → ChainR.SIn) (IP : ℕ → PIn) : Prop where
  ns : ∀ j < J, kd.getD j 0 = 0 → NS n0 nw nr na nm (IR j).n0 (IR j).nw (IR j).nr (IR j).na (IR j).nm
  rr : ∀ j < J, kd.getD j 0 = 0 → ORep S (ch j) a0 P0 W R1 A Am (IR j)
  ac : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
    ATChain h (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
      n0 nw nr na nm m (IP j).T (IP j).X
  rp : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
    ORepP S (ch j) (chi kd ch j) a0 P0 W R1 A Am n0 nw nr na nm (IP j).T
theorem plan_repT {ch : ℕ → G → ℤ} {kd : List ℕ} {tr ti : List ℤ} {J a0 n0 nw nr na nm : ℕ} {m : ChainG.Len}
    {P0 W R1 Am : G → ℕ → ℕ} {F : ℕ → G → ℕ → ℕ} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (Rl : RulesQT S ch kd tr ti J) (O : OrdQT S ch kd tr ti J a0 n0 nw nr na nm m P0 W R1 (F 1) Am IR IP)
    (T : Tree P0 W R1 (F 1) Am (F 2) (F 3) (F 4) (F 5) (F 6) (F 7))
    (Wn : OWin a0 P0 W R1 (F 1) Am n0 nw nr na nm) (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2)
    (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o75 : m.m7 ≤ m.m5) :
    ∀ j < J, LevAll S (ch j) a0 na m F (compX h kd IR IP m j) := by
  have pr : ∀ i < J, (kd.getD i 0 = 1 ∨ kd.getD i 0 = 3 ∨ kd.getD i 0 = 5) →
      LevAll S (ch i) a0 na m F (levPr (IP i)) ∧ LevAll S (chi kd ch i) a0 na m F (levPi (IP i)) := by
    intro i hi hk
    have O1 := O.rp i hi hk
    have R := atchain_rep (Rl.pr i hi hk) (Rl.pi i hi hk) ha0 T (O.ac i hi hk) Wn O1 o3 o4 o5 o6 o75
    exact ⟨levAll_of (X := levPr (IP i)) (F := F) O1.ar R.1, levAll_of (X := levPi (IP i)) (F := F) O1.ai R.2⟩
  intro j hj
  rcases Rl.shape j hj with hk | hk | hk | hk | ⟨hk, hj1, hk'⟩
  · have e : compX h kd IR IP m j = levR h (IR j) m := by
      unfold compX
      rw [if_pos hk]
    rw [e]
    have N := O.ns j hj hk
    have O1 := O.rr j hj hk
    refine levAll_of (X := levR h (IR j) m) (F := F) (fun l hl s hs => O1.av l (lt_of_lt_of_eq hl N.ea.symm) s hs) ?_
    exact chainR_rep (Rl.real j hj hk) ha0 T (owin_of Wn N) O1 m o3 o4 o5 o6 o75
  · have e : compX h kd IR IP m j = levPr (IP j) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_neg (show ¬ kd.getD j 0 = 2 by omega)]
    rw [e]
    exact (pr j hj (Or.inl hk)).1
  · have e : compX h kd IR IP m j = levPr (IP j) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_neg (show ¬ kd.getD j 0 = 2 by omega)]
    rw [e]
    exact (pr j hj (Or.inr (Or.inl hk))).1
  · have e : compX h kd IR IP m j = levPr (IP j) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_neg (show ¬ kd.getD j 0 = 2 by omega)]
    rw [e]
    exact (pr j hj (Or.inr (Or.inr hk))).1
  · have e : compX h kd IR IP m j = levPi (IP (j - 1)) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_pos hk]
    rw [e]
    have hk5 : ¬ kd.getD (j - 1) 0 = 5 := by omega
    have q := (pr (j - 1) (by omega) (by omega)).2
    have hc : chi kd ch (j - 1) = ch j := by
      unfold chi
      rw [if_neg hk5, show j - 1 + 1 = j by omega]
    rw [hc] at q
    exact q
end Gen
section Tab
variable {q : ℕ} [NeZero q]
theorem rulesQT_of {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} (hR : resB t q = true)
    (hM : mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))) :
    RulesQT (slotQT t q h kd tr ti hR hM) (chq (q := q) t) kd tr ti t.J := by
  refine ⟨fun j hj hk y z => ?_, fun j hj hk => ?_, fun j hj hk => ?_, hK⟩
  · exact (ruleQT hR hM hj y z).1.resolve_left (fun hne => hne hk)
  · have R := ruleQT hR hM hj
    rcases hk with hk | hk | hk
    · rw [chi_ne5 (show ¬ kd.getD j 0 = 5 by omega), hk, cfr_1]
      exact ruleT_re1 (cr := chq (q := q) t j) (ci := chq (q := q) t (j + 1)) (t0 := tr.getD j 1)
        (t1 := ti.getD j 0) (fun y z => ((R y z).2.2.1.resolve_left (fun hne => hne hk)).1)
    · rw [chi_ne5 (show ¬ kd.getD j 0 = 5 by omega), hk, cfr_3]
      exact ruleT_re3 (cr := chq (q := q) t j) (ci := chq (q := q) t (j + 1)) (t0 := tr.getD j 1)
        (t1 := ti.getD j 0) (fun y z => ((R y z).2.2.2.resolve_left (fun hne => hne hk)).1)
    · rw [hk, cfr_5]
      exact ruleT_r5 (cr := chq (q := q) t j) (t0 := tr.getD j 1)
        (fun y z => (R y z).2.1.resolve_left (fun hne => hne hk))
  · have R := ruleQT hR hM hj
    rcases hk with hk | hk | hk
    · rw [chi_ne5 (show ¬ kd.getD j 0 = 5 by omega), hk, cfi_1]
      exact ruleT_im1 (cr := chq (q := q) t j) (ci := chq (q := q) t (j + 1)) (t0 := tr.getD j 1)
        (t1 := ti.getD j 0) (fun y z => ((R y z).2.2.1.resolve_left (fun hne => hne hk)).2)
    · rw [chi_ne5 (show ¬ kd.getD j 0 = 5 by omega), hk, cfi_3]
      exact ruleT_im3 (cr := chq (q := q) t j) (ci := chq (q := q) t (j + 1)) (t0 := tr.getD j 1)
        (t1 := ti.getD j 0) (fun y z => ((R y z).2.2.2.resolve_left (fun hne => hne hk)).2)
    · rw [chi_5 hk, hk, cfi_5]
      exact ruleT_i5 (cr := chq (q := q) t j)
theorem laneTabT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} (hq : q ∣ LogShort.wheel)
    (hR : resB t q = true) (hM : mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n0 nw nr na nm : ℕ} {m : ChainG.Len} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (O : OrdQT (slotQT t q h kd tr ti hR hM) (chq t) kd tr ti t.J a0 n0 nw nr na nm m (P0c (kq q) R B)
      (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B) IR IP)
    (Wn : OWin a0 (P0c (kq q) R B) (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B)
      n0 nw nr na nm)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk na m k)
      (fun j => compX h kd IR IP m j k) := by
  have hx := x.isLt
  have hix := ix_res hR hx
  have hco := ((resB_spec hR).2 x hx).2.1
  have L := lane_allQ (S := slotQT t q h kd tr ti hR hM) (orthQF hR hF)
    (plan_repT (F := Fk (kq q) R M B) (rulesQT_of hR hM hK) O (treeQ (kq q) (kq_mul hq) R M B) Wn ha0 o3 o4
      o5 o6 o75)
    (cf := fun k i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ))
    (x0 := kq q (t.res.getD x 0))
    (fun k i => congrArg (fun v : ℕ => (v : ℤ)) (cnt_kq hq (Refined.idx (B := B) R M k) hco i)) hk1 hk7
  have e2 : ∀ j, kkq t j (kq q (t.res.getD x 0)) = t.kA j x := by
    intro j
    show t.kA j (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  have e3 : (slotQT t q h kd tr ti hR hM).sl (kq q (t.res.getD x 0)) = t.slA x := by
    show t.slA (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  intro l hl
  have e := L l hl
  simp only [e2, e3] at e
  exact e
end Tab
end CutSound.LaneQT
end
end
section
noncomputable section
namespace CutSound.OrdQD
open Finset PairTree LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
def Cov (R B a0 n : ℕ) : Prop :=
  ∀ m : AtomTuples.Atom B, a0 ≤ Refined.coarse R (AtomTuples.value m) ∧
    Refined.coarse R (AtomTuples.value m) < a0 + n
theorem pa_out {κ : ℕ → G} {R B a0 n : ℕ} (hC : Cov R B a0 n) (r : ℕ) {j : ℕ} (hj : j < a0 ∨ a0 + n ≤ j)
    (x : G) : Pa κ R B r x j = 0 := by
  rw [ph_count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨-, hc, -⟩
  have := hC m
  omega
theorem fa_out {κ : ℕ → G} {R M B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n ≤ j) (x : G) :
    Fk κ R M B 1 x j = 0 := by
  unfold Fk
  rw [gcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨ht, -⟩
  have e : Refined.idx (B := B) R M 1 t = Refined.coarse R (AtomTuples.value (t 0)) := rfl
  have := hC (t 0)
  omega
theorem am_out {κ : ℕ → G} {R M B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n + 1 ≤ j)
    (x : G) : Amc κ R M B x j = 0 := by
  unfold Amc
  rw [gcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨ht, -⟩
  have e : Refined.mixT (B := B) R M t = Refined.coarse R (AtomTuples.value (t 0)) +
      (if Nat.mod (Refined.fineBin R (AtomTuples.value (t 0))) 3 = 2 ∧ M ≤ AtomTuples.value (t 0) then 1 else 0) :=
    rfl
  have := hC (t 0)
  split_ifs at e <;> omega
theorem lsh_out {κ : ℕ → G} {R B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n + 1 ≤ j) (x : G) :
    lshift (Pa κ R B 2) x j = 0 := by
  unfold lshift
  split_ifs with h1
  · exact pa_out hC 2 (by omega) x
  · rfl
theorem owin_cov {κ : ℕ → G} {R M B a0 n : ℕ} (hC : Cov R B a0 n) :
    OWin a0 (P0c κ R B) (Wc κ R B) (R1c κ R B) (Fk κ R M B 1) (Amc κ R M B) n (n + 1) n n (n + 1) where
  l0 := fun j hj x => pa_out hC 0 (Or.inl hj) x
  lw := fun j hj x => by
    have e0 := pa_out (κ := κ) hC 0 (Or.inl hj) x
    have e1 := pa_out (κ := κ) hC 1 (Or.inl hj) x
    have e2 := lsh_out (κ := κ) hC (Or.inl hj) x
    show Pa κ R B 0 x j + 2 * Pa κ R B 1 x j + 2 * lshift (Pa κ R B 2) x j = 0
    omega
  lr := fun j hj x => by
    have e1 := pa_out (κ := κ) hC 1 (Or.inl hj) x
    have e2 := pa_out (κ := κ) hC 2 (Or.inl hj) x
    show Pa κ R B 1 x j + Pa κ R B 2 x j = 0
    omega
  la := fun j hj x => fa_out hC (Or.inl hj) x
  lm := fun j hj x => am_out hC (Or.inl hj) x
  h0 := fun l hl x => pa_out hC 0 (Or.inr (by omega)) x
  hw := fun l hl x => by
    have e0 := pa_out (κ := κ) hC 0 (j := a0 + l) (Or.inr (by omega)) x
    have e1 := pa_out (κ := κ) hC 1 (j := a0 + l) (Or.inr (by omega)) x
    have e2 := lsh_out (κ := κ) hC (j := a0 + l) (Or.inr (by omega)) x
    show Pa κ R B 0 x (a0 + l) + 2 * Pa κ R B 1 x (a0 + l) + 2 * lshift (Pa κ R B 2) x (a0 + l) = 0
    omega
  hr := fun l hl x => by
    have e1 := pa_out (κ := κ) hC 1 (j := a0 + l) (Or.inr (by omega)) x
    have e2 := pa_out (κ := κ) hC 2 (j := a0 + l) (Or.inr (by omega)) x
    show Pa κ R B 1 x (a0 + l) + Pa κ R B 2 x (a0 + l) = 0
    omega
  ha := fun l hl x => fa_out hC (Or.inr (by omega)) x
  hm := fun l hl x => am_out hC (Or.inr (by omega)) x
def irQ (S : Slot G h) (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) : ChainR.SIn :=
  ⟨n, n + 1, n, n, n + 1, fun l s => prjc S c P0 (a0 + l) s, fun l s => prjc S c W (a0 + l) s,
    fun l s => prjc S c R1 (a0 + l) s, fun l s => prjc S c A (a0 + l) s, fun l s => prjc S c Am (a0 + l) s⟩
def ctQ (S : Slot G h) (cr ci : G → ℤ) (a0 : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) : SokC.CT :=
  ⟨fun l s => prjc S cr P0 (a0 + l) s, fun l s => prjc S ci P0 (a0 + l) s,
    fun l s => prjc S cr W (a0 + l) s, fun l s => prjc S ci W (a0 + l) s,
    fun l s => prjc S cr R1 (a0 + l) s, fun l s => prjc S ci R1 (a0 + l) s,
    fun l s => prjc S cr A (a0 + l) s, fun l s => prjc S ci A (a0 + l) s,
    fun l s => prjc S cr Am (a0 + l) s, fun l s => prjc S ci Am (a0 + l) s⟩
theorem orep_irQ (S : Slot G h) (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    ORep S c a0 P0 W R1 A Am (irQ S c a0 n P0 W R1 A Am) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem oreppQ (S : Slot G h) (cr ci : G → ℤ) (a0 n0 nw nr na nm : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    ORepP S cr ci a0 P0 W R1 A Am n0 nw nr na nm (ctQ S cr ci a0 P0 W R1 A Am) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem ordQ_of {S : Slot G h} {ch : ℕ → G → ℤ} {kd : List ℕ} {J a0 n : ℕ} {m : ChainG.Len}
    {P0 W R1 A Am : G → ℕ → ℕ} {IP : ℕ → PIn}
    (hT : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 → (IP j).T = ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)
    (ag : ∀ j < J, kd.getD j 0 = 1 → AChain h (-1) 0 n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ae : ∀ j < J, kd.getD j 0 = 3 → AChain h (-1) (-1) n (n + 1) n n (n + 1) m (IP j).T (IP j).X) :
    OrdQ S ch kd J a0 n (n + 1) n n (n + 1) m P0 W R1 A Am (fun j => irQ S (ch j) a0 n P0 W R1 A Am) IP where
  ns := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  rr := fun j _ _ => orep_irQ S (ch j) a0 n P0 W R1 A Am
  ag := ag
  ae := ae
  rp := fun j hj hk => by
    rw [hT j hj hk]
    exact oreppQ S (ch j) (ch (j + 1)) a0 n (n + 1) n n (n + 1) P0 W R1 A Am
theorem ordQT_of {S : Slot G h} {ch : ℕ → G → ℤ} {kd : List ℕ} {tr ti : List ℤ} {J a0 n : ℕ}
    {m : ChainG.Len} {P0 W R1 A Am : G → ℕ → ℕ} {IP : ℕ → PIn}
    (hT : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      (IP j).T = ctQ S (ch j) (chi kd ch j) a0 P0 W R1 A Am)
    (ac : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      ATChain h (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
        n (n + 1) n n (n + 1) m (IP j).T (IP j).X) :
    OrdQT S ch kd tr ti J a0 n (n + 1) n n (n + 1) m P0 W R1 A Am (fun j => irQ S (ch j) a0 n P0 W R1 A Am) IP where
  ns := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  rr := fun j _ _ => orep_irQ S (ch j) a0 n P0 W R1 A Am
  ac := ac
  rp := fun j hj hk => by
    rw [hT j hj hk]
    exact oreppQ S (ch j) (chi kd ch j) a0 n (n + 1) n n (n + 1) P0 W R1 A Am
end Gen
end CutSound.OrdQD
end
end
section
noncomputable section
namespace CutSound.S1CntQ
open Finset ClassQ PairTree
def rowQ (q : ℕ) (x : (ZMod q)ˣ) : ℕ :=
  if Nat.mod (x : ZMod q).val 2 = 1 then (x : ZMod q).val / 2 else ((x : ZMod q).val + q) / 2
theorem mod2_facts (n : ℕ) : Nat.mod n 2 + 2 * (n / 2) = n ∧ Nat.mod n 2 < 2 :=
  ⟨Nat.mod_add_div n 2, Nat.mod_lt n (by norm_num)⟩
theorem row_iff {q m : ℕ} [NeZero q] (hq2 : Nat.mod q 2 = 1) (hm2 : Nat.mod m 2 = 1) (hmq : m.Coprime q)
    (x : (ZMod q)ˣ) : Nat.mod m (2 * q) = 2 * rowQ q x + 1 ↔ kq q m = x := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : (x : ZMod q).val < q := ZMod.val_lt _
  have hvc : ((x : ZMod q).val).Coprime q := ZMod.val_coe_unit_coprime x
  have hx : x = kq q (x : ZMod q).val := by
    apply Units.ext
    rw [kq_val hvc]
    exact (ZMod.natCast_zmod_val _).symm
  have hk : kq q m = x ↔ Nat.mod m q = (x : ZMod q).val := by
    have e1 : Nat.mod (x : ZMod q).val q = (x : ZMod q).val := Nat.mod_eq_of_lt hv
    constructor
    · intro he
      have e2 := (kq_eq_iff hmq hvc).mp (he.trans hx)
      rw [e2, e1]
    · intro he
      rw [hx]
      exact (kq_eq_iff hmq hvc).mpr (by rw [he, e1])
  rw [hk]
  have f1 : Nat.mod (Nat.mod m (2 * q)) q = Nat.mod m q := Nat.mod_mod_of_dvd m (dvd_mul_left q 2)
  have f2 : Nat.mod (Nat.mod m (2 * q)) 2 = Nat.mod m 2 := Nat.mod_mod_of_dvd m (dvd_mul_right 2 q)
  have f3 : Nat.mod m (2 * q) < 2 * q := Nat.mod_lt m (by omega)
  have f5 : Nat.mod m q < q := Nat.mod_lt m hq0
  have f4 : Nat.mod m (2 * q) = Nat.mod m q ∨ Nat.mod m (2 * q) = Nat.mod m q + q := by
    by_cases hr : Nat.mod m (2 * q) < q
    · left
      rw [← f1]
      exact (Nat.mod_eq_of_lt hr).symm
    · right
      have g1 : Nat.mod (Nat.mod m (2 * q)) q = Nat.mod (Nat.mod m (2 * q) - q) q :=
        Nat.mod_eq_sub_mod (by omega)
      have g2 : Nat.mod (Nat.mod m (2 * q) - q) q = Nat.mod m (2 * q) - q :=
        Nat.mod_eq_of_lt (show Nat.mod m (2 * q) - q < q by omega)
      omega
  have p1 := mod2_facts (Nat.mod m (2 * q))
  have p2 := mod2_facts (x : ZMod q).val
  have p3 := mod2_facts q
  have p4 := mod2_facts ((x : ZMod q).val + q)
  unfold rowQ
  split_ifs with hp <;> constructor <;> intro hh <;> omega
def cntQ (q R B j : ℕ) (x : (ZMod q)ˣ) : ℕ :=
  (univ.filter (fun m : AtomTuples.Atom B => Refined.fineBin R (AtomTuples.value m) = j ∧
    kq q (AtomTuples.value m) = x)).card
theorem pa_cntQ (q R B : ℕ) {r : ℕ} (hr : r < 3) (x : (ZMod q)ˣ) (i : ℕ) :
    Pa (kq q) R B r x i = cntQ q R B (3 * i + r) x := by
  rw [PairTree.ph_count]
  unfold cntQ
  congr 1
  apply Finset.filter_congr
  intro m _
  have e1 : Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 + 3 * (Refined.fineBin R (AtomTuples.value m) / 3) =
      Refined.fineBin R (AtomTuples.value m) := Nat.mod_add_div _ 3
  have e2 : Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 < 3 := Nat.mod_lt _ (by norm_num)
  show (Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 = r ∧
      Refined.fineBin R (AtomTuples.value m) / 3 = i ∧ kq q (AtomTuples.value m) = x) ↔
    (Refined.fineBin R (AtomTuples.value m) = 3 * i + r ∧ kq q (AtomTuples.value m) = x)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by omega, by omega, h3⟩
theorem wheel_eq : LogShort.wheel = SwarSieve.wheelProd * 945 := SwarSieve.wheelProd_945.symm
theorem cop_wheel (y : ℕ) : y.Coprime LogShort.wheel ↔ y.Coprime SwarSieve.wheelProd := by
  rw [wheel_eq]
  exact SwarSieve.coprime_945 y
theorem two_dvd_wheelProd : 2 ∣ SwarSieve.wheelProd := by
  rw [SwarSieve.wheelProd_eq]
  decide
theorem odd_of_cop {y : ℕ} (hy : y.Coprime SwarSieve.wheelProd) : Nat.mod y 2 = 1 :=
  Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right two_dvd_wheelProd hy))
theorem value_inj {B : ℕ} : Function.Injective (fun m : AtomTuples.Atom B => AtomTuples.value m) :=
  fun a b h => Subtype.ext (Fin.ext h)
theorem ideal_le_iff {R y : ℕ} (hR : 0 < R) (j : ℕ) (hy : 0 < y) :
    Edge.ideal (3 * R) j ≤ y ↔ j ≤ Refined.fineBin R y := by
  have e : Refined.fineBin R y = Edge.logBin (3 * R) y := rfl
  rw [e]
  exact Edge.ideal_log (by omega) hy
theorem ideal_ge_two {Rf j : ℕ} (hR : 0 < Rf) (hj : 1 ≤ j) : 2 ≤ Edge.ideal Rf j := by
  have hx : (0:ℝ) < (j : ℝ) / (Rf : ℝ) := by
    apply div_pos
    · exact Nat.cast_pos.mpr (by omega)
    · exact Nat.cast_pos.mpr hR
  have h1 : (1:ℝ) < Real.exp ((j : ℝ) / (Rf : ℝ)) := by
    have := Real.add_one_lt_exp hx.ne'
    linarith
  have h2 : 1 < Edge.ideal Rf j := by
    unfold Edge.ideal
    exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega
theorem cntQ_fcnt {q R B j : ℕ} [NeZero q] (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) (hR : 0 < R)
    (hB : 1 ≤ B) (hj : 1 ≤ j) (x : (ZMod q)ˣ) :
    cntQ q R B j x = SegQ.fcntQ q (3 * R) (B + 1) (rowQ q x) j := by
  unfold cntQ SegQ.fcntQ HistCount.cntI SegQ.edgeQ
  rw [← Finset.card_map (⟨fun m : AtomTuples.Atom B => AtomTuples.value m, value_inj⟩ :
    AtomTuples.Atom B ↪ ℕ)]
  refine congrArg Finset.card ?_
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨m, ⟨hb, hc⟩, rfl⟩
    have hv1 : 1 < AtomTuples.value m := m.prop.1
    have hvB : AtomTuples.value m < B + 1 := m.val.isLt
    have hcw : (AtomTuples.value m).Coprime SwarSieve.wheelProd := (cop_wheel _).mp m.prop.2
    have hcq : (AtomTuples.value m).Coprime q := Nat.Coprime.coprime_dvd_right hq m.prop.2
    have hlo : Edge.ideal (3 * R) j ≤ AtomTuples.value m := (ideal_le_iff hR j (by omega)).mpr (le_of_eq hb.symm)
    have hhi : AtomTuples.value m < Edge.ideal (3 * R) (j + 1) := by
      by_contra hc'
      have := (ideal_le_iff hR (j + 1) (by omega)).mp (Nat.le_of_not_lt hc')
      omega
    refine ⟨⟨le_trans (min_le_left _ _) hlo, lt_min hhi hvB⟩, hcw, ?_⟩
    exact (row_iff hq2 (odd_of_cop hcw) hcq x).mpr hc
  · rintro ⟨⟨hlo, hhi⟩, hcw, hres⟩
    have hcap : y < B + 1 := lt_of_lt_of_le hhi (min_le_right _ _)
    have h2 := ideal_ge_two (show 0 < 3 * R by omega) hj
    have hy1 : 1 < y := by
      have : 2 ≤ min (Edge.ideal (3 * R) j) (B + 1) := le_min h2 (by omega)
      omega
    have hlo' : Edge.ideal (3 * R) j ≤ y := by
      rcases (min_le_iff.mp hlo) with h | h
      · exact h
      · omega
    have hhi' : y < Edge.ideal (3 * R) (j + 1) := lt_of_lt_of_le hhi (min_le_left _ _)
    have hfb1 : j ≤ Refined.fineBin R y := (ideal_le_iff hR j (by omega)).mp hlo'
    have hfb2 : Refined.fineBin R y < j + 1 := by
      by_contra hc'
      have := (ideal_le_iff hR (j + 1) (by omega)).mpr (Nat.le_of_not_lt hc')
      omega
    have hcwh : y.Coprime LogShort.wheel := (cop_wheel y).mpr hcw
    have hcq : y.Coprime q := Nat.Coprime.coprime_dvd_right hq hcwh
    refine ⟨⟨⟨y, hcap⟩, hy1, hcwh⟩, ⟨?_, ?_⟩, rfl⟩
    · show Refined.fineBin R y = j
      omega
    · exact (row_iff hq2 (odd_of_cop hcw) hcq x).mp hres
theorem pa_fcnt {q R B : ℕ} [NeZero q] (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) (hR : 0 < R)
    (hB : 1 ≤ B) {r : ℕ} (hr : r < 3) (x : (ZMod q)ˣ) {i : ℕ} (hi : 1 ≤ 3 * i + r) :
    Pa (kq q) R B r x i = SegQ.fcntQ q (3 * R) (B + 1) (rowQ q x) (3 * i + r) := by
  rw [pa_cntQ q R B hr x i]
  exact cntQ_fcnt hq hq2 hR hB hi x
theorem bcnt_lane {q Rf cap h j0 a i : ℕ} (hi : i < 2^h - 1) :
    SegQ.bcnt q Rf cap h j0 a i = SegQ.fcntQ q Rf cap a (j0 + i) := by
  unfold SegQ.bcnt
  rw [if_pos hi]
set_option maxRecDepth 100000 in
theorem small_not_cop : ∀ y < 43, 1 < y → ¬ y.Coprime LogShort.wheel := by
  decide +kernel
theorem atom_ge {B : ℕ} (m : AtomTuples.Atom B) : 43 ≤ AtomTuples.value m := by
  by_contra hc
  exact small_not_cop (AtomTuples.value m) (by omega) m.prop.1 m.prop.2
theorem cov_of_edges {R B a0 n : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n))) : OrdQD.Cov R B a0 n := by
  intro m
  have h43 := atom_ge m
  have hvB : AtomTuples.value m < B + 1 := m.val.isLt
  have f1 : 3 * a0 ≤ Refined.fineBin R (AtomTuples.value m) :=
    (ideal_le_iff hR (3 * a0) (by omega)).mp (le_trans hlo h43)
  have f2 : Refined.fineBin R (AtomTuples.value m) < 3 * (a0 + n) := by
    by_contra hc
    have := (ideal_le_iff hR (3 * (a0 + n)) (by omega)).mpr (Nat.le_of_not_lt hc)
    omega
  show a0 ≤ Refined.fineBin R (AtomTuples.value m) / 3 ∧ Refined.fineBin R (AtomTuples.value m) / 3 < a0 + n
  omega
end CutSound.S1CntQ
end
end
section
noncomputable section
namespace CutSound.ChainX
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC
section Gen
variable {R : Type*} [CommSemiring R]
def fdat2 (h : ℕ) (u v : ℕ → ℕ → R) (L : ℕ) : ℕ → R := fun s =>
  if 1 ≤ L then u (L - 1) s + v (L - 1) (h + s) else 0
def fgar2 (h : ℕ) (u v : ℕ → ℕ → R) (L : ℕ) : ℕ → R := fun s =>
  (if 1 ≤ L then v (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0)
theorem fdat2_self (h : ℕ) (u : ℕ → ℕ → R) : fdat2 h u u = fdat h u := rfl
theorem fgar2_self (h : ℕ) (u : ℕ → ℕ → R) : fgar2 h u u = fgar h u := rfl
theorem fdat2_eq (h : ℕ) (u v : ℕ → ℕ → R) (L : ℕ) :
    fdat2 h u v L = fun s => if 1 ≤ L then u (L - 1) s + v (L - 1) (h + s) else 0 := rfl
theorem fgar2_eq (h : ℕ) (u v : ℕ → ℕ → R) (L : ℕ) :
    fgar2 h u v L = fun s =>
      (if 1 ≤ L then v (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0) := rfl
def fx2 (B : R) (h : ℕ) (u v : ℕ → ℕ → R) (L : ℕ) : R :=
  gword B h (v L) + B^h * gword B h (fun s => u L s + v L (h + s))
theorem lane_fold2 (B : R) (h : ℕ) (c d : ℕ → R) :
    B^(2*h) * gword B (h + h) c * B^h + B^(2*h) * gword B (h + h) d =
      B^(2*h) * (gword B h d + B^h * gword B h (fun s => c s + d (h + s))) +
        (B^(2*h))^2 * gword B h (fun s => c (h + s)) := by
  rw [gword_split B h h c, gword_split B h h d, gword_add]
  ring
theorem fold_point2 (B : R) (h : ℕ) (u v : ℕ → ℕ → R) (i : ℕ) :
    (if 1 ≤ i then fx2 B h u v (i - 1) else 0) + (if 2 ≤ i then fy B h u (i - 2) else 0) =
      lane2 B h (fgar2 h u v i) (fdat2 h u v i) := by
  rw [fgar2_eq, fdat2_eq]
  simp only [fx2, fy, lane2]
  by_cases h1 : 1 ≤ i
  · by_cases h2 : 2 ≤ i
    · simp only [h1, h2, ite_true, gword_add]
      all_goals ring
    · simp only [h1, h2, ite_true, ite_false, add_zero, gword_add]
      all_goals ring
  · have h2 : ¬ 2 ≤ i := by omega
    simp only [h1, h2, ite_false, add_zero, gword_zero, mul_zero]
    all_goals simp [gword_zero]
theorem prod_fold2 (B : R) (h La Lb : ℕ) (a p q : ℕ → ℕ → R) :
    enc B h La a * (enc B h Lb p * B^h + enc B h Lb q) =
      lword B h (La + Lb + 2) (fgar2 h (ucv h La Lb a p) (ucv h La Lb a q))
        (fdat2 h (ucv h La Lb a p) (ucv h La Lb a q)) := by
  have e1 : enc B h La a * (enc B h Lb p * B^h + enc B h Lb q) =
      B^(2*h) * gword (B^(2*h)) (La + Lb) (fx2 B h (ucv h La Lb a p) (ucv h La Lb a q)) +
        (B^(2*h))^2 * gword (B^(2*h)) (La + Lb) (fy B h (ucv h La Lb a p)) := by
    have m1 : enc B h La a * (enc B h Lb p * B^h + enc B h Lb q) =
        (enc B h La a * enc B h Lb p) * B^h + enc B h La a * enc B h Lb q := by ring
    rw [m1, enc_mul, enc_mul, gword_mulc, gword_smul (B^(2*h)) (B^(2*h)),
      gword_smul (B^(2*h)) ((B^(2*h))^2), ← gword_add, ← gword_add]
    apply gword_congr
    intro L _
    exact lane_fold2 B h (ucv h La Lb a p L) (ucv h La Lb a q L)
  have hx : fx2 B h (ucv h La Lb a p) (ucv h La Lb a q) (La + Lb) = 0 := by
    have hp : ∀ s, ucv h La Lb a p (La + Lb) s = 0 := fun s => ucv_zero h La Lb a p (by omega) s
    have hq : ∀ s, ucv h La Lb a q (La + Lb) s = 0 := fun s => ucv_zero h La Lb a q (by omega) s
    have e2 : gword B h (ucv h La Lb a q (La + Lb)) = gword B h (fun _ => (0:R)) :=
      gword_congr B h (fun s _ => hq s)
    have e3 : gword B h (fun s => ucv h La Lb a p (La + Lb) s + ucv h La Lb a q (La + Lb) (h + s)) =
        gword B h (fun _ => (0:R)) :=
      gword_congr B h (fun s _ => by rw [hp, hq, add_zero])
    unfold fx2
    rw [e2, e3, gword_zero, mul_zero, add_zero]
  rw [e1, gword_shift (B^(2*h)) (La + Lb) 2, gword_shift1,
    shift_merge (B^(2*h)) (La + Lb) (fx2 B h (ucv h La Lb a p) (ucv h La Lb a q)) (fy B h (ucv h La Lb a p)) hx]
  unfold lword
  apply gword_congr
  intro i _
  exact fold_point2 B h (ucv h La Lb a p) (ucv h La Lb a q) i
theorem fold2_zero (h La Lb : ℕ) (a p q : ℕ → ℕ → R) (L : ℕ) (hL : La + Lb + 2 ≤ L) (s : ℕ) :
    fgar2 h (ucv h La Lb a p) (ucv h La Lb a q) L s = 0 ∧
      fdat2 h (ucv h La Lb a p) (ucv h La Lb a q) L s = 0 := by
  have z1 : ucv h La Lb a q (L - 1) s = 0 := ucv_zero h La Lb a q (L := L - 1) (by omega) s
  have z2 : ucv h La Lb a q (L - 1) (h + s) = 0 := ucv_zero h La Lb a q (L := L - 1) (by omega) (h + s)
  have z3 : ucv h La Lb a p (L - 2) (h + s) = 0 := ucv_zero h La Lb a p (L := L - 2) (by omega) (h + s)
  have z4 : ucv h La Lb a p (L - 1) s = 0 := ucv_zero h La Lb a p (L := L - 1) (by omega) s
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  constructor
  · show (if 1 ≤ L then ucv h La Lb a q (L - 1) s else 0) +
        (if 2 ≤ L then ucv h La Lb a p (L - 2) (h + s) else 0) = 0
    rw [ite_eq_left h1, ite_eq_left h2, z1, z3, add_zero]
  · show (if 1 ≤ L then ucv h La Lb a p (L - 1) s + ucv h La Lb a q (L - 1) (h + s) else 0) = 0
    rw [ite_eq_left h1, z4, z2, add_zero]
theorem prod_fold2_ext (B : R) (h La Lb N : ℕ) (a p q : ℕ → ℕ → R) (hN : La + Lb + 2 ≤ N) :
    enc B h La a * (enc B h Lb p * B^h + enc B h Lb q) =
      lword B h N (fgar2 h (ucv h La Lb a p) (ucv h La Lb a q)) (fdat2 h (ucv h La Lb a p) (ucv h La Lb a q)) := by
  have e := lword_extend B h (La + Lb + 2) (N - (La + Lb + 2)) (fgar2 h (ucv h La Lb a p) (ucv h La Lb a q))
    (fdat2 h (ucv h La Lb a p) (ucv h La Lb a q))
    (fun l hl1 _ => ⟨fun s _ => (fold2_zero h La Lb a p q l hl1 s).1,
      fun s _ => (fold2_zero h La Lb a p q l hl1 s).2⟩)
  rw [show La + Lb + 2 + (N - (La + Lb + 2)) = N by omega] at e
  rw [e, prod_fold2]
end Gen
def fpd2 (h La Lb : ℕ) (a p q : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fdat2 h (ucv h La Lb a p) (ucv h La Lb a q)
def fpg2 (h La Lb : ℕ) (a p q : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fgar2 h (ucv h La Lb a p) (ucv h La Lb a q)
theorem fpd2_self (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) : fpd2 h La Lb a b b = fpd h La Lb a b := rfl
theorem fpg2_self (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) : fpg2 h La Lb a b b = fpg h La Lb a b := rfl
def tf (h w Lb : ℕ) (p q : ℕ → ℕ → ℤ) : ℤ :=
  enc ((2:ℤ)^w) h Lb p * ((2:ℤ)^w)^h + enc ((2:ℤ)^w) h Lb q
theorem tf_one (h w Lb : ℕ) (b : ℕ → ℕ → ℤ) :
    tf h w Lb b b = enc ((2:ℤ)^w) h Lb b * (((2:ℤ)^w)^h + 1) := by
  unfold tf
  ring
theorem prod_lanes2 (h w m La Lb : ℕ) (a p q : ℕ → ℕ → ℤ) :
    enc ((2:ℤ)^w) h La a * tf h w Lb p q ≡
      lword ((2:ℤ)^w) h m (fpg2 h La Lb a p q) (fpd2 h La Lb a p q) [ZMOD (2:ℤ)^(2*h*w*m)] := by
  unfold tf fpg2 fpd2
  rw [prod_fold2_ext ((2:ℤ)^w) h La Lb (max m (La + Lb + 2)) a p q (Nat.le_max_right _ _)]
  exact lword_trunc h w (Nat.le_max_left _ _) _ _
theorem fold2_signed {h w m La Lb V Y MS : ℕ} (hw : 0 < w) (hh : 0 < h) {X P Q : ℕ → ℕ → ℤ}
    (hx : TR h w m V (enc ((2:ℤ)^w) h La X)) (hy : TR h w m Y (tf h w Lb P Q))
    (hS : SB h w m (fpg2 h La Lb X P Q) (fpd2 h La Lb X P Q)) (hMS : Nat.mod MS (2^(2*h*w*m)) = msW h w m) :
    (V * Y + MS) &&& ChainG.mhW h w m = enc (2^w) h m (bz w (fpd2 h La Lb X P Q)) :=
  fold_signed hw hh (tr_congr (tr_mul hx hy) (prod_lanes2 h w m La Lb X P Q)) hS hMS
theorem tr_shl {h w m V : ℕ} {X : ℤ} (hv : TR h w m V X) : TR h w m (V <<< (h * w)) (X * ((2:ℤ)^w)^h) := by
  have e : ((V <<< (h * w) : ℕ) : ℤ) = (V : ℤ) * ((2:ℤ)^w)^h := by
    rw [Nat.shiftLeft_eq]
    push_cast
    ring
  unfold TR at *
  rw [e]
  exact Int.ModEq.mul_right _ hv
def zlc (x : ℤ) (a : ℕ → ℕ → ℤ) (y : ℤ) (b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s => x * a l s + y * b l s
theorem enc_zlc (B : ℤ) (h n : ℕ) (x y : ℤ) (a b : ℕ → ℕ → ℤ) :
    enc B h n (zlc x a y b) = x * enc B h n a + y * enc B h n b := by
  rw [enc_smul, enc_smul, enc_add]
  rfl
theorem ucv_zlc_l (h La Lb : ℕ) (x y : ℤ) (a a' b : ℕ → ℕ → ℤ) (L t : ℕ) :
    ucv h La Lb (zlc x a y a') b L t = x * ucv h La Lb a b L t + y * ucv h La Lb a' b L t :=
  GaussG.ucv_lc_l h La Lb x y a a' b L t
theorem ucv_zlc_r (h La Lb : ℕ) (x y : ℤ) (a b b' : ℕ → ℕ → ℤ) (L t : ℕ) :
    ucv h La Lb a (zlc x b y b') L t = x * ucv h La Lb a b L t + y * ucv h La Lb a b' L t :=
  GaussG.ucv_lc_r h La Lb x y a b b' L t
structure KS2 (h w m La Lb : ℕ) (X0 X1 X2 P0 P1 P2 Q0 Q1 Q2 : ℕ → ℕ → ℤ) : Prop where
  s0 : SB h w m (fpg2 h La Lb X0 P0 Q0) (fpd2 h La Lb X0 P0 Q0)
  s1 : SB h w m (fpg2 h La Lb X1 P1 Q1) (fpd2 h La Lb X1 P1 Q1)
  s2 : SB h w m (fpg2 h La Lb X2 P2 Q2) (fpd2 h La Lb X2 P2 Q2)
theorem kara2_spec {α : Type} {h w m La Lb ms x0 x1 x2 y0 y1 y2 : ℕ} (hw : 0 < w) (hh : 0 < h)
    (s1 s2 s3 : Bool) {X0 X1 X2 P0 P1 P2 Q0 Q1 Q2 : ℕ → ℕ → ℤ} (R J : ℕ → ℕ → ℤ)
    (hms : Nat.mod ms (2^(2*h*w*m)) = msW h w m)
    (hx0 : TR h w m x0 (enc ((2:ℤ)^w) h La X0)) (hx1 : TR h w m x1 (enc ((2:ℤ)^w) h La X1))
    (hx2 : TR h w m x2 (enc ((2:ℤ)^w) h La X2))
    (hy0 : TR h w m y0 (tf h w Lb P0 Q0)) (hy1 : TR h w m y1 (tf h w Lb P1 Q1))
    (hy2 : TR h w m y2 (tf h w Lb P2 Q2))
    (eR : ∀ l s, R l s = sgv s1 (fpd2 h La Lb X0 P0 Q0 l s) - sgv s2 (fpd2 h La Lb X1 P1 Q1 l s))
    (eJ : ∀ l s, J l s = sgv s3 (fpd2 h La Lb X2 P2 Q2 l s) - sgv s1 (fpd2 h La Lb X0 P0 Q0 l s) -
      sgv s2 (fpd2 h La Lb X1 P1 Q1 l s))
    (S : KS2 h w m La Lb X0 X1 X2 P0 P1 P2 Q0 Q1 Q2) (hR : DR h w m R) (hJ : DR h w m J) (k : ℕ → ℕ → α) :
    Pilot.ChainH.kara ms (ChainG.mhW h w m) (cdW h w m) x0 x1 x2 y0 y1 y2 s1 s2 s3 k =
      k (enc (2^w) h m (bz w R)) (enc (2^w) h m (bz w J)) := by
  have F1 := fold2_signed hw hh hx0 hy0 S.s0 hms
  have F2 := fold2_signed hw hh hx1 hy1 S.s1 hms
  have F3 := fold2_signed hw hh hx2 hy2 S.s2 hms
  have RE := comb2_bias hw s1 s2 F1 F2 (sb_low S.s0) (sb_low S.s1) R eR hR
  have IM := comb3n_bias hw s3 s1 s2 F3 F1 F2 (sb_low S.s2) (sb_low S.s0) (sb_low S.s1) J eJ hJ
  simp only [Pilot.ChainH.kara, ChainUW.natStrict_eq]
  rw [RE, IM]
theorem fpd2_sv_r (h La Lb : ℕ) (b : Bool) (X P Q : ℕ → ℕ → ℤ) (l s : ℕ) :
    sgv b (fpd2 h La Lb X P Q l s) = fpd2 h La Lb X (GaussG.zsv b P) (GaussG.zsv b Q) l s := by
  unfold fpd2
  rw [GaussG.ucv_sv_r, GaussG.ucv_sv_r]
  cases b <;> simp only [fdat2, GaussG.zsv, sgv_false, sgv_true] <;> split_ifs <;> ring
def eRe (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun L t =>
  ucv h La Lb a c L t - ucv h La Lb b d L t
def eIm (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun L t =>
  ucv h La Lb a d L t + ucv h La Lb b c L t - ucv h La Lb b d L t
def gRe (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun L t =>
  ucv h La Lb a c L t - ucv h La Lb b d L t
def gIm (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun L t =>
  ucv h La Lb a d L t + ucv h La Lb b c L t
theorem eis_re (h La Lb : ℕ) (t0 t1 : ℤ) (a b c d : ℕ → ℕ → ℤ) (L s : ℕ) :
    fpd2 h La Lb a c (zlc t0 c (-t1) d) L s - fpd2 h La Lb b d (zlc t1 c (t0 - t1) d) L s =
      fdat2 h (eRe h La Lb a b c d) (zlc t0 (eRe h La Lb a b c d) (-t1) (eIm h La Lb a b c d)) L s := by
  simp only [fpd2, fdat2, ucv_zlc_l, ucv_zlc_r]
  simp only [eRe, eIm, zlc]
  split_ifs <;> ring
theorem eis_im (h La Lb : ℕ) (t0 t1 : ℤ) (a b c d : ℕ → ℕ → ℤ) (L s : ℕ) :
    fpd2 h La Lb a c (zlc t0 c (-t1) d) L s -
      fpd2 h La Lb (zlc 1 a (-1) b) (zlc 1 c (-1) d) (zlc (t0 - t1) c (-t0) d) L s =
      fdat2 h (eIm h La Lb a b c d) (zlc t1 (eRe h La Lb a b c d) (t0 - t1) (eIm h La Lb a b c d)) L s := by
  simp only [fpd2, fdat2, ucv_zlc_l, ucv_zlc_r]
  simp only [eRe, eIm, zlc]
  split_ifs <;> ring
theorem gauss_re (h La Lb : ℕ) (t0 t1 : ℤ) (a b c d : ℕ → ℕ → ℤ) (L s : ℕ) :
    fpd2 h La Lb a c (zlc t0 c (-t1) d) L s - fpd2 h La Lb b d (zlc t1 c t0 d) L s =
      fdat2 h (gRe h La Lb a b c d) (zlc t0 (gRe h La Lb a b c d) (-t1) (gIm h La Lb a b c d)) L s := by
  simp only [fpd2, fdat2, ucv_zlc_l, ucv_zlc_r]
  simp only [gRe, gIm, zlc]
  split_ifs <;> ring
theorem gauss_im (h La Lb : ℕ) (t0 t1 : ℤ) (a b c d : ℕ → ℕ → ℤ) (L s : ℕ) :
    fpd2 h La Lb (zlc 1 a 1 b) (zlc 1 c 1 d) (zlc (t0 + t1) c (t0 - t1) d) L s -
      fpd2 h La Lb a c (zlc t0 c (-t1) d) L s - fpd2 h La Lb b d (zlc t1 c t0 d) L s =
      fdat2 h (gIm h La Lb a b c d) (zlc t1 (gRe h La Lb a b c d) t0 (gIm h La Lb a b c d)) L s := by
  simp only [fpd2, fdat2, ucv_zlc_l, ucv_zlc_r]
  simp only [gRe, gIm, zlc]
  split_ifs <;> ring
def zsc (t : ℤ) (a : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s => t * a l s
theorem ucv_zsc_r (h La Lb : ℕ) (t : ℤ) (a b : ℕ → ℕ → ℤ) :
    ucv h La Lb a (zsc t b) = zsc t (ucv h La Lb a b) := by
  funext L s
  have e := GaussG.ucv_lc_r h La Lb t 0 a b b L s
  simp only [zero_mul, add_zero] at e
  exact e
def fdt (t : ℤ) (h : ℕ) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fdat2 h u (zsc t u)
def fgt (t : ℤ) (h : ℕ) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fgar2 h u (zsc t u)
theorem fdt_one (h : ℕ) (u : ℕ → ℕ → ℤ) : fdt 1 h u = fdat h u := by
  funext L s
  simp only [fdt, fdat2, zsc, fdat, one_mul]
theorem fgt_one (h : ℕ) (u : ℕ → ℕ → ℤ) : fgt 1 h u = fgar h u := by
  funext L s
  simp only [fgt, fgar2, zsc, fgar, one_mul]
theorem tf_sc (h w Lb : ℕ) (t : ℤ) (b : ℕ → ℕ → ℤ) :
    tf h w Lb b (zsc t b) = enc ((2:ℤ)^w) h Lb b * (((2:ℤ)^w)^h + t) := by
  unfold tf
  have e : enc ((2:ℤ)^w) h Lb (zsc t b) = t * enc ((2:ℤ)^w) h Lb b := (enc_smul _ t h Lb b).symm
  rw [e]
  ring
theorem prod_lanes_t (h w m La Lb : ℕ) (t : ℤ) (a b : ℕ → ℕ → ℤ) :
    enc ((2:ℤ)^w) h La a * (enc ((2:ℤ)^w) h Lb b * (((2:ℤ)^w)^h + t)) ≡
      lword ((2:ℤ)^w) h m (fgt t h (ucv h La Lb a b)) (fdt t h (ucv h La Lb a b)) [ZMOD (2:ℤ)^(2*h*w*m)] := by
  rw [← tf_sc]
  have e := prod_lanes2 h w m La Lb a b (zsc t b)
  unfold fpg2 fpd2 at e
  rw [ucv_zsc_r] at e
  exact e
theorem fold_t_signed {h w m La Lb V Y MS : ℕ} (hw : 0 < w) (hh : 0 < h) (t : ℤ) {X Z : ℕ → ℕ → ℤ}
    (hx : TR h w m V (enc ((2:ℤ)^w) h La X)) (hy : TR h w m Y (enc ((2:ℤ)^w) h Lb Z * (((2:ℤ)^w)^h + t)))
    (hS : SB h w m (fgt t h (ucv h La Lb X Z)) (fdt t h (ucv h La Lb X Z)))
    (hMS : Nat.mod MS (2^(2*h*w*m)) = msW h w m) :
    (V * Y + MS) &&& ChainG.mhW h w m = enc (2^w) h m (bz w (fdt t h (ucv h La Lb X Z))) :=
  fold_signed hw hh (tr_congr (tr_mul hx hy) (prod_lanes_t h w m La Lb t X Z)) hS hMS
end CutSound.ChainX
end
end
section
noncomputable section
namespace CutSound.ChainPXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX
theorem cn_cast (h w : ℕ) : ((Pilot.ChainPX.cn h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + (-1) := by
  have hle : 1 ≤ 2^(h*w) := Nat.succ_le_of_lt (Nat.two_pow_pos (h*w))
  unfold Pilot.ChainPX.cn
  rw [Nat.one_shiftLeft, Nat.cast_sub hle]
  push_cast
  ring
theorem chainRc_cm {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w : ℕ) (neg : Bool) (P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α) :
    Pilot.ChainPX.chainRc (Pilot.ChainH.cm h w) cs w neg P0 Wc R1 R1cT AcT Amc k =
      Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k := rfl
theorem tr_const {h w m c : ℕ} {t : ℤ} (hc : ((c : ℕ) : ℤ) = ((2:ℤ)^w)^h + t) : TR h w m c (((2:ℤ)^w)^h + t) := by
  unfold TR
  unfold Int.ModEq
  rw [hc]
def q2c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) : ℕ → ℕ → ℤ :=
  fun l s => sg neg (fgt t h (ua h I) l s) (fgt t h (ub h I) l s)
def r2c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) : ℕ → ℕ → ℤ :=
  fun l s => sg neg (fdt t h (ua h I) l s) (fdt t h (ub h I) l s)
def u3c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := ucv h m.m2 I.nm (r2c t h neg I) I.am
def r3c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdt t h (u3c t h neg I m)
def u4c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  ucv h m.m4 m.m4 (r2c t h neg I) (r2c t h neg I)
def r4c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdt t h (u4c t h neg I m)
def u5c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  ucv h m.m4 (1 + I.na) (r4c t h neg I m) (lsh I.av)
def r5c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdt t h (u5c t h neg I m)
def u6c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  ucv h m.m6 m.m6 (r4c t h neg I m) (r2c t h neg I)
def r6c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdt t h (u6c t h neg I m)
def u7c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  ucv h m.m7 m.m7 (r5c t h neg I m) (r2c t h neg I)
def r7c (t : ℤ) (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdt t h (u7c t h neg I m)
structure SOKc (t : ℤ) (h w : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : Prop where
  s2 : SB h w m.m2 (q2c t h neg I) (r2c t h neg I)
  s3 : SB h w m.m3 (fgt t h (u3c t h neg I m)) (r3c t h neg I m)
  s4 : SB h w m.m4 (fgt t h (u4c t h neg I m)) (r4c t h neg I m)
  s5 : SB h w m.m5 (fgt t h (u5c t h neg I m)) (r5c t h neg I m)
  s6 : SB h w m.m6 (fgt t h (u6c t h neg I m)) (r6c t h neg I m)
  s7 : SB h w m.m7 (fgt t h (u7c t h neg I m)) (r7c t h neg I m)
set_option maxHeartbeats 1000000 in
theorem chainRc_spec {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (cs : Pilot.ChainH.CS) (m : ChainG.Len)
    (hc : CSR h w m cs) (c : ℕ) (t : ℤ) (hcc : ((c : ℕ) : ℤ) = ((2:ℤ)^w)^h + t) (neg : Bool) (I : SIn)
    (P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5)
    (hP0 : TR h w m.m2 P0 (enc ((2:ℤ)^w) h I.n0 I.p0))
    (hWc : TR h w m.m2 Wc (enc ((2:ℤ)^w) h I.nw I.wv * (((2:ℤ)^w)^h + t)))
    (hR1 : TR h w m.m2 R1 (enc ((2:ℤ)^w) h I.nr I.r1))
    (hR1cT : TR h w m.m2 R1cT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1) * (((2:ℤ)^w)^h + t)))
    (hAcT : TR h w m.m4 AcT (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.av) * (((2:ℤ)^w)^h + t)))
    (hAmc : TR h w m.m2 Amc (enc ((2:ℤ)^w) h I.nm I.am * (((2:ℤ)^w)^h + t)))
    (S : SOKc t h w neg I m) :
    Pilot.ChainPX.chainRc c cs w neg P0 Wc R1 R1cT AcT Amc k =
      k [enc (2^w) h m.m2 (bz w (r2c t h neg I)), enc (2^w) h m.m3 (bz w (r3c t h neg I m)),
         enc (2^w) h m.m4 (bz w (r4c t h neg I m)), enc (2^w) h m.m5 (bz w (r5c t h neg I m)),
         enc (2^w) h m.m6 (bz w (r6c t h neg I m)), enc (2^w) h m.m7 (bz w (r7c t h neg I m))] := by
  have tc : ∀ m', TR h w m' c (((2:ℤ)^w)^h + t) := fun _ => tr_const hcc
  have tp := tr_congr (tr_mul hP0 hWc) (prod_lanes_t h w m.m2 I.n0 I.nw t I.p0 I.wv)
  have tq := tr_congr (tr_mul hR1 hR1cT) (prod_lanes_t h w m.m2 I.nr (1 + I.nr) t I.r1 (lsh I.r1))
  have F2 : ((bif neg then (R1 * R1cT + cs.p22) - (P0 * Wc &&& cs.lm2) else P0 * Wc + R1 * R1cT) + cs.ms2) &&&
      cs.mh2 = enc (2^w) h m.m2 (bz w (r2c t h neg I)) := by
    rw [hc.p22, hc.lm2, hc.ms2, hc.mh2]
    exact fold_signed hw hh (lev2 neg tp tq) S.s2 (msW_mod hw (le_refl _))
  have tv2 : TR h w m.m2 (enc (2^w) h m.m2 (bz w (r2c t h neg I)) + kW h w m.m2)
      (enc ((2:ℤ)^w) h m.m2 (r2c t h neg I)) := bias_twos hw rfl (sb_low S.s2)
  have F3 : ((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + cs.k22) * Amc + cs.ms2) &&& cs.mh3 =
      enc (2^w) h m.m3 (bz w (r3c t h neg I m)) := by
    rw [hc.k22, hc.ms2, hc.mh3]
    have t3 := tr_congr (tr_mul (tr_mono o3 tv2) (tr_mono o3 hAmc))
      (prod_lanes_t h w m.m3 m.m2 I.nm t (r2c t h neg I) I.am)
    exact fold_signed hw hh t3 S.s3 (msW_mod hw o3)
  have tv24 : TR h w m.m4 ((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + kW h w m.m2) &&& lmW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (r2c t h neg I)) := tr_congr (tr_low o4 tv2) (enc_trunc h w o4 _)
  have F4 : (((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + cs.k22) &&& cs.lm4) *
      (((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + cs.k22) &&& cs.lm4) * c) + cs.ms2) &&& cs.mh4 =
      enc (2^w) h m.m4 (bz w (r4c t h neg I m)) := by
    rw [hc.k22, hc.lm4, hc.ms2, hc.mh4]
    have t4 := tr_congr (tr_mul tv24 (tr_mul tv24 (tc m.m4)))
      (prod_lanes_t h w m.m4 m.m4 m.m4 t (r2c t h neg I) (r2c t h neg I))
    exact fold_signed hw hh t4 S.s4 (msW_mod hw o4)
  have tv4 : TR h w m.m4 (enc (2^w) h m.m4 (bz w (r4c t h neg I m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (r4c t h neg I m)) := bias_twos hw rfl (sb_low S.s4)
  have F5 : ((enc (2^w) h m.m4 (bz w (r4c t h neg I m)) + cs.k24) * AcT + cs.ms2) &&& cs.mh5 =
      enc (2^w) h m.m5 (bz w (r5c t h neg I m)) := by
    rw [hc.k24, hc.ms2, hc.mh5]
    have t5 := tr_congr (tr_mul (tr_mono o5 tv4) (tr_mono o5 hAcT))
      (prod_lanes_t h w m.m5 m.m4 (1 + I.na) t (r4c t h neg I m) (lsh I.av))
    exact fold_signed hw hh t5 S.s5 (msW_mod hw (o5.trans o4))
  have tv26 : TR h w m.m6 (((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + kW h w m.m2) &&& lmW h w m.m4) &&&
      lmW h w m.m6) (enc ((2:ℤ)^w) h m.m6 (r2c t h neg I)) := tr_congr (tr_low o6 tv24) (enc_trunc h w o6 _)
  have tv46 : TR h w m.m6 ((enc (2^w) h m.m4 (bz w (r4c t h neg I m)) + kW h w m.m4) &&& lmW h w m.m6)
      (enc ((2:ℤ)^w) h m.m6 (r4c t h neg I m)) := tr_congr (tr_low o6 tv4) (enc_trunc h w o6 _)
  have F6 : (((enc (2^w) h m.m4 (bz w (r4c t h neg I m)) + cs.k24) &&& cs.lm6) *
      ((((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + cs.k22) &&& cs.lm4) &&& cs.lm6) * c) +
      cs.ms6) &&& cs.mh6 = enc (2^w) h m.m6 (bz w (r6c t h neg I m)) := by
    rw [hc.k24, hc.lm6, hc.k22, hc.lm4, hc.ms6, hc.mh6]
    have t6 := tr_congr (tr_mul tv46 (tr_mul tv26 (tc m.m6)))
      (prod_lanes_t h w m.m6 m.m6 m.m6 t (r4c t h neg I m) (r2c t h neg I))
    exact fold_signed hw hh t6 S.s6 (msW_mod hw (le_refl _))
  have hb5 : ∀ l < m.m7, ∀ s < h, bz w (r5c t h neg I m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.s5 l (by omega) s hs).2.1 (S.s5 l (by omega) s hs).2.2
  have f57 : enc (2^w) h m.m5 (bz w (r5c t h neg I m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (r5c t h neg I m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5 (fun l h1 h2 => absurd h2 (by omega))
  have tv5 : TR h w m.m7 (enc (2^w) h m.m7 (bz w (r5c t h neg I m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (r5c t h neg I m)) :=
    bias_twos hw rfl (fun l hl s hs => (S.s5 l (by omega) s hs).2.1)
  have tv27 : TR h w m.m7 ((((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + kW h w m.m2) &&& lmW h w m.m4) &&&
      lmW h w m.m6) &&& lmW h w m.m7) (enc ((2:ℤ)^w) h m.m7 (r2c t h neg I)) :=
    tr_congr (tr_low o7 tv26) (enc_trunc h w o7 _)
  have F7 : (((enc (2^w) h m.m5 (bz w (r5c t h neg I m)) &&& cs.mh7) + cs.k27) *
      (((((enc (2^w) h m.m2 (bz w (r2c t h neg I)) + cs.k22) &&& cs.lm4) &&& cs.lm6) &&& cs.lm7) * c) +
      cs.ms6) &&& cs.mh7 = enc (2^w) h m.m7 (bz w (r7c t h neg I m)) := by
    rw [hc.mh7, hc.k27, hc.k22, hc.lm4, hc.lm6, hc.lm7, hc.ms6, f57]
    have t7 := tr_congr (tr_mul tv5 (tr_mul tv27 (tc m.m7)))
      (prod_lanes_t h w m.m7 m.m7 m.m7 t (r5c t h neg I m) (r2c t h neg I))
    exact fold_signed hw hh t7 S.s7 (msW_mod hw o7)
  simp only [Pilot.ChainPX.chainRc, ChainUW.natStrict_eq]
  rw [F2, F3, F4, F5, F6, F7]
theorem chainRc_cst {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (c : ℕ) (t : ℤ) (hcc : ((c : ℕ) : ℤ) = ((2:ℤ)^w)^h + t) (neg : Bool) (I : SIn) (P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5)
    (hP0 : TR h w m.m2 P0 (enc ((2:ℤ)^w) h I.n0 I.p0))
    (hWc : TR h w m.m2 Wc (enc ((2:ℤ)^w) h I.nw I.wv * (((2:ℤ)^w)^h + t)))
    (hR1 : TR h w m.m2 R1 (enc ((2:ℤ)^w) h I.nr I.r1))
    (hR1cT : TR h w m.m2 R1cT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1) * (((2:ℤ)^w)^h + t)))
    (hAcT : TR h w m.m4 AcT (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.av) * (((2:ℤ)^w)^h + t)))
    (hAmc : TR h w m.m2 Amc (enc ((2:ℤ)^w) h I.nm I.am * (((2:ℤ)^w)^h + t)))
    (S : SOKc t h w neg I m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.ChainPX.chainRc c cs w neg P0 Wc R1 R1cT AcT Amc k) =
      k [enc (2^w) h m.m2 (bz w (r2c t h neg I)), enc (2^w) h m.m3 (bz w (r3c t h neg I m)),
         enc (2^w) h m.m4 (bz w (r4c t h neg I m)), enc (2^w) h m.m5 (bz w (r5c t h neg I m)),
         enc (2^w) h m.m6 (bz w (r6c t h neg I m)), enc (2^w) h m.m7 (bz w (r7c t h neg I m))] := by
  rw [cstS_spec]
  exact chainRc_spec h w hw hh _ m (csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) c t hcc neg I
    P0 Wc R1 R1cT AcT Amc k o3 o4 o5 o6 o7 o75 hP0 hWc hR1 hR1cT hAcT hAmc S
theorem karaX_false {α : Type} (ms mh cd x0 x1 x2 y0 y1 y2 : ℕ) (s1 s2 s3 : Bool) (k : ℕ → ℕ → α) :
    Pilot.ChainPX.karaX false ms mh cd x0 x1 x2 y0 y1 y2 s1 s2 s3 k =
      Pilot.ChainH.kara ms mh cd x0 x1 x2 y0 y1 y2 s1 s2 s3 k := rfl
def kimX (eis : Bool) (s1 s2 s3 : Bool) (F0 F1 F2 : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s =>
  bif eis then sgv s1 (F0 l s) - sgv s3 (F2 l s) else sgv s3 (F2 l s) - sgv s1 (F0 l s) - sgv s2 (F1 l s)
theorem karaX_spec {α : Type} (eis : Bool) {h w m La Lb ms x0 x1 x2 y0 y1 y2 : ℕ} (hw : 0 < w) (hh : 0 < h)
    (s1 s2 s3 : Bool) {X0 X1 X2 P0 P1 P2 Q0 Q1 Q2 : ℕ → ℕ → ℤ} (R J : ℕ → ℕ → ℤ)
    (hms : Nat.mod ms (2^(2*h*w*m)) = msW h w m)
    (hx0 : TR h w m x0 (enc ((2:ℤ)^w) h La X0)) (hx1 : TR h w m x1 (enc ((2:ℤ)^w) h La X1))
    (hx2 : TR h w m x2 (enc ((2:ℤ)^w) h La X2))
    (hy0 : TR h w m y0 (tf h w Lb P0 Q0)) (hy1 : TR h w m y1 (tf h w Lb P1 Q1))
    (hy2 : TR h w m y2 (tf h w Lb P2 Q2))
    (eR : ∀ l s, R l s = sgv s1 (fpd2 h La Lb X0 P0 Q0 l s) - sgv s2 (fpd2 h La Lb X1 P1 Q1 l s))
    (eJ : ∀ l s, J l s = kimX eis s1 s2 s3 (fpd2 h La Lb X0 P0 Q0) (fpd2 h La Lb X1 P1 Q1)
      (fpd2 h La Lb X2 P2 Q2) l s)
    (S : KS2 h w m La Lb X0 X1 X2 P0 P1 P2 Q0 Q1 Q2) (hR : DR h w m R) (hJ : DR h w m J) (k : ℕ → ℕ → α) :
    Pilot.ChainPX.karaX eis ms (ChainG.mhW h w m) (cdW h w m) x0 x1 x2 y0 y1 y2 s1 s2 s3 k =
      k (enc (2^w) h m (bz w R)) (enc (2^w) h m (bz w J)) := by
  cases eis
  · rw [karaX_false]
    exact kara2_spec hw hh s1 s2 s3 R J hms hx0 hx1 hx2 hy0 hy1 hy2 eR
      (fun l s => by rw [eJ]; rfl) S hR hJ k
  · have F1 := fold2_signed hw hh hx0 hy0 S.s0 hms
    have F3 := fold2_signed hw hh hx2 hy2 S.s2 hms
    have F2 := fold2_signed hw hh hx1 hy1 S.s1 hms
    have RE := comb2_bias hw s1 s2 F1 F2 (sb_low S.s0) (sb_low S.s1) R eR hR
    have IM := comb2_bias hw s1 s3 F1 F3 (sb_low S.s0) (sb_low S.s2) J (fun l s => by rw [eJ]; rfl) hJ
    simp only [Pilot.ChainPX.karaX, ChainUW.natStrict_eq, cond_true]
    rw [RE, IM]
end CutSound.ChainPXS
end
end
section
noncomputable section
namespace CutSound.ChainPXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX
theorem tr_sub_p {h w m p V E : ℕ} {X Y : ℤ} (hp : p = pW h w m) (hV : TR h w m V X) (hE : TR h w m E Y)
    (hlt : E < p) : TR h w m ((V + p) - E) (X - Y) := by
  have h0 : TR h w m p 0 := by
    rw [hp]
    unfold TR pW
    push_cast
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  unfold TR at *
  rw [Nat.cast_sub (show E ≤ V + p by omega), Nat.cast_add]
  have hs := (hV.add h0).sub hE
  rw [add_zero] at hs
  exact hs
def TwOK (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) : Prop :=
  (tau = 0 ∧ t0 = 1 ∧ t1 = 0) ∨ (tau = 1 ∧ t0 = -1 ∧ t1 = 0) ∨ (tau = 2 ∧ t0 = 0 ∧ t1 = 1) ∨
    (tau = 3 ∧ t0 = (bif eis then -1 else 0) ∧ t1 = -1)
def yQ0 (t0 t1 : ℤ) (C D : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := zlc t0 C (-t1) D
def yQ1 (eis : Bool) (t0 t1 : ℤ) (C D : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  bif eis then zlc t1 C (t0 - t1) D else zlc t1 C t0 D
def xT (eis : Bool) (C D : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bif eis then zlc 1 C (-1) D else zlc 1 C 1 D
def yQ2 (eis : Bool) (t0 t1 : ℤ) (C D : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  bif eis then zlc (t0 - t1) C (-t0) D else zlc (t0 + t1) C (t0 - t1) D
theorem xthird_tr (eis : Bool) {h w m L p c d : ℕ} {C D : ℕ → ℕ → ℤ} (hp : p = pW h w m)
    (hc : TR h w m c (enc ((2:ℤ)^w) h L C)) (hd : TR h w m d (enc ((2:ℤ)^w) h L D)) (ld : d < p) :
    TR h w m (Pilot.ChainPX.xthird eis p c d) (enc ((2:ℤ)^w) h L (xT eis C D)) := by
  cases eis
  · exact tr_eq (tr_add hc hd) (by simp only [xT, cond_false, enc_zlc]; ring)
  · exact tr_eq (tr_sub_p hp hc hd ld) (by simp only [xT, cond_true, enc_zlc]; ring)
theorem premul_spec {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1)
    {h w m L p c d : ℕ} {C D : ℕ → ℕ → ℤ} (hp : p = pW h w m)
    (hc : TR h w m c (enc ((2:ℤ)^w) h L C)) (hd : TR h w m d (enc ((2:ℤ)^w) h L D)) (lc : c < p) (ld : d < p)
    (k : ℕ → ℕ → ℕ → α) :
    ∃ y0 y1 y2 : ℕ, Pilot.ChainPX.premul eis tau (h * w) p c d k = k y0 y1 y2 ∧
      TR h w m y0 (tf h w L C (yQ0 t0 t1 C D)) ∧ TR h w m y1 (tf h w L D (yQ1 eis t0 t1 C D)) ∧
      TR h w m y2 (tf h w L (xT eis C D) (yQ2 eis t0 t1 C D)) := by
  have hx := xthird_tr eis hp hc hd ld
  have tq0 : TR h w m ((1 <<< (h * w)) + 1) (((2:ℤ)^w)^h + 1) := tr_cm h w m
  have tq1 : TR h w m ((1 <<< (h * w)) - 1) (((2:ℤ)^w)^h + (-1)) := tr_const (cn_cast h w)
  cases eis <;> rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Pilot.ChainPX.premul, ChainUW.natStrict_eq, cond_true, cond_false] <;>
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
  · exact tr_eq (tr_mul hc tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hd tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hx tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hc tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hd tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hx tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_shl hc) hd ld) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_add (tr_shl hd) hc) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_add (tr_shl hx) hc) hd ld)
      (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_add (tr_shl hc) hd) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_shl hd) hc lc) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_add (tr_shl hx) hd) hc lc)
      (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hc tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hd tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hx tq0) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hc tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hd tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_mul hx tq1) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_shl hc) hd ld) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_add (tr_shl hd) hc) hd ld) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_shl hx) hc lc) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_add (tr_shl hc) hd) hc lc) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_sub_p hp (tr_shl hd) hc lc) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
  · exact tr_eq (tr_add (tr_shl hx) hd) (by simp only [tf, cond_true, cond_false, yQ0, yQ1, yQ2, xT, enc_zlc] <;> ring)
theorem trunc_mul_and (V A ms y K : ℕ) (hy : y < 2^K) :
    ((V &&& Pilot.lowMask K) * A + ms) &&& y = (V * A + ms) &&& y := by
  rw [and_mod_of_lt hy, and_mod_of_lt (x := V * A + ms) hy]
  have e : V &&& Pilot.lowMask K = Nat.mod V (2^K) := and_lowMask V K
  rw [e]
  have hm : Nat.ModEq (2^K) (Nat.mod V (2^K) * A + ms) (V * A + ms) :=
    ((Nat.mod_modEq V (2^K)).mul_right A).add_right ms
  rw [show Nat.mod (Nat.mod V (2^K) * A + ms) (2^K) = Nat.mod (V * A + ms) (2^K) from hm]
theorem mhW_lt' (h w m : ℕ) : ChainG.mhW h w m < 2^(m * (2*h*w)) := by
  have e : ChainG.mhW h w m < 2^(2*h*w*m) := packed_lt _ _ _ (fun _ _ => patHi_lt h w)
  rw [Nat.mul_comm m (2*h*w)]
  exact e
theorem chainRt_eq {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w m3 : ℕ) (hmh : cs.mh3 < 2^(m3 * (2 * h * w)))
    (neg : Bool) (P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α) :
    Pilot.ChainPX.chainRt h cs w m3 neg P0 Wc R1 R1cT AcT Amc k =
      Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k := by
  simp only [Pilot.ChainPX.chainRt, Pilot.ChainH.chainR, ChainUW.natStrict_eq]
  rw [trunc_mul_and _ _ _ _ _ hmh]
end CutSound.ChainPXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
theorem bit_and3 (a b c : ℕ) : (a &&& b) &&& (b &&& c) = (a &&& b) &&& c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and] <;>
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> rfl
theorem and_low_eq {Y m2 m3 K : ℕ} (h23 : m2 &&& Pilot.lowMask K = m3) :
    (Y &&& m2) &&& m3 = Nat.mod (Y &&& m2) (2^K) := by
  rw [← h23, bit_and3]
  exact and_lowMask (Y &&& m2) K
theorem and_congr_mod {x y z K : ℕ} (hz : z < 2^K) (e : Nat.mod x (2^K) = Nat.mod y (2^K)) :
    x &&& z = y &&& z := by
  have h1 : x &&& z = Nat.mod x (2^K) &&& z := and_mod_of_lt hz
  have h2 : y &&& z = Nat.mod y (2^K) &&& z := and_mod_of_lt hz
  rw [h1, h2, e]
theorem split_core {f A m3 K sb : ℕ} (hsb : sb ≤ K) (h3 : m3 < 2^K)
    (ea : f &&& m3 = Nat.mod f (2^K)) (eb : f &&& (m3 >>> sb) = Nat.mod f (2^(K - sb))) :
    ((f &&& m3) * (A &&& Pilot.lowMask sb) + ((f &&& (m3 >>> sb)) * (A >>> sb)) <<< sb) &&& m3 =
      (f * A) &&& m3 := by
  apply and_congr_mod h3
  have ec : A &&& Pilot.lowMask sb = Nat.mod A (2^sb) := and_lowMask A sb
  rw [ea, eb, ec, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hK : 2^(K - sb) * 2^sb = 2^K := by rw [← pow_add, Nat.sub_add_cancel hsb]
  have e1 : Nat.ModEq (2^K) (Nat.mod f (2^K) * Nat.mod A (2^sb)) (f * Nat.mod A (2^sb)) :=
    (Nat.mod_modEq f (2^K)).mul_right _
  have e2 : Nat.ModEq (2^K) (Nat.mod f (2^(K - sb)) * 2^sb) (f * 2^sb) := by
    have q := (Nat.mod_modEq f (2^(K - sb))).mul_right' (2^sb)
    rw [hK] at q
    exact q
  have e3 := e1.add (e2.mul_right (A / 2^sb))
  have r1 : Nat.mod f (2^(K - sb)) * 2^sb * (A / 2^sb) = Nat.mod f (2^(K - sb)) * (A / 2^sb) * 2^sb := by
    first
    | exact Nat.mul_right_comm _ _ _
    | ring
  have r2 : f * Nat.mod A (2^sb) + f * 2^sb * (A / 2^sb) = f * A := by
    have q : Nat.mod A (2^sb) + 2^sb * (A / 2^sb) = A := Nat.mod_add_div A (2^sb)
    calc f * Nat.mod A (2^sb) + f * 2^sb * (A / 2^sb) = f * (Nat.mod A (2^sb) + 2^sb * (A / 2^sb)) := by
          first
          | ring
          | rw [Nat.mul_add, Nat.mul_assoc]
      _ = f * A := by rw [q]
  rw [r1, r2] at e3
  exact e3
theorem chainGs_eq {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w m3 s P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α) (hs : s ≤ m3) (h3 : cu.mh3 < 2^(m3 * (2 * h * w)))
    (h23 : cu.mh2 &&& Pilot.lowMask (m3 * (2 * h * w)) = cu.mh3)
    (hsh : cu.mh3 >>> (s * (2 * h * w)) = cu.mh2 &&& Pilot.lowMask (m3 * (2 * h * w) - s * (2 * h * w))) :
    Pilot.ChainPX.chainGs h cu w m3 s P0 Wc R1 R1cT AcT Amc k =
      Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc k := by
  simp only [Pilot.ChainPX.chainGs, Pilot.ChainH.chainG, ChainUW.natStrict_eq]
  rw [split_core (Nat.mul_le_mul hs (le_refl (2 * h * w))) h3 (and_low_eq h23) (and_low_eq hsh.symm)]
theorem mh_low (h w M m : ℕ) (hm : m ≤ M) :
    ChainG.mhW h w M &&& Pilot.lowMask (m * (2 * h * w)) = ChainG.mhW h w m := by
  have e := (split_word (2*h*w) m (M - m) (fun _ => patHi h w) (fun _ _ => patHi_lt h w)).1
  rw [show m + (M - m) = M by omega] at e
  have e2 : ChainG.mhW h w M &&& Pilot.lowMask (m * (2 * h * w)) =
      Nat.mod (ChainG.mhW h w M) (2^(m * (2 * h * w))) := and_lowMask _ _
  rw [e2, Nat.mul_comm m (2 * h * w)]
  exact e
theorem mh_shr (h w M s : ℕ) (hs : s ≤ M) :
    ChainG.mhW h w M >>> (s * (2 * h * w)) = ChainG.mhW h w (M - s) := by
  have e := shr_const (2*h*w) M (M - s) (patHi h w) (patHi_lt h w) (Nat.sub_le M s)
  rw [show M - (M - s) = s by omega] at e
  exact e
theorem chainGs_eqW {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w m2 m3 s P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α) (hm2 : cu.mh2 = ChainG.mhW h w m2) (hm3 : cu.mh3 = ChainG.mhW h w m3) (o3 : m3 ≤ m2)
    (hs : s ≤ m3) :
    Pilot.ChainPX.chainGs h cu w m3 s P0 Wc R1 R1cT AcT Amc k =
      Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc k := by
  have h3 : cu.mh3 < 2^(m3 * (2 * h * w)) := by
    rw [hm3]
    exact mhW_lt' h w m3
  have h23 : cu.mh2 &&& Pilot.lowMask (m3 * (2 * h * w)) = cu.mh3 := by
    rw [hm2, hm3]
    exact mh_low h w m2 m3 o3
  have hsh : cu.mh3 >>> (s * (2 * h * w)) =
      cu.mh2 &&& Pilot.lowMask (m3 * (2 * h * w) - s * (2 * h * w)) := by
    rw [hm2, hm3, mh_shr h w m3 s hs, ← Nat.sub_mul]
    exact (mh_low h w m2 (m3 - s) (by omega)).symm
  exact chainGs_eq h cu w m3 s P0 Wc R1 R1cT AcT Amc k hs h3 h23 hsh
theorem enc_zero0 (B : ℤ) (h n : ℕ) : enc B h n (fun _ _ => 0) = 0 := by
  first
  | (unfold enc; simp only [gword_zero, mul_zero]; done)
  | (have e := enc_smul B 0 h n (fun _ _ => 0); simp only [zero_mul] at e; exact e.symm)
  | simp [enc, gword]
inductive CombRel (h w m : ℕ) : List (Bool × ℕ) → (ℕ → ℕ → ℤ) → Prop where
  | nil : CombRel h w m [] (fun _ _ => 0)
  | cons (b : Bool) {F : ℕ} {D E : ℕ → ℕ → ℤ} {ts : List (Bool × ℕ)}
      (hF : F = enc (2^w) h m (bz w D)) (hD : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D l s)
      (hE : CombRel h w m ts E) : CombRel h w m ((b, F) :: ts) (fun l s => sgv b (D l s) + E l s)
theorem comb_sum {h w m : ℕ} (hw : 0 < w) {ts : List (Bool × ℕ)} {E : ℕ → ℕ → ℤ} (H : CombRel h w m ts E) :
    (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - ((cdW h w m : ℕ) : ℤ)))).sum = enc ((2:ℤ)^w) h m E := by
  induction H with
  | nil => rw [List.map_nil, List.sum_nil, enc_zero0]
  | @cons b F D E ts hF hD _ ih =>
    subst hF
    simp only [List.map_cons, List.sum_cons]
    rw [ih, bz_sub hw hD, enc_sgv, enc_add]
theorem comb_gen {h w m p2 : ℕ} (hw : 0 < w) (hp : p2 = pW h w m) {ts : List (Bool × ℕ)} {E : ℕ → ℕ → ℤ}
    (H : CombRel h w m ts E) (X : ℕ → ℕ → ℤ) (eX : ∀ l s, X l s = E l s)
    (hX : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ X l s) :
    ((Pilot.ChainH.comb (cdW h w m) p2 true ts : ℕ) : ℤ) = enc ((2:ℤ)^w) h m X + (2:ℤ)^(2*h*w*m) := by
  refine comb_twos hw hp ts ?_ hX
  rw [comb_sum hw H]
  exact (enc_ext _ _ _ eX).symm
structure X3 where
  x0 : ℕ → ℕ → ℤ
  x1 : ℕ → ℕ → ℤ
  x2 : ℕ → ℕ → ℤ
structure Y3 where
  p0 : ℕ → ℕ → ℤ
  q0 : ℕ → ℕ → ℤ
  p1 : ℕ → ℕ → ℤ
  q1 : ℕ → ℕ → ℤ
  p2 : ℕ → ℕ → ℤ
  q2 : ℕ → ℕ → ℤ
structure TX (h w m a b c n : ℕ) (X : X3) : Prop where
  t0 : TR h w m a (enc ((2:ℤ)^w) h n X.x0)
  t1 : TR h w m b (enc ((2:ℤ)^w) h n X.x1)
  t2 : TR h w m c (enc ((2:ℤ)^w) h n X.x2)
structure TY (h w m a b c n : ℕ) (Y : Y3) : Prop where
  t0 : TR h w m a (tf h w n Y.p0 Y.q0)
  t1 : TR h w m b (tf h w n Y.p1 Y.q1)
  t2 : TR h w m c (tf h w n Y.p2 Y.q2)
theorem tx_mono {h w m m' a b c n : ℕ} {X : X3} (hm : m' ≤ m) (t : TX h w m a b c n X) :
    TX h w m' a b c n X :=
  ⟨tr_mono hm t.t0, tr_mono hm t.t1, tr_mono hm t.t2⟩
theorem ty_mono {h w m m' a b c n : ℕ} {Y : Y3} (hm : m' ≤ m) (t : TY h w m a b c n Y) :
    TY h w m' a b c n Y :=
  ⟨tr_mono hm t.t0, tr_mono hm t.t1, tr_mono hm t.t2⟩
structure KX (h w m La Lb : ℕ) (X : X3) (Y : Y3) : Prop where
  s0 : SB h w m (fpg2 h La Lb X.x0 Y.p0 Y.q0) (fpd2 h La Lb X.x0 Y.p0 Y.q0)
  s1 : SB h w m (fpg2 h La Lb X.x1 Y.p1 Y.q1) (fpd2 h La Lb X.x1 Y.p1 Y.q1)
  s2 : SB h w m (fpg2 h La Lb X.x2 Y.p2 Y.q2) (fpd2 h La Lb X.x2 Y.p2 Y.q2)
def kxR (h La Lb : ℕ) (s1 s2 : Bool) (X : X3) (Y : Y3) : ℕ → ℕ → ℤ := fun l s =>
  sgv s1 (fpd2 h La Lb X.x0 Y.p0 Y.q0 l s) - sgv s2 (fpd2 h La Lb X.x1 Y.p1 Y.q1 l s)
def kxJ (eis : Bool) (h La Lb : ℕ) (s1 s2 s3 : Bool) (X : X3) (Y : Y3) : ℕ → ℕ → ℤ :=
  kimX eis s1 s2 s3 (fpd2 h La Lb X.x0 Y.p0 Y.q0) (fpd2 h La Lb X.x1 Y.p1 Y.q1) (fpd2 h La Lb X.x2 Y.p2 Y.q2)
def prX (eis : Bool) (C D : ℕ → ℕ → ℤ) : X3 := ⟨C, D, xT eis C D⟩
def prY (eis : Bool) (t0 t1 : ℤ) (C D : ℕ → ℕ → ℤ) : Y3 :=
  ⟨C, yQ0 t0 t1 C D, D, yQ1 eis t0 t1 C D, xT eis C D, yQ2 eis t0 t1 C D⟩
theorem and_lmW_lt (h w m V : ℕ) : V &&& lmW h w m < pW h w m := by
  unfold lmW pW
  rw [← lowMask_eq, and_lowMask]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem karaX3_spec {α : Type} (eis : Bool) {h w m La Lb ms x0 x1 x2 y0 y1 y2 : ℕ} (hw : 0 < w) (hh : 0 < h)
    (s1 s2 s3 : Bool) {X : X3} {Y : Y3} (R J : ℕ → ℕ → ℤ) (eR : R = kxR h La Lb s1 s2 X Y)
    (eJ : J = kxJ eis h La Lb s1 s2 s3 X Y) (hms : Nat.mod ms (2^(2*h*w*m)) = msW h w m)
    (hx : TX h w m x0 x1 x2 La X) (hy : TY h w m y0 y1 y2 Lb Y) (S : KX h w m La Lb X Y)
    (hR : DR h w m R) (hJ : DR h w m J) (k : ℕ → ℕ → α) :
    Pilot.ChainPX.karaX eis ms (ChainG.mhW h w m) (cdW h w m) x0 x1 x2 y0 y1 y2 s1 s2 s3 k =
      k (enc (2^w) h m (bz w R)) (enc (2^w) h m (bz w J)) := by
  subst eR eJ
  exact karaX_spec eis hw hh s1 s2 s3 _ _ hms hx.t0 hx.t1 hx.t2 hy.t0 hy.t1 hy.t2 (fun l s => rfl)
    (fun l s => rfl) ⟨S.s0, S.s1, S.s2⟩ hR hJ k
theorem premul_free {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) (sh p c d : ℕ)
    (k : ℕ → ℕ → ℕ → α) :
    Pilot.ChainPX.premul eis tau sh p c d k =
      k (Pilot.ChainPX.premul eis tau sh p c d (fun a _ _ => a))
        (Pilot.ChainPX.premul eis tau sh p c d (fun _ b _ => b))
        (Pilot.ChainPX.premul eis tau sh p c d (fun _ _ x => x)) := by
  cases eis <;> rcases ht with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    simp only [Pilot.ChainPX.premul, ChainUW.natStrict_eq, cond_true, cond_false]
theorem premul_all {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1)
    {h w m L p c d : ℕ} {C D : ℕ → ℕ → ℤ} (hp : p = pW h w m)
    (hc : TR h w m c (enc ((2:ℤ)^w) h L C)) (hd : TR h w m d (enc ((2:ℤ)^w) h L D)) (lc : c < p) (ld : d < p) :
    ∃ y0 y1 y2 : ℕ, (∀ k : ℕ → ℕ → ℕ → α, Pilot.ChainPX.premul eis tau (h * w) p c d k = k y0 y1 y2) ∧
      TY h w m y0 y1 y2 L (prY eis t0 t1 C D) := by
  obtain ⟨y0, y1, y2, e, a0, a1, a2⟩ := premul_spec (α := ℕ × ℕ × ℕ) eis tau t0 t1 ht hp hc hd lc ld
    (fun a b x => (a, b, x))
  have n2 := premul_free eis tau t0 t1 ht (h * w) p c d (fun a b x => (a, b, x))
  have e' : (Pilot.ChainPX.premul eis tau (h * w) p c d (fun a _ _ => a),
      Pilot.ChainPX.premul eis tau (h * w) p c d (fun _ b _ => b),
      Pilot.ChainPX.premul eis tau (h * w) p c d (fun _ _ x => x)) = (y0, y1, y2) := n2.symm.trans e
  have e0 : Pilot.ChainPX.premul eis tau (h * w) p c d (fun a _ _ => a) = y0 := congrArg Prod.fst e'
  have e1 : Pilot.ChainPX.premul eis tau (h * w) p c d (fun _ b _ => b) = y1 :=
    congrArg (fun q => q.2.1) e'
  have e2 : Pilot.ChainPX.premul eis tau (h * w) p c d (fun _ _ x => x) = y2 :=
    congrArg (fun q => q.2.2) e'
  refine ⟨y0, y1, y2, fun k => ?_, ⟨a0, a1, a2⟩⟩
  rw [premul_free eis tau t0 t1 ht (h * w) p c d k, e0, e1, e2]
structure XIn where
  n0 : ℕ
  nr : ℕ
  nw : ℕ
  nt : ℕ
  na : ℕ
  nm : ℕ
  P : X3
  R : X3
  W : Y3
  T : Y3
  A : Y3
  M : Y3
structure XW (h w : ℕ) (m : ChainG.Len) (o : Pilot.ChainPX.XOps) (I : XIn) : Prop where
  P : TX h w m.m2 o.P0r o.P0i o.P0x I.n0 I.P
  R : TX h w m.m2 o.R1r o.R1i o.R1x I.nr I.R
  W : TY h w m.m2 o.Wr o.Wi o.Wx I.nw I.W
  T : TY h w m.m2 o.Rr o.Ri o.Rx I.nt I.T
  A : TY h w m.m4 o.Ar o.Ai o.Ax I.na I.A
  M : TY h w m.m2 o.Mr o.Mi o.Mx I.nm I.M
def xr2 (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) : ℕ → ℕ → ℤ :=
  zadd (kxR h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi) I.P I.W)
    (kxR h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri) I.R I.T)
def xi2 (eis : Bool) (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) : ℕ → ℕ → ℤ :=
  zadd (kxJ eis h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi)
      (Pilot.ChainH.sx g.P0x g.Wx) I.P I.W)
    (kxJ eis h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri)
      (Pilot.ChainH.sx g.R1x g.Rx) I.R I.T)
def cx3r (eis : Bool) (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxR h m.m2 I.nm g.Mr g.Mi (prX eis (xr2 h g I) (xi2 eis h g I)) I.M
def cx3i (eis : Bool) (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxJ eis h m.m2 I.nm g.Mr g.Mi g.Mx (prX eis (xr2 h g I) (xi2 eis h g I)) I.M
structure SOK23 (eis : Bool) (h w : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) : Prop where
  kP : KX h w m.m2 I.n0 I.nw I.P I.W
  kR : KX h w m.m2 I.nr I.nt I.R I.T
  d2r : DR h w m.m2 (xr2 h g I)
  d2i : DR h w m.m2 (xi2 eis h g I)
  k3 : KX h w m.m3 m.m2 I.nm (prX eis (xr2 h g I) (xi2 eis h g I)) I.M
  d3r : DR h w m.m3 (cx3r eis h g I m)
  d3i : DR h w m.m3 (cx3i eis h g I m)
theorem lev2X (eis : Bool) {h w m : ℕ} (hw : 0 < w) (b1 b2 b3 c1 c2 c3 : Bool) {f1 f2 f3 g1 g2 g3 : ℕ}
    {F1 F2 F3 G1 G2 G3 : ℕ → ℕ → ℤ}
    (h1 : f1 = enc (2^w) h m (bz w F1)) (h2 : f2 = enc (2^w) h m (bz w F2)) (h3 : f3 = enc (2^w) h m (bz w F3))
    (k1 : g1 = enc (2^w) h m (bz w G1)) (k2 : g2 = enc (2^w) h m (bz w G2)) (k3 : g3 = enc (2^w) h m (bz w G3))
    (l1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ F1 l s) (l2 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ F2 l s)
    (l3 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ F3 l s) (l4 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ G1 l s)
    (l5 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ G2 l s) (l6 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ G3 l s)
    (Er Ei : ℕ → ℕ → ℤ)
    (eR : ∀ l s, Er l s = (sgv b1 (F1 l s) - sgv b2 (F2 l s)) + (sgv c1 (G1 l s) - sgv c2 (G2 l s)))
    (eI : ∀ l s, Ei l s = kimX eis b1 b2 b3 F1 F2 F3 l s + kimX eis c1 c2 c3 G1 G2 G3 l s)
    (hR : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ Er l s) (hI : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ Ei l s) :
    ((Pilot.ChainH.comb (cdW h w m) (pW h w m) true [(b1, f1), (!b2, f2), (c1, g1), (!c2, g2)] : ℕ) : ℤ) =
        enc ((2:ℤ)^w) h m Er + (2:ℤ)^(2*h*w*m) ∧
      ((bif eis then Pilot.ChainH.comb (cdW h w m) (pW h w m) true [(b1, f1), (!b3, f3), (c1, g1), (!c3, g3)]
        else Pilot.ChainH.comb (cdW h w m) (pW h w m) true
          [(b3, f3), (!b1, f1), (!b2, f2), (c3, g3), (!c1, g1), (!c2, g2)] : ℕ) : ℤ) =
        enc ((2:ℤ)^w) h m Ei + (2:ℤ)^(2*h*w*m) := by
  constructor
  · exact comb_gen hw rfl (.cons b1 h1 l1 (.cons (!b2) h2 l2 (.cons c1 k1 l4 (.cons (!c2) k2 l5 .nil)))) Er
      (fun l s => by rw [eR]; simp only [sgv_not]; ring) hR
  · cases eis
    · exact comb_gen hw rfl (.cons b3 h3 l3 (.cons (!b1) h1 l1 (.cons (!b2) h2 l2
        (.cons c3 k3 l6 (.cons (!c1) k1 l4 (.cons (!c2) k2 l5 .nil)))))) Ei
        (fun l s => by rw [eI]; simp only [kimX, sgv_not, cond_false]; ring) hI
    · exact comb_gen hw rfl (.cons b1 h1 l1 (.cons (!b3) h3 l3 (.cons c1 k1 l4 (.cons (!c3) k3 l6 .nil)))) Ei
        (fun l s => by rw [eI]; simp only [kimX, sgv_not, cond_true]; ring) hI
set_option maxHeartbeats 4000000 in
theorem chainCX23_spec {α : Type} (eis : Bool) (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (cs : Pilot.ChainH.CS)
    (m : ChainG.Len) (hc : CSR h w m cs) (hx : CSX h w m cs) (o : Pilot.ChainPX.XOps) (g : Pilot.ChainPX.XSg)
    (I : XIn) (k : ℕ → ℕ → ℕ → ℕ → α) (o3 : m.m3 ≤ m.m2) (W : XW h w m o I) (S : SOK23 eis h w g I m) :
    ∃ vr2 vi2 : ℕ, ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xr2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xi2 eis h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      Pilot.ChainPX.chainCX23 eis cs o g k =
        k vr2 vi2 (enc (2^w) h m.m3 (bz w (cx3r eis h g I m))) (enc (2^w) h m.m3 (bz w (cx3i eis h g I m))) := by
  have ms2 := msW_mod (h := h) hw (le_refl m.m2)
  have F1 := fold2_signed hw hh W.P.t0 W.W.t0 S.kP.s0 ms2
  have F2 := fold2_signed hw hh W.P.t1 W.W.t1 S.kP.s1 ms2
  have F3 := fold2_signed hw hh W.P.t2 W.W.t2 S.kP.s2 ms2
  have G1 := fold2_signed hw hh W.R.t0 W.T.t0 S.kR.s0 ms2
  have G2 := fold2_signed hw hh W.R.t1 W.T.t1 S.kR.s1 ms2
  have G3 := fold2_signed hw hh W.R.t2 W.T.t2 S.kR.s2 ms2
  obtain ⟨V1, V2⟩ := lev2X eis hw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi)
    (Pilot.ChainH.sx g.P0x g.Wx) (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri)
    (Pilot.ChainH.sx g.R1x g.Rx) F1 F2 F3 G1 G2 G3 (sb_low S.kP.s0) (sb_low S.kP.s1) (sb_low S.kP.s2)
    (sb_low S.kR.s0) (sb_low S.kR.s1) (sb_low S.kR.s2) (xr2 h g I) (xi2 eis h g I) (fun l s => rfl)
    (fun l s => rfl) (fun l hl s hs => (S.d2r l hl s hs).1) (fun l hl s hs => (S.d2i l hl s hs).1)
  refine ⟨_, _, V1, V2, ?_⟩
  simp only [Pilot.ChainPX.chainCX23, ChainUW.natStrict_eq]
  simp only [hc.mh2, hc.mh3, hc.ms2, hc.p22, hc.lm2, hx.cd2, hx.cd3]
  have tvr2 := tr_of_cast V1
  have tvi2 := tr_of_cast V2
  have tvx2 := xthird_tr eis rfl tvr2 (tr_low (le_refl m.m2) tvi2) (and_lmW_lt h w m.m2 _)
  have TX3 : TX h w m.m3 _ _ _ m.m2 (prX eis (xr2 h g I) (xi2 eis h g I)) :=
    ⟨tr_mono o3 tvr2, tr_mono o3 tvi2, tr_mono o3 tvx2⟩
  exact karaX3_spec eis hw hh g.Mr g.Mi g.Mx (cx3r eis h g I m) (cx3i eis h g I m) rfl rfl (msW_mod hw o3)
    TX3 (ty_mono o3 W.M) S.k3 S.d3r S.d3i _
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
structure CSY (h w : ℕ) (m : ChainG.Len) (cs : Pilot.ChainH.CS) : Prop where
  cd4 : cs.cd4 = cdW h w m.m4
  p26 : cs.p26 = pW h w m.m6
  p27 : cs.p27 = pW h w m.m7
theorem csRaw_okY (h w : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (h4 : m.m4 ≤ m.m2) :
    CSY h w m (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) := by
  have e1 : onwR h w m.m2 = packed (2*h*w) m.m2 (fun _ => 1) := one_eq (2*h*w) m.m2 hlb
  have hC : onwR h w m.m2 * Pilot.ChainH.patCd h w = cdW h w m.m2 := by
    rw [e1, one_mul_const]
    try rfl
  refine ⟨?_, shl_pw h w m.m6, shl_pw h w m.m7⟩
  show (onwR h w m.m2 * Pilot.ChainH.patCd h w) >>> ((m.m2 - m.m4) * (2*h*w)) = cdW h w m.m4
  rw [hC]
  exact shr_const (2*h*w) m.m2 m.m4 (Pilot.ChainH.patCd h w) (patCd_lt h w hw) h4
structure CXD where
  eis : Bool
  t0 : ℤ
  t1 : ℤ
  Xr : ℕ → ℕ → ℤ
  Xi : ℕ → ℕ → ℤ
  na : ℕ
  YA : Y3
  sr : Bool
  si : Bool
  sx : Bool
def cx4r (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxR h m.m4 m.m4 true true (prX D.eis D.Xr D.Xi) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
def cx4i (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxJ D.eis h m.m4 m.m4 true true true (prX D.eis D.Xr D.Xi) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
def cx5r (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxR h m.m4 D.na D.sr D.si (prX D.eis (cx4r h D m) (cx4i h D m)) D.YA
def cx5i (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxJ D.eis h m.m4 D.na D.sr D.si D.sx (prX D.eis (cx4r h D m) (cx4i h D m)) D.YA
def cx6r (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxR h m.m6 m.m6 true true (prX D.eis (cx4r h D m) (cx4i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
def cx6i (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxJ D.eis h m.m6 m.m6 true true true (prX D.eis (cx4r h D m) (cx4i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
def cx7r (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxR h m.m7 m.m7 true true (prX D.eis (cx5r h D m) (cx5i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
def cx7i (h : ℕ) (D : CXD) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kxJ D.eis h m.m7 m.m7 true true true (prX D.eis (cx5r h D m) (cx5i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
structure SOK47 (h w : ℕ) (D : CXD) (m : ChainG.Len) : Prop where
  k4 : KX h w m.m4 m.m4 m.m4 (prX D.eis D.Xr D.Xi) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
  d4r : DR h w m.m4 (cx4r h D m)
  d4i : DR h w m.m4 (cx4i h D m)
  k5 : KX h w m.m5 m.m4 D.na (prX D.eis (cx4r h D m) (cx4i h D m)) D.YA
  d5r : DR h w m.m5 (cx5r h D m)
  d5i : DR h w m.m5 (cx5i h D m)
  k6 : KX h w m.m6 m.m6 m.m6 (prX D.eis (cx4r h D m) (cx4i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
  d6r : DR h w m.m6 (cx6r h D m)
  d6i : DR h w m.m6 (cx6i h D m)
  k7 : KX h w m.m7 m.m7 m.m7 (prX D.eis (cx5r h D m) (cx5i h D m)) (prY D.eis D.t0 D.t1 D.Xr D.Xi)
  d7r : DR h w m.m7 (cx7r h D m)
  d7i : DR h w m.m7 (cx7i h D m)
set_option maxHeartbeats 4000000 in
theorem chainCX47_spec {α : Type} (D : CXD) (tau : ℕ) (ht : TwOK D.eis tau D.t0 D.t1) (h w : ℕ) (hw : 0 < w)
    (hh : 0 < h) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hc : CSR h w m cs) (hx : CSX h w m cs)
    (hy : CSY h w m cs) (vr2 vi2 Ar Ai Ax : ℕ)
    (hr2 : ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 D.Xr + (2:ℤ)^(2*h*w*m.m2))
    (hi2 : ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 D.Xi + (2:ℤ)^(2*h*w*m.m2))
    (hA : TY h w m.m4 Ar Ai Ax D.na D.YA) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o7 : m.m7 ≤ m.m6) (o75 : m.m7 ≤ m.m5) (S : SOK47 h w D m) (k : List ℕ → α) :
    Pilot.ChainPX.chainCX47 D.eis tau h cs w vr2 vi2 Ar Ai Ax D.sr D.si D.sx k =
      k [enc (2^w) h m.m4 (bz w (cx4r h D m)), enc (2^w) h m.m4 (bz w (cx4i h D m)),
         enc (2^w) h m.m5 (bz w (cx5r h D m)), enc (2^w) h m.m5 (bz w (cx5i h D m)),
         enc (2^w) h m.m6 (bz w (cx6r h D m)), enc (2^w) h m.m6 (bz w (cx6i h D m)),
         enc (2^w) h m.m7 (bz w (cx7r h D m)), enc (2^w) h m.m7 (bz w (cx7i h D m))] := by
  simp only [Pilot.ChainPX.chainCX47, ChainUW.natStrict_eq]
  simp only [hc.lm4, hc.mh4, hc.ms2, hc.k24, hc.mh5, hc.lm6, hc.ms6, hc.mh6, hc.mh7, hc.k27, hc.lm7, hx.p24,
    hx.cd5, hx.cd6, hx.cd7, hy.cd4, hy.p26, hy.p27]
  have tv2r := tr_of_cast hr2
  have tv2i := tr_of_cast hi2
  have tv4r : TR h w m.m4 (vr2 &&& lmW h w m.m4) (enc ((2:ℤ)^w) h m.m4 D.Xr) :=
    tr_congr (tr_low o4 tv2r) (enc_trunc h w o4 _)
  have tv4i : TR h w m.m4 (vi2 &&& lmW h w m.m4) (enc ((2:ℤ)^w) h m.m4 D.Xi) :=
    tr_congr (tr_low o4 tv2i) (enc_trunc h w o4 _)
  obtain ⟨y0, y1, y2, ep4, ty4⟩ := premul_all (α := α) D.eis tau D.t0 D.t1 ht rfl tv4r tv4i
    (and_lmW_lt h w m.m4 _) (and_lmW_lt h w m.m4 _)
  rw [ep4]
  have tx4 : TX h w m.m4 _ _ _ m.m4 (prX D.eis D.Xr D.Xi) :=
    ⟨tv4r, tv4i, xthird_tr D.eis rfl tv4r tv4i (and_lmW_lt h w m.m4 _)⟩
  rw [karaX3_spec D.eis hw hh true true true (cx4r h D m) (cx4i h D m) rfl rfl (msW_mod hw o4) tx4 ty4 S.k4
    S.d4r S.d4i]
  have tw4r : TR h w m.m4 (enc (2^w) h m.m4 (bz w (cx4r h D m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (cx4r h D m)) := bias_twos hw rfl (fun l hl s hs => (S.d4r l hl s hs).1)
  have tw4i : TR h w m.m4 (enc (2^w) h m.m4 (bz w (cx4i h D m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (cx4i h D m)) := bias_twos hw rfl (fun l hl s hs => (S.d4i l hl s hs).1)
  have tw4x := xthird_tr D.eis rfl tw4r (tr_low (le_refl m.m4) tw4i) (and_lmW_lt h w m.m4 _)
  have tx5 : TX h w m.m4 _ _ _ m.m4 (prX D.eis (cx4r h D m) (cx4i h D m)) := ⟨tw4r, tw4i, tw4x⟩
  rw [karaX3_spec D.eis hw hh D.sr D.si D.sx (cx5r h D m) (cx5i h D m) rfl rfl (msW_mod hw (o5.trans o4))
    (tx_mono o5 tx5) (ty_mono o5 hA) S.k5 S.d5r S.d5i]
  have tv6r : TR h w m.m6 ((vr2 &&& lmW h w m.m4) &&& lmW h w m.m6) (enc ((2:ℤ)^w) h m.m6 D.Xr) :=
    tr_congr (tr_low o6 tv4r) (enc_trunc h w o6 _)
  have tv6i : TR h w m.m6 ((vi2 &&& lmW h w m.m4) &&& lmW h w m.m6) (enc ((2:ℤ)^w) h m.m6 D.Xi) :=
    tr_congr (tr_low o6 tv4i) (enc_trunc h w o6 _)
  obtain ⟨z0, z1, z2, ep6, ty6⟩ := premul_all (α := α) D.eis tau D.t0 D.t1 ht rfl tv6r tv6i
    (and_lmW_lt h w m.m6 _) (and_lmW_lt h w m.m6 _)
  rw [ep6]
  have tx6 : TX h w m.m6 _ _ _ m.m6 (prX D.eis (cx4r h D m) (cx4i h D m)) :=
    ⟨tr_congr (tr_low o6 tw4r) (enc_trunc h w o6 _), tr_congr (tr_low o6 tw4i) (enc_trunc h w o6 _),
     tr_congr (tr_low o6 tw4x) (enc_trunc h w o6 _)⟩
  rw [karaX3_spec D.eis hw hh true true true (cx6r h D m) (cx6i h D m) rfl rfl (msW_mod hw (le_refl m.m6)) tx6
    ty6 S.k6 S.d6r S.d6i]
  have hb5r : ∀ l < m.m7, ∀ s < h, bz w (cx5r h D m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.d5r l (by omega) s hs).1 (S.d5r l (by omega) s hs).2
  have hb5i : ∀ l < m.m7, ∀ s < h, bz w (cx5i h D m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.d5i l (by omega) s hs).1 (S.d5i l (by omega) s hs).2
  have f57r : enc (2^w) h m.m5 (bz w (cx5r h D m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (cx5r h D m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5r (fun l h1 h2 => absurd h2 (by omega))
  have f57i : enc (2^w) h m.m5 (bz w (cx5i h D m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (cx5i h D m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5i (fun l h1 h2 => absurd h2 (by omega))
  rw [f57r, f57i]
  have tx7r : TR h w m.m7 (enc (2^w) h m.m7 (bz w (cx5r h D m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (cx5r h D m)) := bias_twos hw rfl (fun l hl s hs => (S.d5r l (by omega) s hs).1)
  have tx7i : TR h w m.m7 (enc (2^w) h m.m7 (bz w (cx5i h D m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (cx5i h D m)) := bias_twos hw rfl (fun l hl s hs => (S.d5i l (by omega) s hs).1)
  have tx7x := xthird_tr D.eis rfl tx7r (tr_low (le_refl m.m7) tx7i) (and_lmW_lt h w m.m7 _)
  have tx7 : TX h w m.m7 _ _ _ m.m7 (prX D.eis (cx5r h D m) (cx5i h D m)) := ⟨tx7r, tx7i, tx7x⟩
  have tv7r : TR h w m.m7 (((vr2 &&& lmW h w m.m4) &&& lmW h w m.m6) &&& lmW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 D.Xr) := tr_congr (tr_low o7 tv6r) (enc_trunc h w o7 _)
  have tv7i : TR h w m.m7 (((vi2 &&& lmW h w m.m4) &&& lmW h w m.m6) &&& lmW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 D.Xi) := tr_congr (tr_low o7 tv6i) (enc_trunc h w o7 _)
  obtain ⟨u0, u1, u2, ep7, ty7⟩ := premul_all (α := α) D.eis tau D.t0 D.t1 ht rfl tv7r tv7i
    (and_lmW_lt h w m.m7 _) (and_lmW_lt h w m.m7 _)
  rw [ep7]
  exact karaX3_spec D.eis hw hh true true true (cx7r h D m) (cx7i h D m) rfl rfl (msW_mod hw o7) tx7 ty7
    S.k7 S.d7r S.d7i _
def cxd (eis : Bool) (t0 t1 : ℤ) (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) : CXD :=
  ⟨eis, t0, t1, xr2 h g I, xi2 eis h g I, I.na, I.A, g.Ar, g.Ai, g.Ax⟩
structure SOKCX (eis : Bool) (t0 t1 : ℤ) (h w : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) : Prop where
  s23 : SOK23 eis h w g I m
  s47 : SOK47 h w (cxd eis t0 t1 h g I) m
theorem chainCX_spec {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (hw : 0 < w) (hh : 0 < h) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hc : CSR h w m cs) (hx : CSX h w m cs)
    (hy : CSY h w m cs) (o : Pilot.ChainPX.XOps) (g : Pilot.ChainPX.XSg) (I : XIn) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m o I) (S : SOKCX eis t0 t1 h w g I m) :
    ∃ vr2 vi2 : ℕ, ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xr2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xi2 eis h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      Pilot.ChainPX.chainCX eis tau h cs w o g k =
        k [vr2, vi2, enc (2^w) h m.m3 (bz w (cx3r eis h g I m)), enc (2^w) h m.m3 (bz w (cx3i eis h g I m)),
           enc (2^w) h m.m4 (bz w (cx4r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m4 (bz w (cx4i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m5 (bz w (cx5r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m5 (bz w (cx5i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m6 (bz w (cx6r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m6 (bz w (cx6i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m7 (bz w (cx7r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m7 (bz w (cx7i h (cxd eis t0 t1 h g I) m))] := by
  obtain ⟨vr2, vi2, e1, e2, E23⟩ := chainCX23_spec (α := α) eis h w hw hh cs m hc hx o g I
    (fun vr2 vi2 re3 im3 => Pilot.ChainPX.chainCX47 eis tau h cs w vr2 vi2 o.Ar o.Ai o.Ax g.Ar g.Ai g.Ax
      fun r => k ([vr2, vi2, re3, im3] ++ r)) o3 W S.s23
  refine ⟨vr2, vi2, e1, e2, ?_⟩
  show Pilot.ChainPX.chainCX23 eis cs o g (fun vr2 vi2 re3 im3 => Pilot.ChainPX.chainCX47 eis tau h cs w vr2 vi2
    o.Ar o.Ai o.Ax g.Ar g.Ai g.Ax fun r => k ([vr2, vi2, re3, im3] ++ r)) = _
  rw [E23]
  exact chainCX47_spec (cxd eis t0 t1 h g I) tau ht h w hw hh cs m hc hx hy vr2 vi2 o.Ar o.Ai o.Ax e1 e2 W.A
    o4 o5 o6 o7 o75 S.s47 _
theorem chainCX_cst {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (o : Pilot.ChainPX.XOps)
    (g : Pilot.ChainPX.XSg) (I : XIn) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m o I) (S : SOKCX eis t0 t1 h w g I m) :
    ∃ vr2 vi2 : ℕ, ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xr2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (xi2 eis h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (fun cs => Pilot.ChainPX.chainCX eis tau h cs w o g k) =
        k [vr2, vi2, enc (2^w) h m.m3 (bz w (cx3r eis h g I m)), enc (2^w) h m.m3 (bz w (cx3i eis h g I m)),
           enc (2^w) h m.m4 (bz w (cx4r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m4 (bz w (cx4i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m5 (bz w (cx5r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m5 (bz w (cx5i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m6 (bz w (cx6r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m6 (bz w (cx6i h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m7 (bz w (cx7r h (cxd eis t0 t1 h g I) m)),
           enc (2^w) h m.m7 (bz w (cx7i h (cxd eis t0 t1 h g I) m))] := by
  rw [cstS_spec]
  exact chainCX_spec eis tau t0 t1 ht h w hw hh _ m (csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega))
    (csRaw_okX h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) (csRaw_okY h w hw hlb m o4) o g I k
    o3 o4 o5 o6 o7 o75 W S
structure TRep (h w m V : ℕ) (X : ℕ → ℕ → ℤ) : Prop where
  tw : ((V : ℕ) : ℤ) = enc ((2:ℤ)^w) h m X + (2:ℤ)^(2*h*w*m)
  dr : DR h w m X
structure BRep (h w m V : ℕ) (X : ℕ → ℕ → ℤ) : Prop where
  word : V = enc (2^w) h m (bz w X)
  dr : DR h w m X
theorem chainCX_rep {α : Type} (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (o : Pilot.ChainPX.XOps)
    (g : Pilot.ChainPX.XSg) (I : XIn) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m o I) (S : SOKCX eis t0 t1 h w g I m) :
    ∃ v2r v2i v3r v3i v4r v4i v5r v5i v6r v6i v7r v7i : ℕ,
      Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (fun cs => Pilot.ChainPX.chainCX eis tau h cs w o g k) =
        k [v2r, v2i, v3r, v3i, v4r, v4i, v5r, v5i, v6r, v6i, v7r, v7i] ∧
      TRep h w m.m2 v2r (xr2 h g I) ∧ TRep h w m.m2 v2i (xi2 eis h g I) ∧
      BRep h w m.m3 v3r (cx3r eis h g I m) ∧ BRep h w m.m3 v3i (cx3i eis h g I m) ∧
      BRep h w m.m4 v4r (cx4r h (cxd eis t0 t1 h g I) m) ∧ BRep h w m.m4 v4i (cx4i h (cxd eis t0 t1 h g I) m) ∧
      BRep h w m.m5 v5r (cx5r h (cxd eis t0 t1 h g I) m) ∧ BRep h w m.m5 v5i (cx5i h (cxd eis t0 t1 h g I) m) ∧
      BRep h w m.m6 v6r (cx6r h (cxd eis t0 t1 h g I) m) ∧ BRep h w m.m6 v6i (cx6i h (cxd eis t0 t1 h g I) m) ∧
      BRep h w m.m7 v7r (cx7r h (cxd eis t0 t1 h g I) m) ∧ BRep h w m.m7 v7i (cx7i h (cxd eis t0 t1 h g I) m) := by
  obtain ⟨vr2, vi2, e1, e2, E⟩ := chainCX_cst eis tau t0 t1 ht h w hw hh hlb m o g I k o3 o4 o5 o6 o7 o75 W S
  exact ⟨vr2, vi2, _, _, _, _, _, _, _, _, _, _, E, ⟨e1, S.s23.d2r⟩, ⟨e2, S.s23.d2i⟩, ⟨rfl, S.s23.d3r⟩,
    ⟨rfl, S.s23.d3i⟩, ⟨rfl, S.s47.d4r⟩, ⟨rfl, S.s47.d4i⟩, ⟨rfl, S.s47.d5r⟩, ⟨rfl, S.s47.d5i⟩,
    ⟨rfl, S.s47.d6r⟩, ⟨rfl, S.s47.d6i⟩, ⟨rfl, S.s47.d7r⟩, ⟨rfl, S.s47.d7i⟩⟩
theorem kx_eis (h La Lb : ℕ) (t0 t1 : ℤ) (A B C D : ℕ → ℕ → ℤ) (l s : ℕ) :
    kxR h La Lb true true (prX true A B) (prY true t0 t1 C D) l s =
        fdat2 h (eRe h La Lb A B C D) (zlc t0 (eRe h La Lb A B C D) (-t1) (eIm h La Lb A B C D)) l s ∧
      kxJ true h La Lb true true true (prX true A B) (prY true t0 t1 C D) l s =
        fdat2 h (eIm h La Lb A B C D) (zlc t1 (eRe h La Lb A B C D) (t0 - t1) (eIm h La Lb A B C D)) l s :=
  ⟨eis_re h La Lb t0 t1 A B C D l s, eis_im h La Lb t0 t1 A B C D l s⟩
theorem kx_gauss (h La Lb : ℕ) (t0 t1 : ℤ) (A B C D : ℕ → ℕ → ℤ) (l s : ℕ) :
    kxR h La Lb true true (prX false A B) (prY false t0 t1 C D) l s =
        fdat2 h (gRe h La Lb A B C D) (zlc t0 (gRe h La Lb A B C D) (-t1) (gIm h La Lb A B C D)) l s ∧
      kxJ false h La Lb true true true (prX false A B) (prY false t0 t1 C D) l s =
        fdat2 h (gIm h La Lb A B C D) (zlc t1 (gRe h La Lb A B C D) t0 (gIm h La Lb A B C D)) l s :=
  ⟨gauss_re h La Lb t0 t1 A B C D l s, gauss_im h La Lb t0 t1 A B C D l s⟩
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
theorem fd_sub2 (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h La Lb (ChainC.zsub a b) (ChainC.zsub c d) l s =
      ChainC.fpd h La Lb a c l s - ChainC.fpd h La Lb a d l s - ChainC.fpd h La Lb b c l s +
        ChainC.fpd h La Lb b d l s := by
  show fdat h (ucv h La Lb (ChainC.zsub a b) (ChainC.zsub c d)) l s = _
  rw [GaussG.ucv_sub_l, GaussG.ucv_sub_r, GaussG.ucv_sub_r]
  simp only [ChainC.fpd, fdat, ChainC.zsub]
  split_ifs <;> ring
theorem kx_rmul {h La Lb : ℕ} {s1 s2 s3 : Bool} {X : X3} {Y : Y3} {Xr Xi Yr Yi : ℕ → ℕ → ℤ} {l s : ℕ}
    (e0 : sgv s1 (fpd2 h La Lb X.x0 Y.p0 Y.q0 l s) = ChainC.fpd h La Lb Xr Yr l s)
    (e1 : sgv s2 (fpd2 h La Lb X.x1 Y.p1 Y.q1 l s) = ChainC.fpd h La Lb Xi Yi l s)
    (e2 : sgv s3 (fpd2 h La Lb X.x2 Y.p2 Y.q2 l s) =
      ChainC.fpd h La Lb (ChainC.zsub Xr Xi) (ChainC.zsub Yr Yi) l s) :
    kxR h La Lb s1 s2 X Y l s = ChainLinkCG.rmul h La Lb 1 0 (-1) Xr Xi Yr Yi l s ∧
      kxJ true h La Lb s1 s2 s3 X Y l s = ChainLinkCG.rmul h La Lb 0 1 (-1) Xr Xi Yr Yi l s := by
  have k := fd_sub2 h La Lb Xr Xi Yr Yi l s
  constructor
  · show sgv s1 (fpd2 h La Lb X.x0 Y.p0 Y.q0 l s) - sgv s2 (fpd2 h La Lb X.x1 Y.p1 Y.q1 l s) = _
    rw [e0, e1]
    simp only [ChainLinkCG.rmul, ChainC.fpd]
    ring
  · show sgv s1 (fpd2 h La Lb X.x0 Y.p0 Y.q0 l s) - sgv s3 (fpd2 h La Lb X.x2 Y.p2 Y.q2 l s) = _
    rw [e0, e2, k]
    simp only [ChainLinkCG.rmul, ChainC.fpd]
    ring
theorem sv_both {h La Lb : ℕ} {a b : Bool} {x p q X Y : ℕ → ℕ → ℤ} (hq : q = p) (hx : GaussG.zsv a x = X)
    (hy : GaussG.zsv b p = Y) (l s : ℕ) :
    sgv (Pilot.ChainH.sx a b) (fpd2 h La Lb x p q l s) = ChainC.fpd h La Lb X Y l s := by
  rw [hq, fpd2_self, SokC.fpd_sv, hx, hy]
theorem sv_right {h La Lb : ℕ} {b : Bool} {x p q Y : ℕ → ℕ → ℤ} (hq : q = p) (hy : GaussG.zsv b p = Y)
    (l s : ℕ) : sgv b (fpd2 h La Lb x p q l s) = ChainC.fpd h La Lb x Y l s := by
  rw [hq, fpd2_self, SokC.fpd_sv_r, hy]
theorem xT_true (A B : ℕ → ℕ → ℤ) : xT true A B = ChainC.zsub A B := by
  funext l s
  simp only [xT, cond_true, zlc, ChainC.zsub] <;> ring
theorem yq_one (C D : ℕ → ℕ → ℤ) :
    yQ0 1 0 C D = C ∧ yQ1 true 1 0 C D = D ∧ yQ2 true 1 0 C D = ChainC.zsub C D := by
  refine ⟨?_, ?_, ?_⟩ <;> funext l s <;> simp only [yQ0, yQ1, yQ2, cond_true, zlc, ChainC.zsub] <;> ring
theorem kx_pr1 (h La Lb : ℕ) (A B C D : ℕ → ℕ → ℤ) (l s : ℕ) :
    kxR h La Lb true true (prX true A B) (prY true 1 0 C D) l s =
        ChainLinkCG.rmul h La Lb 1 0 (-1) A B C D l s ∧
      kxJ true h La Lb true true true (prX true A B) (prY true 1 0 C D) l s =
        ChainLinkCG.rmul h La Lb 0 1 (-1) A B C D l s := by
  obtain ⟨q0, q1, q2⟩ := yq_one C D
  apply kx_rmul
  · show sgv true (fpd2 h La Lb A C (yQ0 1 0 C D) l s) = _
    rw [q0, fpd2_self, sgv_true]
  · show sgv true (fpd2 h La Lb B D (yQ1 true 1 0 C D) l s) = _
    rw [q1, fpd2_self, sgv_true]
  · show sgv true (fpd2 h La Lb (xT true A B) (xT true C D) (yQ2 true 1 0 C D) l s) = _
    rw [q2, xT_true A B, xT_true C D, fpd2_self, sgv_true]
theorem kx_svr {h La Lb : ℕ} {s1 s2 s3 : Bool} {A B : ℕ → ℕ → ℤ} {Y : Y3} {Yr Yi : ℕ → ℕ → ℤ}
    (hq : Y.q0 = Y.p0 ∧ Y.q1 = Y.p1 ∧ Y.q2 = Y.p2) (e0 : GaussG.zsv s1 Y.p0 = Yr)
    (e1 : GaussG.zsv s2 Y.p1 = Yi) (e2 : GaussG.zsv s3 Y.p2 = ChainC.zsub Yr Yi) (l s : ℕ) :
    kxR h La Lb s1 s2 (prX true A B) Y l s = ChainLinkCG.rmul h La Lb 1 0 (-1) A B Yr Yi l s ∧
      kxJ true h La Lb s1 s2 s3 (prX true A B) Y l s = ChainLinkCG.rmul h La Lb 0 1 (-1) A B Yr Yi l s := by
  apply kx_rmul
  · exact sv_right hq.1 e0 l s
  · exact sv_right hq.2.1 e1 l s
  · show sgv s3 (fpd2 h La Lb (xT true A B) Y.p2 Y.q2 l s) = _
    rw [xT_true]
    exact sv_right hq.2.2 e2 l s
theorem kx_sv2 {h La Lb : ℕ} {a1 a2 a3 b1 b2 b3 : Bool} {X : X3} {Y : Y3} {Xr Xi Yr Yi : ℕ → ℕ → ℤ}
    (hq : Y.q0 = Y.p0 ∧ Y.q1 = Y.p1 ∧ Y.q2 = Y.p2)
    (x0 : GaussG.zsv a1 X.x0 = Xr) (x1 : GaussG.zsv a2 X.x1 = Xi) (x2 : GaussG.zsv a3 X.x2 = ChainC.zsub Xr Xi)
    (y0 : GaussG.zsv b1 Y.p0 = Yr) (y1 : GaussG.zsv b2 Y.p1 = Yi) (y2 : GaussG.zsv b3 Y.p2 = ChainC.zsub Yr Yi)
    (l s : ℕ) :
    kxR h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) X Y l s =
        ChainLinkCG.rmul h La Lb 1 0 (-1) Xr Xi Yr Yi l s ∧
      kxJ true h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) (Pilot.ChainH.sx a3 b3) X Y l s =
        ChainLinkCG.rmul h La Lb 0 1 (-1) Xr Xi Yr Yi l s :=
  kx_rmul (sv_both hq.1 x0 y0 l s) (sv_both hq.2.1 x1 y1 l s) (sv_both hq.2.2 x2 y2 l s)
structure XSgE (g : Pilot.ChainPX.XSg) (I : XIn) (T : SokC.CT) : Prop where
  p0 : GaussG.zsv g.P0r I.P.x0 = T.P0re
  p1 : GaussG.zsv g.P0i I.P.x1 = T.P0im
  p2 : GaussG.zsv g.P0x I.P.x2 = ChainC.zsub T.P0re T.P0im
  r0 : GaussG.zsv g.R1r I.R.x0 = T.R1re
  r1 : GaussG.zsv g.R1i I.R.x1 = T.R1im
  r2 : GaussG.zsv g.R1x I.R.x2 = ChainC.zsub T.R1re T.R1im
  w0 : GaussG.zsv g.Wr I.W.p0 = T.Wre
  w1 : GaussG.zsv g.Wi I.W.p1 = T.Wim
  w2 : GaussG.zsv g.Wx I.W.p2 = ChainC.zsub T.Wre T.Wim
  t0 : GaussG.zsv g.Rr I.T.p0 = lsh T.R1re
  t1 : GaussG.zsv g.Ri I.T.p1 = lsh T.R1im
  t2 : GaussG.zsv g.Rx I.T.p2 = lsh (ChainC.zsub T.R1re T.R1im)
  a0 : GaussG.zsv g.Ar I.A.p0 = lsh T.Are
  a1 : GaussG.zsv g.Ai I.A.p1 = lsh T.Aim
  a2 : GaussG.zsv g.Ax I.A.p2 = lsh (ChainC.zsub T.Are T.Aim)
  m0 : GaussG.zsv g.Mr I.M.p0 = T.Amre
  m1 : GaussG.zsv g.Mi I.M.p1 = T.Amim
  m2 : GaussG.zsv g.Mx I.M.p2 = ChainC.zsub T.Amre T.Amim
  qw : I.W.q0 = I.W.p0 ∧ I.W.q1 = I.W.p1 ∧ I.W.q2 = I.W.p2
  qt : I.T.q0 = I.T.p0 ∧ I.T.q1 = I.T.p1 ∧ I.T.q2 = I.T.p2
  qa : I.A.q0 = I.A.p0 ∧ I.A.q1 = I.A.p1 ∧ I.A.q2 = I.A.p2
  qm : I.M.q0 = I.M.p0 ∧ I.M.q1 = I.M.p1 ∧ I.M.q2 = I.M.p2
def cxLev (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) : ChainLinkCG.PLev :=
  ⟨xr2 h g I, cx3r true h g I m, cx4r h (cxd true 1 0 h g I) m, cx5r h (cxd true 1 0 h g I) m,
    cx6r h (cxd true 1 0 h g I) m, cx7r h (cxd true 1 0 h g I) m, xi2 true h g I, cx3i true h g I m,
    cx4i h (cxd true 1 0 h g I) m, cx5i h (cxd true 1 0 h g I) m, cx6i h (cxd true 1 0 h g I) m,
    cx7i h (cxd true 1 0 h g I) m⟩
theorem eis_achain (h : ℕ) {g : Pilot.ChainPX.XSg} {I : XIn} {T : SokC.CT} (Sg : XSgE g I T) (m : ChainG.Len)
    (na : ℕ) (hnt : I.nt = 1 + I.nr) (hna : I.na = 1 + na) :
    ChainLinkCG.AChain h (-1) (-1) I.n0 I.nw I.nr na I.nm m T (cxLev h g I m) := by
  have t2' : GaussG.zsv g.Rx I.T.p2 = ChainC.zsub (lsh T.R1re) (lsh T.R1im) := Sg.t2.trans (SokC.lsh_sub _ _)
  have a2' : GaussG.zsv g.Ax I.A.p2 = ChainC.zsub (lsh T.Are) (lsh T.Aim) := Sg.a2.trans (SokC.lsh_sub _ _)
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · show kxR h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi) I.P I.W l s +
        kxR h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri) I.R I.T l s = _
    rw [hnt, (kx_sv2 Sg.qw Sg.p0 Sg.p1 Sg.p2 Sg.w0 Sg.w1 Sg.w2 l s).1,
      (kx_sv2 Sg.qt Sg.r0 Sg.r1 Sg.r2 Sg.t0 Sg.t1 t2' l s).1]
  · show kxJ true h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi)
        (Pilot.ChainH.sx g.P0x g.Wx) I.P I.W l s +
        kxJ true h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri)
          (Pilot.ChainH.sx g.R1x g.Rx) I.R I.T l s = _
    rw [hnt, (kx_sv2 Sg.qw Sg.p0 Sg.p1 Sg.p2 Sg.w0 Sg.w1 Sg.w2 l s).2,
      (kx_sv2 Sg.qt Sg.r0 Sg.r1 Sg.r2 Sg.t0 Sg.t1 t2' l s).2]
  · exact (kx_svr Sg.qm Sg.m0 Sg.m1 Sg.m2 l s).1
  · exact (kx_svr Sg.qm Sg.m0 Sg.m1 Sg.m2 l s).2
  · exact (kx_pr1 h m.m4 m.m4 (xr2 h g I) (xi2 true h g I) (xr2 h g I) (xi2 true h g I) l s).1
  · exact (kx_pr1 h m.m4 m.m4 (xr2 h g I) (xi2 true h g I) (xr2 h g I) (xi2 true h g I) l s).2
  · show kxR h m.m4 I.na g.Ar g.Ai (prX true (cx4r h (cxd true 1 0 h g I) m) (cx4i h (cxd true 1 0 h g I) m))
        I.A l s = _
    rw [hna]
    exact (kx_svr Sg.qa Sg.a0 Sg.a1 a2' l s).1
  · show kxJ true h m.m4 I.na g.Ar g.Ai g.Ax
        (prX true (cx4r h (cxd true 1 0 h g I) m) (cx4i h (cxd true 1 0 h g I) m)) I.A l s = _
    rw [hna]
    exact (kx_svr Sg.qa Sg.a0 Sg.a1 a2' l s).2
  · exact (kx_pr1 h m.m6 m.m6 (cx4r h (cxd true 1 0 h g I) m) (cx4i h (cxd true 1 0 h g I) m) (xr2 h g I)
      (xi2 true h g I) l s).1
  · exact (kx_pr1 h m.m6 m.m6 (cx4r h (cxd true 1 0 h g I) m) (cx4i h (cxd true 1 0 h g I) m) (xr2 h g I)
      (xi2 true h g I) l s).2
  · exact (kx_pr1 h m.m7 m.m7 (cx5r h (cxd true 1 0 h g I) m) (cx5i h (cxd true 1 0 h g I) m) (xr2 h g I)
      (xi2 true h g I) l s).1
  · exact (kx_pr1 h m.m7 m.m7 (cx5r h (cxd true 1 0 h g I) m) (cx5i h (cxd true 1 0 h g I) m) (xr2 h g I)
      (xi2 true h g I) l s).2
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
def krc (eis : Bool) (t0 t1 : ℤ) : ChainLinkTA.Cf :=
  bif eis then ⟨1, 0, -1, t0, -t1, -t0 + t1⟩ else ⟨1, 0, -1, t0, -t1, -t0⟩
def kic (eis : Bool) (t0 t1 : ℤ) : ChainLinkTA.Cf :=
  bif eis then ⟨0, 1, -1, t1, t0 - t1, -t0⟩ else ⟨0, 1, 0, t1, t0, -t1⟩
theorem kx_T (eis : Bool) (h La Lb : ℕ) (t0 t1 : ℤ) (A B C D : ℕ → ℕ → ℤ) (l s : ℕ) :
    kxR h La Lb true true (prX eis A B) (prY eis t0 t1 C D) l s =
        ChainLinkT.rmulT h La Lb (krc eis t0 t1).a1 (krc eis t0 t1).a2 (krc eis t0 t1).a3 (krc eis t0 t1).b1
          (krc eis t0 t1).b2 (krc eis t0 t1).b3 A B C D l s ∧
      kxJ eis h La Lb true true true (prX eis A B) (prY eis t0 t1 C D) l s =
        ChainLinkT.rmulT h La Lb (kic eis t0 t1).a1 (kic eis t0 t1).a2 (kic eis t0 t1).a3 (kic eis t0 t1).b1
          (kic eis t0 t1).b2 (kic eis t0 t1).b3 A B C D l s := by
  cases eis <;> constructor <;>
    simp only [kxR, kxJ, kimX, prX, prY, xT, yQ0, yQ1, yQ2, krc, kic, cond_true, cond_false, sgv_true, fpd2,
      fdat2, ChainLinkT.rmulT, ucv_zlc_l, ucv_zlc_r] <;>
    split_ifs <;> ring
def xsv (b0 b1 b2 : Bool) (X : X3) : X3 := ⟨GaussG.zsv b0 X.x0, GaussG.zsv b1 X.x1, GaussG.zsv b2 X.x2⟩
def ysv (b0 b1 b2 : Bool) (Y : Y3) : Y3 :=
  ⟨GaussG.zsv b0 Y.p0, GaussG.zsv b0 Y.q0, GaussG.zsv b1 Y.p1, GaussG.zsv b1 Y.q1, GaussG.zsv b2 Y.p2,
    GaussG.zsv b2 Y.q2⟩
theorem fpd2_sv (h La Lb : ℕ) (a b : Bool) (x p q : ℕ → ℕ → ℤ) (l s : ℕ) :
    sgv (Pilot.ChainH.sx a b) (fpd2 h La Lb x p q l s) =
      fpd2 h La Lb (GaussG.zsv a x) (GaussG.zsv b p) (GaussG.zsv b q) l s := by
  unfold fpd2
  rw [GaussG.ucv_sv_l, GaussG.ucv_sv_l, GaussG.ucv_sv_r, GaussG.ucv_sv_r, SokC.sgv_sx]
  cases a <;> cases b <;> simp only [fdat2, GaussG.zsv, sgv_false, sgv_true] <;> split_ifs <;> ring
theorem kxR_sv (h La Lb : ℕ) (a1 a2 a3 b1 b2 b3 : Bool) (X : X3) (Y : Y3) (l s : ℕ) :
    kxR h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) X Y l s =
      kxR h La Lb true true (xsv a1 a2 a3 X) (ysv b1 b2 b3 Y) l s := by
  simp only [kxR, xsv, ysv, fpd2_sv, sgv_true, SokC.zsv_true]
theorem kxJ_sv (eis : Bool) (h La Lb : ℕ) (a1 a2 a3 b1 b2 b3 : Bool) (X : X3) (Y : Y3) (l s : ℕ) :
    kxJ eis h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) (Pilot.ChainH.sx a3 b3) X Y l s =
      kxJ eis h La Lb true true true (xsv a1 a2 a3 X) (ysv b1 b2 b3 Y) l s := by
  simp only [kxJ, kimX, xsv, ysv, fpd2_sv, sgv_true, SokC.zsv_true]
theorem kxR_svy (h La Lb : ℕ) (b1 b2 b3 : Bool) (X : X3) (Y : Y3) (l s : ℕ) :
    kxR h La Lb b1 b2 X Y l s = kxR h La Lb true true X (ysv b1 b2 b3 Y) l s := by
  simp only [kxR, ysv, fpd2_sv_r, sgv_true, SokC.zsv_true]
theorem kxJ_svy (eis : Bool) (h La Lb : ℕ) (b1 b2 b3 : Bool) (X : X3) (Y : Y3) (l s : ℕ) :
    kxJ eis h La Lb b1 b2 b3 X Y l s = kxJ eis h La Lb true true true X (ysv b1 b2 b3 Y) l s := by
  simp only [kxJ, kimX, ysv, fpd2_sv_r, sgv_true, SokC.zsv_true]
theorem kxT_both {eis : Bool} {t0 t1 : ℤ} {h La Lb : ℕ} {a1 a2 a3 b1 b2 b3 : Bool} {X : X3} {Y : Y3}
    {Xr Xi Yr Yi : ℕ → ℕ → ℤ} (hX : xsv a1 a2 a3 X = prX eis Xr Xi) (hY : ysv b1 b2 b3 Y = prY eis t0 t1 Yr Yi)
    (l s : ℕ) :
    kxR h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) X Y l s =
        ChainLinkT.rmulT h La Lb (krc eis t0 t1).a1 (krc eis t0 t1).a2 (krc eis t0 t1).a3 (krc eis t0 t1).b1
          (krc eis t0 t1).b2 (krc eis t0 t1).b3 Xr Xi Yr Yi l s ∧
      kxJ eis h La Lb (Pilot.ChainH.sx a1 b1) (Pilot.ChainH.sx a2 b2) (Pilot.ChainH.sx a3 b3) X Y l s =
        ChainLinkT.rmulT h La Lb (kic eis t0 t1).a1 (kic eis t0 t1).a2 (kic eis t0 t1).a3 (kic eis t0 t1).b1
          (kic eis t0 t1).b2 (kic eis t0 t1).b3 Xr Xi Yr Yi l s := by
  rw [kxR_sv h La Lb a1 a2 a3 b1 b2 b3 X Y l s, kxJ_sv eis h La Lb a1 a2 a3 b1 b2 b3 X Y l s, hX, hY]
  exact kx_T eis h La Lb t0 t1 Xr Xi Yr Yi l s
theorem kxT_right {eis : Bool} {t0 t1 : ℤ} {h La Lb : ℕ} {b1 b2 b3 : Bool} {A B : ℕ → ℕ → ℤ} {Y : Y3}
    {Yr Yi : ℕ → ℕ → ℤ} (hY : ysv b1 b2 b3 Y = prY eis t0 t1 Yr Yi) (l s : ℕ) :
    kxR h La Lb b1 b2 (prX eis A B) Y l s =
        ChainLinkT.rmulT h La Lb (krc eis t0 t1).a1 (krc eis t0 t1).a2 (krc eis t0 t1).a3 (krc eis t0 t1).b1
          (krc eis t0 t1).b2 (krc eis t0 t1).b3 A B Yr Yi l s ∧
      kxJ eis h La Lb b1 b2 b3 (prX eis A B) Y l s =
        ChainLinkT.rmulT h La Lb (kic eis t0 t1).a1 (kic eis t0 t1).a2 (kic eis t0 t1).a3 (kic eis t0 t1).b1
          (kic eis t0 t1).b2 (kic eis t0 t1).b3 A B Yr Yi l s := by
  rw [kxR_svy h La Lb b1 b2 b3 (prX eis A B) Y l s, kxJ_svy eis h La Lb b1 b2 b3 (prX eis A B) Y l s, hY]
  exact kx_T eis h La Lb t0 t1 A B Yr Yi l s
structure XSgT (eis : Bool) (t0 t1 : ℤ) (g : Pilot.ChainPX.XSg) (I : XIn) (T : SokC.CT) : Prop where
  hP : xsv g.P0r g.P0i g.P0x I.P = prX eis T.P0re T.P0im
  hR : xsv g.R1r g.R1i g.R1x I.R = prX eis T.R1re T.R1im
  hW : ysv g.Wr g.Wi g.Wx I.W = prY eis t0 t1 T.Wre T.Wim
  hT : ysv g.Rr g.Ri g.Rx I.T = prY eis t0 t1 (lsh T.R1re) (lsh T.R1im)
  hA : ysv g.Ar g.Ai g.Ax I.A = prY eis t0 t1 (lsh T.Are) (lsh T.Aim)
  hM : ysv g.Mr g.Mi g.Mx I.M = prY eis t0 t1 T.Amre T.Amim
def cxLevT (eis : Bool) (t0 t1 : ℤ) (h : ℕ) (g : Pilot.ChainPX.XSg) (I : XIn) (m : ChainG.Len) :
    ChainLinkCG.PLev :=
  ⟨xr2 h g I, cx3r eis h g I m, cx4r h (cxd eis t0 t1 h g I) m, cx5r h (cxd eis t0 t1 h g I) m,
    cx6r h (cxd eis t0 t1 h g I) m, cx7r h (cxd eis t0 t1 h g I) m, xi2 eis h g I, cx3i eis h g I m,
    cx4i h (cxd eis t0 t1 h g I) m, cx5i h (cxd eis t0 t1 h g I) m, cx6i h (cxd eis t0 t1 h g I) m,
    cx7i h (cxd eis t0 t1 h g I) m⟩
theorem atchain_cx (eis : Bool) (t0 t1 : ℤ) (h : ℕ) {g : Pilot.ChainPX.XSg} {I : XIn} {T : SokC.CT}
    (Sg : XSgT eis t0 t1 g I T) (m : ChainG.Len) (na : ℕ) (hnt : I.nt = 1 + I.nr) (hna : I.na = 1 + na) :
    ChainLinkTA.ATChain h (krc eis t0 t1) (kic eis t0 t1) I.n0 I.nw I.nr na I.nm m T (cxLevT eis t0 t1 h g I m) := by
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · show kxR h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi) I.P I.W l s +
        kxR h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri) I.R I.T l s = _
    rw [hnt, (kxT_both Sg.hP Sg.hW l s).1, (kxT_both Sg.hR Sg.hT l s).1]
  · show kxJ eis h I.n0 I.nw (Pilot.ChainH.sx g.P0r g.Wr) (Pilot.ChainH.sx g.P0i g.Wi)
        (Pilot.ChainH.sx g.P0x g.Wx) I.P I.W l s +
        kxJ eis h I.nr I.nt (Pilot.ChainH.sx g.R1r g.Rr) (Pilot.ChainH.sx g.R1i g.Ri)
          (Pilot.ChainH.sx g.R1x g.Rx) I.R I.T l s = _
    rw [hnt, (kxT_both Sg.hP Sg.hW l s).2, (kxT_both Sg.hR Sg.hT l s).2]
  · exact (kxT_right Sg.hM l s).1
  · exact (kxT_right Sg.hM l s).2
  · exact (kx_T eis h m.m4 m.m4 t0 t1 (xr2 h g I) (xi2 eis h g I) (xr2 h g I) (xi2 eis h g I) l s).1
  · exact (kx_T eis h m.m4 m.m4 t0 t1 (xr2 h g I) (xi2 eis h g I) (xr2 h g I) (xi2 eis h g I) l s).2
  · show kxR h m.m4 I.na g.Ar g.Ai (prX eis (cx4r h (cxd eis t0 t1 h g I) m) (cx4i h (cxd eis t0 t1 h g I) m))
        I.A l s = _
    rw [hna]
    exact (kxT_right Sg.hA l s).1
  · show kxJ eis h m.m4 I.na g.Ar g.Ai g.Ax
        (prX eis (cx4r h (cxd eis t0 t1 h g I) m) (cx4i h (cxd eis t0 t1 h g I) m)) I.A l s = _
    rw [hna]
    exact (kxT_right Sg.hA l s).2
  · exact (kx_T eis h m.m6 m.m6 t0 t1 (cx4r h (cxd eis t0 t1 h g I) m) (cx4i h (cxd eis t0 t1 h g I) m)
      (xr2 h g I) (xi2 eis h g I) l s).1
  · exact (kx_T eis h m.m6 m.m6 t0 t1 (cx4r h (cxd eis t0 t1 h g I) m) (cx4i h (cxd eis t0 t1 h g I) m)
      (xr2 h g I) (xi2 eis h g I) l s).2
  · exact (kx_T eis h m.m7 m.m7 t0 t1 (cx5r h (cxd eis t0 t1 h g I) m) (cx5i h (cxd eis t0 t1 h g I) m)
      (xr2 h g I) (xi2 eis h g I) l s).1
  · exact (kx_T eis h m.m7 m.m7 t0 t1 (cx5r h (cxd eis t0 t1 h g I) m) (cx5i h (cxd eis t0 t1 h g I) m)
      (xr2 h g I) (xi2 eis h g I) l s).2
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
theorem rmulT_untw (h La Lb : ℕ) (a1 a2 a3 : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkT.rmulT h La Lb a1 a2 a3 a1 a2 a3 ar ai br bi l s =
      ChainLinkCG.rmul h La Lb a1 a2 a3 ar ai br bi l s := by
  simp only [ChainLinkT.rmulT, ChainLinkCG.rmul, fdat]
  by_cases hl : 1 ≤ l
  · simp only [if_pos hl]
    ring
  · simp only [if_neg hl, mul_zero, add_zero]
theorem achain_of_atchain {h : ℕ} {p q : ℤ} {kr ki : ChainLinkTA.Cf} {n0 nw nr na nm : ℕ} {m : ChainG.Len}
    {T : SokC.CT} {X : ChainLinkCG.PLev} (C : ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T X)
    (ha1 : kr.a1 = 1) (ha2 : kr.a2 = 0) (ha3 : kr.a3 = p) (hb1 : kr.b1 = 1) (hb2 : kr.b2 = 0) (hb3 : kr.b3 = p)
    (ja1 : ki.a1 = 0) (ja2 : ki.a2 = 1) (ja3 : ki.a3 = q) (jb1 : ki.b1 = 0) (jb2 : ki.b2 = 1) (jb3 : ki.b3 = q) :
    ChainLinkCG.AChain h p q n0 nw nr na nm m T X := by
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · rw [C.r2 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw, rmulT_untw]
  · rw [C.i2 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw, rmulT_untw]
  · rw [C.r3 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw]
  · rw [C.i3 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw]
  · rw [C.r4 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw]
  · rw [C.i4 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw]
  · rw [C.r5 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw]
  · rw [C.i5 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw]
  · rw [C.r6 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw]
  · rw [C.i6 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw]
  · rw [C.r7 l s, ha1, ha2, ha3, hb1, hb2, hb3, rmulT_untw]
  · rw [C.i7 l s, ja1, ja2, ja3, jb1, jb2, jb3, rmulT_untw]
theorem gauss_achain_cx (h : ℕ) {g : Pilot.ChainPX.XSg} {I : XIn} {T : SokC.CT} (Sg : XSgT false 1 0 g I T)
    (m : ChainG.Len) (na : ℕ) (hnt : I.nt = 1 + I.nr) (hna : I.na = 1 + na) :
    ChainLinkCG.AChain h (-1) 0 I.n0 I.nw I.nr na I.nm m T (cxLevT false 1 0 h g I m) := by
  have C := atchain_cx false 1 0 h Sg m na hnt hna
  exact achain_of_atchain C rfl rfl rfl rfl (by simp only [krc, Bool.cond_false, neg_zero]) rfl
    rfl rfl rfl rfl rfl (by simp only [kic, Bool.cond_false, neg_zero])
theorem eis_achain_cx (h : ℕ) {g : Pilot.ChainPX.XSg} {I : XIn} {T : SokC.CT} (Sg : XSgT true 1 0 g I T)
    (m : ChainG.Len) (na : ℕ) (hnt : I.nt = 1 + I.nr) (hna : I.na = 1 + na) :
    ChainLinkCG.AChain h (-1) (-1) I.n0 I.nw I.nr na I.nm m T (cxLevT true 1 0 h g I m) := by
  have C := atchain_cx true 1 0 h Sg m na hnt hna
  exact achain_of_atchain C rfl rfl rfl rfl (by simp only [krc, Bool.cond_true, neg_zero]) (by
    simp only [krc, Bool.cond_true, add_zero]) rfl rfl rfl rfl (by simp only [kic, Bool.cond_true, sub_zero]) rfl
end CutSound.ChainCXS
end
end
