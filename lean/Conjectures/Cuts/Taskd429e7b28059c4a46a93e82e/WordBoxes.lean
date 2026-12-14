import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordCompute
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Records

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K14, K19 and K28 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP
namespace SplitG
theorem lt_of_shr {Y K : ℕ} (hY : Y >>> K = 0) : Y < 2^K := by
  rw [Nat.shiftRight_eq_div_pow] at hY
  by_contra hc
  have h1 : 0 < Y / 2^K := Nat.div_pos (Nat.not_lt.mp hc) (Nat.two_pow_pos K)
  rw [hY] at h1
  exact Nat.lt_irrefl 0 h1
theorem fitW_lt {K : ℕ} {vs : List ℕ} (hf : Pilot.ChainS.fitW K vs = true) : ∀ u ∈ vs, u < 2^K := by
  intro u hu
  unfold Pilot.ChainS.fitW at hf
  have h1 := List.all_eq_true.mp hf u hu
  simp only [beq_iff_eq] at h1
  exact lt_of_shr h1
theorem ok_of_ckTop {E v x : ℕ} {ok : Bool} (hT : Pilot.CheckP.ckTop E v = true)
    (hv : v = Pilot.CheckP.withChk E ok x) : ok = true := by
  unfold Pilot.CheckP.ckTop at hT
  simp only [beq_iff_eq] at hT
  cases ok with
  | true => rfl
  | false =>
    exfalso
    have e : v = x + 2^E := by
      rw [hv]
      show (bif false then x else x + (1 <<< E)) = x + 2^E
      rw [Bool.cond_false, Nat.one_shiftLeft]
    rw [Nat.shiftRight_eq_div_pow, e] at hT
    have h3 : 0 < (x + 2^E) / 2^E := Nat.div_pos (Nat.le_add_left _ _) (Nat.two_pow_pos _)
    rw [hT] at h3
    exact Nat.lt_irrefl 0 h3
theorem ok_of_recB2 {N E K v x : ℕ} {ok : Bool} {vs : List ℕ} (hT : Pilot.CheckP.ckTop N v = true)
    (hv : v = Pilot.CheckP.recB2 E K ok x vs) (hN : N = E + vs.length * K) : ok = true := by
  rw [hN] at hT
  unfold Pilot.CheckP.recB2 at hv
  exact ok_of_ckTop hT hv
theorem fldAt_shl {E K X Y : ℕ} (hX : X < 2^E) (hY : Y < 2^K) :
    Pilot.CheckP.fldAt E K (X + (Y <<< E)) = Y := by
  unfold Pilot.CheckP.fldAt Pilot.lowMask
  rw [PagesU1.shr_add_shl hX, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hY]
theorem catW_one (K Y : ℕ) : Pilot.NodesU.catW K [Y] = Y := by
  rw [PagesU1.catW_cons, PagesU1.catW_nil, Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero]
theorem fldAt_recB2 {E K X Y : ℕ} (hX : X < 2^E) (hY : Y < 2^K) :
    Pilot.CheckP.fldAt E K (Pilot.CheckP.recB2 E K true X [Y]) = Y := by
  have e : Pilot.CheckP.recB2 E K true X [Y] = X + (Y <<< E) := by
    unfold Pilot.CheckP.recB2 Pilot.CheckP.withChk
    rw [Bool.cond_true, catW_one]
  rw [e]
  exact fldAt_shl hX hY
set_option maxHeartbeats 4000000 in
theorem cstL2_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL2, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem cstL3r_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL3r, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem cstL45_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL45, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem cstL67_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  simp only [Pilot.ChainS.cstL67, ChainUW.natStrict_eq]
theorem mhW_lt (h w m : ℕ) : ChainG.mhW h w m < 2^(2 * h * w * m) :=
  Word.packed_lt (2 * h * w) m (fun _ => LayoutNat.patHi h w) (fun _ _ => LayoutNat.patHi_lt h w)
theorem chainG3x_zero {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w f2 Amc : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainG3x h cu w 0 f2 Amc k = Pilot.ChainS.chainG3 cu f2 Amc k := by
  rfl
theorem chainR3x_zero {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w f2 Amc : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainR3x h cs w 0 f2 Amc k = Pilot.ChainS.chainR3 cs f2 Amc k := by
  rfl
end SplitG

/-- An extractor puts a window and two moments into each field. Its arithmetic
may use enlarged intermediate lanes for the two smallest primes. -/
structure BoxEncoding (extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ)
    (recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  extW_lt {lb hs w nW : ℕ} (h3w : 3 * w ≤ 128) {cs Xs : List ℕ}
      (hb : ∀ j, j < cs.length → j < Xs.length → Xs.getD j 0 >>> (lb * cs.getD j 0) < 2^(lb * nW)) :
      extW lb hs w nW cs Xs < 2^((lb * nW + 256 * hs) * min cs.length Xs.length)
  fieldsX {v lb hs w nW n : ℕ} {CS L : List ℕ} (Xf : ℕ → ℕ) (h3w : 3 * w ≤ 128) (hCS : CS.length = n)
      (hL : L.length = n)
      (hv : ∀ i < n, Pilot.NodesU.fld (lb * nW + 256 * hs) i v =
        Pilot.NodesU.fld (lb * nW + 256 * hs) i (extW lb hs w nW CS L))
      (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
      ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
        Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i)
  fieldsC {v E lb hs w nW n : ℕ} {ok : Bool} {CS L : List ℕ} (Xf : ℕ → ℕ)
      (hv : v = Pilot.CheckP.withChk E ok (extW lb hs w nW CS L))
      (hT : Pilot.CheckP.ckTop E v = true) (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128)
      (hCS : CS.length = n) (hL : L.length = n)
      (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
      ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
        Pilot.NodesU.fld (lb * nW + 256 * hs) i v = recC lb hs w nW C (CS.getD i 0) (Xf i)

theorem ordinaryBoxEncoding : BoxEncoding Pilot.CheckP.extW NdRecG.recC :=
  ⟨@NdRecG.extW_lt, @NdRecG.fieldsX, @NdRecG.fieldsC⟩

namespace SplitGX
theorem extW1_ltFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {lb hs w nW c E F : ℕ} (h3w : 3 * w ≤ 128) (hF : F < 2^(lb * (c + nW)))
    (hE : (lb * nW + 256 * hs) * 1 ≤ E) : extW lb hs w nW [c] [F] < 2^E := by
  have hb : ∀ j, j < [c].length → j < [F].length → [F].getD j 0 >>> (lb * [c].getD j 0) < 2^(lb * nW) := by
    intro j hj _
    have hj1 : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show F >>> (lb * c) < 2^(lb * nW)
    exact NdRecG.shr_lt hF rfl
  have hmin : min [c].length [F].length = 1 := rfl
  have h1 := Z.extW_lt (hs := hs) h3w hb
  rw [hmin] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hE)
theorem fldAt_recB2_2 {E K X a c : ℕ} (hX : X < 2^E) (ha : a < 2^K) (hc : c < 2^K) :
    Pilot.CheckP.fldAt E K (Pilot.CheckP.recB2 E K true X [a, c]) = a ∧
      Pilot.CheckP.fldAt (E + K) K (Pilot.CheckP.recB2 E K true X [a, c]) = c := by
  have e : Pilot.CheckP.recB2 E K true X [a, c] = X + ((a + (c <<< K)) <<< E) := by
    unfold Pilot.CheckP.recB2 Pilot.CheckP.withChk
    rw [Bool.cond_true, PagesU1.catW_cons, SplitG.catW_one]
  rw [e]
  constructor
  · unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [PagesU1.shr_add_shl hX, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [Nat.shiftRight_add, PagesU1.shr_add_shl hX, PagesU1.shr_add_shl ha, Nat.one_shiftLeft,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]
set_option maxHeartbeats 4000000 in
theorem bodyR2_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (negPW : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR2 tau h w cs negPW x k =
      k ([x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u)) (Pilot.ChainS.bodyR2 tau h w cs negPW x (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyR2, Pilot.ChainS.chainR2, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyR3_cps {α : Type} (tau h w m3t : ℕ) (cs : Pilot.ChainH.CS) (sAm : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y k =
      k (Nat.ble 1 x.Am) (Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyR3, Pilot.ChainS.chainR3x, ChainUW.natStrict_eq]
  rcases Bool.eq_false_or_eq_true (m3t == 0) with hm | hm <;>
    simp only [hm, Bool.cond_true, Bool.cond_false, Pilot.ChainS.chainR3, Pilot.ChainS.chainR3t, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyR5_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR5 tau h w cs sA x y k =
      k (Nat.ble 1 x.A) (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ a _ _ => a))
        (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ _ a _ => a))
        (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyR5, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem okR2 {v N E K tau h w m2 m3 m4 m5 m6 m7 : ℕ} {negPW : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 tau h w cs negPW x
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2]) (X f2) [f2])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    [x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR2_cps tau h w _ negPW x _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (ChainCXS.band_split hok).1
set_option maxHeartbeats 4000000 in
theorem okR3 {v N E tau h w m3t m2 m3 m4 m5 m6 m7 y : ℕ} {sAm : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y
      (fun ok f3 => Pilot.CheckP.withChk E ok (X f3))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E) : Nat.ble 1 x.Am = true := by
  rw [hN] at hT
  have e1 := hv.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR3_cps tau h w m3t _ sAm x y _)
  exact SplitG.ok_of_ckTop hT e2
set_option maxHeartbeats 4000000 in
theorem okR5 {v N E K tau h w m2 m3 m4 m5 m6 m7 y : ℕ} {sA : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR5 tau h w cs sA x y
      (fun ok f5 v4l f5h => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [v4l, f5h]) (X f5) [v4l, f5h])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) : Nat.ble 1 x.A = true := by
  have e1 := hv.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR5_cps tau h w _ sA x y _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (ChainCXS.band_split hok).1
set_option maxHeartbeats 4000000 in
theorem rPos4 {x : Pilot.Check95.WR} (h2 : [x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u) = true)
    (h3 : Nat.ble 1 x.Am = true) (h45 : Nat.ble 1 x.A = true) : x.toList.all (fun u => Nat.ble 1 u) = true := by
  simp only [Pilot.Check95.WR.toList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2 ⊢
  tauto
def g2Ok (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : Bool :=
  Pilot.ChainS.bodyG2 h w b cu G (fun ok _ => ok)
def g2F (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.bodyG2 h w b cu G (fun _ a => a)
set_option maxHeartbeats 4000000 in
theorem bodyG2_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG2 h w b cu G k = k (g2Ok h w b cu G) (g2F h w b cu G) := by
  simp only [g2Ok, g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.chainG2, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyG3_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG3 h w b 0 cu G y k =
      k (Pilot.ChainS.bodyG3 h w b 0 cu G y (fun ok _ => ok)) (Pilot.ChainS.bodyG3 h w b 0 cu G y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyG3, SplitG.chainG3x_zero, Pilot.ChainS.chainG3, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyG67_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (y a c : ℕ) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyG67 h w b cu y a c k =
      k (Pilot.ChainS.bodyG67 h w b cu y a c (fun ok _ _ => ok)) (Pilot.ChainS.bodyG67 h w b cu y a c (fun _ u _ => u))
        (Pilot.ChainS.bodyG67 h w b cu y a c (fun _ _ u => u)) := by
  simp only [Pilot.ChainS.bodyG67, Pilot.ChainS.chainG67, ChainUW.natStrict_eq]

abbrev extW1_lt := @extW1_ltFor _ _ ordinaryBoxEncoding
end SplitGX
namespace SplitRecCB
set_option maxHeartbeats 4000000 in
theorem g4_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (y : ℕ) : Pilot.ChainS.bodyG4 h w b cu y (fun _ a => a) ≤ cu.mh4 := by
  simp only [Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxHeartbeats 4000000 in
theorem g5_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ) :
    Pilot.ChainS.bodyG5 h w b cu G y (fun _ a _ _ => a) ≤ cu.mh5 := by
  simp only [Pilot.ChainS.bodyG5, Pilot.ChainS.chainG5, ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxHeartbeats 4000000 in
theorem bodyG4_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (y : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG4 h w b cu y k =
      k (Pilot.ChainS.bodyG4 h w b cu y (fun ok _ => ok)) (Pilot.ChainS.bodyG4 h w b cu y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyG5_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyG5 h w b cu G y k =
      k (Pilot.ChainS.bodyG5 h w b cu G y (fun ok _ _ _ => ok)) (Pilot.ChainS.bodyG5 h w b cu G y (fun _ a _ _ => a))
        (Pilot.ChainS.bodyG5 h w b cu G y (fun _ _ a _ => a)) (Pilot.ChainS.bodyG5 h w b cu G y (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyG5, Pilot.ChainS.chainG5, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem gt_of_splitF (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR)
    (h2 : SplitGX.g2Ok h w b cu G = true)
    (h3 : Pilot.ChainS.bodyG3 h w b 0 cu G (SplitGX.g2F h w b cu G) (fun ok _ => ok) = true)
    (h4 : Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun ok _ => ok) = true)
    (h5 : Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun ok _ _ _ => ok) = true)
    (h67 : Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a))
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)) (fun ok _ _ => ok) = true)
    (hT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [BoxG.bodyGT_ok, BoxG.bodyGT_out]
  unfold Pilot.ChainS.okT at hT
  simp only [SplitGX.g2Ok, SplitGX.g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.bodyG3, Pilot.ChainS.bodyG4,
    Pilot.ChainS.bodyG5, Pilot.ChainS.bodyG67, Pilot.ChainS.chainG2, SplitG.chainG3x_zero,
    Pilot.ChainS.chainG3, Pilot.ChainS.chainG4, Pilot.ChainS.chainG5, Pilot.ChainS.chainG67,
    Pilot.ChainH.chainG, Pilot.ChainS.okG, ChainUW.natStrict_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Pilot.Check95.WR.toList] at h2 h3 h4 h5 h67 ⊢
  tauto
set_option maxHeartbeats 4000000 in
theorem gCoreFFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {xa xb xc xd xe Na Nb Nc Nd Ne E2 K2 X0 E3 E4 K4 E5 K5 E55 E6 h w b TW B t2 t3 t4 t5 t6 t7
    lb hs ww nW c4 c5 : ℕ} {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {cu : Pilot.ChainH.CU} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainS.bodyG2 h w b cu G (fun ok f2 => Pilot.CheckP.recB2 E2 K2
      (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2]))
    (hxb : xb = Pilot.ChainS.bodyG3 h w b 0 cu G (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)))
    (hxc : xc = Pilot.ChainS.bodyG4 h w b cu (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 =>
      Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4]) (extW lb hs ww nW [c4] [f4]) [f4]))
    (hxd : xd = Pilot.ChainS.bodyG5 h w b cu G (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h =>
      Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (extW lb hs ww nW [c5] [f5])
        [f4h, f5h]))
    (hxe : xe = Pilot.ChainS.bodyG67 h w b cu (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd)
      (Pilot.CheckP.fldAt E55 K5 xd) (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (ke : Pilot.CheckP.ckTop Ne xe = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (h3w : 3 * ww ≤ 128) (hX0 : X0 < 2^E2)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hNa : Na = E2 + K2) (hNb : Nb = E3) (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hNe : Ne = E6)
    (hE55 : E55 = E5 + K5)
    (hm4 : cu.mh4 < 2^(lb * (c4 + nW))) (hm5 : cu.mh5 < 2^(lb * (c5 + nW))) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [hNb] at kb
  rw [hNe] at ke
  have hxa1 : xa = Pilot.CheckP.recB2 E2 K2 (SplitGX.g2Ok h w b cu G && Pilot.ChainS.fitW K2 [SplitGX.g2F h w b cu G])
      X0 [SplitGX.g2F h w b cu G] :=
    hxa.trans (SplitGX.bodyG2_cps h w b cu G _)
  have hok2 : (SplitGX.g2Ok h w b cu G && Pilot.ChainS.fitW K2 [SplitGX.g2F h w b cu G]) = true :=
    SplitG.ok_of_recB2 ka hxa1 (by rw [hNa, List.length_singleton, Nat.one_mul])
  obtain ⟨hO2, hfit2⟩ := ChainCXS.band_split hok2
  have hY2 : SplitGX.g2F h w b cu G < 2^K2 := SplitG.fitW_lt hfit2 _ (List.mem_singleton_self _)
  have hr2 : Pilot.CheckP.fldAt E2 K2 xa = SplitGX.g2F h w b cu G := by
    rw [hxa1, hok2]
    exact SplitG.fldAt_recB2 hX0 hY2
  have hxb1 : xb = Pilot.CheckP.withChk E3 (Pilot.ChainS.bodyG3 h w b 0 cu G (SplitGX.g2F h w b cu G)
      (fun ok _ => ok)) (X3 (Pilot.ChainS.bodyG3 h w b 0 cu G (SplitGX.g2F h w b cu G) (fun _ a => a))) := by
    rw [hxb, hr2]
    exact SplitGX.bodyG3_cps h w b cu G (SplitGX.g2F h w b cu G) _
  have hO3 := SplitG.ok_of_ckTop kb hxb1
  have hxc1 : xc = Pilot.CheckP.recB2 E4 K4
      (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun ok _ => ok) &&
        Pilot.ChainS.fitW K4 [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)])
      (extW lb hs ww nW [c4] [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)])
      [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)] := by
    rw [hxc, hr2]
    exact bodyG4_cps h w b cu (SplitGX.g2F h w b cu G) _
  have hok4 := SplitG.ok_of_recB2 kc hxc1 (by rw [hNc, List.length_singleton, Nat.one_mul])
  obtain ⟨hO4, hfit4⟩ := ChainCXS.band_split hok4
  have hY4 : Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a) < 2^K4 :=
    SplitG.fitW_lt hfit4 _ (List.mem_singleton_self _)
  have hX4 : extW lb hs ww nW [c4]
      [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)] < 2^E4 :=
    SplitGX.extW1_ltFor Z h3w (lt_of_le_of_lt (g4_le h w b cu _) hm4) hE4
  have hr4 : Pilot.CheckP.fldAt E4 K4 xc = Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a) := by
    rw [hxc1, hok4]
    exact SplitG.fldAt_recB2 hX4 hY4
  have hxd1 : xd = Pilot.CheckP.recB2 E5 K5
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun ok _ _ _ => ok) &&
        Pilot.ChainS.fitW K5
          [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ a _ => a),
           Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ _ a => a)])
      (extW lb hs ww nW [c5]
        [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ a _ _ => a)])
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)] := by
    rw [hxd, hr4]
    exact bodyG5_cps h w b cu G _ _
  have hok5 := SplitG.ok_of_recB2 kd hxd1 (hNd.trans rfl)
  obtain ⟨hO5, hfit5⟩ := ChainCXS.band_split hok5
  have hw4 := SplitG.fitW_lt hfit5
    (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun _ _ a _ => a)) (by simp)
  have hw5 := SplitG.fitW_lt hfit5
    (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun _ _ _ a => a)) (by simp)
  have hX5 : extW lb hs ww nW [c5]
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ a _ _ => a)] < 2^E5 :=
    SplitGX.extW1_ltFor Z h3w (lt_of_le_of_lt (g5_le h w b cu G _) hm5) hE5
  have hxd2 : xd = Pilot.CheckP.recB2 E5 K5 true
      (extW lb hs ww nW [c5]
        [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ a _ _ => a)])
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)] := by
    rw [hxd1, hok5]
  obtain ⟨hr45, hr55⟩ := SplitGX.fldAt_recB2_2 hX5 hw4 hw5
  rw [← hxd2] at hr45 hr55
  rw [← hE55] at hr55
  have hxe1 : xe = Pilot.CheckP.withChk E6 (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a))
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)) (fun ok _ _ => ok))
      (X6 (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
        (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ _ a _ => a))
        (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ _ _ a => a)) (fun _ u _ => u))
        (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
          (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ a _ => a))
          (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ _ a => a)) (fun _ _ u => u))) := by
    rw [hxe, hr2, hr45, hr55]
    exact SplitGX.bodyG67_cps h w b cu _ _ _ _
  have hO67 := SplitG.ok_of_ckTop ke hxe1
  exact gt_of_splitF h w b TW B t2 t3 t4 t5 t6 t7 cu G T hO2 hO3 hO4 hO5 hO67 kT
set_option maxHeartbeats 4000000 in
theorem gSplitFFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {xa xb xc xd xe Na Nb Nc Nd Ne E2 K2 X0 E3 E4 K4 E5 K5 E55 E6 h w b TW B t2 t3 t4 t5 t6 t7
    m2 m3 m4 m5 m6 m7 lb hs ww nW c4 c5 : ℕ} {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b 0 cu G
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG4 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (extW lb hs ww nW [c4] [f4]) [f4])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG5 h w b cu G
      (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (extW lb hs ww nW [c5] [f5]) [f4h, f5h])))
    (hxe : xe = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (ke : Pilot.CheckP.ckTop Ne xe = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hL : lb = 2 * h * w) (h3w : 3 * ww ≤ 128) (hm4 : m4 = c4 + nW) (hm5 : m5 = c5 + nW)
    (hX0 : X0 < 2^E2)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hNa : Na = E2 + K2) (hNb : Nb = E3) (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hNe : Ne = E6)
    (hE55 : E55 = E5 + K5) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok)) = true := by
  have hm4' : (BoxG.cuW h w m2 m3 m4 m5 m6 m7).mh4 < 2^(lb * (c4 + nW)) := by
    rw [hL, ← hm4]
    exact SplitG.mhW_lt h w m4
  have hm5' : (BoxG.cuW h w m2 m3 m4 m5 m6 m7).mh5 < 2^(lb * (c5 + nW)) := by
    rw [hL, ← hm5]
    exact SplitG.mhW_lt h w m5
  have hxa' : xa = Pilot.ChainS.bodyG2 h w b (BoxG.cuW h w m2 m3 m4 m5 m6 m7) G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2]) :=
    hxa.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxb' : xb = Pilot.ChainS.bodyG3 h w b 0 (BoxG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)) :=
    hxb.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxc' : xc = Pilot.ChainS.bodyG4 h w b (BoxG.cuW h w m2 m3 m4 m5 m6 m7) (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (extW lb hs ww nW [c4] [f4]) [f4]) :=
    hxc.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxd' : xd = Pilot.ChainS.bodyG5 h w b (BoxG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E4 K4 xc)
      (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [f4h, f5h])
        (extW lb hs ww nW [c5] [f5]) [f4h, f5h]) :=
    hxd.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxe' : xe = Pilot.ChainS.bodyG67 h w b (BoxG.cuW h w m2 m3 m4 m5 m6 m7) (Pilot.CheckP.fldAt E2 K2 xa)
      (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)) :=
    hxe.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  rw [BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7]
  exact gCoreFFor Z hxa' hxb' hxc' hxd' hxe' ka kb kc kd ke kT h3w hX0 hE4 hE5 hNa hNb hNc hNd hNe hE55 hm4' hm5'

abbrev gCoreF := @gCoreFFor _ _ ordinaryBoxEncoding
abbrev gSplitF := @gSplitFFor _ _ ordinaryBoxEncoding
end SplitRecCB

end PrimeAP
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K17 and K28 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP
namespace SplitRec
theorem getD_rep (a : ℕ) : ∀ i : ℕ, (List.replicate (i + 1) a).getD i 0 = a
  | 0 => rfl
  | i + 1 => by
    show (a :: List.replicate (i + 1) a).getD (i + 1) 0 = a
    rw [List.getD_cons_succ]
    exact getD_rep a i
theorem gd0 (a : ℕ) (l : List ℕ) : (a :: l).getD 0 0 = a := rfl
theorem gd1 (a b : ℕ) (l : List ℕ) : (a :: b :: l).getD 1 0 = b := rfl
theorem fieldsBFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {v E K E3 lb hs w nW n : ℕ} {ok : Bool} {CS L vs : List ℕ} (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K vs) (extW lb hs w nW CS L) vs)
    (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + vs.length * K)
    (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128) (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    (∀ i < vs.length, Pilot.CheckP.fldAt (E + i * K) K v = vs.getD i 0) ∧
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (Pilot.CheckP.fldAt 0 E v) =
        recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hok := SplitG.ok_of_recB2 hT hv hE3
  have hvs : ∀ u ∈ vs, u < 2^K := SplitG.fitW_lt (ChainCXS.band_split hok).2
  have hb := NdRecG.hb_of hCS hL hX htop
  have hx : extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (Z.extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨-, hlow, hst, -⟩ := NdRecG.recB2_dec hv hT hE3 hx hvs
  exact ⟨hst, Z.fieldsX Xf h3w hCS hL (fun i _ => by rw [hlow]) hX htop⟩

abbrev fieldsB := @fieldsBFor _ _ ordinaryBoxEncoding
end SplitRec
namespace SplitRecC2
set_option maxHeartbeats 8000000 in
theorem bodyR2_L2 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR2 tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k =
      Pilot.ChainS.bodyR2 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k := by
  simp only [Pilot.ChainS.bodyR2, Pilot.ChainS.chainR2, Pilot.ChainS.cstL2, Pilot.ChainH.cstS,
    ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem bodyR3_L3r {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sAm : Bool)
    (x : Pilot.Check95.WR) (y : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k =
      Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k := by
  simp only [Pilot.ChainS.bodyR3, SplitG.chainR3x_zero, Pilot.ChainS.chainR3,
    Pilot.ChainS.cstL3r, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem bodyR4_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (y : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyR4 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) y k =
      Pilot.ChainS.bodyR4 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) y k := by
  simp only [Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, Pilot.ChainS.cstL45,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem bodyR5_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR5 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k =
      Pilot.ChainS.bodyR5 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k := by
  simp only [Pilot.ChainS.bodyR5, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem bodyR67_L67 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k =
      Pilot.ChainS.bodyR67 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, Pilot.ChainS.cstL67,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyR4_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (y : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyR4 tau h w cs y k = k (Pilot.ChainS.bodyR4 tau h w cs y (fun a => a)) := by
  simp only [Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, ChainUW.natStrict_eq]
set_option maxHeartbeats 4000000 in
theorem bodyR67_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w cs sA y a c k =
      k (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun u _ => u)) (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun _ u => u)) := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, ChainUW.natStrict_eq]
def obRt (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg sAm sA : Bool) (x : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F))
set_option maxHeartbeats 16000000 in
theorem rt_out (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg sAm sA : Bool)
    (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F) =
      [Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a),
       Pilot.ChainS.bodyR3 tau h w 0 cs sAm x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun _ a => a),
       Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a),
       Pilot.ChainS.bodyR5 tau h w cs sA x
         (Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a))
         (fun _ a _ _ => a),
       Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR5 tau h w cs sA x
           (Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyR5 tau h w cs sA x
           (Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ _ a => a)) (fun u _ => u),
       Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR5 tau h w cs sA x
           (Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyR5 tau h w cs sA x
           (Pilot.ChainS.bodyR4 tau h w cs (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ _ a => a)) (fun _ u => u)] := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, Pilot.CheckP.fixR, Pilot.ChainS.bodyR2,
    Pilot.ChainS.chainR2, Pilot.ChainS.bodyR3, SplitG.chainR3x_zero, Pilot.ChainS.chainR3,
    Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, Pilot.ChainS.bodyR5, Pilot.ChainS.bodyR67,
    Pilot.ChainS.chainR67, Pilot.ChainS.flipR, ChainUW.natStrict_eq]
set_option maxHeartbeats 16000000 in
theorem recRFFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {v2 vx v3 v4 v5 v67 N2 Nx N3 N4 N5 N67 E2 K2 X0 Ex E3 E4 K4 E5 K5 E55 E67
    tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {Cx C3 C4 C5 C67 CS6 : List ℕ} {neg sAm sA : Bool}
    {x : Pilot.Check95.WR}
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 tau h w cs neg x
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hx : vx = Pilot.CheckP.withChk Ex true (extW lb hs ww nW Cx [Pilot.CheckP.fldAt E2 K2 v2]))
    (h3 : v3 = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 tau h w 0 cs sAm x
      (Pilot.CheckP.fldAt E2 K2 v2) (fun ok f3 => Pilot.CheckP.withChk E3 ok (extW lb hs ww nW C3 [f3]))))
    (h4 : v4 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR4 tau h w cs
      (Pilot.CheckP.fldAt E2 K2 v2) (fun f4 => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [f4])
        (extW lb hs ww nW C4 [f4]) [f4])))
    (h5 : v5 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR5 tau h w cs sA x
      (Pilot.CheckP.fldAt E4 K4 v4) (fun ok f5 v4l f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [v4l, f5h]) (extW lb hs ww nW C5 [f5]) [v4l, f5h])))
    (h67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR67 tau h w cs sA
      (Pilot.CheckP.fldAt E2 K2 v2) (Pilot.CheckP.fldAt E5 K5 v5) (Pilot.CheckP.fldAt E55 K5 v5)
      (fun f6 f7 => Pilot.CheckP.withChk E67 true (extW lb hs ww nW C67 [f6, f7]))))
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (kx : Pilot.CheckP.ckTop Nx vx = true)
    (k3 : Pilot.CheckP.ckTop N3 v3 = true) (k4 : Pilot.CheckP.ckTop N4 v4 = true)
    (k5 : Pilot.CheckP.ckTop N5 v5 = true) (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (n2 : N2 = E2 + K2) (x0 : X0 < 2^E2) (nx : Nx = Ex) (n3 : N3 = E3)
    (n4 : N4 = E4 + K4) (n5 : N5 = E5 + 2 * K5) (e55 : E55 = E5 + K5) (n67 : N67 = E67) (h3w : 3 * ww ≤ 128)
    (hEx : (lb * nW + 256 * hs) * 1 ≤ Ex) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hE67 : (lb * nW + 256 * hs) * 2 ≤ E67)
    (hCx : Cx = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC4 : C4 = [CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, Cx.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 vx =
      recC lb hs ww nW C (Cx.getD 0 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      recC lb hs ww nW C (C3.getD 0 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 1 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4) =
      recC lb hs ww nW C (C4.getD 0 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 2 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5) =
      recC lb hs ww nW C (C5.getD 0 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      recC lb hs ww nW C (C67.getD 0 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      recC lb hs ww nW C (C67.getD 1 0) ((obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 5 0)) := by
  subst hCx hC3 hC4 hC5 hC67
  have hOB : obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x
      (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).trans (rt_out tau h w _ neg sAm sA x)
  have e2 := ((h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR2_L2 tau h w m2 m3 m4 m5 m6 m7 neg x _)).trans (SplitGX.bodyR2_cps tau h w _ neg x _)
  have ok2 := SplitG.ok_of_recB2 k2 e2 (by rw [n2, List.length_singleton, Nat.one_mul])
  have hY2 := SplitG.fitW_lt (ChainCXS.band_split ok2).2 _ (List.mem_singleton_self _)
  have r2 : Pilot.CheckP.fldAt E2 K2 v2 = Pilot.ChainS.bodyR2 tau h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x (fun _ a => a) := by
    rw [e2, ok2]
    exact SplitG.fldAt_recB2 x0 hY2
  rw [r2] at hx h3 h4 h67
  have fx := Z.fieldsC (fun i => (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0) hx
    (by rw [← nx]; exact kx) hEx h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have e3 := ((h3.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR3_L3r tau h w m2 m3 m4 m5 m6 m7 sAm x _ _)).trans (SplitGX.bodyR3_cps tau h w 0 _ sAm x _ _)
  have f3 := Z.fieldsC (fun i => (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 1) 0) e3
    (by rw [← n3]; exact k3) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have e4 := ((h4.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR4_L45 tau h w m2 m3 m4 m5 m6 m7 _ _)).trans (bodyR4_cps tau h w _ _ _)
  obtain ⟨rb4, f4⟩ := SplitRec.fieldsBFor Z (fun i => (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 2) 0) e4 k4
    (by rw [n4, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 2 (by norm_num))
  have r4 := rb4 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [r4] at h5
  have e5 := ((h5.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR5_L45 tau h w m2 m3 m4 m5 m6 m7 sA x _ _)).trans (SplitGX.bodyR5_cps tau h w _ sA x _ _)
  obtain ⟨rb5, f5⟩ := SplitRec.fieldsBFor Z (fun i => (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 3) 0) e5 k5
    (n5.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 3 (by norm_num))
  have r50 := rb5 0 (by norm_num : 0 < 2)
  have r51 := rb5 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r50
  rw [Nat.one_mul, ← e55, SplitRec.gd1] at r51
  rw [r50, r51] at h67
  have e67 := ((h67.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR67_L67 tau h w m2 m3 m4 m5 m6 m7 sA _ _ _ _)).trans (bodyR67_cps tau h w _ sA _ _ _ _)
  have f67 := Z.fieldsC (fun i => (obRt tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 4) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨fx 0 (by norm_num), f3 0 (by norm_num), f4 0 (by norm_num), f5 0 (by norm_num), f67 0 (by norm_num),
    f67 1 (by norm_num)⟩
def obGs (h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 : ℕ) (G T : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F))
set_option maxHeartbeats 16000000 in
theorem gs_out (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU)
    (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      [SplitGX.g2F h w b cu G,
       Pilot.ChainS.bodyG3 h w b 0 cu G (SplitGX.g2F h w b cu G) (fun _ a => a),
       Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
         (fun _ a _ _ => a),
       Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ _ a => a)) (fun _ u _ => u),
       Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ _ a => a)) (fun _ _ u => u)] := by
  rw [BoxG.bodyGT_out]
  simp only [SplitGX.g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.chainG2, Pilot.ChainS.bodyG3, SplitG.chainG3x_zero,
    Pilot.ChainS.chainG3, Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, Pilot.ChainS.bodyG5,
    Pilot.ChainS.chainG5, Pilot.ChainS.bodyG67, Pilot.ChainS.chainG67, Pilot.ChainH.chainG, ChainUW.natStrict_eq]
set_option maxHeartbeats 16000000 in
theorem recGFFor
    {extW : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ}
    {recC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (Z : BoxEncoding extW recC) {xa xx xb xc xd xe Na Nx Nb Nc Nd Ne E2 K2 X0 Ex E3 E4 K4 E5 K5 E55 E6 h w b TW B t2 t3 t4 t5 t6 t7
    m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {Cx C3 C4 C5 C67 CS6 : List ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hxx : xx = Pilot.CheckP.withChk Ex true (extW lb hs ww nW Cx [Pilot.CheckP.fldAt E2 K2 xa]))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b 0 cu G
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (extW lb hs ww nW C3 [f3]))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG4 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (extW lb hs ww nW C4 [f4]) [f4])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG5 h w b cu G
      (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (extW lb hs ww nW C5 [f5]) [f4h, f5h])))
    (hxe : xe = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (extW lb hs ww nW C67 [f6, f7]))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kx : Pilot.CheckP.ckTop Nx xx = true)
    (kb : Pilot.CheckP.ckTop Nb xb = true) (kc : Pilot.CheckP.ckTop Nc xc = true)
    (kd : Pilot.CheckP.ckTop Nd xd = true) (ke : Pilot.CheckP.ckTop Ne xe = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hNa : Na = E2 + K2) (hX0 : X0 < 2^E2) (hNx : Nx = Ex) (hNb : Nb = E3)
    (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hE55 : E55 = E5 + K5) (hNe : Ne = E6) (h3w : 3 * ww ≤ 128)
    (hEx : (lb * nW + 256 * hs) * 1 ≤ Ex) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hE6 : (lb * nW + 256 * hs) * 2 ≤ E6)
    (hCx : Cx = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC4 : C4 = [CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, Cx.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xx =
      recC lb hs ww nW C (Cx.getD 0 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xb =
      recC lb hs ww nW C (C3.getD 0 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 1 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 xc) =
      recC lb hs ww nW C (C4.getD 0 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 2 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 xd) =
      recC lb hs ww nW C (C5.getD 0 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xe =
      recC lb hs ww nW C (C67.getD 0 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 xe =
      recC lb hs ww nW C (C67.getD 1 0) ((obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 5 0)) := by
  subst hCx hC3 hC4 hC5 hC67
  have hOB : obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T = _ :=
    (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu
      G T (fun _ F => F)) h3 h4 h5 h6 h7).trans (gs_out h w b TW B t2 t3 t4 t5 t6 t7 _ G T)
  have ea := (hxa.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG2_cps h w b _ G _)
  have ok2 := SplitG.ok_of_recB2 ka ea (by rw [hNa, List.length_singleton, Nat.one_mul])
  have hY2 := SplitG.fitW_lt (ChainCXS.band_split ok2).2 _ (List.mem_singleton_self _)
  have r2 : Pilot.CheckP.fldAt E2 K2 xa = SplitGX.g2F h w b (BoxG.cuW h w m2 m3 m4 m5 m6 m7) G := by
    rw [ea, ok2]
    exact SplitG.fldAt_recB2 hX0 hY2
  rw [r2] at hxx hxb hxc hxe
  have fx := Z.fieldsC (fun i => (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD i 0) hxx
    (by rw [← hNx]; exact kx) hEx h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have eb := (hxb.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG3_cps h w b _ G _ _)
  have f3 := Z.fieldsC (fun i => (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 1) 0) eb
    (by rw [← hNb]; exact kb) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have ec := (hxc.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitRecCB.bodyG4_cps h w b _ _ _)
  obtain ⟨rb4, f4⟩ := SplitRec.fieldsBFor Z
    (fun i => (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 2) 0) ec kc
    (by rw [hNc, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 2 (by norm_num))
  have r4 := rb4 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [r4] at hxd
  have ed := (hxd.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitRecCB.bodyG5_cps h w b _ G _ _)
  obtain ⟨rb5, f5⟩ := SplitRec.fieldsBFor Z
    (fun i => (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 3) 0) ed kd
    (hNd.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i; rfl)
    (fun i hi => by
      interval_cases i
      exact htop 3 (by norm_num))
  have r50 := rb5 0 (by norm_num : 0 < 2)
  have r51 := rb5 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r50
  rw [Nat.one_mul, ← hE55, SplitRec.gd1] at r51
  rw [r50, r51] at hxe
  have ee := (hxe.trans (BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG67_cps h w b _ _ _ _ _)
  have f67 := Z.fieldsC (fun i => (obGs h w b m3 TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 4) 0) ee
    (by rw [← hNe]; exact ke) hE6 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨fx 0 (by norm_num), f3 0 (by norm_num), f4 0 (by norm_num), f5 0 (by norm_num), f67 0 (by norm_num),
    f67 1 (by norm_num)⟩

abbrev recRF := @recRFFor _ _ ordinaryBoxEncoding
abbrev recGF := @recGFFor _ _ ordinaryBoxEncoding
end SplitRecC2

end PrimeAP
end
end

section
/-!
# Two real records per order

Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K17 and K28 (Apache-2.0).
The six fields in each component are stored in five extracts. The final two
orders share an extract and the G component uses a smaller stride after packing.
-/

noncomputable section
open CutSound

namespace PrimeAP.SplitRec

variable {q h nW L₁ L₂ wG wR dd Kc KA : ℕ}
  {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {t : Pilot.NodesL.Tab} {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan}
  {d : ℕ → ℕ → ℕ → ℕ → ℤ} {Xs : List ℕ}

theorem xo_cons {j A : ℕ} {L : List ℕ} (h : (p.outs o).getD j [] = A :: L) (i : ℕ) :
    NdG.Xo p o j (i + 2) = L.getD i 0 := by
  unfold NdG.Xo
  rw [h, show i + 2 - 1 = i + 1 by omega, List.getD_cons_succ]

def entry (L h w nW : ℕ) (cs out : List ℕ) (i b v : ℕ) : Prop :=
  ∃ C, cs.getD i 0 ≤ C ∧
    Pilot.NodesU.fld (L * nW + 256 * h) b v =
      NdRecG.recC L h w nW C (cs.getD i 0) (out.getD i 0)

def six (L h w nW : ℕ) (cs out : List ℕ) (v2 v3 v4 v5 v67 : ℕ) : Prop :=
  (∀ i < 6, out.getD i 0 < 2 ^ (L * (cs.getD i 0 + nW))) →
    entry L h w nW cs out 0 0 v2 ∧ entry L h w nW cs out 1 0 v3 ∧
    entry L h w nW cs out 2 0 v4 ∧ entry L h w nW cs out 3 0 v5 ∧
    entry L h w nW cs out 4 0 v67 ∧ entry L h w nW cs out 5 1 v67

structure Plan (p : Pilot.NodesPK.ParamsP) (pP : Pilot.NodesPK.PlanP)
    (h nW L₁ L₂ wG wR dd : ℕ) : Prop where
  hJ : p.t.J = 2
  ph : p.hs = h
  pn : pP.nW = nW
  pL : pP.L = L₂
  pE : pP.E1 = L₂ * nW + 256 * h
  gL : p.lb.getD 0 0 = L₁
  rL : p.lb.getD 1 0 = L₂
  gw : p.w.getD 0 0 = wG
  rw : p.w.getD 1 0 = wR
  glay : pP.lay.getD 0 (0, 0) = (0, wG)
  rlay : pP.lay.getD 1 (0, 0) = (p.hs * wR, wR)
  hs3 : 3 ≤ p.hs
  hL : p.hs * wG ≤ L₂
  hL' : L₂ ≤ L₁
  hnd : pP.nW ≤ 2 ^ dd
  src : pP.src = [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)],
    [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]]

theorem out_top (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    {j L nW A : ℕ} {out : List ℕ} (hj : j < t.J) (hL : p.lb.getD j 0 = L)
    (hN : pP.nW = nW) (ho : (p.outs o).getD j [] = A :: out) (i : ℕ) (hi : i < 6) :
    out.getD i 0 < 2 ^ (L * (pP.cs.getD i 0 + nW)) := by
  have H := NdG.topK C hl hj (i + 2) (by omega) (by omega)
  rw [xo_cons ho, hL, hN, Nat.add_sub_cancel] at H
  exact H

theorem r_of (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (U : Plan p pP h nW L₁ L₂ wG wR dd) {A : ℕ} {out : List ℕ} (ho : (p.outs o).getD 1 [] = A :: out)
    {i b v : ℕ} (hi : i < 6) (H : entry L₂ h wR nW pP.cs out i b v)
    (he : Pilot.NodesPK.recK pP Xs (i + 2) 1 = Pilot.NodesU.fld (L₂ * nW + 256 * h) b v) :
    NdG.RecP p o pP Xs (i + 2) 1 := by
  have hj : 1 < t.J := by rw [← C.ht, U.hJ]; decide
  refine NdG.recP_of C U.hs3 hl (CS := List.replicate (b + 1) (pP.cs.getD i 0))
    (jt := List.replicate (b + 1) 1) (kt := List.replicate (b + 1) (i + 2)) (i := b) (v := v)
    hj (by omega) (by omega) U.rL U.rw U.rlay U.pL ?_ (getD_rep _ b) (getD_rep _ b)
    (by rw [getD_rep, Nat.add_sub_cancel]) ?_
  · rw [getD_rep, getD_rep, getD_rep, U.pn, U.ph, xo_cons ho]
    exact H
  · rw [U.pn, U.ph]
    exact he

theorem g_of (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (U : Plan p pP h nW L₁ L₂ wG wR dd) {A : ℕ} {out : List ℕ} (ho : (p.outs o).getD 0 [] = A :: out)
    {i b v : ℕ} (hi : i < 6) (H : entry L₁ h wG nW pP.cs out i b v)
    (he : Pilot.NodesPK.recK pP Xs (i + 2) 0 =
      Pilot.NodesPK.reG L₁ L₂ h wG nW dd (Pilot.NodesU.fld (L₁ * nW + 256 * h) b v)) :
    NdG.RecP p o pP Xs (i + 2) 0 := by
  refine NdG.recP_G C U.hs3 hl (CS := List.replicate (b + 1) (pP.cs.getD i 0))
    (jt := List.replicate (b + 1) 0) (kt := List.replicate (b + 1) (i + 2)) (i := b) (v := v)
    (by omega) (by omega) U.gL U.gw U.glay U.pL U.hL U.hL' U.hnd ?_ (getD_rep _ b) (getD_rep _ b)
    (by rw [getD_rep, Nat.add_sub_cancel]) ?_
  · rw [getD_rep, getD_rep, getD_rep, U.pn, U.ph, xo_cons ho]
    exact H
  · rw [U.pn, U.ph]
    exact he

theorem g_lt (C : NdG.NdCtx q p t pP P Kc KA)
    (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (U : Plan p pP h nW L₁ L₂ wG wR dd) {A : ℕ} {out : List ℕ} (ho : (p.outs o).getD 0 [] = A :: out)
    {i b v : ℕ} (hi : i < 6) (H : entry L₁ h wG nW pP.cs out i b v) :
    Pilot.NodesPK.reG L₁ L₂ h wG nW dd (Pilot.NodesU.fld (L₁ * nW + 256 * h) b v) <
      2 ^ (L₂ * nW + 256 * h) := by
  obtain ⟨Cc, hc, he⟩ := H
  have h := NdG.reG_lt C U.hs3 hl (k := i + 2) (Cc := Cc) (by omega) (by omega) U.gL U.gw U.hL U.hL'
    U.hnd (by rw [Nat.add_sub_cancel]; exact hc)
  rw [U.pn, U.ph, Nat.add_sub_cancel, xo_cons ho, ← he] at h
  exact h

set_option maxHeartbeats 1800000 in
theorem hrec (C : NdG.NdCtx q p t pP P Kc KA)
    (U : Plan p pP h nW L₁ L₂ wG wR dd)
    {G R : List ℕ} {A B x2 x3 x4 x5 x67 y2 y3 y4 y5 y67 : ℕ}
    (hG : (p.outs o).getD 0 [] = A :: G) (hR : (p.outs o).getD 1 [] = B :: R)
    (fg : six L₁ h wG nW pP.cs G x2 x3 x4 x5 x67)
    (fr : six L₂ h wR nW pP.cs R y2 y3 y4 y5 y67)
    (hXs : Xs = [Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 1 x2, Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 1 x3,
      Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 1 x4, Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 1 x5,
      Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 2 x67, y2, y3, y4, y5, y67]) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP p (p.outs o) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, NdG.RecP p o pP Xs k j := by
  intro d hl
  have hJ : t.J = 2 := by rw [← C.ht, U.hJ]
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := fg (out_top C hl C.J0 U.gL U.pn hG)
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := fr (out_top C hl (by omega) U.rL U.pn hR)
  have hg : ∀ {v i}, i < 6 → entry L₁ h wG nW pP.cs G i 0 v →
      Pilot.NodesU.fld (L₂ * nW + 256 * h) 0 (Pilot.NodesPK.reGs L₁ L₂ h wG nW dd 1 v) =
        Pilot.NodesPK.reG L₁ L₂ h wG nW dd (Pilot.NodesU.fld (L₁ * nW + 256 * h) 0 v) := by
    intro v i hi hv
    refine PagesPKRec.fld_reGs (by decide) ?_
    intro j hj
    obtain rfl : j = 0 := by omega
    exact g_lt C hl U hG hi hv
  have h67 : ∀ j < 2, Pilot.NodesPK.reG L₁ L₂ h wG nW dd
      (Pilot.NodesU.fld (L₁ * nW + 256 * h) j x67) < 2 ^ (L₂ * nW + 256 * h) := by
    intro j hj
    interval_cases j
    · exact g_lt C hl U hG (by decide) g6
    · exact g_lt C hl U hG (by decide) g7
  intro k hk2 hk7 j hj
  rw [hJ] at hj
  interval_cases j
  · interval_cases k
    · refine g_of C hl U hG (by decide) g2 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact hg (by decide) g2
    · refine g_of C hl U hG (by decide) g3 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact hg (by decide) g3
    · refine g_of C hl U hG (by decide) g4 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact hg (by decide) g4
    · refine g_of C hl U hG (by decide) g5 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact hg (by decide) g5
    · refine g_of C hl U hG (by decide) g6 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact PagesPKRec.fld_reGs (i := 0) (by decide) h67
    · refine g_of C hl U hG (by decide) g7 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact PagesPKRec.fld_reGs (i := 1) (by decide) h67
  · interval_cases k
    · refine r_of C hl U hR (by decide) r2 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl
    · refine r_of C hl U hR (by decide) r3 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl
    · refine r_of C hl U hR (by decide) r4 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl
    · refine r_of C hl U hR (by decide) r5 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl
    · refine r_of C hl U hR (by decide) r6 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl
    · refine r_of C hl U hR (by decide) r7 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      rfl

end PrimeAP.SplitRec
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K14, K17, K19 and K28 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP

namespace WideSplit

theorem encoding : BoxEncoding Wide.extW Wide.recC :=
  ⟨@Wide.extW_lt, @Wide.fieldsX, @Wide.fieldsC⟩

abbrev extW1_lt := @SplitGX.extW1_ltFor _ _ encoding
abbrev gCoreF := @SplitRecCB.gCoreFFor _ _ encoding
abbrev gSplitF := @SplitRecCB.gSplitFFor _ _ encoding
abbrev fieldsB := @SplitRec.fieldsBFor _ _ encoding
abbrev recRF := @SplitRecC2.recRFFor _ _ encoding
abbrev recGF := @SplitRecC2.recGFFor _ _ encoding

end WideSplit

end PrimeAP
end
end

section
/-!
# Wide windows for the two real channels

Adapted from the companion BoxesPair and from wanyank,
Task6e0f1bf5168b5b9e6f14218d, K17 and K28 (Apache-2.0). For one or two
slots both channels use the same expanded layout.
-/

noncomputable section
open CutSound
namespace PrimeAP.Wide

variable {q h nW L₁ L₂ wG wR dd Kc KA : ℕ}
  {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {t : Pilot.NodesL.Tab} {pP : Pilot.NodesPK.PlanP} {P : CutSound.PagesQ9.Plan}
  {d : ℕ → ℕ → ℕ → ℕ → ℤ} {Xs : List ℕ}

def six (L h w nW : ℕ) (cs out : List ℕ) (v2 v3 v4 v5 v67 : ℕ) : Prop :=
  (∀ i < 6, out.getD i 0 < 2 ^ (L * (cs.getD i 0 + nW))) →
    entry L h w nW cs out 0 0 v2 ∧ entry L h w nW cs out 1 0 v3 ∧
    entry L h w nW cs out 2 0 v4 ∧ entry L h w nW cs out 3 0 v5 ∧
    entry L h w nW cs out 4 0 v67 ∧ entry L h w nW cs out 5 1 v67

structure Plan (p : Pilot.NodesPK.ParamsP) (pP : Pilot.NodesPK.PlanP)
    (h nW L₁ L₂ wG wR dd : ℕ) : Prop where
  hJ : p.t.J = 2
  ph : p.hs = h
  pn : pP.nW = nW
  pL : pP.L = 216
  pE : pP.E1 = 216 * nW + 256 * h
  gL : p.lb.getD 0 0 = L₁
  rL : p.lb.getD 1 0 = L₂
  gw : p.w.getD 0 0 = wG
  rw : p.w.getD 1 0 = wR
  glay : pP.lay.getD 0 (0, 0) = (p.hs * wG, wG)
  rlay : pP.lay.getD 1 (0, 0) = (p.hs * wR, wR)
  hL : L₁ ≤ 216
  hL' : L₂ ≤ 216
  hnd : pP.nW ≤ 2 ^ dd
  src : pP.src = [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)],
    [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]]

set_option maxHeartbeats 1800000 in
theorem hrec (C : NdG.NdCtx q p t pP P Kc KA)
    (U : Plan p pP h nW L₁ L₂ wG wR dd)
    {G R : List ℕ} {A B x2 x3 x4 x5 x67 y2 y3 y4 y5 y67 : ℕ}
    (hG : (p.outs o).getD 0 [] = A :: G) (hR : (p.outs o).getD 1 [] = B :: R)
    (fg : six L₁ h wG nW pP.cs G x2 x3 x4 x5 x67)
    (fr : six L₂ h wR nW pP.cs R y2 y3 y4 y5 y67)
    (hXs : Xs = [expand L₁ 216 h nW dd 1 x2, expand L₁ 216 h nW dd 1 x3,
      expand L₁ 216 h nW dd 1 x4, expand L₁ 216 h nW dd 1 x5, expand L₁ 216 h nW dd 2 x67,
      expand L₂ 216 h nW dd 1 y2, expand L₂ 216 h nW dd 1 y3,
      expand L₂ 216 h nW dd 1 y4, expand L₂ 216 h nW dd 1 y5, expand L₂ 216 h nW dd 2 y67]) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      CutSound.BridgeP.LanesOKP p (p.outs o) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < t.J, NdG.RecP p o pP Xs k j := by
  intro d hl
  have hJ : t.J = 2 := by rw [← C.ht, U.hJ]
  have hj₁ : 1 < t.J := by omega
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := fg (SplitRec.out_top C hl C.J0 U.gL U.pn hG)
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := fr (SplitRec.out_top C hl hj₁ U.rL U.pn hR)
  intro k hk2 hk7 j hj
  rw [hJ] at hj
  interval_cases j
  · interval_cases k
    · refine rec_of C hl C.J0 (i := 0) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g2 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := x2) (by decide)
    · refine rec_of C hl C.J0 (i := 1) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g3 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := x3) (by decide)
    · refine rec_of C hl C.J0 (i := 2) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g4 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := x4) (by decide)
    · refine rec_of C hl C.J0 (i := 3) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g5 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := x5) (by decide)
    · refine rec_of C hl C.J0 (i := 4) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g6 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 2) (X := x67) (by decide)
    · refine rec_of C hl C.J0 (i := 5) (by decide) U.pL U.ph U.pn U.gL U.gw U.glay
        U.hL U.hnd hG g7 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₁) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 1) (nf := 2) (X := x67) (by decide)
  · interval_cases k
    · refine rec_of C hl hj₁ (i := 0) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r2 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := y2) (by decide)
    · refine rec_of C hl hj₁ (i := 1) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r3 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := y3) (by decide)
    · refine rec_of C hl hj₁ (i := 2) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r4 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := y4) (by decide)
    · refine rec_of C hl hj₁ (i := 3) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r5 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 1) (X := y5) (by decide)
    · refine rec_of C hl hj₁ (i := 4) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r6 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 0) (nf := 2) (X := y67) (by decide)
    · refine rec_of C hl hj₁ (i := 5) (by decide) U.pL U.ph U.pn U.rL U.rw U.rlay
        U.hL' U.hnd hR r7 ?_
      rw [Pilot.NodesPK.recK, U.pE, U.src, hXs]
      exact fld_expand (lb := L₂) (L := 216) (hs := h) (nW := nW) (d := dd)
        (i := 1) (nf := 2) (X := y67) (by decide)

end PrimeAP.Wide
end
end
