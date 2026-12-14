import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K06
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS
theorem sgv_sgv (s : Bool) (x : ℤ) : sgv s (sgv s x) = x := by
  cases s <;> simp only [sgv, cond_true, cond_false, neg_neg]
theorem sgv_negx (s : Bool) (x : ℤ) : sgv s (-x) = -(sgv s x) := by
  cases s <;> rfl
theorem sgv_mulr (s : Bool) (x y : ℤ) : sgv s (x * y) = sgv s x * y := by
  cases s <;> simp only [sgv, cond_true, cond_false, neg_mul]
theorem sgv_modEq (s : Bool) {n a b : ℤ} (e : a ≡ b [ZMOD n]) : sgv s a ≡ sgv s b [ZMOD n] := by
  cases s
  · exact Int.ModEq.neg e
  · exact e
def STw (h w m : ℕ) (s : Bool) (V : ℕ) (X : ℤ) : Prop := TR h w m V (sgv s X)
theorem ssum_val {sa sb sr : Bool} {a b : ℕ} (hp : 1 ≤ Pilot.WordsP.ssum sa sb sr a b) :
    sgv sr ((Pilot.WordsP.ssum sa sb sr a b : ℕ) : ℤ) = sgv sa (a : ℤ) + sgv sb (b : ℤ) := by
  cases sa <;> cases sb <;> cases sr <;> simp [Pilot.WordsP.ssum, sgv] at hp ⊢ <;> omega
theorem ssum_stw {h w m t : ℕ} {sa sb sr : Bool} {a b : ℕ} {X Y : ℤ} (hp : 1 ≤ Pilot.WordsP.ssum sa sb sr a b)
    (ha : STw h w m sa (a * 2^t) X) (hb : STw h w m sb (b * 2^t) Y) :
    STw h w m sr (Pilot.WordsP.ssum sa sb sr a b * 2^t) (X + Y) := by
  have e := ssum_val hp
  unfold STw TR at ha hb ⊢
  have qa := sgv_modEq sa ha
  have qb := sgv_modEq sb hb
  rw [sgv_sgv] at qa qb
  have e2 : sgv sr ((Pilot.WordsP.ssum sa sb sr a b * 2^t : ℕ) : ℤ) =
      sgv sa ((a * 2^t : ℕ) : ℤ) + sgv sb ((b * 2^t : ℕ) : ℤ) := by
    push_cast
    rw [sgv_mulr, sgv_mulr, sgv_mulr, e]
    ring
  have q := qa.add qb
  rw [← e2] at q
  have q2 := sgv_modEq sr q
  rw [sgv_sgv] at q2
  exact q2
theorem stw_eq {h w m : ℕ} {s : Bool} {V : ℕ} {X Y : ℤ} (hv : STw h w m s V X) (e : X = Y) : STw h w m s V Y := by
  rw [← e]
  exact hv
theorem stw_neg {h w m : ℕ} {s : Bool} {V : ℕ} {X : ℤ} (hv : STw h w m s V X) : STw h w m (!s) V (-X) := by
  unfold STw at hv ⊢
  rw [sgv_not, sgv_negx, neg_neg]
  exact hv
theorem stw_mulc {h w m : ℕ} {s : Bool} {V : ℕ} {X : ℤ} (c : ℕ) (hv : STw h w m s V X) :
    STw h w m s (V * c) (X * (c : ℤ)) := by
  unfold STw at hv ⊢
  rw [sgv_mulr]
  exact tr_mul hv (show TR h w m c (c : ℤ) from Int.ModEq.refl _)
theorem stw_shl {h w m t : ℕ} {s : Bool} {a : ℕ} {X : ℤ} (ha : STw h w m s (a * 2^t) X) :
    STw h w m s ((a <<< (h * w)) * 2^t) (X * ((2:ℤ)^w)^h) := by
  have e : (a <<< (h * w)) * 2^t = (a * 2^t) <<< (h * w) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    ring
  unfold STw at ha ⊢
  rw [e, sgv_mulr]
  exact tr_shl ha
theorem stw0 {h w m : ℕ} {s : Bool} {V : ℕ} {X : ℤ} (hv : STw h w m s V X) : STw h w m s (V * 2^0) X := by
  rw [pow_zero, mul_one]
  exact hv
theorem stw0' {h w m : ℕ} {s : Bool} {V : ℕ} {X : ℤ} (hv : STw h w m s (V * 2^0) X) : STw h w m s V X := by
  rw [pow_zero, mul_one] at hv
  exact hv
theorem enc_sv (B : ℤ) (h n : ℕ) (s : Bool) (a : ℕ → ℕ → ℤ) :
    enc B h n (GaussG.zsv s a) = sgv s (enc B h n a) := by
  cases s
  · have e : GaussG.zsv false a = fun l t => (-1) * a l t := by
      funext l t
      show -(a l t) = (-1) * a l t
      ring
    rw [e, ← enc_smul]
    show _ = -(enc B h n a)
    ring
  · rfl
theorem tf_sv (h w n : ℕ) (s : Bool) (p q : ℕ → ℕ → ℤ) :
    tf h w n (GaussG.zsv s p) (GaussG.zsv s q) = sgv s (tf h w n p q) := by
  unfold tf
  rw [enc_sv, enc_sv]
  cases s <;> simp only [sgv, cond_true, cond_false] <;> ring
theorem stw_lsh {h w m n : ℕ} {s : Bool} {V : ℕ} {C : ℕ → ℕ → ℤ} (hv : STw h w m s V (enc ((2:ℤ)^w) h n C)) :
    STw h w m s (V * 2^(2*h*w)) (enc ((2:ℤ)^w) h (1 + n) (lsh C)) := by
  refine stw_eq (stw_mulc (2^(2*h*w)) hv) ?_
  rw [← enc_shift]
  push_cast
  rw [← pow_mul, show w * (2 * h) = 2 * h * w by ring]
theorem stw_tr {h w m n : ℕ} {s : Bool} {V : ℕ} {C : ℕ → ℕ → ℤ} (hv : STw h w m s V (enc ((2:ℤ)^w) h n C)) :
    TR h w m V (enc ((2:ℤ)^w) h n (GaussG.zsv s C)) := by
  rw [enc_sv]
  exact hv
theorem tf_tr {h w m n : ℕ} {s : Bool} {V : ℕ} {p q : ℕ → ℕ → ℤ} (hv : STw h w m s V (tf h w n p q)) :
    TR h w m V (tf h w n (GaussG.zsv s p) (GaussG.zsv s q)) := by
  rw [tf_sv]
  exact hv
theorem shl0_eq (t x : ℕ) : Pilot.CheckP.shl0 t x = x * 2^t := by
  unfold Pilot.CheckP.shl0
  cases ht : (t == 0)
  · simp only [cond_false]
    exact Nat.shiftLeft_eq x t
  · simp only [cond_true]
    rw [beq_iff_eq.mp ht, pow_zero, mul_one]
theorem band_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h
  cases a <;> cases b <;> decide
theorem band4 {a b c d : Bool} (h : (a && b && c && d) = true) :
    ((a = true ∧ b = true) ∧ c = true) ∧ d = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem band5 {a b c d e : Bool} (h : (a && b && c && d && e) = true) :
    (((a = true ∧ b = true) ∧ c = true) ∧ d = true) ∧ e = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem xform_stw (eis : Bool) {h w m n t : ℕ} {sa sb sx : Bool} {a b : ℕ} {C D : ℕ → ℕ → ℤ}
    (hp : 1 ≤ Pilot.CheckP.xform eis sa sb sx a b)
    (ha : STw h w m sa (a * 2^t) (enc ((2:ℤ)^w) h n C)) (hb : STw h w m sb (b * 2^t) (enc ((2:ℤ)^w) h n D)) :
    STw h w m sx (Pilot.CheckP.xform eis sa sb sx a b * 2^t) (enc ((2:ℤ)^w) h n (xT eis C D)) := by
  cases eis
  · exact stw_eq (ssum_stw hp ha hb) (by simp only [xT, cond_false, enc_zlc] <;> ring)
  · exact stw_eq (ssum_stw hp ha (stw_neg hb)) (by simp only [xT, cond_true, enc_zlc] <;> ring)
structure YW (h w m n : ℕ) (eis : Bool) (t0 t1 : ℤ) (s0 s1 s2 : Bool) (u : ℕ × ℕ × ℕ × Bool)
    (C D : ℕ → ℕ → ℤ) : Prop where
  y0 : STw h w m s0 u.1 (tf h w n C (yQ0 t0 t1 C D))
  y1 : STw h w m s1 u.2.1 (tf h w n D (yQ1 eis t0 t1 C D))
  y2 : STw h w m s2 u.2.2.1 (tf h w n (xT eis C D) (yQ2 eis t0 t1 C D))
theorem fc0 (h w : ℕ) : ((Pilot.CheckP.foldC 0 h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + 1 := cm_cast h w
theorem fc1 (h w : ℕ) : ((Pilot.CheckP.foldC 1 h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + (-1) := cn_cast h w
theorem yw01 {h w m n t : ℕ} (eis : Bool) (t0 : ℤ) (c : ℕ) (hc : ((c : ℕ) : ℤ) = ((2:ℤ)^w)^h + t0)
    {sa sb sx : Bool} {a b : ℕ} {C D : ℕ → ℕ → ℤ} (ok : Bool) (hx : 1 ≤ Pilot.CheckP.xform eis sa sb sx a b)
    (ha : STw h w m sa (a * 2^t) (enc ((2:ℤ)^w) h n C)) (hb : STw h w m sb (b * 2^t) (enc ((2:ℤ)^w) h n D)) :
    YW h w m n eis t0 0 sa sb sx
      (a * (c * 2^t), b * (c * 2^t), Pilot.CheckP.xform eis sa sb sx a b * (c * 2^t), ok) C D := by
  have e : ∀ v : ℕ, v * (c * 2^t) = v * 2^t * c := fun v => by ring
  refine ⟨?_, ?_, ?_⟩
  · show STw h w m sa (a * (c * 2^t)) _
    rw [e]
    exact stw_eq (stw_mulc c ha) (by rw [hc]; simp only [tf, yQ0, enc_zlc] <;> ring)
  · show STw h w m sb (b * (c * 2^t)) _
    rw [e]
    exact stw_eq (stw_mulc c hb)
      (by rw [hc]; cases eis <;> simp only [tf, yQ1, cond_true, cond_false, enc_zlc] <;> ring)
  · show STw h w m sx (Pilot.CheckP.xform eis sa sb sx a b * (c * 2^t)) _
    rw [e]
    exact stw_eq (stw_mulc c (xform_stw eis hx ha hb))
      (by rw [hc]; cases eis <;> simp only [tf, xT, yQ2, cond_true, cond_false, enc_zlc] <;> ring)
def yv (eis : Bool) (tau sh t c : ℕ) (sa sb ss sd yr yi yx : Bool) (a b : ℕ) : ℕ × ℕ × ℕ × Bool :=
  Pilot.CheckP.yforms eis tau sh t c sa sb ss sd yr yi yx a b (fun u0 u1 u2 ok => (u0, u1, u2, ok))
theorem yforms_yv {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (sh t c : ℕ)
    (sa sb ss sd yr yi yx : Bool) (a b : ℕ) (k : ℕ → ℕ → ℕ → Bool → α) :
    Pilot.CheckP.yforms eis tau sh t c sa sb ss sd yr yi yx a b k =
      k (yv eis tau sh t c sa sb ss sd yr yi yx a b).1 (yv eis tau sh t c sa sb ss sd yr yi yx a b).2.1
        (yv eis tau sh t c sa sb ss sd yr yi yx a b).2.2.1 (yv eis tau sh t c sa sb ss sd yr yi yx a b).2.2.2 := by
  unfold yv
  cases eis <;> rcases ht with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    simp only [Pilot.CheckP.yforms, ChainUW.natStrict_eq, cond_true, cond_false]
theorem yv_spec (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) {h w m n t : ℕ}
    (sa sb ss sd yr yi yx : Bool) (a b : ℕ) {C D : ℕ → ℕ → ℤ}
    (ha : STw h w m sa (a * 2^t) (enc ((2:ℤ)^w) h n C)) (hb : STw h w m sb (b * 2^t) (enc ((2:ℤ)^w) h n D))
    (hok : (yv eis tau (h * w) t (Pilot.CheckP.foldC tau h w) sa sb ss sd yr yi yx a b).2.2.2 = true) :
    YW h w m n eis t0 t1 (Pilot.CheckP.tw tau sa yr) (Pilot.CheckP.tw tau sb yi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis ss sd) yx)
      (yv eis tau (h * w) t (Pilot.CheckP.foldC tau h w) sa sb ss sd yr yi yx a b) C D := by
  have na := stw_neg ha
  have nb := stw_neg hb
  unfold yv at hok ⊢
  cases eis <;> rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Pilot.CheckP.yforms, ChainUW.natStrict_eq, cond_true, cond_false, shl0_eq] at hok ⊢
  · exact yw01 false 1 _ (fc0 h w) _ (Nat.le_of_ble_eq_true hok) ha hb
  · exact yw01 false (-1) _ (fc1 h w) _ (Nat.le_of_ble_eq_true hok) ha hb
  · obtain ⟨⟨⟨⟨hM, hP⟩, h0⟩, h1⟩, h2⟩ := band5 hok
    have sM := ssum_stw (Nat.le_of_ble_eq_true hM) ha nb
    have sP := ssum_stw (Nat.le_of_ble_eq_true hP) ha hb
    exact ⟨stw_eq (ssum_stw (Nat.le_of_ble_eq_true h0) (stw_shl ha) nb) (by simp only [tf, yQ0, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h1) (stw_shl hb) ha)
        (by simp only [tf, yQ1, cond_false, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h2) (stw_shl sP) sM)
        (by simp only [tf, xT, yQ2, cond_false, enc_zlc] <;> ring)⟩
  · obtain ⟨⟨⟨⟨hM, hP⟩, h0⟩, h1⟩, h2⟩ := band5 hok
    have sM := ssum_stw (Nat.le_of_ble_eq_true hM) ha nb
    have sP := ssum_stw (Nat.le_of_ble_eq_true hP) ha hb
    exact ⟨stw_eq (ssum_stw (Nat.le_of_ble_eq_true h0) (stw_shl ha) hb) (by simp only [tf, yQ0, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h1) (stw_shl hb) na)
        (by simp only [tf, yQ1, cond_false, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h2) (stw_shl sP) (stw_neg sM))
        (by simp only [tf, xT, yQ2, cond_false, enc_zlc] <;> ring)⟩
  · exact yw01 true 1 _ (fc0 h w) _ (Nat.le_of_ble_eq_true hok) ha hb
  · exact yw01 true (-1) _ (fc1 h w) _ (Nat.le_of_ble_eq_true hok) ha hb
  · obtain ⟨⟨⟨hM, h0⟩, h1⟩, h2⟩ := band4 hok
    have sM := ssum_stw (Nat.le_of_ble_eq_true hM) ha nb
    exact ⟨stw_eq (ssum_stw (Nat.le_of_ble_eq_true h0) (stw_shl ha) nb) (by simp only [tf, yQ0, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h1) (stw_shl hb) sM)
        (by simp only [tf, yQ1, cond_true, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h2) (stw_shl sM) na)
        (by simp only [tf, xT, yQ2, cond_true, enc_zlc] <;> ring)⟩
  · obtain ⟨⟨⟨hM, h0⟩, h1⟩, h2⟩ := band4 hok
    have sM := ssum_stw (Nat.le_of_ble_eq_true hM) ha nb
    exact ⟨stw_eq (ssum_stw (Nat.le_of_ble_eq_true h0) (stw_shl ha) (stw_neg sM))
        (by simp only [tf, yQ0, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h1) (stw_shl hb) na)
        (by simp only [tf, yQ1, cond_true, enc_zlc] <;> ring),
      stw_eq (ssum_stw (Nat.le_of_ble_eq_true h2) (stw_shl sM) hb)
        (by simp only [tf, xT, yQ2, cond_true, enc_zlc] <;> ring)⟩
theorem yw_ty {h w m n : ℕ} {eis : Bool} {t0 t1 : ℤ} {s0 s1 s2 : Bool} {u : ℕ × ℕ × ℕ × Bool}
    {C D : ℕ → ℕ → ℤ} (Y : YW h w m n eis t0 t1 s0 s1 s2 u C D) :
    TY h w m u.1 u.2.1 u.2.2.1 n (ysv s0 s1 s2 (prY eis t0 t1 C D)) :=
  ⟨tf_tr Y.y0, tf_tr Y.y1, tf_tr Y.y2⟩
structure KRep (h w m n : ℕ) (sa sb : Bool) (a b : ℕ) (C D : ℕ → ℕ → ℤ) : Prop where
  re : STw h w m sa a (enc ((2:ℤ)^w) h n C)
  im : STw h w m sb b (enc ((2:ℤ)^w) h n D)
structure CXRep (h w : ℕ) (m : ChainG.Len) (n0 nw nr na nm : ℕ) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (T : SokC.CT) : Prop where
  P : KRep h w m.m2 n0 g.P0r g.P0i re.P0 im.P0 T.P0re T.P0im
  W : KRep h w m.m2 nw g.Wr g.Wi re.W im.W T.Wre T.Wim
  R : KRep h w m.m2 nr g.Rr g.Ri re.R1 im.R1 T.R1re T.R1im
  A : KRep h w m.m4 na g.Ar g.Ai re.A im.A T.Are T.Aim
  M : KRep h w m.m2 nm g.Mr g.Mi re.Am im.Am T.Amre T.Amim
def yW (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ × ℕ × ℕ × Bool :=
  yv eis tau (h * w) 0 (Pilot.CheckP.foldC tau h w) g.Wr g.Wi g.Ws g.Wd g.Wyr g.Wyi g.Wyx re.W im.W
def yR (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ × ℕ × ℕ × Bool :=
  yv eis tau (h * w) (2 * h * w) (Pilot.CheckP.foldC tau h w) g.Rr g.Ri g.Rs g.Rd g.Ryr g.Ryi g.Ryx re.R1 im.R1
def yA (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ × ℕ × ℕ × Bool :=
  yv eis tau (h * w) (2 * h * w) (Pilot.CheckP.foldC tau h w) g.Ar g.Ai g.As g.Ad g.Ayr g.Ayi g.Ayx re.A im.A
def yM (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ × ℕ × ℕ × Bool :=
  yv eis tau (h * w) 0 (Pilot.CheckP.foldC tau h w) g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am
def oxOf (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : Pilot.ChainPX.XOps :=
  ⟨re.P0, im.P0, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0, re.R1, im.R1,
    Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1,
    (yW eis tau h w g re im).1, (yW eis tau h w g re im).2.1, (yW eis tau h w g re im).2.2.1,
    (yR eis tau h w g re im).1, (yR eis tau h w g re im).2.1, (yR eis tau h w g re im).2.2.1,
    (yA eis tau h w g re im).1, (yA eis tau h w g re im).2.1, (yA eis tau h w g re im).2.2.1,
    (yM eis tau h w g re im).1, (yM eis tau h w g re im).2.1, (yM eis tau h w g re im).2.2.1⟩
def okOf23 (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : Bool :=
  [re.P0, im.P0, re.W, im.W, re.R1, im.R1, re.Am, im.Am, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
    Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun x => Nat.ble 1 x) &&
    (yW eis tau h w g re im).2.2.2 && (yR eis tau h w g re im).2.2.2 && (yM eis tau h w g re im).2.2.2
def okOfA (eis : Bool) (tau h w : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : Bool :=
  Nat.ble 1 re.A && Nat.ble 1 im.A && (yA eis tau h w g re im).2.2.2
def xinOf (eis : Bool) (t0 t1 : ℤ) (tau n0 nw nr na nm : ℕ) (g : Pilot.CheckP.CXSg) (T : SokC.CT) : XIn :=
  ⟨n0, nr, nw, 1 + nr, 1 + na, nm,
    xsv g.P0r g.P0i g.P0x (prX eis T.P0re T.P0im),
    xsv g.Rr g.Ri g.Rx (prX eis T.R1re T.R1im),
    ysv (Pilot.CheckP.tw tau g.Wr g.Wyr) (Pilot.CheckP.tw tau g.Wi g.Wyi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Ws g.Wd) g.Wyx) (prY eis t0 t1 T.Wre T.Wim),
    ysv (Pilot.CheckP.tw tau g.Rr g.Ryr) (Pilot.CheckP.tw tau g.Ri g.Ryi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Rs g.Rd) g.Ryx) (prY eis t0 t1 (lsh T.R1re) (lsh T.R1im)),
    ysv (Pilot.CheckP.tw tau g.Ar g.Ayr) (Pilot.CheckP.tw tau g.Ai g.Ayi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.As g.Ad) g.Ayx) (prY eis t0 t1 (lsh T.Are) (lsh T.Aim)),
    ysv (Pilot.CheckP.tw tau g.Mr g.Myr) (Pilot.CheckP.tw tau g.Mi g.Myi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Ms g.Md) g.Myx) (prY eis t0 t1 T.Amre T.Amim)⟩
theorem chainCX23_A {α : Type} (eis : Bool) (cs : Pilot.ChainH.CS) (o : Pilot.ChainPX.XOps) (g : Pilot.ChainPX.XSg)
    (k : ℕ → ℕ → ℕ → ℕ → α) (a b c : ℕ) :
    Pilot.ChainPX.chainCX23 eis cs o g k = Pilot.ChainPX.chainCX23 eis cs { o with Ar := a, Ai := b, Ax := c } g k := by
  unfold Pilot.ChainPX.chainCX23
  rfl
theorem bodyCX23_eq {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.CheckP.bodyCX23 eis tau h w cs g re im k =
      Pilot.ChainPX.chainCX23 eis cs (oxOf eis tau h w g re im) (Pilot.CheckP.xsgOf eis tau g)
        (fun a b c d => k (okOf23 eis tau h w g re im) a b c d) := by
  simp only [Pilot.CheckP.bodyCX23, ChainUW.natStrict_eq, yforms_yv ht]
  exact chainCX23_A eis cs _ _ _ _ _ _
theorem bodyCX47_eq {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (vr2 vi2 : ℕ)
    (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyCX47 eis tau h w cs g re im vr2 vi2 k =
      Pilot.ChainPX.chainCX47 eis tau h cs w vr2 vi2 (oxOf eis tau h w g re im).Ar (oxOf eis tau h w g re im).Ai
        (oxOf eis tau h w g re im).Ax (Pilot.CheckP.xsgOf eis tau g).Ar (Pilot.CheckP.xsgOf eis tau g).Ai
        (Pilot.CheckP.xsgOf eis tau g).Ax (fun r => k (okOfA eis tau h w g re im) r) := by
  simp only [Pilot.CheckP.bodyCX47, ChainUW.natStrict_eq, yforms_yv ht]
  try rfl
theorem xw_of (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (ht : TwOK eis tau t0 t1) {h w : ℕ} {m : ChainG.Len}
    {n0 nw nr na nm : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR} {T : SokC.CT}
    (H : CXRep h w m n0 nw nr na nm g re im T) (k23 : okOf23 eis tau h w g re im = true)
    (kA : okOfA eis tau h w g re im = true) :
    XW h w m (oxOf eis tau h w g re im) (xinOf eis t0 t1 tau n0 nw nr na nm g T) := by
  obtain ⟨k1, kM⟩ := band_split k23
  obtain ⟨k2, kR⟩ := band_split k1
  obtain ⟨hL, kW⟩ := band_split k2
  obtain ⟨_, kA'⟩ := band_split kA
  have hP := Nat.le_of_ble_eq_true
    (List.all_eq_true.mp hL (Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0) (by simp))
  have hR := Nat.le_of_ble_eq_true
    (List.all_eq_true.mp hL (Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1) (by simp))
  exact
    { P := ⟨stw_tr H.P.re, stw_tr H.P.im, stw_tr (stw0' (xform_stw eis hP (stw0 H.P.re) (stw0 H.P.im)))⟩
      R := ⟨stw_tr H.R.re, stw_tr H.R.im, stw_tr (stw0' (xform_stw eis hR (stw0 H.R.re) (stw0 H.R.im)))⟩
      W := yw_ty (yv_spec eis tau t0 t1 ht _ _ _ _ _ _ _ _ _ (stw0 H.W.re) (stw0 H.W.im) kW)
      T := yw_ty (yv_spec eis tau t0 t1 ht _ _ _ _ _ _ _ _ _ (stw_lsh H.R.re) (stw_lsh H.R.im) kR)
      A := yw_ty (yv_spec eis tau t0 t1 ht _ _ _ _ _ _ _ _ _ (stw_lsh H.A.re) (stw_lsh H.A.im) kA')
      M := yw_ty (yv_spec eis tau t0 t1 ht _ _ _ _ _ _ _ _ _ (stw0 H.M.re) (stw0 H.M.im) kM) }
theorem zsv_inv (s : Bool) (a : ℕ → ℕ → ℤ) : GaussG.zsv s (GaussG.zsv s a) = a := by
  funext l t
  show sgv s (sgv s (a l t)) = a l t
  exact sgv_sgv s (a l t)
theorem zsv_inj {s : Bool} {a b : ℕ → ℕ → ℤ} (e : GaussG.zsv s a = GaussG.zsv s b) : a = b := by
  rw [← zsv_inv s a, e, zsv_inv]
theorem xsv_inv (a b c : Bool) (X : X3) : xsv a b c (xsv a b c X) = X := by
  cases X
  simp only [xsv, zsv_inv]
theorem ysv_inv (a b c : Bool) (Y : Y3) : ysv a b c (ysv a b c Y) = Y := by
  cases Y
  simp only [ysv, zsv_inv]
theorem xsgt_of (eis : Bool) (t0 t1 : ℤ) (tau n0 nw nr na nm : ℕ) (g : Pilot.CheckP.CXSg) (T : SokC.CT) :
    XSgT eis t0 t1 (Pilot.CheckP.xsgOf eis tau g) (xinOf eis t0 t1 tau n0 nw nr na nm g T) T :=
  ⟨xsv_inv g.P0r g.P0i g.P0x (prX eis T.P0re T.P0im), xsv_inv g.Rr g.Ri g.Rx (prX eis T.R1re T.R1im),
    ysv_inv (Pilot.CheckP.tw tau g.Wr g.Wyr) (Pilot.CheckP.tw tau g.Wi g.Wyi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Ws g.Wd) g.Wyx) (prY eis t0 t1 T.Wre T.Wim),
    ysv_inv (Pilot.CheckP.tw tau g.Rr g.Ryr) (Pilot.CheckP.tw tau g.Ri g.Ryi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Rs g.Rd) g.Ryx) (prY eis t0 t1 (lsh T.R1re) (lsh T.R1im)),
    ysv_inv (Pilot.CheckP.tw tau g.Ar g.Ayr) (Pilot.CheckP.tw tau g.Ai g.Ayi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.As g.Ad) g.Ayx) (prY eis t0 t1 (lsh T.Are) (lsh T.Aim)),
    ysv_inv (Pilot.CheckP.tw tau g.Mr g.Myr) (Pilot.CheckP.tw tau g.Mi g.Myi)
      (Pilot.CheckP.tw tau (Pilot.CheckP.thd eis g.Ms g.Md) g.Myx) (prY eis t0 t1 T.Amre T.Amim)⟩
theorem yq_eq {s0 s1 s2 : Bool} {Y : Y3} {C D : ℕ → ℕ → ℤ} (e : ysv s0 s1 s2 Y = prY true 1 0 C D) :
    Y.q0 = Y.p0 ∧ Y.q1 = Y.p1 ∧ Y.q2 = Y.p2 := by
  obtain ⟨q0, q1, q2⟩ := yq_one C D
  have i0 : GaussG.zsv s0 Y.q0 = GaussG.zsv s0 Y.p0 :=
    ((congrArg Y3.q0 e).trans q0).trans (congrArg Y3.p0 e).symm
  have i1 : GaussG.zsv s1 Y.q1 = GaussG.zsv s1 Y.p1 :=
    ((congrArg Y3.q1 e).trans q1).trans (congrArg Y3.p1 e).symm
  have i2 : GaussG.zsv s2 Y.q2 = GaussG.zsv s2 Y.p2 :=
    ((congrArg Y3.q2 e).trans (q2.trans (xT_true C D).symm)).trans (congrArg Y3.p2 e).symm
  exact ⟨zsv_inj i0, zsv_inj i1, zsv_inj i2⟩
theorem xsge_of {g : Pilot.ChainPX.XSg} {I : XIn} {T : SokC.CT} (Sg : XSgT true 1 0 g I T) : XSgE g I T :=
  ⟨congrArg X3.x0 Sg.hP, congrArg X3.x1 Sg.hP, (congrArg X3.x2 Sg.hP).trans (xT_true _ _),
    congrArg X3.x0 Sg.hR, congrArg X3.x1 Sg.hR, (congrArg X3.x2 Sg.hR).trans (xT_true _ _),
    congrArg Y3.p0 Sg.hW, congrArg Y3.p1 Sg.hW, (congrArg Y3.p2 Sg.hW).trans (xT_true _ _),
    congrArg Y3.p0 Sg.hT, congrArg Y3.p1 Sg.hT,
    (congrArg Y3.p2 Sg.hT).trans ((xT_true _ _).trans (SokC.lsh_sub _ _).symm),
    congrArg Y3.p0 Sg.hA, congrArg Y3.p1 Sg.hA,
    (congrArg Y3.p2 Sg.hA).trans ((xT_true _ _).trans (SokC.lsh_sub _ _).symm),
    congrArg Y3.p0 Sg.hM, congrArg Y3.p1 Sg.hM, (congrArg Y3.p2 Sg.hM).trans (xT_true _ _),
    yq_eq Sg.hW, yq_eq Sg.hT, yq_eq Sg.hA, yq_eq Sg.hM⟩
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS CutSound.SokG
def pnb (eis : Bool) (r i A : ℤ) : Prop :=
  bif eis then (|r| ≤ A ∧ |i| ≤ A ∧ |r - i| ≤ A) else (|r + i| ≤ A ∧ |r - i| ≤ A)
theorem pnb_t {r i A : ℤ} : pnb true r i A ↔ (|r| ≤ A ∧ |i| ≤ A ∧ |r - i| ≤ A) := Iff.rfl
theorem pnb_f {r i A : ℤ} : pnb false r i A ↔ (|r + i| ≤ A ∧ |r - i| ≤ A) := Iff.rfl
theorem abs_eq_le {X Y C : ℤ} (e : X = Y) (h : |Y| ≤ C) : |X| ≤ C := by
  rw [e]
  exact h
theorem abs_sub_le2 (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg]
  exact abs_add_le' (le_refl |x|) (abs_neg y).le
theorem pnb_r {eis : Bool} {r i A : ℤ} (h : pnb eis r i A) : |r| ≤ A ∧ |i| ≤ A := by
  cases eis
  · obtain ⟨h1, h2⟩ := pnb_f.mp h
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨b1, b2⟩ := abs_le.mp h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h1, h2, _⟩ := pnb_t.mp h
    exact ⟨h1, h2⟩
theorem pnb_zero (eis : Bool) : pnb eis 0 0 0 := by
  cases eis <;> simp [pnb]
theorem pnb_congr {eis : Bool} {r i r' i' A : ℤ} (e1 : r = r') (e2 : i = i') (h : pnb eis r i A) : pnb eis r' i' A := by
  rw [← e1, ← e2]
  exact h
theorem pnb_add {eis : Bool} {r1 i1 A1 r2 i2 A2 : ℤ} (h1 : pnb eis r1 i1 A1) (h2 : pnb eis r2 i2 A2) :
    pnb eis (r1 + r2) (i1 + i2) (A1 + A2) := by
  cases eis
  · obtain ⟨a1, a2⟩ := pnb_f.mp h1
    obtain ⟨b1, b2⟩ := pnb_f.mp h2
    exact pnb_f.mpr ⟨abs_eq_le (by ring) (abs_add_le' a1 b1), abs_eq_le (by ring) (abs_add_le' a2 b2)⟩
  · obtain ⟨a1, a2, a3⟩ := pnb_t.mp h1
    obtain ⟨b1, b2, b3⟩ := pnb_t.mp h2
    exact pnb_t.mpr ⟨abs_add_le' a1 b1, abs_add_le' a2 b2, abs_eq_le (by ring) (abs_add_le' a3 b3)⟩
theorem l1_of {a b A : ℤ} (h1 : |a + b| ≤ A) (h2 : |a - b| ≤ A) : |a| + |b| ≤ A := by
  obtain ⟨p1, p2⟩ := abs_le.mp h1
  obtain ⟨q1, q2⟩ := abs_le.mp h2
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] <;>
    linarith
theorem comb_bound {p q A B X1 X2 Z : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ A) (hB : 0 ≤ B)
    (h1 : |X1| ≤ B) (h2 : |X2| ≤ B) (e : Z = p * X1 + q * X2) : |Z| ≤ A * B := by
  rw [e]
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  have k1 := mul_le_mul_of_nonneg_left u1 hp
  have k2 := mul_le_mul_of_nonneg_left l1 hp
  have k3 := mul_le_mul_of_nonneg_left u2 hq
  have k4 := mul_le_mul_of_nonneg_left l2 hq
  have k5 := mul_le_mul_of_nonneg_right hpq hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem hex_unit {c d B : ℤ} (hc : |c| ≤ B) (hd : |d| ≤ B) (hcd : |c - d| ≤ B) (u1 u2 : ℤ)
    (hu : (u1 = 1 ∧ u2 = 0) ∨ (u1 = 1 ∧ u2 = 1) ∨ (u1 = 0 ∧ u2 = 1) ∨ (u1 = -1 ∧ u2 = 0) ∨
      (u1 = -1 ∧ u2 = -1) ∨ (u1 = 0 ∧ u2 = -1)) :
    pnb true (u1 * c - u2 * d) (u1 * d + u2 * c - u2 * d) B := by
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  obtain ⟨e1, e2⟩ := abs_le.mp hcd
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact pnb_t.mpr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
theorem hex_sec {a b c d A B p q u1 u2 v1 v2 : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ A) (hB : 0 ≤ B)
    (ea : a = p * u1 + q * v1) (eb : b = p * u2 + q * v2)
    (hu : pnb true (u1 * c - u2 * d) (u1 * d + u2 * c - u2 * d) B)
    (hv : pnb true (v1 * c - v2 * d) (v1 * d + v2 * c - v2 * d) B) :
    pnb true (a * c - b * d) (a * d + b * c - b * d) (A * B) := by
  obtain ⟨u1', u2', u3'⟩ := pnb_t.mp hu
  obtain ⟨v1', v2', v3'⟩ := pnb_t.mp hv
  subst ea eb
  exact pnb_t.mpr ⟨comb_bound hp hq hpq hB u1' v1' (by ring), comb_bound hp hq hpq hB u2' v2' (by ring),
    comb_bound hp hq hpq hB u3' v3' (by ring)⟩
def pim (eis : Bool) (a b c d : ℤ) : ℤ := bif eis then a * d + b * c - b * d else a * d + b * c
theorem hex_mul {a b c d A B : ℤ} (hx : pnb true a b A) (hy : pnb true c d B) :
    pnb true (a * c - b * d) (pim true a b c d) (A * B) := by
  obtain ⟨ha, hb, hab⟩ := pnb_t.mp hx
  obtain ⟨hc, hd, hcd⟩ := pnb_t.mp hy
  have hB : 0 ≤ B := le_trans (abs_nonneg c) hc
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  obtain ⟨c1, c2⟩ := abs_le.mp hab
  have U := hex_unit hc hd hcd
  show pnb true (a * c - b * d) (a * d + b * c - b * d) (A * B)
  rcases le_total 0 b with h0 | h0 <;> rcases le_total 0 a with h1 | h1 <;> rcases le_total b a with h2 | h2
  · exact hex_sec (p := a - b) (q := b) (u1 := 1) (u2 := 0) (v1 := 1) (v2 := 1) (by linarith) h0 (by linarith) hB
      (by ring) (by ring) (U 1 0 (by norm_num)) (U 1 1 (by norm_num))
  · exact hex_sec (p := a) (q := b - a) (u1 := 1) (u2 := 1) (v1 := 0) (v2 := 1) h1 (by linarith) (by linarith) hB
      (by ring) (by ring) (U 1 1 (by norm_num)) (U 0 1 (by norm_num))
  · exact hex_sec (p := a - b) (q := b) (u1 := 1) (u2 := 0) (v1 := 1) (v2 := 1) (by linarith) h0 (by linarith) hB
      (by ring) (by ring) (U 1 0 (by norm_num)) (U 1 1 (by norm_num))
  · exact hex_sec (p := b) (q := -a) (u1 := 0) (u2 := 1) (v1 := -1) (v2 := 0) h0 (by linarith) (by linarith) hB
      (by ring) (by ring) (U 0 1 (by norm_num)) (U (-1) 0 (by norm_num))
  · exact hex_sec (p := -b) (q := a) (u1 := 0) (u2 := -1) (v1 := 1) (v2 := 0) (by linarith) h1 (by linarith) hB
      (by ring) (by ring) (U 0 (-1) (by norm_num)) (U 1 0 (by norm_num))
  · exact hex_sec (p := -b) (q := a) (u1 := 0) (u2 := -1) (v1 := 1) (v2 := 0) (by linarith) h1 (by linarith) hB
      (by ring) (by ring) (U 0 (-1) (by norm_num)) (U 1 0 (by norm_num))
  · exact hex_sec (p := -a) (q := a - b) (u1 := -1) (u2 := -1) (v1 := 0) (v2 := -1) (by linarith) (by linarith)
      (by linarith) hB (by ring) (by ring) (U (-1) (-1) (by norm_num)) (U 0 (-1) (by norm_num))
  · exact hex_sec (p := b - a) (q := -b) (u1 := -1) (u2 := 0) (v1 := -1) (v2 := -1) (by linarith) (by linarith)
      (by linarith) hB (by ring) (by ring) (U (-1) 0 (by norm_num)) (U (-1) (-1) (by norm_num))
theorem pnb_mul {eis : Bool} {a b c d A B : ℤ} (hx : pnb eis a b A) (hy : pnb eis c d B) :
    pnb eis (a * c - b * d) (pim eis a b c d) (A * B) := by
  cases eis
  · obtain ⟨x1, x2⟩ := pnb_f.mp hx
    obtain ⟨y1, y2⟩ := pnb_f.mp hy
    have g := GaussG.gauss_term a b c d A B (l1_of x1 x2) (l1_of y1 y2)
    exact pnb_f.mpr ⟨le_trans (abs_add_le' (le_refl _) (le_refl _)) g, le_trans (abs_sub_le2 _ _) g⟩
  · exact hex_mul hx hy
theorem pnb_tw {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) : pnb eis t0 t1 1 := by
  cases eis <;> rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> norm_num [pnb]
def NDom (eis : Bool) (ar ai A : ℕ → ℕ → ℤ) : Prop := ∀ l s, pnb eis (ar l s) (ai l s) (A l s)
set_option maxHeartbeats 1000000 in
theorem gconv_bil {n m : ℕ} {fr fi gr gi F G : ℕ → ℤ} (c1 c2 c3 c4 : ℤ)
    (ht : ∀ i j, |c1 * (fr i * gr j) + c2 * (fr i * gi j) + c3 * (fi i * gr j) + c4 * (fi i * gi j)| ≤ F i * G j)
    (k : ℕ) :
    |c1 * gconv n m fr gr k + c2 * gconv n m fr gi k + c3 * gconv n m fi gr k + c4 * gconv n m fi gi k| ≤
      gconv n m F G k := by
  simp only [gconv]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ => ?_))
  by_cases h1 : v.1 < n
  · by_cases h2 : v.2 < m
    · simp only [if_pos h1, if_pos h2]
      exact ht v.1 v.2
    · simp only [if_pos h1, if_neg h2, mul_zero, add_zero, abs_zero, le_refl]
  · simp only [if_neg h1, zero_mul, mul_zero, add_zero, abs_zero, le_refl]
set_option maxHeartbeats 1000000 in
theorem ucv_bil {h La Lb : ℕ} {ar ai br bi A B : ℕ → ℕ → ℤ} (c1 c2 c3 c4 : ℤ)
    (ht : ∀ l1 i l2 j, |c1 * (ar l1 i * br l2 j) + c2 * (ar l1 i * bi l2 j) + c3 * (ai l1 i * br l2 j) +
      c4 * (ai l1 i * bi l2 j)| ≤ A l1 i * B l2 j) (L t : ℕ) :
    |c1 * ucv h La Lb ar br L t + c2 * ucv h La Lb ar bi L t + c3 * ucv h La Lb ai br L t +
      c4 * ucv h La Lb ai bi L t| ≤ ucv h La Lb A B L t := by
  simp only [ucv]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
  by_cases hp : p.1 < La ∧ p.2 < Lb
  · simp only [if_pos hp]
    exact gconv_bil c1 c2 c3 c4 (fun i j => ht p.1 i p.2 j) t
  · simp only [if_neg hp, mul_zero, add_zero, abs_zero, le_refl]
theorem pnb_ucv {eis : Bool} {h La Lb : ℕ} {ar ai br bi A B : ℕ → ℕ → ℤ} (x1 x2 x3 y1 y2 y3 : ℤ)
    (hp : ∀ l1 i l2 j, pnb eis (x1 * (ar l1 i * br l2 j) + x2 * (ar l1 i * bi l2 j + ai l1 i * br l2 j) +
      x3 * (ai l1 i * bi l2 j)) (y1 * (ar l1 i * br l2 j) + y2 * (ar l1 i * bi l2 j + ai l1 i * br l2 j) +
      y3 * (ai l1 i * bi l2 j)) (A l1 i * B l2 j)) (L t : ℕ) :
    pnb eis (x1 * ucv h La Lb ar br L t + x2 * (ucv h La Lb ar bi L t + ucv h La Lb ai br L t) +
        x3 * ucv h La Lb ai bi L t)
      (y1 * ucv h La Lb ar br L t + y2 * (ucv h La Lb ar bi L t + ucv h La Lb ai br L t) +
        y3 * ucv h La Lb ai bi L t) (ucv h La Lb A B L t) := by
  cases eis
  · exact pnb_f.mpr
      ⟨abs_eq_le (by ring) (ucv_bil (ar := ar) (ai := ai) (br := br) (bi := bi) (x1 + y1) (x2 + y2) (x2 + y2)
          (x3 + y3) (fun l1 i l2 j => abs_eq_le (by ring) (pnb_f.mp (hp l1 i l2 j)).1) L t),
        abs_eq_le (by ring) (ucv_bil (ar := ar) (ai := ai) (br := br) (bi := bi) (x1 - y1) (x2 - y2) (x2 - y2)
          (x3 - y3) (fun l1 i l2 j => abs_eq_le (by ring) (pnb_f.mp (hp l1 i l2 j)).2) L t)⟩
  · exact pnb_t.mpr
      ⟨abs_eq_le (by ring) (ucv_bil (ar := ar) (ai := ai) (br := br) (bi := bi) x1 x2 x2 x3
          (fun l1 i l2 j => abs_eq_le (by ring) (pnb_t.mp (hp l1 i l2 j)).1) L t),
        abs_eq_le (by ring) (ucv_bil (ar := ar) (ai := ai) (br := br) (bi := bi) y1 y2 y2 y3
          (fun l1 i l2 j => abs_eq_le (by ring) (pnb_t.mp (hp l1 i l2 j)).2.1) L t),
        abs_eq_le (by ring) (ucv_bil (ar := ar) (ai := ai) (br := br) (bi := bi) (x1 - y1) (x2 - y2) (x2 - y2)
          (x3 - y3) (fun l1 i l2 j => abs_eq_le (by ring) (pnb_t.mp (hp l1 i l2 j)).2.2) L t)⟩
theorem pt_a {eis : Bool} (t0 t1 : ℤ) {xr xi yr yi A B : ℤ} (hx : pnb eis xr xi A) (hy : pnb eis yr yi B) :
    pnb eis ((krc eis t0 t1).a1 * (xr * yr) + (krc eis t0 t1).a2 * (xr * yi + xi * yr) +
        (krc eis t0 t1).a3 * (xi * yi))
      ((kic eis t0 t1).a1 * (xr * yr) + (kic eis t0 t1).a2 * (xr * yi + xi * yr) + (kic eis t0 t1).a3 * (xi * yi))
      (A * B) := by
  refine pnb_congr ?_ ?_ (pnb_mul hx hy) <;> cases eis <;>
    simp only [krc, kic, pim, Bool.cond_true, Bool.cond_false] <;> ring
theorem pt_b {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {xr xi yr yi A B : ℤ}
    (hx : pnb eis xr xi A) (hy : pnb eis yr yi B) :
    pnb eis ((krc eis t0 t1).b1 * (xr * yr) + (krc eis t0 t1).b2 * (xr * yi + xi * yr) +
        (krc eis t0 t1).b3 * (xi * yi))
      ((kic eis t0 t1).b1 * (xr * yr) + (kic eis t0 t1).b2 * (xr * yi + xi * yr) + (kic eis t0 t1).b3 * (xi * yi))
      (A * B) := by
  have q := pnb_mul (pnb_tw ht) (pnb_mul hx hy)
  rw [one_mul] at q
  refine pnb_congr ?_ ?_ q <;> cases eis <;> simp only [krc, kic, pim, Bool.cond_true, Bool.cond_false] <;> ring
theorem pnb_rmulT {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {h La Lb : ℕ}
    {ar ai br bi A B : ℕ → ℕ → ℤ} (ha : NDom eis ar ai A) (hb : NDom eis br bi B) :
    NDom eis
      (fun l s => ChainLinkT.rmulT h La Lb (krc eis t0 t1).a1 (krc eis t0 t1).a2 (krc eis t0 t1).a3
        (krc eis t0 t1).b1 (krc eis t0 t1).b2 (krc eis t0 t1).b3 ar ai br bi l s)
      (fun l s => ChainLinkT.rmulT h La Lb (kic eis t0 t1).a1 (kic eis t0 t1).a2 (kic eis t0 t1).a3
        (kic eis t0 t1).b1 (kic eis t0 t1).b2 (kic eis t0 t1).b3 ar ai br bi l s)
      (fdat h (ucv h La Lb A B)) := by
  intro l s
  simp only [ChainLinkT.rmulT, fdat]
  split_ifs
  · exact pnb_add (pnb_ucv _ _ _ _ _ _ (fun l1 i l2 j => pt_a t0 t1 (ha l1 i) (hb l2 j)) (l - 1) s)
      (pnb_ucv _ _ _ _ _ _ (fun l1 i l2 j => pt_b ht (ha l1 i) (hb l2 j)) (l - 1) (h + s))
  · exact pnb_zero eis
theorem pnb_lsh {eis : Bool} {ar ai A : ℕ → ℕ → ℤ} (h : NDom eis ar ai A) : NDom eis (lsh ar) (lsh ai) (lsh A) := by
  intro l s
  show pnb eis (if 1 ≤ l then ar (l - 1) s else 0) (if 1 ≤ l then ai (l - 1) s else 0)
    (if 1 ≤ l then A (l - 1) s else 0)
  split_ifs
  · exact h _ _
  · exact pnb_zero eis
theorem lev_step {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {h La Lb : ℕ}
    {ar ai br bi Er Ei : ℕ → ℕ → ℤ} {G H : ℕ → ℕ → ℕ} (ha : NDom eis ar ai (castA G))
    (hb : NDom eis br bi (castA H))
    (er : ∀ l s, Er l s = ChainLinkT.rmulT h La Lb (krc eis t0 t1).a1 (krc eis t0 t1).a2 (krc eis t0 t1).a3
      (krc eis t0 t1).b1 (krc eis t0 t1).b2 (krc eis t0 t1).b3 ar ai br bi l s)
    (ei : ∀ l s, Ei l s = ChainLinkT.rmulT h La Lb (kic eis t0 t1).a1 (kic eis t0 t1).a2 (kic eis t0 t1).a3
      (kic eis t0 t1).b1 (kic eis t0 t1).b2 (kic eis t0 t1).b3 ar ai br bi l s) :
    NDom eis Er Ei (castA (fdat h (ucv h La Lb G H))) := by
  rw [castA_fdat, castA_ucv]
  intro l s
  rw [er l s, ei l s]
  exact pnb_rmulT ht ha hb l s
theorem nd_dr {eis : Bool} {ar ai A : ℕ → ℕ → ℤ} (h : NDom eis ar ai A) : Dom ar A := fun l s => (pnb_r (h l s)).1
theorem nd_di {eis : Bool} {ar ai A : ℕ → ℕ → ℤ} (h : NDom eis ar ai A) : Dom ai A := fun l s => (pnb_r (h l s)).2
theorem nd_dom_x {eis : Bool} {ar ai A : ℕ → ℕ → ℤ} (h : NDom eis ar ai A) : Dom (xT eis ar ai) A := by
  intro l s
  have q := h l s
  cases eis
  · obtain ⟨q1, _⟩ := pnb_f.mp q
    exact abs_eq_le (show xT false ar ai l s = ar l s + ai l s by simp only [xT, Bool.cond_false, zlc]; ring) q1
  · obtain ⟨_, _, q3⟩ := pnb_t.mp q
    exact abs_eq_le (show xT true ar ai l s = ar l s - ai l s by simp only [xT, Bool.cond_true, zlc]; ring) q3
theorem nd_dom_q {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {C D B : ℕ → ℕ → ℤ}
    (hb : NDom eis C D B) :
    Dom (yQ0 t0 t1 C D) B ∧ Dom (yQ1 eis t0 t1 C D) B ∧ Dom (yQ2 eis t0 t1 C D) B := by
  have hq : NDom eis (fun l s => t0 * C l s - t1 * D l s) (fun l s => pim eis t0 t1 (C l s) (D l s)) B := by
    intro l s
    have q := pnb_mul (pnb_tw ht) (hb l s)
    rw [one_mul] at q
    exact q
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · exact abs_eq_le (by simp only [yQ0, zlc]; ring) (pnb_r (hq l s)).1
  · exact abs_eq_le (by cases eis <;> simp only [yQ1, pim, zlc, Bool.cond_true, Bool.cond_false] <;> ring) (pnb_r (hq l s)).2
  · exact abs_eq_le (by cases eis <;> simp only [yQ2, xT, pim, zlc, Bool.cond_true, Bool.cond_false] <;> ring)
      (nd_dom_x hq l s)
theorem fd2_dom {h : ℕ} {u v U : ℕ → ℕ → ℤ} (hu : Dom u U) (hv : Dom v U) :
    Dom (fdat2 h u v) (fdat h U) ∧ Dom (fgar2 h u v) (fgar h U) := by
  constructor
  · intro L s
    show |(if 1 ≤ L then u (L - 1) s + v (L - 1) (h + s) else 0)| ≤
      (if 1 ≤ L then U (L - 1) s + U (L - 1) (h + s) else 0)
    split_ifs
    · exact abs_add_le' (hu _ _) (hv _ _)
    · simp
  · intro L s
    show |(if 1 ≤ L then v (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0)| ≤
      (if 1 ≤ L then U (L - 1) s else 0) + (if 2 ≤ L then U (L - 2) (h + s) else 0)
    have t1 : |(if 1 ≤ L then v (L - 1) s else 0)| ≤ (if 1 ≤ L then U (L - 1) s else 0) := by
      split_ifs
      · exact hv _ _
      · simp
    have t2 : |(if 2 ≤ L then u (L - 2) (h + s) else 0)| ≤ (if 2 ≤ L then U (L - 2) (h + s) else 0) := by
      split_ifs
      · exact hu _ _
      · simp
    exact abs_add_le' t1 t2
theorem sb_fold2 {h w b m La Lb : ℕ} (hbw : b + 2 ≤ w) {x p q : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (dx : Dom x (castA A)) (dp : Dom p (castA B)) (dq : Dom q (castA B))
    (hB : ∀ l < m, ∀ s < h, fdat h (ucv h La Lb A B) l s < 2^b) :
    SB h w m (fpg2 h La Lb x p q) (fpd2 h La Lb x p q) := by
  have up : Dom (ucv h La Lb x p) (castA (ucv h La Lb A B)) := by
    rw [castA_ucv]
    exact ucv_dom dx dp
  have uq : Dom (ucv h La Lb x q) (castA (ucv h La Lb A B)) := by
    rw [castA_ucv]
    exact ucv_dom dx dq
  obtain ⟨d1, d2⟩ := fd2_dom (h := h) up uq
  have d1' : Dom (fpd2 h La Lb x p q) (castA (fdat h (ucv h La Lb A B))) := by
    rw [castA_fdat]
    exact d1
  have d2' : Dom (fpg2 h La Lb x p q) (castA (fgar h (ucv h La Lb A B))) := by
    rw [castA_fgar]
    exact d2
  exact sb_of_dom d2' d1' (garb_bound hbw hB) (data_bound hbw hB)
theorem kx_of {h w b M La Lb : ℕ} (hbw : b + 2 ≤ w) {X : X3} {Y : Y3} {A B : ℕ → ℕ → ℕ}
    (dX : Dom X.x0 (castA A) ∧ Dom X.x1 (castA A) ∧ Dom X.x2 (castA A))
    (dY : Dom Y.p0 (castA B) ∧ Dom Y.q0 (castA B) ∧ Dom Y.p1 (castA B) ∧ Dom Y.q1 (castA B) ∧
      Dom Y.p2 (castA B) ∧ Dom Y.q2 (castA B))
    (hB : ∀ l < M, ∀ s < h, fdat h (ucv h La Lb A B) l s < 2^b) : KX h w M La Lb X Y :=
  ⟨sb_fold2 hbw dX.1 dY.1 dY.2.1 hB, sb_fold2 hbw dX.2.1 dY.2.2.1 dY.2.2.2.1 hB,
    sb_fold2 hbw dX.2.2 dY.2.2.2.2.1 dY.2.2.2.2.2 hB⟩
theorem xdom {eis : Bool} {a0 a1 a2 : Bool} {X : X3} {Xr Xi A : ℕ → ℕ → ℤ}
    (hX : xsv a0 a1 a2 X = prX eis Xr Xi) (dX : NDom eis Xr Xi A) : Dom X.x0 A ∧ Dom X.x1 A ∧ Dom X.x2 A :=
  ⟨SokC.dom_raw (congrArg X3.x0 hX) (nd_dr dX), SokC.dom_raw (congrArg X3.x1 hX) (nd_di dX),
    SokC.dom_raw (congrArg X3.x2 hX) (nd_dom_x dX)⟩
theorem ydom {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {b0 b1 b2 : Bool} {Y : Y3}
    {Yr Yi B : ℕ → ℕ → ℤ} (hY : ysv b0 b1 b2 Y = prY eis t0 t1 Yr Yi) (dY : NDom eis Yr Yi B) :
    Dom Y.p0 B ∧ Dom Y.q0 B ∧ Dom Y.p1 B ∧ Dom Y.q1 B ∧ Dom Y.p2 B ∧ Dom Y.q2 B := by
  obtain ⟨q0, q1, q2⟩ := nd_dom_q ht dY
  exact ⟨SokC.dom_raw (congrArg Y3.p0 hY) (nd_dr dY), SokC.dom_raw (congrArg Y3.q0 hY) q0,
    SokC.dom_raw (congrArg Y3.p1 hY) (nd_di dY), SokC.dom_raw (congrArg Y3.q1 hY) q1,
    SokC.dom_raw (congrArg Y3.p2 hY) (nd_dom_x dY), SokC.dom_raw (congrArg Y3.q2 hY) q2⟩
theorem xdomP {eis : Bool} {Xr Xi A : ℕ → ℕ → ℤ} (dX : NDom eis Xr Xi A) :
    Dom (prX eis Xr Xi).x0 A ∧ Dom (prX eis Xr Xi).x1 A ∧ Dom (prX eis Xr Xi).x2 A :=
  ⟨nd_dr dX, nd_di dX, nd_dom_x dX⟩
theorem ydomP {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) {Yr Yi B : ℕ → ℕ → ℤ}
    (dY : NDom eis Yr Yi B) :
    Dom (prY eis t0 t1 Yr Yi).p0 B ∧ Dom (prY eis t0 t1 Yr Yi).q0 B ∧ Dom (prY eis t0 t1 Yr Yi).p1 B ∧
      Dom (prY eis t0 t1 Yr Yi).q1 B ∧ Dom (prY eis t0 t1 Yr Yi).p2 B ∧ Dom (prY eis t0 t1 Yr Yi).q2 B :=
  ⟨nd_dr dY, (nd_dom_q ht dY).1, nd_di dY, (nd_dom_q ht dY).2.1, nd_dom_x dY, (nd_dom_q ht dY).2.2⟩
structure DomX (eis : Bool) (tau : ℕ) (t0 t1 : ℤ) (g : Pilot.ChainPX.XSg) (I : XIn) (T : SokC.CT)
    (J : ChainG.GIn) : Prop where
  sg : XSgT eis t0 t1 g I T
  tw : TwOK eis tau t0 t1
  n0 : I.n0 = J.n0
  nw : I.nw = J.nw
  nr : I.nr = J.nr
  nt : I.nt = 1 + I.nr
  na : I.na = 1 + J.na
  nm : I.nm = J.nm
  dp : NDom eis T.P0re T.P0im (castA J.p0)
  dw : NDom eis T.Wre T.Wim (castA J.wv)
  dr : NDom eis T.R1re T.R1im (castA J.r1)
  da : NDom eis T.Are T.Aim (castA J.av)
  dm : NDom eis T.Amre T.Amim (castA J.am)
theorem pnb_of_dom2 {ar ai A : ℕ → ℕ → ℤ} (h : GaussG.Dom2 ar ai A) : NDom false ar ai A := by
  intro l s
  exact pnb_f.mpr ⟨le_trans (abs_add_le' (le_refl _) (le_refl _)) (h l s), le_trans (abs_sub_le2 _ _) (h l s)⟩
set_option maxHeartbeats 4000000 in
theorem sokcx_of_dom {h w b : ℕ} (hbw : b + 2 ≤ w) {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} {g : Pilot.ChainPX.XSg}
    {I : XIn} {T : SokC.CT} {J : ChainG.GIn} (m : ChainG.Len) (D : DomX eis tau t0 t1 g I T J)
    (B2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2^b) (B3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2^b)
    (B4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2^b) (B5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2^b)
    (B6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2^b) (B7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2^b) :
    SOKCX eis t0 t1 h w g I m := by
  have AT := atchain_cx eis t0 t1 h D.sg m J.na D.nt D.na
  have L2 : NDom eis (xr2 h g I) (xi2 eis h g I) (castA (ChainG.g2 h J)) := by
    rw [SokC.g2_cast, ← D.n0, ← D.nw, ← D.nr]
    intro l s
    have e1 : xr2 h g I l s = _ := AT.r2 l s
    have e2 : xi2 eis h g I l s = _ := AT.i2 l s
    rw [e1, e2]
    exact pnb_add (pnb_rmulT D.tw D.dp D.dw l s) (pnb_rmulT D.tw D.dr (pnb_lsh D.dr) l s)
  have L3 : NDom eis (cx3r eis h g I m) (cx3i eis h g I m) (castA (ChainG.g3 h J m)) := by
    have q := lev_step D.tw L2 D.dm AT.r3 AT.i3
    rw [D.nm] at q
    exact q
  have L4 : NDom eis (cx4r h (cxd eis t0 t1 h g I) m) (cx4i h (cxd eis t0 t1 h g I) m)
      (castA (ChainG.g4 h J m)) := lev_step D.tw L2 L2 AT.r4 AT.i4
  have dA : NDom eis (lsh T.Are) (lsh T.Aim) (castA (lsh J.av)) := by
    rw [castA_lsh]
    exact pnb_lsh D.da
  have dR : NDom eis (lsh T.R1re) (lsh T.R1im) (castA (lsh J.r1)) := by
    rw [castA_lsh]
    exact pnb_lsh D.dr
  have L5 : NDom eis (cx5r h (cxd eis t0 t1 h g I) m) (cx5i h (cxd eis t0 t1 h g I) m)
      (castA (ChainG.g5 h J m)) := lev_step D.tw L4 dA AT.r5 AT.i5
  have L6 : NDom eis (cx6r h (cxd eis t0 t1 h g I) m) (cx6i h (cxd eis t0 t1 h g I) m)
      (castA (ChainG.g6 h J m)) := lev_step D.tw L4 L2 AT.r6 AT.i6
  have L7 : NDom eis (cx7r h (cxd eis t0 t1 h g I) m) (cx7i h (cxd eis t0 t1 h g I) m)
      (castA (ChainG.g7 h J m)) := lev_step D.tw L5 L2 AT.r7 AT.i7
  have hBa : ∀ l < m.m2, ∀ s < h, fdat h (ucv h I.n0 I.nw J.p0 J.wv) l s < 2^b := by
    rw [D.n0, D.nw]
    intro l hl s hs
    have q := B2 l hl s hs
    have e : ChainG.g2 h J l s = fdat h (ucv h J.n0 J.nw J.p0 J.wv) l s +
        fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1)) l s := rfl
    omega
  have hBr : ∀ l < m.m2, ∀ s < h, fdat h (ucv h I.nr I.nt J.r1 (lsh J.r1)) l s < 2^b := by
    rw [D.nt, D.nr]
    intro l hl s hs
    have q := B2 l hl s hs
    have e : ChainG.g2 h J l s = fdat h (ucv h J.n0 J.nw J.p0 J.wv) l s +
        fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1)) l s := rfl
    omega
  have hB3 : ∀ l < m.m3, ∀ s < h, fdat h (ucv h m.m2 I.nm (ChainG.g2 h J) J.am) l s < 2^b := by
    rw [D.nm]
    exact B3
  have hB5 : ∀ l < m.m5, ∀ s < h, fdat h (ucv h m.m4 I.na (ChainG.g4 h J m) (lsh J.av)) l s < 2^b := by
    rw [D.na]
    exact B5
  exact ⟨⟨kx_of hbw (xdom D.sg.hP D.dp) (ydom D.tw D.sg.hW D.dw) hBa,
      kx_of hbw (xdom D.sg.hR D.dr) (ydom D.tw D.sg.hT dR) hBr,
      SokC.dr_of_dom hbw (nd_dr L2) B2, SokC.dr_of_dom hbw (nd_di L2) B2,
      kx_of hbw (xdomP L2) (ydom D.tw D.sg.hM D.dm) hB3,
      SokC.dr_of_dom hbw (nd_dr L3) B3, SokC.dr_of_dom hbw (nd_di L3) B3⟩,
    ⟨kx_of hbw (xdomP L2) (ydomP D.tw L2) B4,
      SokC.dr_of_dom hbw (nd_dr L4) B4, SokC.dr_of_dom hbw (nd_di L4) B4,
      kx_of hbw (xdomP L4) (ydom D.tw D.sg.hA dA) hB5,
      SokC.dr_of_dom hbw (nd_dr L5) B5, SokC.dr_of_dom hbw (nd_di L5) B5,
      kx_of hbw (xdomP L4) (ydomP D.tw L2) B6,
      SokC.dr_of_dom hbw (nd_dr L6) B6, SokC.dr_of_dom hbw (nd_di L6) B6,
      kx_of hbw (xdomP L5) (ydomP D.tw L2) B7,
      SokC.dr_of_dom hbw (nd_dr L7) B7, SokC.dr_of_dom hbw (nd_di L7) B7⟩⟩
theorem bodyR_eq {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (negPW : Bool) (x : Pilot.Check95.WR)
    (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyR tau h w cs negPW x k =
      Pilot.ChainPX.chainRc (Pilot.CheckP.foldC tau h w) cs w negPW x.P0 (x.W * Pilot.CheckP.foldC tau h w) x.R1
        (x.R1 * (Pilot.CheckP.foldC tau h w <<< (2 * h * w))) (x.A * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
        (x.Am * Pilot.CheckP.foldC tau h w) (fun F => k (x.toList.all (fun v => Nat.ble 1 v)) F) := by
  simp only [Pilot.CheckP.bodyR, ChainUW.natStrict_eq]
  try rfl
theorem bodyRt_eq {α : Type} (h w m3 : ℕ) (cs : Pilot.ChainH.CS) (negPW : Bool) (x : Pilot.Check95.WR)
    (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyRt h w m3 cs negPW x k =
      Pilot.ChainPX.chainRt h cs w m3 negPW x.P0 (x.W * Pilot.ChainH.cm h w) x.R1
        (x.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w))) (x.A * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (x.Am * Pilot.ChainH.cm h w) (fun F => k (x.toList.all (fun v => Nat.ble 1 v)) F) := by
  simp only [Pilot.CheckP.bodyRt, ChainUW.natStrict_eq]
  try rfl
theorem bodyGT_eq {α : Type} (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR)
    (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T k =
      Pilot.ChainH.chainG h cu w G.P0 (G.W * Pilot.ChainH.cm h w) G.R1 (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.Am * Pilot.ChainH.cm h w) (fun FG =>
        Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D =>
          k (D.all (fun d => d == 0) && FG.all (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0) &&
            G.toList.all (fun v => Nat.ble 1 v)) FG)) := by
  simp only [Pilot.CheckP.bodyGT, ChainUW.natStrict_eq]
  try rfl
theorem bodyGTs_eq {α : Type} (h w b m3 s TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU)
    (G T : Pilot.Check95.WR) (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T k =
      Pilot.ChainPX.chainGs h cu w m3 s G.P0 (G.W * Pilot.ChainH.cm h w) G.R1
        (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.Am * Pilot.ChainH.cm h w) (fun FG =>
        Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D =>
          k (D.all (fun d => d == 0) && FG.all (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0) &&
            G.toList.all (fun v => Nat.ble 1 v)) FG)) := by
  simp only [Pilot.CheckP.bodyGTs, ChainUW.natStrict_eq]
  try rfl
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.DomQ
open Finset LinkG ChainLinkG OrdQD
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
def gQ (S : Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) : ChainG.GIn :=
  ⟨n, n + 1, n, n, n + 1,
    fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), P0 x (a0 + l),
    fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), W x (a0 + l),
    fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), R1 x (a0 + l),
    fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), A x (a0 + l),
    fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), Am x (a0 + l)⟩
theorem prj_le (S : Slot G h) {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1) (F : G → ℕ → ℕ) (L s : ℕ) :
    |prjc S c F L s| ≤ ((∑ x ∈ univ.filter (fun x : G => S.sl x = s), F x L : ℕ) : ℤ) := by
  unfold prjc LaneG.prj
  rw [Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  have h0 : (0 : ℤ) ≤ (F x L : ℤ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right (hc x) h0).trans (le_of_eq (one_mul _))
theorem prj_add (S : Slot G h) (a b : G → ℤ) (F : G → ℕ → ℕ) (L s : ℕ) :
    prjc S a F L s + prjc S b F L s = prjc S (fun x => a x + b x) F L s := by
  unfold prjc LaneG.prj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  show a x * (F x L : ℤ) + b x * (F x L : ℤ) = (a x + b x) * (F x L : ℤ)
  ring
theorem prj_sub (S : Slot G h) (a b : G → ℤ) (F : G → ℕ → ℕ) (L s : ℕ) :
    prjc S a F L s - prjc S b F L s = prjc S (fun x => a x - b x) F L s := by
  unfold prjc LaneG.prj
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  show a x * (F x L : ℤ) - b x * (F x L : ℤ) = (a x - b x) * (F x L : ℤ)
  ring
theorem ndom_arr (S : Slot G h) {eis : Bool} {cr ci : G → ℤ} (hb : ∀ x, ChainCXS.pnb eis (cr x) (ci x) 1)
    (a0 : ℕ) (F : G → ℕ → ℕ) :
    ChainCXS.NDom eis (fun l s => prjc S cr F (a0 + l) s) (fun l s => prjc S ci F (a0 + l) s)
      (SokG.castA (fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), F x (a0 + l))) := by
  intro l s
  cases eis
  · have hb' := fun x => ChainCXS.pnb_f.mp (hb x)
    apply ChainCXS.pnb_f.mpr
    show |prjc S cr F (a0 + l) s + prjc S ci F (a0 + l) s| ≤ _ ∧ |prjc S cr F (a0 + l) s - prjc S ci F (a0 + l) s| ≤ _
    rw [prj_add, prj_sub]
    exact ⟨prj_le S (fun x => (hb' x).1) F (a0 + l) s, prj_le S (fun x => (hb' x).2) F (a0 + l) s⟩
  · have hb' := fun x => ChainCXS.pnb_t.mp (hb x)
    apply ChainCXS.pnb_t.mpr
    show |prjc S cr F (a0 + l) s| ≤ _ ∧ |prjc S ci F (a0 + l) s| ≤ _ ∧
      |prjc S cr F (a0 + l) s - prjc S ci F (a0 + l) s| ≤ _
    rw [prj_sub]
    exact ⟨prj_le S (fun x => (hb' x).1) F (a0 + l) s, prj_le S (fun x => (hb' x).2.1) F (a0 + l) s,
      prj_le S (fun x => (hb' x).2.2) F (a0 + l) s⟩
theorem domIn_irQ (S : Slot G h) {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    SokG.DomIn (irQ S c a0 n P0 W R1 A Am) (gQ S a0 n P0 W R1 A Am) where
  n0 := rfl
  nw := rfl
  nr := rfl
  na := rfl
  nm := rfl
  p0 := fun l s => prj_le S hc P0 (a0 + l) s
  wv := fun l s => prj_le S hc W (a0 + l) s
  r1 := fun l s => prj_le S hc R1 (a0 + l) s
  av := fun l s => prj_le S hc A (a0 + l) s
  am := fun l s => prj_le S hc Am (a0 + l) s
theorem ndom_ctQ (S : Slot G h) {eis : Bool} {cr ci : G → ℤ} (hb : ∀ x, ChainCXS.pnb eis (cr x) (ci x) 1)
    (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    ChainCXS.NDom eis (ctQ S cr ci a0 P0 W R1 A Am).P0re (ctQ S cr ci a0 P0 W R1 A Am).P0im
        (SokG.castA (gQ S a0 n P0 W R1 A Am).p0) ∧
      ChainCXS.NDom eis (ctQ S cr ci a0 P0 W R1 A Am).Wre (ctQ S cr ci a0 P0 W R1 A Am).Wim
        (SokG.castA (gQ S a0 n P0 W R1 A Am).wv) ∧
      ChainCXS.NDom eis (ctQ S cr ci a0 P0 W R1 A Am).R1re (ctQ S cr ci a0 P0 W R1 A Am).R1im
        (SokG.castA (gQ S a0 n P0 W R1 A Am).r1) ∧
      ChainCXS.NDom eis (ctQ S cr ci a0 P0 W R1 A Am).Are (ctQ S cr ci a0 P0 W R1 A Am).Aim
        (SokG.castA (gQ S a0 n P0 W R1 A Am).av) ∧
      ChainCXS.NDom eis (ctQ S cr ci a0 P0 W R1 A Am).Amre (ctQ S cr ci a0 P0 W R1 A Am).Amim
        (SokG.castA (gQ S a0 n P0 W R1 A Am).am) :=
  ⟨ndom_arr S hb a0 P0, ndom_arr S hb a0 W, ndom_arr S hb a0 R1, ndom_arr S hb a0 A, ndom_arr S hb a0 Am⟩
end Gen
def chB (t : Pilot.NodesL.Tab) (kd : List ℕ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun x => decide (t.chA 0 x = 1) && Pilot.NodesL.allBelow t.J (fun j =>
    decide ((-1 ≤ t.chA j x ∧ t.chA j x ≤ 1) ∧
      (kd.getD j 0 ≠ 1 ∨ ((-1 ≤ t.chA j x + t.chA (j + 1) x ∧ t.chA j x + t.chA (j + 1) x ≤ 1) ∧
        (-1 ≤ t.chA j x - t.chA (j + 1) x ∧ t.chA j x - t.chA (j + 1) x ≤ 1))) ∧
      (kd.getD j 0 ≠ 3 ∨ ((-1 ≤ t.chA (j + 1) x ∧ t.chA (j + 1) x ≤ 1) ∧
        (-1 ≤ t.chA j x - t.chA (j + 1) x ∧ t.chA j x - t.chA (j + 1) x ≤ 1))))))
theorem chB_spec {t : Pilot.NodesL.Tab} {kd : List ℕ} (hC : chB t kd = true) :
    ∀ x < t.nc, t.chA 0 x = 1 ∧ ∀ j < t.J, (-1 ≤ t.chA j x ∧ t.chA j x ≤ 1) ∧
      (kd.getD j 0 ≠ 1 ∨ ((-1 ≤ t.chA j x + t.chA (j + 1) x ∧ t.chA j x + t.chA (j + 1) x ≤ 1) ∧
        (-1 ≤ t.chA j x - t.chA (j + 1) x ∧ t.chA j x - t.chA (j + 1) x ≤ 1))) ∧
      (kd.getD j 0 ≠ 3 ∨ ((-1 ≤ t.chA (j + 1) x ∧ t.chA (j + 1) x ≤ 1) ∧
        (-1 ≤ t.chA j x - t.chA (j + 1) x ∧ t.chA j x - t.chA (j + 1) x ≤ 1))) := by
  unfold chB at hC
  simp only [Bool.and_eq_true, ClassQ.allBelow_iff, decide_eq_true_eq] at hC
  exact hC
section Units
variable {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {kd : List ℕ}
theorem ch0_one (hR : ClassQ.resB t q = true) (hC : chB t kd = true) (x : (ZMod q)ˣ) : ClassQ.chq t 0 x = 1 :=
  ((chB_spec hC) (ClassQ.ixq t x) (ClassQ.ix_spec hR x).1).1
theorem chq_abs (hR : ClassQ.resB t q = true) (hC : chB t kd = true) {j : ℕ} (hj : j < t.J) (x : (ZMod q)ˣ) :
    |ClassQ.chq t j x| ≤ 1 := by
  have e := ((((chB_spec hC) (ClassQ.ixq t x) (ClassQ.ix_spec hR x).1).2 j hj).1)
  exact abs_le.mpr ⟨e.1, e.2⟩
theorem pnb_gauss (hR : ClassQ.resB t q = true) (hC : chB t kd = true) {j : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 1) (x : (ZMod q)ˣ) :
    ChainCXS.pnb false (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := by
  have e := ((((chB_spec hC) (ClassQ.ixq t x) (ClassQ.ix_spec hR x).1).2 j hj).2.1).resolve_left
    (fun hne => hne hk)
  exact ChainCXS.pnb_f.mpr ⟨abs_le.mpr e.1, abs_le.mpr e.2⟩
theorem pnb_eis (hR : ClassQ.resB t q = true) (hC : chB t kd = true) {j : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 3) (x : (ZMod q)ˣ) :
    ChainCXS.pnb true (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := by
  have e0 := ((((chB_spec hC) (ClassQ.ixq t x) (ClassQ.ix_spec hR x).1).2 j hj).1)
  have e := ((((chB_spec hC) (ClassQ.ixq t x) (ClassQ.ix_spec hR x).1).2 j hj).2.2).resolve_left
    (fun hne => hne hk)
  exact ChainCXS.pnb_t.mpr ⟨abs_le.mpr e0, abs_le.mpr e.1, abs_le.mpr e.2⟩
end Units
end CutSound.DomQ
end
end
section
noncomputable section
namespace CutSound.S1DigQ
open Finset PairTree
abbrev CfgT : Type := List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool))
def relabT (t : Pilot.NodesL.Tab) (u h : ℕ) : Pilot.NodesL.Tab :=
  { t with sl := t.sl.map (fun s => Nat.mod (u * s) h) }
theorem mod_mul_zero (u h : ℕ) : Nat.mod (u * 0) h = 0 :=
  (congrArg (fun z => Nat.mod z h) (Nat.mul_zero u)).trans (Nat.zero_mod h)
theorem getD_mapm (u h : ℕ) : ∀ (l : List ℕ) (x : ℕ),
    (l.map (fun s => Nat.mod (u * s) h)).getD x 0 = Nat.mod (u * l.getD x 0) h
  | [], 0 => (mod_mul_zero u h).symm
  | [], _ + 1 => (mod_mul_zero u h).symm
  | _ :: _, 0 => rfl
  | _ :: l, x + 1 => getD_mapm u h l x
theorem slA_relab (t : Pilot.NodesL.Tab) (u h x : ℕ) : (relabT t u h).slA x = Nat.mod (u * t.slA x) h :=
  getD_mapm u h t.sl x
theorem J_relab (t : Pilot.NodesL.Tab) (u h : ℕ) : (relabT t u h).J = t.J := rfl
theorem resB_relab (t : Pilot.NodesL.Tab) (u h q : ℕ) : ClassQ.resB (relabT t u h) q = ClassQ.resB t q := rfl
theorem chB_relab (t : Pilot.NodesL.Tab) (u h : ℕ) (kd : List ℕ) : DomQ.chB (relabT t u h) kd = DomQ.chB t kd :=
  rfl
theorem mulIx_relab (t : Pilot.NodesL.Tab) (u h q a b : ℕ) :
    ClassQ.mulIx (relabT t u h) q a b = ClassQ.mulIx t q a b := rfl
theorem mod_mul_add (u x y h : ℕ) :
    Nat.mod (u * Nat.mod (x + y) h) h = Nat.mod (Nat.mod (u * x) h + Nat.mod (u * y) h) h := by
  have e1 : Nat.mod (u * Nat.mod (x + y) h) h = Nat.mod (Nat.mod u h * Nat.mod (Nat.mod (x + y) h) h) h :=
    Nat.mul_mod _ _ _
  have e2 : Nat.mod (Nat.mod (x + y) h) h = Nat.mod (x + y) h := Nat.mod_mod _ _
  have e3 : Nat.mod (u * (x + y)) h = Nat.mod (Nat.mod u h * Nat.mod (x + y) h) h := Nat.mul_mod _ _ _
  have e4 : Nat.mod (u * x + u * y) h = Nat.mod (Nat.mod (u * x) h + Nat.mod (u * y) h) h := Nat.add_mod _ _ _
  have e5 : u * (x + y) = u * x + u * y := Nat.mul_add u x y
  rw [e1, e2, ← e3, e5, e4]
theorem mod_inv {u v h a : ℕ} (hv : Nat.mod (v * u) h = 1) (ha : a < h) : Nat.mod (v * Nat.mod (u * a) h) h = a := by
  have e1 : Nat.mod (v * Nat.mod (u * a) h) h = Nat.mod (Nat.mod v h * Nat.mod (Nat.mod (u * a) h) h) h :=
    Nat.mul_mod _ _ _
  have e2 : Nat.mod (Nat.mod (u * a) h) h = Nat.mod (u * a) h := Nat.mod_mod _ _
  have e3 : Nat.mod (v * (u * a)) h = Nat.mod (Nat.mod v h * Nat.mod (u * a) h) h := Nat.mul_mod _ _ _
  have e4 : Nat.mod (v * u * a) h = Nat.mod (Nat.mod (v * u) h * Nat.mod a h) h := Nat.mul_mod _ _ _
  have e5 : Nat.mod a h = a := Nat.mod_eq_of_lt ha
  have e6 : v * (u * a) = v * u * a := (Nat.mul_assoc v u a).symm
  rw [e1, e2, ← e3, e6, e4, hv, e5, Nat.one_mul, e5]
theorem mulB_relab {t : Pilot.NodesL.Tab} {q h : ℕ} {kd : List ℕ} (u : ℕ) (hM : ClassQ.mulB t q h kd = true) :
    ClassQ.mulB (relabT t u h) q h kd = true := by
  unfold ClassQ.mulB
  simp only [Bool.and_eq_true, ClassQ.allBelow_iff, decide_eq_true_eq]
  intro a ha
  have ha' : a < t.nc := ha
  have hpos : 0 < h := by
    have := (ClassQ.mulB_spec hM ha' ha').1
    omega
  refine ⟨?_, fun b hb => ⟨?_, fun j hj => ?_⟩⟩
  · rw [slA_relab]
    exact Nat.mod_lt _ hpos
  · have hb' : b < t.nc := hb
    rw [mulIx_relab, slA_relab, slA_relab, slA_relab, (ClassQ.mulB_spec hM ha' hb').2.1]
    exact mod_mul_add u _ _ h
  · have hb' : b < t.nc := hb
    exact (ClassQ.mulB_spec hM ha' hb').2.2 j hj
theorem orth_relab {t : Pilot.NodesL.Tab} {q h u v : ℕ} {kd : List ℕ} (hv : Nat.mod (v * u) h = 1)
    (hM : ClassQ.mulB t q h kd = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val)) :
    LaneG.Orth (G := Fin (relabT t u h).nc) (fun x => (relabT t u h).slA x.val) (relabT t u h).J (relabT t u h).N
      (fun j x => (relabT t u h).chA j x.val) (fun j x => (relabT t u h).kA j x.val) := by
  intro x0 x hs
  have hs1 : (relabT t u h).slA x.val = (relabT t u h).slA x0.val := hs
  rw [slA_relab, slA_relab] at hs1
  have h0 : t.slA x0.val < h := (ClassQ.mulB_spec hM x0.isLt x0.isLt).1
  have h1 : t.slA x.val < h := (ClassQ.mulB_spec hM x.isLt x.isLt).1
  have hst : t.slA x.val = t.slA x0.val :=
    calc t.slA x.val = Nat.mod (v * Nat.mod (u * t.slA x.val) h) h := (mod_inv hv h1).symm
      _ = Nat.mod (v * Nat.mod (u * t.slA x0.val) h) h := by rw [hs1]
      _ = t.slA x0.val := mod_inv hv h0
  exact hF x0 x hst
def coefK (a b : ℕ) : List (ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | k :: r => (if k.1 = a ∧ k.2.1 = b then k.2.2 else 0) + coefK a b r
def wsK (b : ℕ) (f : ℕ → ℤ) : List (ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | k :: r => (if k.2.1 = b then k.2.2 * f k.1 else 0) + wsK b f r
def allK (p : ℕ × ℕ × ℤ → Bool) : List (ℕ × ℕ × ℤ) → Bool
  | [] => true
  | k :: r => p k && allK p r
def keysB (k1 k2 : List (ℕ × ℕ × ℤ)) : Bool :=
  allK (fun k => decide (coefK k.1 k.2.1 k1 = coefK k.1 k.2.1 k2)) k1 &&
    allK (fun k => decide (coefK k.1 k.2.1 k1 = coefK k.1 k.2.1 k2)) k2
def bnd : List (ℕ × ℕ × ℤ) → ℕ
  | [] => 0
  | k :: r => k.1 + 1 + bnd r
theorem allK_spec (p : ℕ × ℕ × ℤ → Bool) : ∀ (l : List (ℕ × ℕ × ℤ)), allK p l = true → ∀ k ∈ l, p k = true
  | [], _, k, hk => by simp at hk
  | k' :: r, hl, k, hk => by
    have e : (p k' && allK p r) = true := hl
    rw [Bool.and_eq_true] at e
    rcases List.mem_cons.mp hk with h1 | h1
    · rw [h1]
      exact e.1
    · exact allK_spec p r e.2 k h1
theorem coefK_zero (a b : ℕ) : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ k ∈ l, ¬ (k.1 = a ∧ k.2.1 = b)) → coefK a b l = 0
  | [], _ => rfl
  | k :: r, hn => by
    have h1 : ¬ (k.1 = a ∧ k.2.1 = b) := hn k (List.mem_cons.mpr (Or.inl rfl))
    have h2 := coefK_zero a b r (fun k' hk' => hn k' (List.mem_cons.mpr (Or.inr hk')))
    show (if k.1 = a ∧ k.2.1 = b then k.2.2 else 0) + coefK a b r = 0
    rw [if_neg h1, h2, add_zero]
theorem keysB_spec {k1 k2 : List (ℕ × ℕ × ℤ)} (hk : keysB k1 k2 = true) (a b : ℕ) :
    coefK a b k1 = coefK a b k2 := by
  unfold keysB at hk
  rw [Bool.and_eq_true] at hk
  by_cases h1 : ∃ k ∈ k1, k.1 = a ∧ k.2.1 = b
  · obtain ⟨k, hk1, ha, hb⟩ := h1
    have e : coefK k.1 k.2.1 k1 = coefK k.1 k.2.1 k2 := of_decide_eq_true (allK_spec _ k1 hk.1 k hk1)
    rw [ha, hb] at e
    exact e
  · have z1 : coefK a b k1 = 0 := coefK_zero a b k1 (fun k hk1 hab => h1 ⟨k, hk1, hab⟩)
    by_cases h2 : ∃ k ∈ k2, k.1 = a ∧ k.2.1 = b
    · obtain ⟨k, hk2, ha, hb⟩ := h2
      have e : coefK k.1 k.2.1 k1 = coefK k.1 k.2.1 k2 := of_decide_eq_true (allK_spec _ k2 hk.2 k hk2)
      rw [ha, hb] at e
      exact e
    · rw [z1, coefK_zero a b k2 (fun k hk2 hab => h2 ⟨k, hk2, hab⟩)]
theorem bnd_gt : ∀ (l : List (ℕ × ℕ × ℤ)), ∀ k ∈ l, k.1 < bnd l
  | [], k, hk => by simp at hk
  | k' :: r, k, hk => by
    have e : bnd (k' :: r) = k'.1 + 1 + bnd r := rfl
    rcases List.mem_cons.mp hk with h1 | h1
    · rw [e, h1]
      omega
    · have := bnd_gt r k h1
      rw [e]
      omega
theorem wsK_rows (b : ℕ) (f : ℕ → ℤ) {A : ℕ} : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ k ∈ l, k.1 < A) →
    wsK b f l = ∑ a ∈ range A, f a * coefK a b l
  | [], _ => by
    show (0 : ℤ) = ∑ a ∈ range A, f a * 0
    simp
  | k :: r, hA => by
    have hr : ∀ k' ∈ r, k'.1 < A := fun k' hk' => hA k' (List.mem_cons.mpr (Or.inr hk'))
    have hk : k.1 < A := hA k (List.mem_cons.mpr (Or.inl rfl))
    have e : ∑ a ∈ range A, f a * (if k.1 = a ∧ k.2.1 = b then k.2.2 else 0) =
        if k.2.1 = b then k.2.2 * f k.1 else 0 := by
      by_cases hb : k.2.1 = b
      · have hc : k.1 = k.1 ∧ k.2.1 = b := ⟨rfl, hb⟩
        rw [Finset.sum_eq_single k.1, if_pos hc, if_pos hb]
        · exact mul_comm _ _
        · intro x _ hx
          rw [if_neg (show ¬ (k.1 = x ∧ k.2.1 = b) from fun hh => hx hh.1.symm), mul_zero]
        · intro hn
          exact absurd (Finset.mem_range.mpr hk) hn
      · rw [if_neg hb]
        exact Finset.sum_eq_zero (fun x _ => by
          rw [if_neg (show ¬ (k.1 = x ∧ k.2.1 = b) from fun hh => hb hh.2), mul_zero])
    show (if k.2.1 = b then k.2.2 * f k.1 else 0) + wsK b f r =
      ∑ a ∈ range A, f a * ((if k.1 = a ∧ k.2.1 = b then k.2.2 else 0) + coefK a b r)
    rw [wsK_rows b f r hr, ← e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => (mul_add _ _ _).symm)
theorem wsK_coef {k1 k2 : List (ℕ × ℕ × ℤ)} (hc : ∀ a b, coefK a b k1 = coefK a b k2) (b : ℕ) (f : ℕ → ℤ) :
    wsK b f k1 = wsK b f k2 := by
  have h1 : ∀ k ∈ k1, k.1 < bnd k1 + bnd k2 := fun k hk => by
    have := bnd_gt k1 k hk
    omega
  have h2 : ∀ k ∈ k2, k.1 < bnd k1 + bnd k2 := fun k hk => by
    have := bnd_gt k2 k hk
    omega
  rw [wsK_rows b f k1 h1, wsK_rows b f k2 h2]
  exact Finset.sum_congr rfl (fun a _ => by rw [hc a b])
theorem wsK_append (b : ℕ) (f : ℕ → ℤ) : ∀ (l1 l2 : List (ℕ × ℕ × ℤ)),
    wsK b f (l1 ++ l2) = wsK b f l1 + wsK b f l2
  | [], l2 => by
    show wsK b f l2 = 0 + wsK b f l2
    rw [zero_add]
  | k :: r, l2 => by
    show (if k.2.1 = b then k.2.2 * f k.1 else 0) + wsK b f (r ++ l2) =
      ((if k.2.1 = b then k.2.2 * f k.1 else 0) + wsK b f r) + wsK b f l2
    rw [wsK_append b f r l2, add_assoc]
theorem wsK_one (b : ℕ) (f : ℕ → ℤ) (k : ℕ × ℕ × ℤ) : wsK b f [k] = if k.2.1 = b then k.2.2 * f k.1 else 0 := by
  show (if k.2.1 = b then k.2.2 * f k.1 else 0) + 0 = _
  rw [add_zero]
theorem wsK_zero (b : ℕ) (f : ℕ → ℤ) (hf : ∀ a, f a = 0) : ∀ (l : List (ℕ × ℕ × ℤ)), wsK b f l = 0
  | [] => rfl
  | k :: r => by
    show (if k.2.1 = b then k.2.2 * f k.1 else 0) + wsK b f r = 0
    rw [wsK_zero b f hf r, hf k.1, mul_zero, ite_self, add_zero]
theorem ws_range (b : ℕ) (f : ℕ → ℤ) (g : ℕ → ℕ × ℕ × ℤ) : ∀ n : ℕ,
    wsK b f ((List.range n).map g) = ∑ x ∈ range n, if (g x).2.1 = b then (g x).2.2 * f (g x).1 else 0
  | 0 => (Finset.sum_range_zero _).symm
  | n + 1 => by
    rw [List.range_succ, List.map_append, wsK_append, ws_range b f g n, Finset.sum_range_succ]
    congr 1
    exact wsK_one b f (g n)
def rowI (q r : ℕ) : ℕ := if Nat.mod r 2 = 1 then r / 2 else (r + q) / 2
def tkeys (t : Pilot.NodesL.Tab) (q j : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range t.nc).map (fun x => (rowI q (t.res.getD x 0), t.slA x, t.chA j x))
def tabB (t : Pilot.NodesL.Tab) (q : ℕ) (ck : List (List (ℕ × ℕ × ℤ))) : Bool :=
  Pilot.NodesL.allBelow t.J (fun j => decide (tkeys t q j = ck.getD j []))
def ekeys : List (ℕ × ℕ × Bool) → List (ℕ × ℕ × ℤ)
  | [] => []
  | e :: r => (e.1, e.2.1, if e.2.2 = true then -1 else 1) :: ekeys r
def ent (cfg : CfgT) (p : ℕ) : List (ℕ × ℕ × Bool) := (cfg.getD p (0, 0, 0, 0, 0, [])).2.2.2.2.2
def pkeys (cfg : CfgT) : List ℕ → List (ℕ × ℕ × ℤ)
  | [] => []
  | p :: r => ekeys (ent cfg p) ++ pkeys cfg r
def cfgB (t : Pilot.NodesL.Tab) (pm : List (List ℕ)) (ck : List (List (ℕ × ℕ × ℤ))) (cfg : CfgT) : Bool :=
  Pilot.NodesL.allBelow t.J (fun j => keysB (pkeys cfg (pm.getD j [])) (ck.getD j []))
theorem coef_of {t : Pilot.NodesL.Tab} {q : ℕ} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : CfgT}
    (hT : tabB t q ck = true) (hC : cfgB t pm ck cfg = true) {j : ℕ} (hj : j < t.J) (a b : ℕ) :
    coefK a b (pkeys cfg (pm.getD j [])) = coefK a b (tkeys t q j) := by
  unfold tabB at hT
  unfold cfgB at hC
  rw [ClassQ.allBelow_iff] at hT hC
  have e1 : tkeys t q j = ck.getD j [] := of_decide_eq_true (hT j hj)
  rw [e1]
  exact keysB_spec (hC j hj) a b
def sgnP (cfg : CfgT) (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) : List ℕ → ℤ
  | [] => 0
  | pt :: r => ((SegQ.sumB h cnt rho b p false (ent cfg pt) : ℤ) - (SegQ.sumB h cnt rho b p true (ent cfg pt) : ℤ)) +
      sgnP cfg h cnt rho b p r
theorem sumB_sub (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) : ∀ (es : List (ℕ × ℕ × Bool)),
    (SegQ.sumB h cnt rho b p false es : ℤ) - (SegQ.sumB h cnt rho b p true es : ℤ) =
      wsK b (fun a => (SegQ.gB h cnt rho a p : ℤ)) (ekeys es)
  | [] => by
    show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0
    simp
  | (a, c, g) :: r => by
    have ih := sumB_sub h cnt rho b p r
    have e1 : SegQ.sumB h cnt rho b p false ((a, c, g) :: r) =
        (if c = b ∧ g = false then SegQ.gB h cnt rho a p else 0) + SegQ.sumB h cnt rho b p false r := rfl
    have e2 : SegQ.sumB h cnt rho b p true ((a, c, g) :: r) =
        (if c = b ∧ g = true then SegQ.gB h cnt rho a p else 0) + SegQ.sumB h cnt rho b p true r := rfl
    have e3 : wsK b (fun a => (SegQ.gB h cnt rho a p : ℤ)) (ekeys ((a, c, g) :: r)) =
        (if c = b then (if g = true then -1 else 1) * (SegQ.gB h cnt rho a p : ℤ) else 0) +
          wsK b (fun a => (SegQ.gB h cnt rho a p : ℤ)) (ekeys r) := rfl
    rw [e1, e2, e3, ← ih]
    by_cases hc : c = b
    · cases g
      · have p1 : c = b ∧ false = false := ⟨hc, rfl⟩
        have n1 : ¬ (c = b ∧ false = true) := fun hh => absurd hh.2 (by decide)
        have n2 : ¬ (false = true) := by decide
        rw [if_pos p1, if_neg n1, if_pos hc, if_neg n2]
        push_cast
        ring
      · have n1 : ¬ (c = b ∧ true = false) := fun hh => absurd hh.2 (by decide)
        have p1 : c = b ∧ true = true := ⟨hc, rfl⟩
        have p2 : true = true := rfl
        rw [if_neg n1, if_pos p1, if_pos hc, if_pos p2]
        push_cast
        ring
    · have n1 : ¬ (c = b ∧ g = false) := fun hh => hc hh.1
      have n2 : ¬ (c = b ∧ g = true) := fun hh => hc hh.1
      rw [if_neg n1, if_neg n2, if_neg hc]
      push_cast
      ring
theorem sgnP_eq (cfg : CfgT) (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) : ∀ (ps : List ℕ),
    sgnP cfg h cnt rho b p ps = wsK b (fun a => (SegQ.gB h cnt rho a p : ℤ)) (pkeys cfg ps)
  | [] => rfl
  | pt :: r => by
    show ((SegQ.sumB h cnt rho b p false (ent cfg pt) : ℤ) - (SegQ.sumB h cnt rho b p true (ent cfg pt) : ℤ)) +
        sgnP cfg h cnt rho b p r = wsK b (fun a => (SegQ.gB h cnt rho a p : ℤ)) (ekeys (ent cfg pt) ++ pkeys cfg r)
    rw [wsK_append, sumB_sub, sgnP_eq cfg h cnt rho b p r]
theorem tkeys_ws (t : Pilot.NodesL.Tab) (q j b : ℕ) (f : ℕ → ℤ) :
    wsK b f (tkeys t q j) =
      ∑ x ∈ range t.nc, if t.slA x = b then t.chA j x * f (rowI q (t.res.getD x 0)) else 0 := by
  unfold tkeys
  exact ws_range b f _ t.nc
theorem sum_ix {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (g : ℕ → ℤ) :
    ∑ u : (ZMod q)ˣ, g (ClassQ.ixq t u) = ∑ x ∈ range t.nc, g x := by
  refine Finset.sum_nbij' (fun u => ClassQ.ixq t u) (fun x => ClassQ.kq q (t.res.getD x 0)) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (ClassQ.ix_spec hR u).1
  · intro x _
    exact Finset.mem_univ _
  · intro u _
    show ClassQ.kq q (t.res.getD (ClassQ.ixq t u) 0) = u
    apply Units.ext
    rw [(ClassQ.ix_spec hR u).2, ClassQ.kq_val (ZMod.val_coe_unit_coprime u)]
    exact ZMod.natCast_zmod_val _
  · intro x hx
    exact ClassQ.ix_res hR (Finset.mem_range.mp hx)
  · intro u _
    rfl
theorem tab_units {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (j b : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ range t.nc, (if t.slA x = b then t.chA j x * f (rowI q (t.res.getD x 0)) else 0) =
      ∑ u ∈ univ.filter (fun u : (ZMod q)ˣ => ClassQ.slq t u = b), ClassQ.chq t j u * f (S1CntQ.rowQ q u) := by
  rw [Finset.sum_filter, ← sum_ix hR]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  show (if t.slA (ClassQ.ixq t u) = b then
      t.chA j (ClassQ.ixq t u) * f (rowI q (t.res.getD (ClassQ.ixq t u) 0)) else 0) =
    (if t.slA (ClassQ.ixq t u) = b then t.chA j (ClassQ.ixq t u) * f (rowI q (u : ZMod q).val) else 0)
  rw [(ClassQ.ix_spec hR u).2]
theorem sgn_units {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : CfgT} (hR : ClassQ.resB t q = true) (hT : tabB t q ck = true) (hC : cfgB t pm ck cfg = true) {j : ℕ}
    (hj : j < t.J) (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) :
    sgnP cfg h cnt rho b p (pm.getD j []) =
      ∑ u ∈ univ.filter (fun u : (ZMod q)ˣ => ClassQ.slq t u = b),
        ClassQ.chq t j u * (SegQ.gB h cnt rho (S1CntQ.rowQ q u) p : ℤ) := by
  rw [sgnP_eq, wsK_coef (coef_of hT hC hj), tkeys_ws]
  exact tab_units hR j b (fun a => (SegQ.gB h cnt rho a p : ℤ))
theorem dig_prjc {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : CfgT} {h : ℕ} (S : LinkG.Slot (ZMod q)ˣ h) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    (hR : ClassQ.resB t q = true) (hT : tabB t q ck = true) (hC : cfgB t pm ck cfg = true) {j : ℕ} (hj : j < t.J)
    (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B)
    {hb j0 rho p r i : ℕ} (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    sgnP cfg hb (SegQ.bcnt q (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc S (ClassQ.chq t j) (Pa (ClassQ.kq q) R B r) i b := by
  rw [sgn_units hR hT hC hj]
  unfold LinkG.prjc LaneG.prj
  have hf : univ.filter (fun u : (ZMod q)ˣ => S.sl u = b) = univ.filter (fun u => ClassQ.slq t u = b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS u]
  rw [hf]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hc : rho ≤ p ∧ p - rho < 2^hb := ⟨hp, by omega⟩
  have e1 : SegQ.gB hb (SegQ.bcnt q (3 * R) (B + 1) hb j0) rho (S1CntQ.rowQ q u) p =
      SegQ.fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q u) (3 * i + r) := by
    unfold SegQ.gB
    rw [if_pos hc, S1CntQ.bcnt_lane hp2, hfb]
  rw [e1, S1CntQ.pa_fcnt hq hq2 hR0 hB hr u hi]
theorem dig_zero (cfg : CfgT) (ps : List ℕ) {q Rf cap hb j0 rho p : ℕ} (hn : ¬ (rho ≤ p ∧ p - rho < 2^hb - 1))
    (b : ℕ) : sgnP cfg hb (SegQ.bcnt q Rf cap hb j0) rho b p ps = 0 := by
  have e : ∀ a, SegQ.gB hb (SegQ.bcnt q Rf cap hb j0) rho a p = 0 := by
    intro a
    unfold SegQ.gB SegQ.bcnt
    by_cases hc : rho ≤ p ∧ p - rho < 2^hb
    · have hc2 : ¬ (p - rho < 2^hb - 1) := fun hh => hn ⟨hc.1, hh⟩
      rw [if_pos hc, if_neg hc2]
    · rw [if_neg hc]
  rw [sgnP_eq]
  exact wsK_zero b _ (fun a => by simp only [e a, Nat.cast_zero]) _
theorem sumB_neg0 (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) : ∀ (es : List (ℕ × ℕ × Bool)),
    (∀ e ∈ es, e.2.2 = false) → SegQ.sumB h cnt rho b p true es = 0
  | [], _ => rfl
  | (a, c, g) :: r, hpos => by
    have hg : g = false := hpos (a, c, g) (List.mem_cons.mpr (Or.inl rfl))
    have ih := sumB_neg0 h cnt rho b p r (fun e he => hpos e (List.mem_cons.mpr (Or.inr he)))
    have n1 : ¬ (c = b ∧ g = true) := fun hh => absurd (hg.symm.trans hh.2) (by decide)
    show (if c = b ∧ g = true then SegQ.gB h cnt rho a p else 0) + SegQ.sumB h cnt rho b p true r = 0
    rw [if_neg n1, ih, Nat.add_zero]
theorem digP_bias {h fs bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {b p : ℕ} (hb : bia ≠ 0)
    (hle : SegQ.sumB h cnt rho b p true es ≤
      SegQ.sumB h cnt rho b p false es + (if rho ≤ p ∧ p - rho < 2^h - 1 then 2^(fs - 1) else 0)) :
    (SegQ.digP h fs bia rho cnt es b p : ℤ) =
      ((SegQ.sumB h cnt rho b p false es : ℤ) - (SegQ.sumB h cnt rho b p true es : ℤ)) +
        ((if rho ≤ p ∧ p - rho < 2^h - 1 then 2^(fs - 1) else 0 : ℕ) : ℤ) := by
  unfold SegQ.digP
  rw [if_neg hb, Nat.cast_sub hle, Nat.cast_add]
  ring
theorem digP_pos {h fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {b p : ℕ}
    (hpos : ∀ e ∈ es, e.2.2 = false) :
    (SegQ.digP h fs 0 rho cnt es b p : ℤ) =
      (SegQ.sumB h cnt rho b p false es : ℤ) - (SegQ.sumB h cnt rho b p true es : ℤ) := by
  have h0 : (0 : ℕ) = 0 := rfl
  unfold SegQ.digP
  rw [if_pos h0, sumB_neg0 h cnt rho b p es hpos, Nat.cast_zero, sub_zero]
end CutSound.S1DigQ
end
end
section
noncomputable section
namespace CutSound.PArr
open Finset PairTree
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
theorem arr_atoms (κ : ℕ → G) (R B : ℕ) (P : AtomTuples.Atom B → Prop) [DecidablePred P] (x : G) (j : ℕ) :
    arr (∑ a : AtomTuples.Atom B, if P a then coarseW κ R a else 0) x j =
      (univ.filter (fun a : AtomTuples.Atom B => P a ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card := by
  rw [Finset.card_filter, arr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hr : P a
  · rw [if_pos hr]
    unfold coarseW
    rw [mono_arr]
    exact if_congr ⟨fun e => ⟨hr, e.1, e.2⟩, fun e => ⟨e.2.1, e.2.2⟩⟩ rfl rfl
  · rw [if_neg hr, if_neg (fun e : P a ∧ Refined.coarse R (AtomTuples.value a) = j ∧
      κ (AtomTuples.value a) = x => hr e.1)]
    exact arr_zero _ _
theorem lo_count (κ : ℕ → G) (R M B : ℕ) (x : G) (j : ℕ) :
    arr (phLo κ R M B) x j = (univ.filter (fun a : AtomTuples.Atom B =>
      (phs R a = 2 ∧ ¬ M ≤ AtomTuples.value a) ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card :=
  arr_atoms κ R B (fun a => phs R a = 2 ∧ ¬ M ≤ AtomTuples.value a) x j
theorem hi_count (κ : ℕ → G) (R M B : ℕ) (x : G) (j : ℕ) :
    arr (phHi κ R M B) x j = (univ.filter (fun a : AtomTuples.Atom B =>
      (phs R a = 2 ∧ M ≤ AtomTuples.value a) ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card :=
  arr_atoms κ R B (fun a => phs R a = 2 ∧ M ≤ AtomTuples.value a) x j
theorem fb_two {R B j : ℕ} {a : AtomTuples.Atom B} (h2 : phs R a = 2)
    (h3 : Refined.coarse R (AtomTuples.value a) = j) : Refined.fineBin R (AtomTuples.value a) = 3 * j + 2 := by
  have h2' : Nat.mod (Refined.fineBin R (AtomTuples.value a)) 3 = 2 := h2
  have h3' : Refined.fineBin R (AtomTuples.value a) / 3 = j := h3
  have hm : Nat.mod (Refined.fineBin R (AtomTuples.value a)) 3 + 3 * (Refined.fineBin R (AtomTuples.value a) / 3) =
      Refined.fineBin R (AtomTuples.value a) := Nat.mod_add_div _ 3
  omega
theorem lo_eq (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : G) (j : ℕ) :
    arr (phLo κ R M B) x j = if j < L then Pa κ R B 2 x j else 0 := by
  rw [lo_count, ph_count]
  by_cases hj : j < L
  · rw [if_pos hj]
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨⟨h2, _⟩, h3, h4⟩
      exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, fun hM => ?_⟩, h3, h4⟩
      have hv : 0 < AtomTuples.value a := by
        have h1v : 1 < AtomTuples.value a := a.prop.1
        omega
      have hf := (S1CntQ.ideal_le_iff hR (3 * L) hv).mp (le_trans hlo hM)
      have hb := fb_two h2 h3
      omega
  · rw [if_neg hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨⟨h2, hM⟩, h3, -⟩
    apply hM
    have hv : 0 < AtomTuples.value a := by
      have h1v : 1 < AtomTuples.value a := a.prop.1
      omega
    have hb := fb_two h2 h3
    exact le_trans hhi ((S1CntQ.ideal_le_iff hR (3 * L + 2) hv).mpr (by omega))
theorem hi_eq (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : G) (j : ℕ) :
    arr (phHi κ R M B) x j = if L ≤ j then Pa κ R B 2 x j else 0 := by
  rw [hi_count, ph_count]
  by_cases hj : L ≤ j
  · rw [if_pos hj]
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨⟨h2, _⟩, h3, h4⟩
      exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, ?_⟩, h3, h4⟩
      have hv : 0 < AtomTuples.value a := by
        have h1v : 1 < AtomTuples.value a := a.prop.1
        omega
      have hb := fb_two h2 h3
      exact le_trans hhi ((S1CntQ.ideal_le_iff hR (3 * L + 2) hv).mpr (by omega))
  · rw [if_neg hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨⟨h2, hM⟩, h3, -⟩
    have hv : 0 < AtomTuples.value a := by
      have h1v : 1 < AtomTuples.value a := a.prop.1
      omega
    have hf := (S1CntQ.ideal_le_iff hR (3 * L) hv).mp (le_trans hlo hM)
    have hb := fb_two h2 h3
    omega
theorem fk1_pa (κ : ℕ → G) (R M B : ℕ) (x : G) (i : ℕ) :
    ChainLinkG.Fk κ R M B 1 x i = Pa κ R B 0 x i + Pa κ R B 1 x i + Pa κ R B 2 x i :=
  coarse_arr κ R M B x i
theorem amc_pa (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : G) (i : ℕ) :
    ChainLinkG.Amc κ R M B x i = Pa κ R B 0 x i + Pa κ R B 1 x i + (if i < L then Pa κ R B 2 x i else 0) +
      (if L + 1 ≤ i then Pa κ R B 2 x (i - 1) else 0) := by
  show arr (tupPoly κ (Refined.mixT (B := B) R M)) x i = _
  rw [mix_arr, lo_eq κ hR hlo hhi x i]
  unfold PairTree.lshift
  by_cases h1 : 1 ≤ i
  · rw [if_pos h1, hi_eq κ hR hlo hhi x (i - 1)]
    by_cases h2 : L ≤ i - 1
    · rw [if_pos h2, if_pos (show L + 1 ≤ i by omega)]
    · rw [if_neg h2, if_neg (show ¬ (L + 1 ≤ i) by omega)]
  · rw [if_neg h1, if_neg (show ¬ (L + 1 ≤ i) by omega)]
def TPa (κ : ℕ → G) (R B r i : ℕ) : ℕ := ∑ x : G, Pa κ R B r x i
theorem sum_ite (c : Prop) [Decidable c] (f : G → ℕ) :
    ∑ x : G, (if c then f x else 0) = if c then ∑ x : G, f x else 0 := by
  by_cases h : c
  · simp only [if_pos h]
  · simp only [if_neg h, Finset.sum_const_zero]
theorem tot_p0 (κ : ℕ → G) (R B i : ℕ) : ∑ x : G, ChainLinkG.P0c κ R B x i = TPa κ R B 0 i := rfl
theorem tot_wc (κ : ℕ → G) (R B i : ℕ) :
    ∑ x : G, ChainLinkG.Wc κ R B x i =
      TPa κ R B 0 i + 2 * TPa κ R B 1 i + 2 * (if 1 ≤ i then TPa κ R B 2 (i - 1) else 0) := by
  have e : ∀ x : G, ChainLinkG.Wc κ R B x i = Pa κ R B 0 x i + 2 * Pa κ R B 1 x i +
      2 * (if 1 ≤ i then Pa κ R B 2 x (i - 1) else 0) := fun x => rfl
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_ite]
  rfl
theorem tot_r1 (κ : ℕ → G) (R B i : ℕ) :
    ∑ x : G, ChainLinkG.R1c κ R B x i = TPa κ R B 1 i + TPa κ R B 2 i := by
  have e : ∀ x : G, ChainLinkG.R1c κ R B x i = Pa κ R B 1 x i + Pa κ R B 2 x i := fun x => rfl
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib]
  rfl
theorem tot_fk1 (κ : ℕ → G) (R M B i : ℕ) :
    ∑ x : G, ChainLinkG.Fk κ R M B 1 x i = TPa κ R B 0 i + TPa κ R B 1 i + TPa κ R B 2 i := by
  rw [Finset.sum_congr rfl (fun x _ => fk1_pa κ R M B x i), Finset.sum_add_distrib, Finset.sum_add_distrib]
  rfl
theorem tot_amc (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (i : ℕ) :
    ∑ x : G, ChainLinkG.Amc κ R M B x i = TPa κ R B 0 i + TPa κ R B 1 i +
      (if i < L then TPa κ R B 2 i else 0) + (if L + 1 ≤ i then TPa κ R B 2 (i - 1) else 0) := by
  rw [Finset.sum_congr rfl (fun x _ => amc_pa κ hR hlo hhi x i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_ite, sum_ite]
  rfl
theorem tpa_out {κ : ℕ → G} {R B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) (r : ℕ) {i : ℕ}
    (hi : i < a0 ∨ a0 + n ≤ i) : TPa κ R B r i = 0 :=
  Finset.sum_eq_zero (fun x _ => OrdQD.pa_out hC r hi x)
end Gen
theorem ideal_mono {R j j' : ℕ} (h : j ≤ j') : Edge.ideal R j ≤ Edge.ideal R j' := by
  unfold Edge.ideal
  have h' : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast h
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (by gcongr))
section Units
variable {q : ℕ} [NeZero q]
theorem pa_zero_win {R B lo hi : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {r i : ℕ} (hr : r < 3) (hj : 3 * i + r < lo ∨ hi ≤ 3 * i + r)
    (x : (ZMod q)ˣ) : Pa (ClassQ.kq q) R B r x i = 0 := by
  rw [S1CntQ.pa_cntQ q R B hr x i]
  unfold S1CntQ.cntQ
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨hb, -⟩
  have h43 := S1CntQ.atom_ge m
  have hvB : AtomTuples.value m < B + 1 := m.val.isLt
  have f1 : lo ≤ Refined.fineBin R (AtomTuples.value m) :=
    (S1CntQ.ideal_le_iff hR lo (by omega)).mp (le_trans hlo h43)
  have f2 : Refined.fineBin R (AtomTuples.value m) < hi := by
    by_contra hc
    have := (S1CntQ.ideal_le_iff hR hi (by omega)).mpr (Nat.le_of_not_lt hc)
    omega
  omega
theorem sum_units_rows {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (f : ℕ → ℕ) :
    ∑ u : (ZMod q)ˣ, f (S1CntQ.rowQ q u) = ∑ x ∈ range t.nc, f (S1DigQ.rowI q (t.res.getD x 0)) := by
  refine Finset.sum_nbij' (fun u => ClassQ.ixq t u) (fun x => ClassQ.kq q (t.res.getD x 0)) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (ClassQ.ix_spec hR u).1
  · intro x _
    exact Finset.mem_univ _
  · intro u _
    show ClassQ.kq q (t.res.getD (ClassQ.ixq t u) 0) = u
    apply Units.ext
    rw [(ClassQ.ix_spec hR u).2, ClassQ.kq_val (ZMod.val_coe_unit_coprime u)]
    exact ZMod.natCast_zmod_val _
  · intro x hx
    exact ClassQ.ix_res hR (Finset.mem_range.mp hx)
  · intro u _
    show f (S1CntQ.rowQ q u) = f (S1DigQ.rowI q (t.res.getD (ClassQ.ixq t u) 0))
    rw [(ClassQ.ix_spec hR u).2]
    rfl
theorem sum_range_list (g : ℕ → ℕ) : ∀ n : ℕ, ∑ x ∈ range n, g x = ((List.range n).map g).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_list g n, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
theorem map_map' (f rk : ℕ → ℕ) : ∀ l : List ℕ, (l.map rk).map f = l.map (fun x => f (rk x))
  | [] => rfl
  | a :: r => by rw [List.map_cons, List.map_cons, List.map_cons, map_map' f rk r]
theorem sum_units_us {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us) (f : ℕ → ℕ) :
    ∑ u : (ZMod q)ˣ, f (S1CntQ.rowQ q u) = (us.map f).sum := by
  rw [sum_units_rows hR f, sum_range_list]
  exact (congrArg List.sum (map_map' f (fun x => S1DigQ.rowI q (t.res.getD x 0)) (List.range t.nc))).symm.trans
    (hp.map f).sum_eq
end Units
def dT (q R cap : ℕ) (us : List ℕ) (j : ℕ) : ℕ := (us.map (fun a => SegQ.fcntQ q R cap a j)).sum
def winF (D : ℕ → ℕ) (lo hi a0 p : ℕ) : ℕ := if lo ≤ 3 * a0 + p ∧ 3 * a0 + p < hi then D (3 * a0 + p) else 0
theorem tpa_win {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hres : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R B Rf capf lo hi a0 : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hRf : 3 * R = Rf) (hcap : B + 1 = capf) (hlo1 : 1 ≤ lo) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {r : ℕ} (hr : r < 3) (l : ℕ) :
    TPa (ClassQ.kq q) R B r (a0 + l) = winF (dT q Rf capf us) lo hi a0 (3 * l + r) := by
  subst hRf hcap
  unfold TPa winF
  by_cases hw : lo ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < hi
  · rw [if_pos hw]
    have e1 : ∀ x : (ZMod q)ˣ, Pa (ClassQ.kq q) R B r x (a0 + l) =
        SegQ.fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q x) (3 * a0 + (3 * l + r)) := fun x => by
      have hi1 : 1 ≤ 3 * (a0 + l) + r := by omega
      rw [S1CntQ.pa_fcnt hq hq2 hR hB hr x hi1, show 3 * (a0 + l) + r = 3 * a0 + (3 * l + r) by omega]
    rw [Finset.sum_congr rfl (fun x _ => e1 x)]
    exact sum_units_us hres hp (fun a => SegQ.fcntQ q (3 * R) (B + 1) a (3 * a0 + (3 * l + r)))
  · rw [if_neg hw]
    apply Finset.sum_eq_zero
    intro x _
    exact pa_zero_win hR hlo hhi hr (by omega) x
end CutSound.PArr
end
end
section
namespace CutSound.Edge
open Finset CutSound.Word CutSound.SwarWord
def roundW (W n micro x : ℕ) : ℕ := ((micro * x + ones W n * lowMask 320) >>> 320) &&& mask W n 48
theorem two_pow_add_lt {a b c : ℕ} (hab : b ≤ a) (hac : a + 1 < c) : 2^a + 2^b < 2^c := by
  have h1 : 2^b ≤ 2^a := Nat.pow_le_pow_right (by decide) hab
  have h2 : 2^(a+1) < 2^c := Nat.pow_lt_pow_right (by decide) hac
  have h3 : 2^(a+1) = 2^a + 2^a := by rw [pow_succ, Nat.mul_two]
  omega
theorem ceilProd_lt {x y : ℕ} (hx : x ≤ 2^205) (hy : y ≤ 2^161) : ceilProd x y < 2^48 := by
  unfold ceilProd
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 320)).mpr
  have h := Nat.mul_le_mul hx hy
  have e : (2:ℕ)^205 * 2^161 = 2^366 := by rw [← pow_add]
  have e2 : (2:ℕ)^48 * 2^320 = 2^368 := by rw [← pow_add]
  rw [e2]
  have h3 : (2:ℕ)^366 + 2^320 < 2^368 := two_pow_add_lt (by norm_num) (by norm_num)
  omega
theorem rounded_gen {W n x : ℕ} (hW : 368 ≤ W) (f : ℕ → ℕ) (hx : x ≤ 2^205)
    (hf : ∀ i < n, f i ≤ 2^161) :
    roundW W n (packed W n f) x = packed W n (fun i => ceilProd x (f i)) := by
  have wp : 0 < W := by omega
  have bound (i : ℕ) (hi : i < n) : f i * x + (2^320 - 1) < 2^368 := by
    have h := Nat.mul_le_mul (hf i hi) hx
    have e : (2:ℕ)^161 * 2^205 = 2^366 := by rw [← pow_add]
    have h3 : (2:ℕ)^366 + 2^320 < 2^368 := two_pow_add_lt (by norm_num) (by norm_num)
    omega
  have fit : Fits W n (fun i => f i * x + (2^320 - 1)) := fun i hi =>
    (bound i hi).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have hsum : packed W n f * x + ones W n * lowMask 320 =
      packed W n (fun i => f i * x + (2^320 - 1)) := by
    rw [pack_scale, lowMask_eq, constant_eq _ _ _ wp, pack_add]
  unfold roundW
  rw [hsum]
  change slice W n 320 48 _ = _
  rw [slice_eq wp 320 48 _ fit (by omega)]
  apply pack_congr
  intro i hi
  have hc : (f i * x + (2^320 - 1)) / 2^320 < 2^48 := by
    have := ceilProd_lt hx (hf i hi)
    unfold ceilProd at this
    rwa [Nat.mul_comm x] at this
  rw [Nat.shiftRight_eq_div_pow, nmod_of_lt hc, ceilProd, Nat.mul_comm x]
theorem tile_sound {R : ℕ} {W n j : ℕ} (hW : 368 ≤ W) (b : ℕ → ℕ × ℕ)
    (hb : ∀ i < n, Covers R i (b i)) (hcap : ∀ i < n, (b i).2 ≤ 2^161)
    {p : ℕ × ℕ} (cp : Covers R j p) (hp : p.2 ≤ 2^205)
    (same : roundW W n (packed W n (fun i => (b i).1)) p.1 =
      roundW W n (packed W n (fun i => (b i).2)) p.2) :
    roundW W n (packed W n (fun i => (b i).1)) p.1 = packed W n (fun i => ideal R (j + i)) := by
  have ordp : p.1 ≤ p.2 := covers_le cp
  have ord (i : ℕ) (hi : i < n) : (b i).1 ≤ (b i).2 := covers_le (hb i hi)
  have a := rounded_gen hW (fun i => (b i).1) (ordp.trans hp) (fun i hi => (ord i hi).trans (hcap i hi))
  have c := rounded_gen hW (fun i => (b i).2) hp hcap
  have eqw := (a.symm.trans same).trans c
  rw [a]
  apply pack_congr
  intro i hi
  have fitA : Fits W n (fun i => ceilProd p.1 (b i).1) := fun t ht =>
    (ceilProd_lt (ordp.trans hp) ((ord t ht).trans (hcap t ht))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fitC : Fits W n (fun i => ceilProd p.2 (b i).2) := fun t ht =>
    (ceilProd_lt hp (hcap t ht)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have eqi := congrArg (lane W i) eqw
  rw [lane_word _ _ _ fitA hi, lane_word _ _ _ fitC hi] at eqi
  exact tight_product cp (hb i hi) eqi
theorem mul_hi_le {p r : ℕ × ℕ} {P Q : ℕ} (hp : p.2 ≤ P) (hr : r.2 ≤ Q) :
    (mul p r).2 ≤ (P*Q+scale-1)/scale :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul hp hr) _) _)
def sqHi (b : ℕ) : ℕ := (b*b+scale-1)/scale
def dhi (s : ℕ) : ℕ → ℕ
  | 0 => scale
  | k+1 => max scale (max (sqHi (dhi s k)) ((sqHi (dhi s k)*(s+1)+scale-1)/scale))
theorem descend_hi (s : ℕ) : ∀ k j, j < 2^k → (descend s k j).2 ≤ dhi s k := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hz : j = 0 := by simpa using hj
    subst hz
    exact le_refl _
  | succ k ih =>
    intro j hj
    have hhalf : j/2 < 2^k := by
      rw [pow_succ] at hj
      omega
    have h := ih (j/2) hhalf
    have hsq := mul_hi_le h h
    have hodd := mul_hi_le hsq (show (unit s).2 ≤ s+1 from le_rfl)
    simp only [descend, dhi]
    split_ifs
    · exact le_max_left _ _
    · exact hsq.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hodd.trans ((le_max_right _ _).trans (le_max_right _ _))
theorem atIdx_eq_descend (s : ℕ) {d j : ℕ} (hd : d ≤ 40) (hj : j < 2^d) : atIdx s j = descend s d j := by
  have h := descend_fuel s d (40 - d) j hj
  rw [show d + (40 - d) = 40 by omega] at h
  exact h
def side (hi : Bool) (p : ℕ × ℕ) : ℕ := if hi then p.2 else p.1
def micro (s : ℕ) (hi : Bool) (d : ℕ) : ℕ := packTree 384 (fun i => side hi (atIdx s i)) d 0
def microX (s : ℕ) (hi : Bool) (d : ℕ) : ℕ :=
  micro s hi d + (side hi (atIdx s (1 <<< d)) <<< (384 * (1 <<< d)))
def roundBias (n : ℕ) : ℕ := ones 384 n * lowMask 320
def rounded (n micro x : ℕ) : ℕ := ((micro * x + roundBias n) >>> 320) &&& mask 384 n 48
def tileCheck (n lo hi : ℕ) (p : ℕ × ℕ) : Bool :=
  Nat.ble p.2 (1 <<< 205) && (rounded n lo p.1 == rounded n hi p.2)
def tile (s d j : ℕ) : ℕ := rounded (1 <<< d) (micro s false d) (atIdx s j).1
def tileOk (s d j : ℕ) : Bool := tileCheck (1 <<< d) (micro s false d) (micro s true d) (atIdx s j)
def tileX (s d j : ℕ) : ℕ := rounded ((1 <<< d) + 1) (microX s false d) (atIdx s j).1
def tileXOk (s d j : ℕ) : Bool :=
  tileCheck ((1 <<< d) + 1) (microX s false d) (microX s true d) (atIdx s j)
theorem micro_eq (s : ℕ) (hi : Bool) (d : ℕ) :
    micro s hi d = packed 384 (2^d) (fun i => side hi (atIdx s i)) := by
  rw [micro, packTree_eq]
  simp only [Nat.zero_add]
theorem microX_eq (s : ℕ) (hi : Bool) (d : ℕ) :
    microX s hi d = packed 384 (2^d + 1) (fun i => side hi (atIdx s i)) := by
  rw [microX, micro_eq, Nat.one_shiftLeft, packed_snoc]
  apply pack_congr
  intro i hi'
  split_ifs with h
  · rfl
  · rw [show i = 2^d by omega]
theorem side_false (p : ℕ × ℕ) : side false p = p.1 := rfl
theorem side_true (p : ℕ × ℕ) : side true p = p.2 := rfl
theorem tileCheck_sound {R : ℕ} {s n j : ℕ} (hs : Covers R 1 (unit s)) (hj : j < 2^40)
    (hn : n ≤ 2^40) (hcap : ∀ i < n, (atIdx s i).2 ≤ 2^161)
    (ok : tileCheck n (packed 384 n (fun i => (atIdx s i).1))
      (packed 384 n (fun i => (atIdx s i).2)) (atIdx s j) = true) :
    rounded n (packed 384 n (fun i => (atIdx s i).1)) (atIdx s j).1 =
      packed 384 n (fun i => ideal R (j + i)) := by
  simp only [tileCheck, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at ok
  have hp : (atIdx s j).2 ≤ 2^205 := by rw [← Nat.one_shiftLeft]; exact ok.1
  show roundW 384 n _ _ = _
  exact tile_sound (by decide) (fun i => atIdx s i) (fun i hi => atIdx_covers hs (by omega)) hcap
    (atIdx_covers hs hj) hp ok.2
theorem tile_eq {R : ℕ} {s d j : ℕ} (hs : Covers R 1 (unit s)) (hj : j < 2^40) (hd : d ≤ 40)
    (hb : dhi s d ≤ 2^161) (ok : tileOk s d j = true) :
    tile s d j = packed 384 (2^d) (fun i => ideal R (j + i)) := by
  have hcap : ∀ i < 2^d, (atIdx s i).2 ≤ 2^161 := fun i hi => by
    rw [atIdx_eq_descend s hd hi]; exact (descend_hi s d i hi).trans hb
  have hn : 2^d ≤ 2^40 := Nat.pow_le_pow_right (by decide) hd
  unfold tileOk at ok
  rw [micro_eq, micro_eq, Nat.one_shiftLeft] at ok
  unfold tile
  rw [micro_eq, Nat.one_shiftLeft]
  exact tileCheck_sound hs hj hn hcap ok
theorem tileX_eq {R : ℕ} {s d j : ℕ} (hs : Covers R 1 (unit s)) (hj : j < 2^40) (hd : d + 1 ≤ 40)
    (hb : dhi s (d+1) ≤ 2^161) (ok : tileXOk s d j = true) :
    tileX s d j = packed 384 (2^d + 1) (fun i => ideal R (j + i)) := by
  have hcap : ∀ i < 2^d + 1, (atIdx s i).2 ≤ 2^161 := fun i hi => by
    have hi2 : i < 2^(d+1) := by rw [pow_succ]; have := Nat.two_pow_pos d; omega
    rw [atIdx_eq_descend s hd hi2]; exact (descend_hi s (d+1) i hi2).trans hb
  have hn : 2^d + 1 ≤ 2^40 := by
    have h1 : 2^(d+1) ≤ 2^40 := Nat.pow_le_pow_right (by decide) hd
    rw [pow_succ] at h1
    have := Nat.two_pow_pos d
    omega
  unfold tileXOk at ok
  rw [microX_eq, microX_eq, Nat.one_shiftLeft] at ok
  unfold tileX
  rw [microX_eq, Nat.one_shiftLeft]
  exact tileCheck_sound hs hj hn hcap ok
end CutSound.Edge
namespace CutSound.HEdge
open Finset CutSound.Word CutSound.SwarWord
open CutSound.Edge (scale scale_eq scale_pos unit one mul Covers mul_covers one_covers covers_le
  mul_hi_le atIdx atIdx_covers tile_sound ideal)
def C : ℕ := 1024
theorem C_eq : C = 1024 := rfl
def lmul (n W a : ℕ) (hi : Bool) : ℕ :=
  (if hi then (W * a + ones C n * (Edge.scale - 1)) >>> 160 else (W * a) >>> 160) &&& mask C n 200
def microPair (s : ℕ) : ℕ → ℕ × ℕ × (ℕ × ℕ)
  | 0 => (Edge.scale, Edge.scale, (s, s+1))
  | k+1 =>
    let r := microPair s k
    let n := 1 <<< k
    (r.1 + (lmul n r.1 r.2.2.1 false <<< (C * n)),
     r.2.1 + (lmul n r.2.1 r.2.2.2 true <<< (C * n)),
     Edge.mul r.2.2 r.2.2)
def microX (s h : ℕ) : ℕ × ℕ :=
  let r := microPair s h
  (r.1 + (r.2.2.1 <<< (C * (1 <<< h))), r.2.1 + (r.2.2.2 <<< (C * (1 <<< h))))
def rounded (n micro x : ℕ) : ℕ := ((micro * x + ones C n * lowMask 320) >>> 320) &&& mask C n 48
def edgesX (s h j0 : ℕ) : Bool × ℕ :=
  let m := microX s h
  let p := Edge.atIdx s j0
  let n := (1 <<< h) + 1
  let a := rounded n m.1 p.1
  (Nat.ble p.2 (1 <<< 205) && (a == rounded n m.2 p.2), a)
def pw (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => unit s
  | k+1 => mul (pw s k) (pw s k)
def mlane (s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one
  | k+1, i => if i < 2^k then mlane s k i else mul (mlane s k (i - 2^k)) (pw s k)
def mext (s h i : ℕ) : ℕ × ℕ := if i < 2^h then mlane s h i else pw s h
theorem pw_covers {R : ℕ} {s : ℕ} (hs : Covers R 1 (unit s)) : ∀ k, Covers R (2^k) (pw s k)
  | 0 => by
    show Covers R (2^0) (unit s)
    rw [pow_zero]; exact hs
  | k+1 => by
    have h := mul_covers (pw_covers hs k) (pw_covers hs k)
    rw [pow_succ, Nat.mul_two]
    exact h
theorem mlane_covers {R : ℕ} {s : ℕ} (hs : Covers R 1 (unit s)) :
    ∀ k i, i < 2^k → Covers R i (mlane s k i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hz : i = 0 := by simpa using hi
    subst hz
    exact one_covers R
  | succ k ih =>
    intro i hi
    rw [pow_succ] at hi
    simp only [mlane]
    split_ifs with h
    · exact ih i h
    · have h1 := mul_covers (ih (i - 2^k) (by omega)) (pw_covers hs k)
      rwa [show i - 2^k + 2^k = i by omega] at h1
theorem mext_covers {R : ℕ} {s h : ℕ} (hs : Covers R 1 (unit s)) (i : ℕ) (hi : i < 2^h + 1) :
    Covers R i (mext s h i) := by
  unfold mext
  split_ifs with h1
  · exact mlane_covers hs h i h1
  · rw [show i = 2^h by omega]; exact pw_covers hs h
def mhi (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale, s+1)
  | k+1 => (max (mhi s k).1 (((mhi s k).1*(mhi s k).2+scale-1)/scale),
      ((mhi s k).2*(mhi s k).2+scale-1)/scale)
theorem mhi_spec (s : ℕ) : ∀ k, (pw s k).2 ≤ (mhi s k).2 ∧ ∀ i < 2^k, (mlane s k i).2 ≤ (mhi s k).1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro i hi
    have hz : i = 0 := by simpa using hi
    subst hz
    exact le_refl _
  | succ k ih =>
    refine ⟨mul_hi_le ih.1 ih.1, ?_⟩
    intro i hi
    rw [pow_succ] at hi
    simp only [mlane, mhi]
    split_ifs with h
    · exact (ih.2 i h).trans (le_max_left _ _)
    · exact (mul_hi_le (ih.2 (i - 2^k) (by omega)) ih.1).trans (le_max_right _ _)
theorem mhi_scale (s : ℕ) : ∀ k, scale ≤ (mhi s k).1 := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact ih.trans (le_max_left _ _)
theorem mhi_succ1 (s k : ℕ) : (mhi s k).1 ≤ (mhi s (k+1)).1 := le_max_left _ _
theorem mhi_succ2 (s k : ℕ) : (mhi s k).2 ≤ (mhi s (k+1)).1 := by
  have hH := mhi_scale s k
  have hsp := scale_pos
  have h1 : scale * (mhi s k).2 ≤ (mhi s k).1 * (mhi s k).2 := Nat.mul_le_mul_right _ hH
  have h2 : (mhi s k).2 = scale * (mhi s k).2 / scale := (Nat.mul_div_cancel_left _ hsp).symm
  have h3 : scale * (mhi s k).2 / scale ≤ ((mhi s k).1 * (mhi s k).2 + scale - 1) / scale :=
    Nat.div_le_div_right (by omega)
  have h4 : ((mhi s k).1 * (mhi s k).2 + scale - 1) / scale ≤ (mhi s (k+1)).1 := le_max_right _ _
  calc (mhi s k).2 = scale * (mhi s k).2 / scale := h2
    _ ≤ ((mhi s k).1 * (mhi s k).2 + scale - 1) / scale := h3
    _ ≤ (mhi s (k+1)).1 := h4
theorem mhi_mono (s : ℕ) {k h : ℕ} (hk : k ≤ h) : (mhi s k).1 ≤ (mhi s h).1 := by
  induction h with
  | zero => rw [show k = 0 by omega]
  | succ h ih =>
    rcases Nat.lt_or_ge k (h+1) with hlt | hge
    · exact (ih (by omega)).trans (mhi_succ1 s h)
    · rw [show k = h + 1 by omega]
theorem lmul_false (n W a : ℕ) : lmul n W a false = slice C n 160 200 (W * a) := by
  rw [lmul, if_neg Bool.false_ne_true]
  rfl
theorem lmul_true (n W a : ℕ) :
    lmul n W a true = slice C n 160 200 (W * a + ones C n * (scale - 1)) := by
  rw [lmul, if_pos rfl]
  rfl
theorem lmul_lo (n a : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i * a < 2^360) :
    lmul n (packed C n f) a false = packed C n (fun i => f i * a / scale) := by
  have fit : Fits C n (fun i => f i * a) := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by rw [C_eq]; omega))
  rw [lmul_false, pack_scale, slice_div (by rw [C_eq]; omega) 160 200 _ fit (by rw [C_eq]; omega)
    (fun i hi => by rw [← pow_add]; exact hf i hi), scale_eq]
theorem lmul_hi (n a : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i * a + (scale - 1) < 2^360) :
    lmul n (packed C n f) a true = packed C n (fun i => (f i * a + scale - 1) / scale) := by
  have wp : 0 < C := by rw [C_eq]; omega
  have fit : Fits C n (fun i => f i * a + (scale - 1)) := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by rw [C_eq]; omega))
  have hsum : packed C n f * a + ones C n * (scale - 1) = packed C n (fun i => f i * a + (scale - 1)) := by
    rw [pack_scale, constant_eq _ _ _ wp, pack_add]
  rw [lmul_true, hsum, slice_div wp 160 200 _ fit (by rw [C_eq]; omega)
    (fun i hi => by rw [← pow_add]; exact hf i hi), scale_eq]
  apply pack_congr
  intro i _
  have hsp : 0 < 2^160 := Nat.two_pow_pos 160
  rw [Nat.add_sub_assoc (Nat.one_le_two_pow)]
theorem lane_bound {R : ℕ} {s h : ℕ} (hs : Covers R 1 (unit s)) (hb : (mhi s h).1 ≤ 2^161)
    {k i : ℕ} (hk : k ≤ h) (hi : i < 2^k) :
    (mlane s k i).1 ≤ 2^161 ∧ (mlane s k i).2 ≤ 2^161 := by
  have h2 := ((mhi_spec s k).2 i hi).trans ((mhi_mono s hk).trans hb)
  exact ⟨(covers_le (mlane_covers hs k i hi)).trans h2, h2⟩
theorem pw_bound {R : ℕ} {s h : ℕ} (hs : Covers R 1 (unit s)) (hb : (mhi s h).1 ≤ 2^161)
    {k : ℕ} (hk : k < h) : (pw s k).1 ≤ 2^161 ∧ (pw s k).2 ≤ 2^161 := by
  have h2 := (mhi_spec s k).1.trans ((mhi_succ2 s k).trans ((mhi_mono s (show k + 1 ≤ h from hk)).trans hb))
  exact ⟨(covers_le (pw_covers hs k)).trans h2, h2⟩
theorem prod_small {x y : ℕ} (hx : x ≤ 2^161) (hy : y ≤ 2^161) : x * y + (scale - 1) < 2^360 := by
  have h := Nat.mul_le_mul hx hy
  have e : (2:ℕ)^161 * 2^161 = 2^322 := by rw [← pow_add]
  have h3 : (2:ℕ)^322 + 2^160 < 2^360 := CutSound.Edge.two_pow_add_lt (by norm_num) (by norm_num)
  have hs : scale - 1 < 2^160 := by rw [scale_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  omega
theorem microPair_eq {R : ℕ} {s h : ℕ} (hs : Covers R 1 (unit s)) (hb : (mhi s h).1 ≤ 2^161) :
    ∀ k ≤ h, microPair s k = (packed C (2^k) (fun i => (mlane s k i).1),
      packed C (2^k) (fun i => (mlane s k i).2), pw s k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [microPair, packed, word, mlane, one, pw, unit]
  | succ k ih =>
    intro hk
    have hr := ih (by omega)
    have hpw := pw_bound hs hb (k := k) (by omega)
    have hl : ∀ i < 2^k, (mlane s k i).1 ≤ 2^161 ∧ (mlane s k i).2 ≤ 2^161 :=
      fun i hi => lane_bound hs hb (by omega) hi
    have hlo := lmul_lo (2^k) (pw s k).1 (fun i => (mlane s k i).1)
      (fun i hi => lt_of_le_of_lt (Nat.le_add_right _ _) (prod_small (hl i hi).1 hpw.1))
    have hhi := lmul_hi (2^k) (pw s k).2 (fun i => (mlane s k i).2)
      (fun i hi => prod_small (hl i hi).2 hpw.2)
    have e2 : 2^(k+1) = 2^k + 2^k := by rw [pow_succ, Nat.mul_two]
    simp only [microPair, hr, Nat.one_shiftLeft]
    rw [hlo, hhi, packed_append, packed_append, e2]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only
      apply pack_congr
      intro i _
      simp only [mlane]
      split_ifs <;> rfl
    · dsimp only
      apply pack_congr
      intro i _
      simp only [mlane]
      split_ifs <;> rfl
theorem microX_eq {R : ℕ} {s h : ℕ} (hs : Covers R 1 (unit s)) (hb : (mhi s h).1 ≤ 2^161) :
    microX s h = (packed C (2^h + 1) (fun i => (mext s h i).1),
      packed C (2^h + 1) (fun i => (mext s h i).2)) := by
  simp only [microX, microPair_eq hs hb h le_rfl, Nat.one_shiftLeft]
  rw [packed_snoc, packed_snoc]
  refine Prod.ext ?_ ?_
  · dsimp only
    apply pack_congr
    intro i _
    simp only [mext]
    split_ifs <;> rfl
  · dsimp only
    apply pack_congr
    intro i _
    simp only [mext]
    split_ifs <;> rfl
theorem edgesX_eq {R : ℕ} {s h j0 : ℕ} (hs : Covers R 1 (unit s)) (hj : j0 < 2^40)
    (hb : (mhi s h).1 ≤ 2^161 ∧ (mhi s h).2 ≤ 2^161) (ok : (edgesX s h j0).1 = true) :
    (edgesX s h j0).2 = packed C (2^h + 1) (fun i => ideal R (j0 + i)) := by
  have hcap : ∀ i < 2^h + 1, (mext s h i).2 ≤ 2^161 := by
    intro i hi
    unfold mext
    split_ifs with h1
    · exact ((mhi_spec s h).2 i h1).trans hb.1
    · exact (mhi_spec s h).1.trans hb.2
  simp only [edgesX, microX_eq hs hb.1, Nat.one_shiftLeft, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq] at ok ⊢
  have hp : (atIdx s j0).2 ≤ 2^205 := ok.1
  exact tile_sound (W := C) (by rw [C_eq]; omega) (mext s h) (fun i hi => mext_covers hs i hi) hcap
    (atIdx_covers hs hj) hp ok.2
end CutSound.HEdge
end
section
namespace CutSound.Hist
open CutSound.Word CutSound.SwarWord
def C : ℕ := 1024
def wheel : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
def phasePrimes (q : ℕ) : List ℕ := wheel.filter (fun p => p != 2 && Nat.mod q p != 0)
def alignedPrimes (q : ℕ) : List ℕ := wheel.filter (fun p => Nat.mod q p == 0)
def tauAddr (n A beta : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, j =>
    let inv2 := (p + 1) / 2
    let kap := Nat.mod (p - Nat.mod (A * inv2) p) p
    let dlt := Nat.mod (p - Nat.mod inv2 p) p
    let t := beta * kap + ones C n * dlt
    ((t - p * Swar.barrett C n t p) <<< (64 * j)) + tauAddr n A beta ps (j + 1)
def tswaps : ℕ → List (ℕ × ℕ)
  | 3 => [(10, 0), (11, 1), (12, 2), (10, 3), (11, 4), (12, 5), (10, 6), (11, 7), (12, 8), (10, 9), (11, 10), (12, 11)]
  | 4 => [(11, 0), (12, 1), (13, 2), (10, 3), (11, 4), (12, 5), (13, 6), (10, 7), (11, 8), (12, 9), (13, 10), (13, 11), (13, 12)]
  | 5 => [(12, 0), (13, 1), (14, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12), (14, 13)]
  | 6 => [(13, 0), (14, 1), (15, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]
  | 7 => [(14, 0), (15, 1), (16, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9)]
  | 8 => [(15, 0), (16, 1), (17, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16)]
  | 9 => [(16, 0), (17, 1), (18, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (17, 12), (18, 13), (17, 14), (18, 15), (17, 16), (18, 17)]
  | 10 => [(17, 0), (18, 1), (19, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (17, 13), (18, 14), (19, 15), (17, 16), (18, 17), (19, 18)]
  | 11 => [(18, 0), (19, 1), (20, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (17, 14), (18, 15), (19, 16), (20, 17), (20, 18), (20, 19)]
  | 12 => [(19, 0), (20, 1), (21, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (17, 15), (18, 16), (19, 17), (20, 18), (21, 19), (21, 20)]
  | 13 => [(20, 0), (21, 1), (22, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (17, 16), (18, 17), (19, 18), (20, 19), (21, 20), (22, 21)]
  | 14 => [(21, 0), (22, 1), (23, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16)]
  | 15 => [(22, 0), (23, 1), (24, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (24, 18), (24, 19), (24, 20), (24, 21), (24, 22), (24, 23)]
  | 16 => [(23, 0), (24, 1), (25, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (25, 18), (24, 19), (25, 20), (24, 21), (25, 22), (24, 23), (25, 24)]
  | 17 => [(24, 0), (25, 1), (26, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (25, 18), (26, 19), (24, 20), (25, 21), (26, 22), (24, 23), (25, 24), (26, 25)]
  | _ => []
def strikeAligned (n U : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => pattern (r * n) (lowMask n <<< (((r - 1) / 2) * n)) (Swar.bitLen 40 (U / r + 1)) |||
      strikeAligned n U rs
def strikePhase (n U tr : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, j =>
    pattern (p * n) ((tr >>> (64 * j * n)) &&& lowMask (p * n)) (Swar.bitLen 40 (U / p + 1)) |||
      strikePhase n U tr ps (j + 1)
def compactStage (q s h hu cmin j0 cap : ℕ) : Bool × ℕ :=
  let n := 1 <<< h
  let A := 2 * q
  let e := HEdge.edgesX s h j0
  let E := Swar.laneMin C n (e.2 &&& lowMask (C * n)) cap
  let En := Swar.laneMin C n (e.2 >>> C) cap
  let beta := Swar.barrett C n E A
  let betan := Swar.barrett C n En A
  let lo := E - A * beta
  let lam := (lo >>> 1) &&& mask C n 8
  let c0 := betan - beta
  let last := lowMask C <<< (C * (n - 1))
  let c := c0 - (c0 &&& last) + (cmin <<< (C * (n - 1)))
  let dd := c + ones C n * 64 - ones C n * cmin
  let okD := (dd &&& (ones C n * 192)) == ones C n * 64
  let d := dd - ones C n * 64
  let okC := (c + ones C n * ((1 <<< 32) - (1 <<< hu) - 1)) &&& (ones C n <<< 32) == 0
  let pp := phasePrimes q
  let addr := tauAddr n A beta pp 0 + (d <<< 704)
  let op1 := ones C n * (fieldStarts pp.length + (1 <<< 704))
  let oh1 := Swar.reach 64 op1 addr 6 op1
  let op2 := ones C n <<< 768
  let oh2 := Swar.reach 128 op2 (lam <<< 768) 7 op2
  let cwd := oh1 + oh2 - ones C n * ((1 <<< 704) + (1 <<< 768))
  (e.1 && okD && okC, Swar.perm (h + 10) (tswaps h) cwd)
def batchR (q rb s h hu cmin j0 cap : ℕ) : Bool × ℕ :=
  let n := 1 <<< h
  let cs := compactStage q s h hu cmin j0 cap
  strict cs.2 fun tr =>
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  strict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (704 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (768 * n)) &&& lowMask (q * n)
  strict (X &&& valid) fun Lw =>
  strict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : ℕ) => Fold.rotr qn t (Fold.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : ℕ) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : ℕ) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  let Y := cnt 0 + (cnt 1 <<< (rb * n)) + (cnt 2 <<< (2 * rb * n)) + (cnt 3 <<< (3 * rb * n)) +
    (cnt 4 <<< (4 * rb * n)) + (cnt 5 <<< (5 * rb * n)) + (cnt 6 <<< (6 * rb * n)) + (cnt 7 <<< (7 * rb * n))
  (cs.1, Y)
def pre (q rb hu cmin cap : ℕ) : Bool :=
  Nat.ble hu 7 && Nat.ble cmin 64 && Nat.ble ((1 <<< hu) + 64) (cmin + 255) && Nat.ble q rb &&
    Nat.ble ((cap / (2 * q)) * 41 + 41) ((1 <<< 32) - 1)
def okWord (q rb s h hu cmin j0 cap : ℕ) : ℕ :=
  let r := batchR q rb s h hu cmin j0 cap
  bif r.1 && pre q rb hu cmin cap then r.2 + (1 <<< (8 * rb * (1 <<< h))) else 0
def okBox (rb h v : ℕ) : Bool := v >>> (8 * rb * (1 <<< h)) == 1
end CutSound.Hist
end
section
namespace CutSound.HistCountIdQ
open CutSound.SwarWord CutSound.HistCount
theorem wheel_in_groups : ∀ p ∈ Hist.wheel, ∃ g ∈ SwarSieve.wheelGroups, p ∈ g := by decide
theorem groups_in_wheel : ∀ g ∈ SwarSieve.wheelGroups, ∀ p ∈ g, p ∈ Hist.wheel := by decide
theorem coprime_wheel (n : ℕ) : n.Coprime SwarSieve.wheelProd ↔ ∀ p ∈ Hist.wheel, ¬ p ∣ n := by
  unfold SwarSieve.wheelProd
  rw [SwarSieve.coprime_groups_iff SwarSieve.wheel_prime n]
  constructor
  · intro h p hp
    obtain ⟨g, hg, hpg⟩ := wheel_in_groups p hp
    exact h g hg p hpg
  · intro h g hg p hpg
    exact h p (groups_in_wheel g hg p hpg)
theorem dvd_two_q {p q : ℕ} (hpq : p ∣ q) (b : ℕ) : p ∣ 2 * q * b := by
  obtain ⟨t, ht⟩ := hpq
  exact ⟨2 * t * b, by rw [ht]; ring⟩
theorem xp_iffQ {q : ℕ} (hq : q / 2 * 2 + 1 = q) (b u : ℕ) :
    ((¬ ∃ r ∈ Hist.alignedPrimes q, r ∣ 2 * u + 1) ∧ ¬ ∃ p ∈ Hist.phasePrimes q, p ∣ 2 * q * b + 2 * u + 1) ↔
      (2 * q * b + 2 * u + 1).Coprime SwarSieve.wheelProd := by
  have e2 : 2 * q * b = 2 * (q * b) := by ring
  have hn2 : ¬ 2 ∣ 2 * q * b + 2 * u + 1 := by
    rintro ⟨k, hk⟩
    omega
  have hsplit : 2 * q * b + 2 * u + 1 = 2 * q * b + (2 * u + 1) := by omega
  rw [coprime_wheel]
  constructor
  · rintro ⟨hA, hP⟩ p hp hd
    by_cases h2 : p = 2
    · subst h2
      exact hn2 hd
    · by_cases hqp : Nat.mod q p = 0
      · apply hA
        have hpq : p ∣ q := Nat.dvd_of_mod_eq_zero hqp
        refine ⟨p, List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hqp⟩, ?_⟩
        rw [hsplit] at hd
        exact (Nat.dvd_add_right (dvd_two_q hpq b)).mp hd
      · apply hP
        exact ⟨p, List.mem_filter.mpr ⟨hp, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr h2, bne_iff_ne.mpr hqp⟩⟩, hd⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, hd⟩
      obtain ⟨hw, hrq⟩ := List.mem_filter.mp hr
      have hrq' : Nat.mod q r = 0 := beq_iff_eq.mp hrq
      have hpq : r ∣ q := Nat.dvd_of_mod_eq_zero hrq'
      apply h r hw
      rw [hsplit]
      exact (Nat.dvd_add_right (dvd_two_q hpq b)).mpr hd
    · rintro ⟨p, hp, hd⟩
      exact h p (List.mem_filter.mp hp).1 hd
theorem mod_shift {A B m : ℕ} (hB : Nat.mod B A = 0) (h1 : B ≤ m) (h2 : m < B + A) : Nat.mod m A = m - B := by
  have eB := nmod_add_div B A
  rw [hB, Nat.zero_add] at eB
  have e := nmod_add_mul (m - B) A (B / A)
  rw [show m - B + A * (B / A) = m by omega] at e
  rw [e, nmod_of_lt (show m - B < A by omega)]
theorem modA_zero (q x : ℕ) : Nat.mod (2 * q * x) (2 * q) = 0 := by
  have e := nmod_add_mul 0 (2 * q) x
  rw [Nat.zero_add] at e
  rw [e]
  exact Nat.zero_mod _
theorem block_cnt {q B a r : ℕ} (hB : Nat.mod B (2 * q) = 0) (ha : 2 * a + 1 < 2 * q) (hr : r ≤ 2 * q) :
    cntI (SegQ.rowAtom q a) B (B + r) =
      (decide (2 * a + 1 < r ∧ (B + 2 * a + 1).Coprime SwarSieve.wheelProd)).toNat := by
  have hm : ∀ m, B ≤ m → m < B + r → (Nat.mod m (2 * q) = 2 * a + 1 ↔ m = B + 2 * a + 1) := by
    intro m h1 h2
    rw [mod_shift hB h1 (by omega)]
    constructor
    · intro h
      omega
    · intro h
      omega
  unfold cntI
  by_cases hc : 2 * a + 1 < r ∧ (B + 2 * a + 1).Coprime SwarSieve.wheelProd
  · rw [decide_eq_true hc]
    show _ = 1
    rw [Finset.card_eq_one]
    refine ⟨B + 2 * a + 1, ?_⟩
    ext m
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      exact (hm m h1 h2).mp h4
    · intro h
      subst h
      exact ⟨⟨by omega, by omega⟩, hc.2, (hm _ (by omega) (by omega)).mpr rfl⟩
  · rw [decide_eq_false hc]
    show _ = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hmI hA
    rw [Finset.mem_Ico] at hmI
    have e := (hm m hmI.1 hmI.2).mp hA.2
    subst e
    exact hc ⟨by omega, hA.1⟩
theorem lc_eq {q b c a : ℕ} (P : ℕ → Prop) (dP : DecidablePred P) (ha : a < q)
    (hP : ∀ k, P k ↔ ((2 * q * b + 2 * q * k + 2 * a + 1).Coprime SwarSieve.wheelProd ∧ k < c)) :
    ∀ K, (∑ k ∈ Finset.range K, (@decide (P k) (dP k)).toNat) =
      cntI (SegQ.rowAtom q a) (2 * q * b) (2 * q * b + 2 * q * min K c)
  | 0 => by simp [cntI]
  | K+1 => by
    rw [Finset.sum_range_succ, lc_eq P dP ha hP K]
    by_cases hK : K < c
    · have e1 : min (K + 1) c = min K c + 1 := by omega
      have e2 : min K c = K := by omega
      have hB : Nat.mod (2 * q * b + 2 * q * K) (2 * q) = 0 := by
        rw [show 2 * q * b + 2 * q * K = 2 * q * (b + K) by ring]
        exact modA_zero q (b + K)
      rw [e1, e2, show 2 * q * b + 2 * q * (K + 1) = (2 * q * b + 2 * q * K) + 2 * q by ring,
        cntI_add (SegQ.rowAtom q a) (show 2 * q * b ≤ 2 * q * b + 2 * q * K by omega)
          (show 2 * q * b + 2 * q * K ≤ 2 * q * b + 2 * q * K + 2 * q by omega),
        block_cnt (B := 2 * q * b + 2 * q * K) (r := 2 * q) hB (by omega) (le_refl (2 * q))]
      have hd : @decide (P K) (dP K) =
          decide (2 * a + 1 < 2 * q ∧ (2 * q * b + 2 * q * K + 2 * a + 1).Coprime SwarSieve.wheelProd) := by
        apply decide_eq_decide.mpr
        rw [hP K]
        exact ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, hK⟩⟩
      rw [hd]
    · have e1 : min (K + 1) c = min K c := by omega
      have hf : ¬ P K := fun h => hK ((hP K).mp h).2
      rw [e1, decide_eq_false hf, Bool.toNat_false, Nat.add_zero]
theorem dc_eq {q b e a : ℕ} (Q : Prop) (dQ : Decidable Q) (ha : a < q) (he : e / (2 * q) = b)
    (hQ : Q ↔ ((2 * q * b + 2 * a + 1).Coprime SwarSieve.wheelProd ∧ a < Nat.mod e (2 * q) / 2)) :
    (@decide Q dQ).toNat = cntI (SegQ.rowAtom q a) (2 * q * b) e := by
  have ee := nmod_add_div e (2 * q)
  have le := nmod_lt e (show 0 < 2 * q by omega)
  rw [he] at ee
  have er : e = 2 * q * b + Nat.mod e (2 * q) := by omega
  have hb := block_cnt (q := q) (B := 2 * q * b) (a := a) (r := Nat.mod e (2 * q)) (modA_zero q b) (by omega)
    (by omega)
  rw [er, hb]
  have hd : @decide Q dQ =
      decide (2 * a + 1 < Nat.mod e (2 * q) ∧ (2 * q * b + 2 * a + 1).Coprime SwarSieve.wheelProd) := by
    apply decide_eq_decide.mpr
    rw [hQ]
    exact ⟨fun h => ⟨by have := h.2; omega, h.1⟩, fun h => ⟨h.2, by have := h.1; omega⟩⟩
  rw [hd]
theorem count_idQ {q : ℕ} {E : ℕ → ℕ} {i a hu : ℕ} (ha : a < q) (hmono : E i ≤ E (i + 1))
    (hc : E (i + 1) / (2 * q) - E i / (2 * q) ≤ 2^hu)
    (P : ℕ → Prop) (dP : DecidablePred P)
    (hP : ∀ k, P k ↔ ((2 * q * (E i / (2 * q)) + 2 * q * k + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
      k < E (i + 1) / (2 * q) - E i / (2 * q)))
    (Q0 Q1 : Prop) (d0 : Decidable Q0) (d1 : Decidable Q1)
    (h0 : Q0 ↔ ((2 * q * (E i / (2 * q)) + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
      a < Nat.mod (E i) (2 * q) / 2))
    (h1 : Q1 ↔ ((2 * q * (E (i + 1) / (2 * q)) + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
      a < Nat.mod (E (i + 1)) (2 * q) / 2)) :
    (∑ k ∈ Finset.range (2^hu), (@decide (P k) (dP k)).toNat) + (@decide Q1 d1).toNat =
      (@decide Q0 d0).toNat + cntI (SegQ.rowAtom q a) (E i) (E (i + 1)) := by
  have hb : E i / (2 * q) ≤ E (i + 1) / (2 * q) := Nat.div_le_div_right hmono
  have hs : 2 * q * (E i / (2 * q)) + 2 * q * (E (i + 1) / (2 * q) - E i / (2 * q)) =
      2 * q * (E (i + 1) / (2 * q)) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hb]
  rw [lc_eq P dP ha hP (2^hu), dc_eq Q0 d0 ha rfl h0, dc_eq Q1 d1 ha rfl h1,
    show min (2^hu) (E (i + 1) / (2 * q) - E i / (2 * q)) = E (i + 1) / (2 * q) - E i / (2 * q) by omega, hs,
    ← cntI_add (SegQ.rowAtom q a) (Nat.mul_le_mul_left (2 * q) hb) (Nat.mul_div_le (E (i + 1)) (2 * q)),
    cntI_add (SegQ.rowAtom q a) (Nat.mul_div_le (E i) (2 * q)) hmono]
end CutSound.HistCountIdQ
end
section
noncomputable section
namespace CutSound.MulGen
open ClassQ
theorem ruleP_trans {e : ℕ} {x1 x2 p1 p2 q1 q2 g1 g2 s1 s2 r1 r2 : ℤ}
    (h1 : RuleP e x1 x2 p1 p2 q1 q2) (h2 : RuleP e q1 q2 g1 g2 s1 s2) (h3 : RuleP e p1 p2 g1 g2 r1 r2) :
    RuleP e x1 x2 r1 r2 s1 s2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases he : e = 0
    · right
      obtain rfl := h2.1.resolve_left (fun hne => hne he)
      obtain rfl := h1.1.resolve_left (fun hne => hne he)
      obtain rfl := h3.1.resolve_left (fun hne => hne he)
      ring
    · exact Or.inl he
  · by_cases he : e = 1
    · right
      obtain ⟨rfl, rfl⟩ := h2.2.1.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h1.2.1.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h3.2.1.resolve_left (fun hne => hne he)
      constructor <;> ring
    · exact Or.inl he
  · by_cases he : e = 3
    · right
      obtain ⟨rfl, rfl⟩ := h2.2.2.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h1.2.2.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h3.2.2.resolve_left (fun hne => hne he)
      constructor <;> ring
    · exact Or.inl he
theorem mod_assoc3 (a b c h : ℕ) : Nat.mod (Nat.mod (a + b) h + c) h = Nat.mod (a + Nat.mod (b + c) h) h := by
  have e1 : Nat.mod (Nat.mod (a + b) h + c) h = Nat.mod (a + b + c) h := Nat.mod_add_mod (a + b) h c
  have e2 : Nat.mod (a + Nat.mod (b + c) h) h = Nat.mod (a + (b + c)) h := Nat.add_mod_mod a (b + c) h
  rw [e1, e2, Nat.add_assoc]
def genB (t : Pilot.NodesL.Tab) (q h : ℕ) (kd gs pa pg dp : List ℕ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun a => decide (t.slA a < h) && Pilot.NodesL.allBelow gs.length (fun i =>
    decide (gs.getD i 0 < t.nc ∧ t.slA (mulIx t q a (gs.getD i 0)) = Nat.mod (t.slA a + t.slA (gs.getD i 0)) h) &&
    Pilot.NodesL.allBelow t.J (fun j => decide (RuleP (kd.getD j 0) (t.chA j a) (t.chA (j + 1) a)
      (t.chA j (gs.getD i 0)) (t.chA (j + 1) (gs.getD i 0)) (t.chA j (mulIx t q a (gs.getD i 0)))
      (t.chA (j + 1) (mulIx t q a (gs.getD i 0))))))) &&
  Pilot.NodesL.allBelow t.nc (fun b => decide ((pg.getD b 0 < gs.length ∧ gs.getD (pg.getD b 0) 0 = b) ∨
    (pa.getD b 0 < t.nc ∧ pg.getD b 0 < gs.length ∧ mulIx t q (pa.getD b 0) (gs.getD (pg.getD b 0) 0) = b ∧
      dp.getD (pa.getD b 0) 0 < dp.getD b 0)))
theorem genB_spec {t : Pilot.NodesL.Tab} {q h : ℕ} {kd gs pa pg dp : List ℕ}
    (hG : genB t q h kd gs pa pg dp = true) :
    (∀ a < t.nc, t.slA a < h ∧ ∀ i < gs.length,
      (gs.getD i 0 < t.nc ∧ t.slA (mulIx t q a (gs.getD i 0)) = Nat.mod (t.slA a + t.slA (gs.getD i 0)) h) ∧
      ∀ j < t.J, RuleP (kd.getD j 0) (t.chA j a) (t.chA (j + 1) a) (t.chA j (gs.getD i 0))
        (t.chA (j + 1) (gs.getD i 0)) (t.chA j (mulIx t q a (gs.getD i 0)))
        (t.chA (j + 1) (mulIx t q a (gs.getD i 0)))) ∧
    ∀ b < t.nc, (pg.getD b 0 < gs.length ∧ gs.getD (pg.getD b 0) 0 = b) ∨
      (pa.getD b 0 < t.nc ∧ pg.getD b 0 < gs.length ∧ mulIx t q (pa.getD b 0) (gs.getD (pg.getD b 0) 0) = b ∧
        dp.getD (pa.getD b 0) 0 < dp.getD b 0) := by
  unfold genB at hG
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hG
  exact hG
section Units
variable {q : ℕ} [NeZero q]
theorem ix_inj {t : Pilot.NodesL.Tab} (hR : resB t q = true) {x y : (ZMod q)ˣ} (he : ixq t x = ixq t y) :
    x = y := by
  apply Units.ext
  exact ZMod.val_injective q (by rw [← (ix_spec hR x).2, ← (ix_spec hR y).2, he])
def PR (t : Pilot.NodesL.Tab) (h : ℕ) (kd : List ℕ) (y : (ZMod q)ˣ) : Prop :=
  ∀ x : (ZMod q)ˣ, slq t (x * y) = Nat.mod (slq t x + slq t y) h ∧ ∀ j < t.J, RuleP (kd.getD j 0) (chq t j x)
    (chq t (j + 1) x) (chq t j y) (chq t (j + 1) y) (chq t j (x * y)) (chq t (j + 1) (x * y))
theorem pr_gen {t : Pilot.NodesL.Tab} {h : ℕ} {kd gs pa pg dp : List ℕ} (hR : resB t q = true)
    (hG : genB t q h kd gs pa pg dp = true) {i : ℕ} (hi : i < gs.length) :
    PR t h kd (kq q (t.res.getD (gs.getD i 0) 0)) := by
  intro x
  obtain ⟨_, hA⟩ := (genB_spec hG).1 (ixq t x) (ix_spec hR x).1
  obtain ⟨⟨hg, hs⟩, hr⟩ := hA i hi
  have hgi : ixq t (kq q (t.res.getD (gs.getD i 0) 0)) = gs.getD i 0 := ix_res hR hg
  have hm : ixq t (x * kq q (t.res.getD (gs.getD i 0) 0)) = mulIx t q (ixq t x) (gs.getD i 0) := by
    rw [ix_mul hR, hgi]
  refine ⟨?_, fun j hj => ?_⟩
  · unfold slq
    rw [hm, hgi]
    exact hs
  · unfold chq
    rw [hm, hgi]
    exact hr j hj
theorem pr_comp {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {y g : (ZMod q)ˣ} (Py : PR t h kd y)
    (Pg : PR t h kd g) : PR t h kd (y * g) := by
  intro x
  rw [← mul_assoc]
  obtain ⟨s1, r1⟩ := Py x
  obtain ⟨s2, r2⟩ := Pg (x * y)
  obtain ⟨s3, r3⟩ := Pg y
  refine ⟨?_, fun j hj => ruleP_trans (r1 j hj) (r2 j hj) (r3 j hj)⟩
  rw [s2, s1, s3]
  exact mod_assoc3 (slq t x) (slq t y) (slq t g) h
theorem pr_all {t : Pilot.NodesL.Tab} {h : ℕ} {kd gs pa pg dp : List ℕ} (hR : resB t q = true)
    (hG : genB t q h kd gs pa pg dp = true) :
    ∀ n, ∀ y : (ZMod q)ˣ, dp.getD (ixq t y) 0 < n → PR t h kd y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    exact absurd hy (Nat.not_lt_zero _)
  | succ n ih =>
    intro y hy
    have hb := (ix_spec hR y).1
    rcases (genB_spec hG).2 (ixq t y) hb with ⟨hi, he⟩ | ⟨hp, hi, hm, hd⟩
    · have hgn : gs.getD (pg.getD (ixq t y) 0) 0 < t.nc := by
        rw [he]
        exact hb
      have e : y = kq q (t.res.getD (gs.getD (pg.getD (ixq t y) 0) 0) 0) := by
        apply ix_inj hR
        rw [ix_res hR hgn]
        exact he.symm
      rw [e]
      exact pr_gen hR hG hi
    · have hgn : gs.getD (pg.getD (ixq t y) 0) 0 < t.nc :=
        (((genB_spec hG).1 (ixq t y) hb).2 (pg.getD (ixq t y) 0) hi).1.1
      have e : y = kq q (t.res.getD (pa.getD (ixq t y) 0) 0) *
          kq q (t.res.getD (gs.getD (pg.getD (ixq t y) 0) 0) 0) := by
        apply ix_inj hR
        rw [ix_mul hR, ix_res hR hp, ix_res hR hgn]
        exact hm.symm
      have hy' : dp.getD (ixq t (kq q (t.res.getD (pa.getD (ixq t y) 0) 0))) 0 < n := by
        rw [ix_res hR hp]
        omega
      rw [e]
      exact pr_comp (ih _ hy') (pr_gen hR hG hi)
theorem mulB_of_gen {t : Pilot.NodesL.Tab} {h : ℕ} {kd gs pa pg dp : List ℕ} (hR : resB t q = true)
    (hG : genB t q h kd gs pa pg dp = true) : mulB t q h kd = true := by
  have hP : ∀ y : (ZMod q)ˣ, PR t h kd y := fun y => pr_all hR hG _ y (Nat.lt_succ_self _)
  unfold mulB
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq]
  intro a ha
  refine ⟨((genB_spec hG).1 a ha).1, fun b hb => ?_⟩
  have ea := ix_res hR ha
  have eb := ix_res hR hb
  obtain ⟨hs, hr⟩ := hP (kq q (t.res.getD b 0)) (kq q (t.res.getD a 0))
  have em : ixq t (kq q (t.res.getD a 0) * kq q (t.res.getD b 0)) = mulIx t q a b := by
    rw [ix_mul hR, ea, eb]
  refine ⟨?_, fun j hj => ?_⟩
  · have e := hs
    unfold slq at e
    rw [em, ea, eb] at e
    exact e
  · have e := hr j hj
    unfold chq at e
    rw [em, ea, eb] at e
    exact e
end Units
end CutSound.MulGen
end
end
