import Conjectures.Tfc.Tf074.Tf072CompactLimit
import Conjectures.Tfc.Tf074.Tf072IntervalArithmetic
import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Conjectures.Tfc.Tf074.Tf072NearRows
import Conjectures.Tfc.Tf074.Tf072Pressure
import Conjectures.Tfc.Tf074.Tf072Profile
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.CellTables
section
/- Interval arithmetic for profile updates and finite row estimates. -/

section
namespace Scout072.Cert

def sliceK (t s : ℕ) := (sliceLog t s).byRat s t

def sliceBall (t s : ℕ) :=
  (exactBox s).add ((sliceLog t s).byRat ((s:ℤ)^2-(t:ℤ)^2) (2*(t:ℤ)*scale))

def sliceSlope (t s : ℕ) :=
  (unitBox.byRat s t).sub ((sliceLog t s).byRat ((s:ℤ)^2+(t:ℤ)^2) (2*(t:ℤ)^2))

lemma sliceK_spec {t : ℕ} (ht : 0 < t) (s : ℕ) :
    (sliceK t s).Holds (K (xval t) (xval s)) := by
  have h := (sliceLog_spec t s).byRat s (show (0:ℤ)<t by exact_mod_cast ht)
  rw [Int.cast_natCast,Int.cast_natCast] at h
  have he : xval s/xval t=(s:ℝ)/t := by
    rw [xval_eq,xval_eq,div_div_div_cancel_right₀ scale_pos.ne']
  rw [K,he]
  exact h

lemma sliceBall_spec {t : ℕ} (ht : 0 < t) (s : ℕ) :
    (sliceBall t s).Holds (ballK (xval t) (xval s)) := by
  have hp := scale_pos
  have hn : 0 < (scale:ℤ) := by decide
  have hb : 0 < (t:ℤ) := by exact_mod_cast ht
  have hx : 0 ≤ xval s := by rw [xval_eq]; positivity
  have he : (xval s^2-xval t^2)/(2*xval t) =
      ((((s:ℤ)^2-(t:ℤ)^2:ℤ):ℝ))/(((2*(t:ℤ)*scale:ℤ):ℝ)) := by
    rw [xval_eq,xval_eq]
    push_cast
    field_simp
  rw [ballK_log (xval_pos ht) hx,he]
  exact (exactBox_spec s).add
    ((sliceLog_spec t s).byRat _ (show 0<2*(t:ℤ)*scale by positivity))

lemma sliceSlope_spec {t s : ℕ} (ht : 0 < t) (hs : t < s) :
    (sliceSlope t s).Holds (ballSlope (xval s) (xval t)) := by
  have hs' : xval t < xval s := by
    rw [xval_eq,xval_eq]
    exact div_lt_div_of_pos_right (by exact_mod_cast hs) scale_pos
  have hp := xval_pos ht
  have hb : 0 < (t:ℤ) := by exact_mod_cast ht
  have hl := sliceLog_spec t s
  rw [abs_of_pos (sub_pos.mpr hs'),Real.log_div
    (add_pos (hp.trans hs') hp).ne' (sub_pos.mpr hs').ne'] at hl
  have hr := unitBox_spec.byRat s hb
  rw [Int.cast_natCast,Int.cast_natCast,mul_one] at hr
  have he : (xval s^2+xval t^2)/(2*xval t^2) =
      ((((s:ℤ)^2+(t:ℤ)^2:ℤ):ℝ))/(((2*(t:ℤ)^2:ℤ):ℝ)) := by
    have hz := scale_pos
    rw [xval_eq,xval_eq]
    push_cast
    field_simp
  have he' : xval s/xval t=(s:ℝ)/t := by
    rw [xval_eq,xval_eq,div_div_div_cancel_right₀ scale_pos.ne']
  rw [ballSlope,he,he']
  exact hr.sub (hl.byRat _ (show 0<2*(t:ℤ)^2 by positivity))

end Scout072.Cert
end

section
namespace Scout072.Cert

structure Knot where
  pos : ℕ
  val : Box
deriving DecidableEq, Repr

def Knot.Fits (k : Knot) (h : ℝ → ℝ) := k.val.Holds (h (xval k.pos))
def Fits (ks : List Knot) (h : ℝ → ℝ) := ∀ k ∈ ks, k.Fits h

lemma fits_cons {k : Knot} {ks : List Knot} {h : ℝ → ℝ} :
    Fits (k::ks) h ↔ k.Fits h ∧ Fits ks h := by
  simp [Fits]

lemma fits_append {xs ys : List Knot} {h : ℝ → ℝ} :
    Fits (xs++ys) h ↔ Fits xs h ∧ Fits ys h := by
  simp [Fits,or_imp,forall_and]

lemma tick_le_iff {a b : ℤ} : tick a ≤ tick b ↔ a ≤ b := by
  rw [tick,tick,div_le_div_iff_of_pos_right scale_pos]
  exact_mod_cast Iff.rfl

lemma xval_le_iff {a b : ℕ} : xval a ≤ xval b ↔ a ≤ b := by
  rw [xval,xval,tick_le_iff]
  exact_mod_cast Iff.rfl

lemma xval_lt_iff {a b : ℕ} : xval a < xval b ↔ a < b := by
  rw [← not_le,xval_le_iff,not_le]

lemma xval_ge_one {a : ℕ} (h : scale ≤ a) : 1 ≤ xval a :=
  xval_scale ▸ xval_mono h

lemma xval_gt_one {a : ℕ} (h : scale < a) : 1 < xval a :=
  xval_scale ▸ (xval_lt_iff.mpr h)

lemma scale_nat_pos : 0 < scale := by decide

def boxRat (a b : ℤ) : Box := unitBox.byRat a b

lemma boxRat_spec (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (boxRat a b).Holds ((a:ℝ)/(b:ℝ)) := by
  have h := unitBox_spec.byRat a hb
  rw [mul_one] at h
  exact h

namespace Box

def sq (u : Box) : Box := u.mul u
def cube (u : Box) : Box := u.sq.mul u

lemma Holds.sq {u : Box} {x : ℝ} (h : u.Holds x) : u.sq.Holds (x^2) := by
  rw [pow_two]
  exact h.mul h

lemma Holds.cube {u : Box} {x : ℝ} (h : u.Holds x) : u.cube.Holds (x^3) := by
  rw [pow_succ]
  exact h.sq.mul h

lemma Holds.le {u v : Box} {x y : ℝ} (h : u.Holds x) (k : v.Holds y) (hv : u.hi ≤ v.lo) :
    x ≤ y := h.2.trans ((tick_mono hv).trans k.1)

lemma Holds.widen {u v : Box} {x : ℝ} (h : u.Holds x) (hl : v.lo ≤ u.lo) (hh : u.hi ≤ v.hi) :
    v.Holds x := ⟨(tick_mono hl).trans h.1,h.2.trans (tick_mono hh)⟩

end Box

end Scout072.Cert
end

section
namespace Scout072.Cert

def cellBox (t a b : ℕ) : Box := (sliceBall t b).sub (sliceBall t a)
def lowCellBox (T U a b : ℕ) : Box :=
  if b ≤ T then cellBox U a b else if U ≤ a then cellBox T a b
  else nilBox.vmax ((sliceBall U b).sub (sliceBall T a))
def highCellBox (T U a b : ℕ) : Box :=
  if b ≤ T then cellBox T a b else if U ≤ a then cellBox U a b
  else (sliceBall T b).sub (sliceBall U a)

lemma cellBox_spec {t : ℕ} (ht : 0 < t) (a b : ℕ) :
    (cellBox t a b).Holds (cellK (xval t) (xval a) (xval b)) :=
  (sliceBall_spec ht b).sub (sliceBall_spec ht a)

lemma cellBox_one (a b : ℕ) :
    (cellBox scale a b).Holds (cellK 1 (xval a) (xval b)) := by
  have h := cellBox_spec scale_nat_pos a b
  rw [xval_scale] at h
  exact h

lemma lowCellBox_spec {T U : ℕ} (hT : 0 < T) (hU : 0 < U) (a b : ℕ) :
    (lowCellBox T U a b).Holds (lowCellK (xval T) (xval U) (xval a) (xval b)) := by
  simp only [lowCellBox,lowCellK,xval_le_iff]
  split_ifs
  · exact cellBox_spec hU a b
  · exact cellBox_spec hT a b
  · exact nilBox_spec.vmax ((sliceBall_spec hU b).sub (sliceBall_spec hT a))

lemma highCellBox_spec {T U : ℕ} (hT : 0 < T) (hU : 0 < U) (a b : ℕ) :
    (highCellBox T U a b).Holds (highCellK (xval T) (xval U) (xval a) (xval b)) := by
  simp only [highCellBox,highCellK,xval_le_iff]
  split_ifs
  · exact cellBox_spec hT a b
  · exact cellBox_spec hU a b
  · exact (sliceBall_spec hT b).sub (sliceBall_spec hU a)

end Scout072.Cert
end

section
namespace Scout072.Cert

def wBox (a : ℕ) : Box :=
  boxRat (((a:ℤ)-scale)*(scale:ℤ)^2) ((a:ℤ)^3)
def wCellBox (a b : ℕ) : Box :=
  (boxRat (((b:ℤ)-scale)*(scale:ℤ)^2) ((a:ℤ)^3)).vmin
    (boxRat ((scale:ℤ)^2) ((a:ℤ)^2))
def wTailBox (m : ℕ) : Box :=
  boxRat ((2*(m:ℤ)-scale)*scale) (2*(m:ℤ)^2)
def qBox (a : Knot) : Box :=
  let sq := a.val.sq
  (sq.add sq).add sq
def envBox (a b : Knot) : Box := (qBox a).mul (wCellBox a.pos b.pos)
def tailBox (U : ℕ) (m : Knot) : Box :=
  ((sliceK U m.pos).mul (qBox m)).mul (wTailBox m.pos)

lemma wBox_spec {a : ℕ} (ha : 0 < a) : (wBox a).Holds (w (xval a)) := by
  have hp : 0 < (a:ℤ) := by exact_mod_cast ha
  have hs := scale_pos
  unfold wBox
  convert boxRat_spec _ (show 0 < (a:ℤ)^3 by positivity) using 1
  rw [w,xval_eq]
  push_cast
  field_simp

lemma wCellBox_spec {a : ℕ} (ha : 0 < a) (b : ℕ) :
    (wCellBox a b).Holds (wcell (xval a) (xval b)) := by
  have hp : 0 < (a:ℤ) := by exact_mod_cast ha
  have hs := scale_pos
  have h₁ := boxRat_spec (((b:ℤ)-scale)*(scale:ℤ)^2) (show 0 < (a:ℤ)^3 by positivity)
  have h₂ := boxRat_spec ((scale:ℤ)^2) (show 0 < (a:ℤ)^2 by positivity)
  convert h₁.vmin h₂ using 1
  · rfl
  rw [wcell,xval_eq,xval_eq]
  push_cast
  congr 1
  · field_simp
  · field_simp

lemma wTailBox_spec {m : ℕ} (hm : 0 < m) :
    (wTailBox m).Holds (1/xval m-1/(2*(xval m)^2)) := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast hm
  have hs := scale_pos
  unfold wTailBox
  convert boxRat_spec _ (show 0 < 2*(m:ℤ)^2 by positivity) using 1
  rw [xval_eq]
  push_cast
  field_simp

lemma qBox_spec {h g : ℝ → ℝ} {a : Knot} (hh : a.Fits h) (hg : a.Fits g) :
    (qBox a).Holds (Q h g (xval a.pos)) := by
  unfold Knot.Fits at hh hg
  exact (hh.sq.add (hh.mul hg)).add hg.sq

lemma envBox_spec {h g : ℝ → ℝ} {a : Knot} (ha : 0 < a.pos)
    (hh : a.Fits h) (hg : a.Fits g) (b : Knot) :
    (envBox a b).Holds (envelope h g (xval a.pos) (xval b.pos)) :=
  (qBox_spec hh hg).mul (wCellBox_spec ha b.pos)

lemma tailBox_spec {h g : ℝ → ℝ} {m : Knot} {U : ℕ} (hU : 0 < U)
    (hm : 0 < m.pos) (hh : m.Fits h) (hg : m.Fits g) :
    (tailBox U m).Holds (tailFee h g (xval U) (xval m.pos)) :=
  ((sliceK_spec hU m.pos).mul (qBox_spec hh hg)).mul (wTailBox_spec hm)

end Scout072.Cert
end

section
namespace Scout072.Cert

def gridFeeBox (T U a b : Knot) : Box :=
  let z := cellBox scale a.pos b.pos
  let high := highCellBox T.pos U.pos a.pos b.pos
  let low := lowCellBox T.pos U.pos a.pos b.pos
  (envBox a b).mul ((high.sub (U.val.mul z)).vmax ((T.val.mul z).sub low))

def gridReserveBox (T U a b : Knot) : Box :=
  let z := cellBox scale a.pos b.pos
  let high := highCellBox T.pos U.pos a.pos b.pos
  (envBox a b).mul ((high.vmin (T.val.mul z)).byRat 2 1)

lemma gridFeeBox_spec {T U a : Knot} {h g : ℝ → ℝ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ha : 0 < a.pos)
    (ht : T.Fits h) (hu : U.Fits h) (hh : a.Fits h) (hg : a.Fits g) (b : Knot) :
    (gridFeeBox T U a b).Holds
      (gridFee h g (xval T.pos) (xval U.pos) (xval a.pos) (xval b.pos)) := by
  unfold Knot.Fits at ht hu
  have hz := cellBox_one a.pos b.pos
  exact (envBox_spec ha hh hg b).mul
    (((highCellBox_spec hT hU _ _).sub (hu.mul hz)).vmax
      ((ht.mul hz).sub (lowCellBox_spec hT hU _ _)))

lemma gridReserveBox_spec {T U a : Knot} {h g : ℝ → ℝ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ha : 0 < a.pos)
    (ht : T.Fits h) (hh : a.Fits h) (hg : a.Fits g) (b : Knot) :
    (gridReserveBox T U a b).Holds
      (gridReserve h g (xval T.pos) (xval U.pos) (xval a.pos) (xval b.pos)) := by
  unfold Knot.Fits at ht
  have hm := (highCellBox_spec hT hU a.pos b.pos).vmin (ht.mul (cellBox_one a.pos b.pos))
  have hv := hm.byRat 2 (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at hv
  exact (envBox_spec ha hh hg b).mul hv

structure Invoice where
  ordered : Bool
  cost : ℤ
  reserve : ℤ
deriving Repr, DecidableEq

def lineInvoice (T U a b : Knot) : Invoice :=
  ⟨decide (scale ≤ a.pos ∧ a.pos ≤ b.pos),
    (gridFeeBox T U a b).hi,(gridReserveBox T U a b).hi⟩

def Invoice.join (left right : Invoice) : Invoice :=
  ⟨left.ordered && right.ordered,left.cost+right.cost,max left.reserve right.reserve⟩

def gridPack (T U : Knot) (a b : Knot) (xs : List Knot) : Invoice :=
  match xs with
  | [] => lineInvoice T U a b
  | c::ys => (lineInvoice T U a c).join (gridPack T U c b ys)

lemma lineInvoice_spec {T U a b : Knot} {h g : ℝ → ℝ} {C : ℤ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : a.Fits h) (hg : a.Fits g)
    (ho : (lineInvoice T U a b).ordered = true) (hc : (lineInvoice T U a b).reserve ≤ C) :
    GridLedger h g (xval T.pos) (xval U.pos) (tick C) (xval a.pos) (xval b.pos)
      (tick (lineInvoice T U a b).cost) := by
  have hord : scale ≤ a.pos ∧ a.pos ≤ b.pos := of_decide_eq_true ho
  have ha := scale_nat_pos.trans_le hord.1
  exact .edge (xval_ge_one hord.1) (xval_mono hord.2)
    (gridFeeBox_spec hT hU ha ht hu hh hg b).2
    ((gridReserveBox_spec hT hU ha ht hh hg b).2.trans (tick_mono hc))

theorem gridPack_spec {T U a b : Knot} {xs : List Knot} {h g : ℝ → ℝ} {C : ℤ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ho : (gridPack T U a b xs).ordered = true) (hc : (gridPack T U a b xs).reserve ≤ C) :
    GridLedger h g (xval T.pos) (xval U.pos) (tick C) (xval a.pos) (xval b.pos)
      (tick (gridPack T U a b xs).cost) := by
  induction xs generalizing a with
  | nil =>
    exact lineInvoice_spec hT hU ht hu (fits_cons.mp hh).1 (fits_cons.mp hg).1 ho hc
  | cons c xs ih =>
    simp only [gridPack,Invoice.join,Bool.and_eq_true,max_le_iff] at ho hc
    obtain ⟨hh₁,hh₂⟩ := fits_cons.mp hh
    obtain ⟨hg₁,hg₂⟩ := fits_cons.mp hg
    simp only [gridPack,Invoice.join,tick_add]
    exact .join (lineInvoice_spec hT hU ht hu hh₁ hg₁ ho.1 hc.1) (ih hh₂ hg₂ ho.2 hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def reserveSafe (v : Invoice) : ℤ := max 0 v.reserve
def slabLeft (S : Box) (b U : Knot) (v : Invoice) : Box :=
  S.mul ((exactBox (v.cost+reserveSafe v)).add (tailBox U.pos b))
def slabRight (T U : Knot) : Box :=
  ((wBox T.pos).vmin (wBox U.pos)).byRat 1589 1600

def slabCheck (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) : Bool :=
  let v := gridPack T U a b xs
  decide (a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
    v.ordered = true ∧ (slabLeft S b U v).hi ≤ (slabRight T U).lo)

def gridCheck (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) (ts : List Knot) : Bool :=
  match ts with
  | [] => slabCheck S a b xs T U
  | V::ys => slabCheck S a b xs T V && gridCheck S a b xs V U ys

lemma slabLeft_spec {S : ℝ} {A : Box} {b U : Knot} {h g : ℝ → ℝ}
    (hA : A.Holds (S/Real.pi)) (hU : 0 < U.pos) (hb : 0 < b.pos)
    (hh : b.Fits h) (hg : b.Fits g) (v : Invoice) :
    (slabLeft A b U v).Holds (S/Real.pi*(tick v.cost + tick (reserveSafe v) +
      tailFee h g (xval U.pos) (xval b.pos))) := by
  rw [← tick_add]
  exact hA.mul ((exactBox_spec _).add (tailBox_spec hU hb hh hg))

lemma slabRight_spec {T U : Knot} (hT : 0 < T.pos) (hU : 0 < U.pos) :
    (slabRight T U).Holds (1589/1600*min (w (xval T.pos)) (w (xval U.pos))) := by
  have he := ((wBox_spec hT).vmin (wBox_spec hU)).byRat 1589
    (show (0:ℤ)<1600 by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat] at he
  exact he

lemma fits_last {a b : Knot} {xs : List Knot} {h : ℝ → ℝ}
    (hh : Fits (a::(xs++[b])) h) : b.Fits h := hh b (by simp)

theorem slabCheck_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs : List Knot}
    {h g : ℝ → ℝ} (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : T.Fits h) (hu : U.Fits h) (hc : slabCheck A a b xs T U = true) :
    middleSlab S h g (xval T.pos) (xval U.pos) := by
  let v := gridPack T U a b xs
  have hc' : a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
      v.ordered = true ∧ (slabLeft A b U v).hi ≤ (slabRight T U).lo :=
    of_decide_eq_true hc
  obtain ⟨ha,hT,hTU,hb,ho,hprice⟩ := hc'
  have hT' := scale_nat_pos.trans hT
  have hU := hT'.trans_le hTU
  have hb' := hU.trans hb
  have hC : 0 ≤ tick (reserveSafe v) :=
    tick_zero.symm.trans_le (tick_mono (le_max_left _ _))
  have hs : v.reserve ≤ reserveSafe v := le_max_right _ _
  have hl := gridPack_spec hT' hU ht hu hh hg ho hs
  rw [ha,xval_scale] at hl
  refine ⟨xval_gt_one hT,xval_mono hTU,xval b.pos,tick (reserveSafe v),tick v.cost,
    xval_lt_iff.mpr hb,hC,hl,?_⟩
  exact (slabLeft_spec hA hU hb' (fits_last hh) (fits_last hg) v).le
    (slabRight_spec hT' hU) hprice

theorem gridCheck_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs ts : List Knot}
    {h g : ℝ → ℝ} (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : Fits (T::(ts++[U])) h) (hc : gridCheck A a b xs T U ts = true) :
    middleCertificate S h g (xval T.pos) (xval U.pos) := by
  induction ts generalizing T with
  | nil =>
    exact .slab (slabCheck_spec hA hh hg (fits_cons.mp ht).1 (fits_last ht) hc)
  | cons V ts ih =>
    rw [gridCheck,Bool.and_eq_true] at hc
    obtain ⟨ht₁,ht₂⟩ := fits_cons.mp ht
    exact .join (.slab (slabCheck_spec hA hh hg ht₁ (fits_cons.mp ht₂).1 hc.1)) (ih ht₂ hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def errorBox (T b : ℕ) : Box :=
  (((sliceBall scale T).byRat 2 1).sub unitBox).sub (sliceBall T scale) |>.add
    (((exactBox T).sub unitBox).mul ((sliceBall scale b).sub unitBox))

def edgeFeeBox (T a b : ℕ) : Box :=
  ((exactBox a).mul ((exactBox a).sub unitBox)).add (errorBox T b)

def slopeItem (a b : Knot) : Box :=
  ((sliceSlope scale b.pos).sub (sliceSlope scale a.pos)).mul (unitBox.sub b.val.cube)

def edgeMultBox (M : ℤ) (T : ℕ) : Box :=
  nilBox.vmax ((exactBox M).sub (boxRat scale T))

def edgePriceItem (M : ℤ) (T : ℕ) (a b : Knot) : Box :=
  let k := 2*(scale:ℤ)*((b.pos:ℤ)-a.pos)
  let d := (a.pos:ℤ)*((a.pos:ℤ)+scale)
  let p := (qBox a).byRat k d
  p.add (((edgeMultBox M T).mul (envBox a b)).mul (cellBox scale a.pos b.pos))

def edgeTailBox (M : ℤ) (T : ℕ) (b : Knot) : Box :=
  let k := boxRat (2*(scale:ℤ)) ((b.pos:ℤ)-T)
  let h := k.add ((exactBox M).mul (sliceK scale b.pos))
  (h.mul (qBox b)).mul (wTailBox b.pos)

lemma exactPos_spec (u : ℕ) : (exactBox u).Holds (xval u) := exactBox_spec u

lemma errorBox_spec {T : ℕ} (ht : 0 < T) (b : ℕ) :
    (errorBox T b).Holds (errorBound (xval T) (xval b)) := by
  have h₂ := (sliceBall_spec scale_nat_pos T).byRat 2 (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at h₂
  have hc := ((h₂.sub unitBox_spec).sub (sliceBall_spec ht scale)).add
    (((exactPos_spec T).sub unitBox_spec).mul ((sliceBall_spec scale_nat_pos b).sub unitBox_spec))
  rw [xval_scale] at hc
  exact hc

lemma edgeFeeBox_spec {T : ℕ} (ht : 0 < T) (a b : ℕ) :
    (edgeFeeBox T a b).Holds (edgeFee (xval T) (xval a) (xval b)) :=
  ((exactPos_spec a).mul ((exactPos_spec a).sub unitBox_spec)).add (errorBox_spec ht b)

lemma slopeItem_spec {h : ℝ → ℝ} {a b : Knot} (ha : scale < a.pos)
    (hab : a.pos ≤ b.pos) (hh : b.Fits h) :
    (slopeItem a b).Holds ((ballSlope (xval b.pos) 1-ballSlope (xval a.pos) 1)*
      deficit h (xval b.pos)) := by
  unfold Knot.Fits at hh
  have he := ((sliceSlope_spec scale_nat_pos (ha.trans_le hab)).sub
    (sliceSlope_spec scale_nat_pos ha)).mul (unitBox_spec.sub hh.cube)
  rw [xval_scale] at he
  exact he

lemma edgeMultBox_spec (M : ℤ) {T : ℕ} (ht : 0 < T) :
    (edgeMultBox M T).Holds (edgeMult (tick M) (xval T)) := by
  have hz := boxRat_spec scale (show (0:ℤ)<T by exact_mod_cast ht)
  rw [Int.cast_natCast,Int.cast_natCast] at hz
  rw [edgeMult,xval_eq,one_div,inv_div]
  exact nilBox_spec.vmax ((exactBox_spec M).sub hz)

lemma edgePriceItem_spec {h g : ℝ → ℝ} {a : Knot} (hh : a.Fits h) (hg : a.Fits g)
    (ha : 0 < a.pos) (M : ℤ) {T : ℕ} (ht : 0 < T) (b : Knot) :
    (edgePriceItem M T a b).Holds (edgeCell h g (tick M) (xval T) (xval a.pos) (xval b.pos)) := by
  have hp : 0 < (a.pos:ℤ) := by exact_mod_cast ha
  have hs := scale_pos
  have hq := (qBox_spec hh hg).byRat (2*(scale:ℤ)*((b.pos:ℤ)-a.pos))
    (show 0 < (a.pos:ℤ)*((a.pos:ℤ)+scale) by positivity)
  have he : (((2*(scale:ℤ)*((b.pos:ℤ)-a.pos):ℤ):ℝ)) /
      ((((a.pos:ℤ)*((a.pos:ℤ)+scale):ℤ):ℝ)) * Q h g (xval a.pos) =
      edgeMain h g (xval a.pos)*(xval b.pos-xval a.pos) := by
    rw [edgeMain,xval_eq,xval_eq]
    push_cast
    field_simp
  rw [he] at hq
  exact hq.add (((edgeMultBox_spec M ht).mul (envBox_spec ha hh hg b)).mul
    (cellBox_one a.pos b.pos))

lemma edgeTailBox_spec {h g : ℝ → ℝ} {b : Knot} (hh : b.Fits h) (hg : b.Fits g)
    (M : ℤ) {T : ℕ} (ht : T < b.pos) :
    (edgeTailBox M T b).Holds (edgeTailPrice h g (tick M) (xval T) (xval b.pos)) := by
  have hp := Nat.zero_lt_of_lt ht
  have hz := boxRat_spec (2*(scale:ℤ)) (show 0 < (b.pos:ℤ)-T from
    sub_pos.mpr (by exact_mod_cast ht))
  have hs := scale_pos
  have hd : 0 < (b.pos:ℝ)-T := sub_pos.mpr (by exact_mod_cast ht)
  have he : 2/(xval b.pos-xval T) =
      (((2*(scale:ℤ):ℤ):ℝ))/((((b.pos:ℤ)-T:ℤ):ℝ)) := by
    rw [xval_eq,xval_eq,← sub_div,div_div_eq_mul_div]
    push_cast
    rfl
  rw [← he] at hz
  have hk := sliceK_spec scale_nat_pos b.pos
  rw [xval_scale] at hk
  exact ((hz.add ((exactBox_spec M).mul hk)).mul (qBox_spec hh hg)).mul (wTailBox_spec hp)

end Scout072.Cert
end

section
namespace Scout072.Cert

def chained (a b : Knot) (xs : List Knot) : Bool :=
  match xs with
  | [] => decide (a.pos ≤ b.pos)
  | c::ys => decide (a.pos ≤ c.pos) && chained c b ys

def chargeSum (f : Knot → Knot → Box) (a b : Knot) (xs : List Knot) : ℤ :=
  match xs with
  | [] => (f a b).hi
  | c::ys => (f a c).hi + chargeSum f c b ys

lemma chained_le {a b : Knot} {xs : List Knot} (ho : chained a b xs = true) : a.pos ≤ b.pos := by
  induction xs generalizing a with
  | nil => exact of_decide_eq_true ho
  | cons c xs ih =>
    rw [chained,Bool.and_eq_true] at ho
    exact (of_decide_eq_true ho.1).trans (ih ho.2)

lemma chargeSum_spec {a b : Knot} {xs : List Knot} {h g : ℝ → ℝ}
    {f : Knot → Knot → Box} {F : ℝ → ℝ → ℝ} {m : ℕ}
    (h₁ : ∀ x y : Knot, m ≤ x.pos → x.pos ≤ y.pos →
      x.Fits h → y.Fits h → x.Fits g → y.Fits g →
      F (xval x.pos) (xval y.pos) ≤ tick (f x y).hi)
    (h₂ : ∀ x y z : ℕ, m ≤ x → x ≤ y → y ≤ z →
      F (xval x) (xval z) = F (xval x) (xval y)+F (xval y) (xval z))
    (ha : m ≤ a.pos) (ho : chained a b xs = true) (hh : Fits (a::(xs++[b])) h)
    (hg : Fits (a::(xs++[b])) g) :
    F (xval a.pos) (xval b.pos) ≤ tick (chargeSum f a b xs) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨hh₁,hh₂⟩ := fits_cons.mp hh
    obtain ⟨hg₁,hg₂⟩ := fits_cons.mp hg
    exact h₁ a b ha (chained_le ho) hh₁ (fits_cons.mp hh₂).1 hg₁ (fits_cons.mp hg₂).1
  | cons c xs ih =>
    obtain ⟨hh₁,hh₂⟩ := fits_cons.mp hh
    obtain ⟨hg₁,hg₂⟩ := fits_cons.mp hg
    rw [chained,Bool.and_eq_true] at ho
    have hac : a.pos ≤ c.pos := of_decide_eq_true ho.1
    rw [chargeSum,tick_add,h₂ _ _ _ ha hac (chained_le ho.2)]
    exact add_le_add (h₁ a c ha hac hh₁ (fits_cons.mp hh₂).1 hg₁ (fits_cons.mp hg₂).1)
      (ih (ha.trans hac) ho.2 hh₂ hg₂)

end Scout072.Cert
end

section
namespace Scout072.Cert

lemma slopeSum_spec {a b : Knot} {xs : List Knot} {h : ℝ → ℝ}
    (hh : shape h) (hc : Continuous h) (ha : scale < a.pos)
    (ho : chained a b xs = true) (hf : Fits (a::(xs++[b])) h) :
    edgeCost h (xval a.pos) (xval b.pos) ≤ tick (chargeSum slopeItem a b xs) := by
  refine chargeSum_spec (m:=scale+1) (F:=edgeCost h) ?_ ?_ ha ho hf hf
  · intro x y hx hxy _ hy _ _
    exact (edgeCost_cell hh hc (xval_gt_one hx) (xval_mono hxy)).trans
      (slopeItem_spec hx hxy hy).2
  · intro x y z hx hxy hyz
    exact edgeCost_join hc (xval_gt_one hx) (xval_mono hxy) (xval_mono hyz)

lemma priceSum_spec {a b : Knot} {xs : List Knot} {h g : ℝ → ℝ}
    (hh : shape h) (hg : shape g) (hc : Continuous h) (hd : Continuous g)
    (ha : scale ≤ a.pos) (ho : chained a b xs = true)
    (hf : Fits (a::(xs++[b])) h) (hf' : Fits (a::(xs++[b])) g)
    (M : ℤ) {T : ℕ} (ht : 0 < T) :
    edgePrice h g (tick M) (xval T) (xval a.pos) (xval b.pos) ≤
      tick (chargeSum (edgePriceItem M T) a b xs) := by
  refine chargeSum_spec (m:=scale) (F:=edgePrice h g (tick M) (xval T)) ?_ ?_ ha ho hf hf'
  · intro x y hx hxy h₁ _ h₂ _
    exact (edgePrice_cell hh hg hc hd _ _ (xval_ge_one hx) (xval_mono hxy)).trans
      (edgePriceItem_spec h₁ h₂ (scale_nat_pos.trans_le hx) M ht y).2
  · intro x y z hx hxy hyz
    exact edgePrice_join hh hg hc hd _ _ (xval_ge_one hx) (xval_mono hxy) (xval_mono hyz)

def slopePack (A : Box) (T : ℕ) (a b : Knot) (xs : List Knot) : ℤ :=
  let f := (sliceSlope T b.pos).neg.add (exactBox (chargeSum slopeItem a b xs))
  (A.mul (f.add ((edgeFeeBox T a.pos b.pos).byRat 30 1))).hi

def pricePack (B : Box) (M : ℤ) (T : ℕ) (a b : Knot) (xs : List Knot) : ℤ :=
  let p := exactBox (chargeSum (edgePriceItem M T) a b xs)
  let f := p.add ((errorBox T b.pos).byRat 3 1)
  ((B.mul (exactBox T).cube).mul (f.add (edgeTailBox M T b))).hi

theorem slopePack_spec {A : Box} {R : ℝ} {T : ℕ} {a b : Knot} {xs : List Knot}
    {h : ℝ → ℝ} (hR : 0 < R) (hA : A.Holds (R/Real.pi)) (hh : shape h) (hc : Continuous h)
    (ht : 0 < T) (ha : scale < a.pos) (hb : T < b.pos)
    (ho : chained a b xs = true) (hf : Fits (a::(xs++[b])) h) :
    slopeBudget h R (xval T) (xval a.pos) (xval b.pos) 30 ≤ tick (slopePack A T a b xs) := by
  have hz := (edgeFeeBox_spec ht a.pos b.pos).byRat 30 (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at hz
  have hp := ((sliceSlope_spec ht hb).neg.add (exactBox_spec (chargeSum slopeItem a b xs))).add hz
  apply le_trans _ (hA.mul hp).2
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (slopeSum_spec hh hc ha ho hf) _) _) (div_pos hR Real.pi_pos).le

theorem pricePack_spec {B : Box} {S : ℝ} {T : ℕ} {a b : Knot} {xs : List Knot}
    {h g : ℝ → ℝ} (hS : 0 < S) (hB : B.Holds (S/Real.pi)) (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (ht : 0 < T)
    (ha : a.pos = scale) (hb : T < b.pos) (ho : chained a b xs = true)
    (hf : Fits (a::(xs++[b])) h) (hf' : Fits (a::(xs++[b])) g) (M : ℤ) :
    S/Real.pi*(xval T)^3*nearPrice h g (tick M) (xval T) (xval b.pos) ≤
      tick (pricePack B M T a b xs) := by
  have hz := (errorBox_spec ht b.pos).byRat 3 (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at hz
  have hh' : b.Fits h := hf b (by simp)
  have hg' : b.Fits g := hf' b (by simp)
  have hp := ((exactBox_spec (chargeSum (edgePriceItem M T) a b xs)).add hz).add
    (edgeTailBox_spec hh' hg' M hb)
  have he := priceSum_spec hh hg hc hd ha.ge ho hf hf' M ht
  rw [ha,xval_scale] at he
  apply le_trans _ ((hB.mul (exactPos_spec T).cube).mul hp).2
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left he _) _)
    (mul_nonneg (div_pos hS Real.pi_pos).le (pow_nonneg (xval_pos ht).le 3))

end Scout072.Cert
end

section
namespace Scout072.Cert

def nearCheck (A B : Box) (T : ℕ) (a b : Knot) (xs : List Knot)
    (p q : Knot) (ys : List Knot) : Bool :=
  let M := slopePack A T a b xs
  decide (scale < T ∧ scale < a.pos ∧ T < b.pos ∧ chained a b xs = true ∧
    p.pos = scale ∧ T < q.pos ∧ chained p q ys = true ∧
    pricePack B M T p q ys ≤ 993125000000000)

theorem nearCheck_spec {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hc : contact u R) (hd : contact v S) {e : X} (he : ‖e‖=1)
    {A B : Box} (hR : A.Holds (R/Real.pi)) (hS : B.Holds (S/Real.pi))
    {T : ℕ} {a b p q : Knot} {xs ys : List Knot}
    (hf : Fits (a::(xs++[b])) (ray u R e))
    (hh : Fits (p::(ys++[q])) (ray u R e))
    (hg : Fits (p::(ys++[q])) (ray v S e))
    (hcheck : nearCheck A B T a b xs p q ys = true) :
    nearCertificate R S (ray u R e) (ray v S e) (xval T) := by
  obtain ⟨hT,ha,hb,ho,hp,hq,hp',hpaid⟩ := of_decide_eq_true hcheck
  let M := slopePack A T a b xs
  have ht := scale_nat_pos.trans hT
  have hs := ray_shape hu hc he
  have hs' := ray_shape hv hd he
  have hi := edge_ray_cont hu R e
  have hj := edge_ray_cont hv S e
  have hM := slopePack_spec hc.1 hR hs hi ht ha hb ho hf
  have hcost := pricePack_spec hd.1 hS hs hs' hi hj ht hp hq hp' hh hg M
  refine ⟨tick M,xval a.pos,xval b.pos,xval q.pos,xval_gt_one ha,
    xval_mono (chained_le ho),xval_lt_iff.mpr hb,xval_lt_iff.mpr hq,hM,?_⟩
  exact hcost.trans ((tick_mono hpaid).trans_eq (by norm_num [tick,scale]))

end Scout072.Cert
end

section
namespace Scout072.Cert
open MeasureTheory Filter Set
open scoped Topology

/-- The cut and shell endpoints are integer multiples of the common tick. -/
def farRatioBox (T b : ℕ) : Box :=
  boxRat (2*(T:ℤ)^2) ((T:ℤ)^2-(b:ℤ)^2)

def farFeeBox (T b : ℕ) : Box :=
  (boxRat (2*(scale:ℤ)^3) (3*(b:ℤ)^3)).add
    (boxRat ((scale:ℤ)^3) ((b:ℤ)*(T:ℤ)^2))

def farEndBox (b : ℕ) : Box :=
  boxRat ((scale:ℤ)^5) (5*(b:ℤ)^5)

def farVolumeBox (a b : ℕ) : Box :=
  boxRat ((b:ℤ)^3 - (a:ℤ)^3) (3*(scale:ℤ)^3)

def farRemBox (T b : ℕ) (D : Box) : Box :=
  (boxRat 25 3).mul ((farFeeBox T b).add
    ((D.mul (sliceK scale b)).mul (farEndBox b)))

def farLimitBox (T : ℕ) : Box :=
  (boxRat 1589 1600).mul (unitBox.sub (boxRat scale T))

lemma farRatioBox_spec {T b : ℕ} (hT : b < T) :
    (farRatioBox T b).Holds (farRatio (xval T) (xval b)) := by
  have hp := scale_pos
  have hd : 0 < (T:ℤ)^2-(b:ℤ)^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by exact_mod_cast hT) (by positivity) (by decide))
  unfold farRatioBox
  convert boxRat_spec _ hd using 1
  rw [farRatio,xval_eq,xval_eq]
  push_cast
  have hs : 0 < (T:ℝ)^2-(b:ℝ)^2 := by exact_mod_cast hd
  rw [div_pow, div_pow, ← sub_div, div_div_eq_mul_div]
  field_simp

lemma farFeeBox_spec {T b : ℕ} (hb : 0 < b) (hT : 0 < T) :
    (farFeeBox T b).Holds (remoteFee (xval T) (xval b)) := by
  have h₁ : 0 < (b:ℤ) := by exact_mod_cast hb
  have h₂ : 0 < (T:ℤ) := by exact_mod_cast hT
  have hs := scale_pos
  have hu := boxRat_spec (2*(scale:ℤ)^3) (show 0 < 3*(b:ℤ)^3 by positivity)
  have hv := boxRat_spec ((scale:ℤ)^3) (show 0 < (b:ℤ)*(T:ℤ)^2 by positivity)
  convert hu.add hv using 1
  · rfl
  rw [remoteFee,xval_eq,xval_eq]
  push_cast
  congr 1 <;> field_simp

lemma farEndBox_spec {b : ℕ} (hb : 0 < b) :
    (farEndBox b).Holds (((xval b)^5)⁻¹/5) := by
  have h₁ : 0 < (b:ℤ) := by exact_mod_cast hb
  have hs := scale_pos
  unfold farEndBox
  convert boxRat_spec _ (show 0 < 5*(b:ℤ)^5 by positivity) using 1
  rw [xval_eq]
  push_cast
  field_simp

lemma farVolumeBox_spec (a b : ℕ) :
    (farVolumeBox a b).Holds ((xval b^3-xval a^3)/3) := by
  have hs := scale_pos
  have hn : 0 < (scale:ℤ) := by exact_mod_cast scale_nat_pos
  unfold farVolumeBox
  convert boxRat_spec _ (show 0 < 3*(scale:ℤ)^3 by positivity) using 1
  rw [xval_eq,xval_eq]
  push_cast
  field_simp

lemma farK_one (b : ℕ) : (sliceK scale b).Holds (K 1 (xval b)) := by
  simpa only [xval_scale] using sliceK_spec scale_nat_pos b

lemma farBall_one (b : ℕ) : (sliceBall scale b).Holds (ballK 1 (xval b)) := by
  simpa only [xval_scale] using sliceBall_spec scale_nat_pos b

lemma farRemBox_spec {T b : ℕ} {d : ℝ} {D : Box}
    (hb : 0 < b) (hT : 0 < T) (hD : D.Holds d) :
    (farRemBox T b D).Holds (remoteRemainder (xval T) (xval b) d (5/3) (5/3)) := by
  have hc : (boxRat 25 3).Holds (pairTail (5/3) (5/3)) := by
    convert boxRat_spec 25 (show (0:ℤ) < 3 by decide) using 1
    norm_num [pairTail]
  exact hc.mul ((farFeeBox_spec hb hT).add
    ((hD.mul (farK_one _)).mul (farEndBox_spec hb)))

lemma farLimitBox_spec {T : ℕ} (hT : 0 < T) :
    (farLimitBox T).Holds ((1589/1600)*(1-1/xval T)) := by
  have hf : (boxRat 1589 1600).Holds (1589/1600) := by
    simpa using boxRat_spec 1589 (show (0:ℤ) < 1600 by decide)
  have hr : (boxRat scale T).Holds (1/xval T) := by
    convert boxRat_spec scale (show (0:ℤ) < T by exact_mod_cast hT) using 1
    rw [xval_eq]
    push_cast
    rw [one_div,inv_div]
  exact hf.mul (unitBox_spec.sub hr)

end Scout072.Cert
end

section
namespace Scout072.Cert
open MeasureTheory Filter Set
open scoped Topology

def farChain (a b : Knot) : List Knot → Bool
  | [] => decide (a.pos ≤ b.pos)
  | c::xs => decide (a.pos ≤ c.pos) && farChain c b xs

def farCellMoment (a b : Knot) : Box :=
  (farVolumeBox a.pos b.pos).mul ⟨b.val.cube.lo,a.val.cube.hi⟩

def farMomSum (a b : Knot) : List Knot → Box
  | [] => farCellMoment a b
  | c::xs => (farCellMoment a c).add (farMomSum c b xs)

def farHeadBox (a b : Knot) (xs : List Knot) : Box :=
  (boxRat 1 3).add (farMomSum a b xs)

noncomputable def farMass (h : ℝ → ℝ) (a b : ℝ) :=
  ∫ s in Ioc a b, s^2*(h s)^3

lemma farMass_int {h : ℝ → ℝ} (hc : Continuous h) (a b : ℝ) :
    IntegrableOn (fun s => s^2*(h s)^3) (Ioc a b) :=
  (show Continuous (fun s => s^2*(h s)^3) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma farMass_split {h : ℝ → ℝ} (hc : Continuous h) {a c b : ℝ} (ha : a ≤ c) (hb : c ≤ b) :
    farMass h a b = farMass h a c + farMass h c b := by
  have hd : Disjoint (Ioc a c) (Ioc c b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  unfold farMass
  rw [← Ioc_union_Ioc_eq_Ioc ha hb,
    setIntegral_union hd measurableSet_Ioc (farMass_int hc _ _) (farMass_int hc _ _)]

lemma farMass_bounds {h : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b^3-a^3)/3)*(h b)^3 ≤ farMass h a b ∧
    farMass h a b ≤ ((b^3-a^3)/3)*(h a)^3 := by
  have hi : IntegrableOn (fun s : ℝ => s^2) (Ioc a b) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← square_mass hab, ← integral_mul_const, ← integral_mul_const]
  constructor
  · apply setIntegral_mono_on (hi.mul_const _) (farMass_int hc _ _) measurableSet_Ioc
    intro s hs
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hh.1 _ (ha.trans hab)).1
        (hh.2 (ha.trans hs.1.le) (ha.trans hab) hs.2) 3) (sq_nonneg s)
  · apply setIntegral_mono_on (farMass_int hc _ _) (hi.mul_const _) measurableSet_Ioc
    intro s hs
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hh.1 _ (ha.trans hs.1.le)).1
        (hh.2 ha (ha.trans hs.1.le) hs.1.le) 3) (sq_nonneg s)

lemma farCellMoment_spec {h : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {a b : Knot} (ha : scale ≤ a.pos) (hab : a.pos ≤ b.pos) (ha' : a.Fits h) (hb' : b.Fits h) :
    (farCellMoment a b).Holds (farMass h (xval a.pos) (xval b.pos)) := by
  unfold Knot.Fits at ha' hb'
  have hx := xval_ge_one ha
  have hxy := xval_mono hab
  obtain ⟨hl,hu⟩ := farMass_bounds hh hc hx hxy
  let box : Box := ⟨b.val.cube.lo,a.val.cube.hi⟩
  have hlo : box.Holds ((h (xval b.pos))^3) :=
    ⟨hb'.cube.1,(pow_le_pow_left₀ (hh.1 _ (hx.trans hxy)).1
      (hh.2 hx (hx.trans hxy) hxy) _).trans ha'.cube.2⟩
  have hhi : box.Holds ((h (xval a.pos))^3) :=
    ⟨hb'.cube.1.trans (pow_le_pow_left₀ (hh.1 _ (hx.trans hxy)).1
      (hh.2 hx (hx.trans hxy) hxy) _),ha'.cube.2⟩
  have hv := farVolumeBox_spec a.pos b.pos
  exact ⟨(hv.mul hlo).1.trans hl,hu.trans (hv.mul hhi).2⟩

lemma farMomSum_spec {h : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {a b : Knot} {xs : List Knot} (ha : scale ≤ a.pos) (hc' : farChain a b xs = true)
    (hf : Fits (a::(xs++[b])) h) :
    a.pos ≤ b.pos ∧ (farMomSum a b xs).Holds (farMass h (xval a.pos) (xval b.pos)) := by
  induction xs generalizing a with
  | nil =>
    simp only [farChain,decide_eq_true_eq] at hc'
    simp only [List.nil_append,fits_cons] at hf
    exact ⟨hc',farCellMoment_spec hh hc ha hc' hf.1 hf.2.1⟩
  | cons c xs ih =>
    simp only [farChain,Bool.and_eq_true,decide_eq_true_eq] at hc'
    rw [fits_cons,List.cons_append] at hf
    obtain ⟨hb,hm⟩ := ih (ha.trans hc'.1) hc'.2 hf.2
    refine ⟨hc'.1.trans hb,?_⟩
    rw [farMass_split hc (xval_mono hc'.1) (xval_mono hb)]
    exact (farCellMoment_spec hh hc ha hc'.1 hf.1 (fits_cons.mp hf.2).1).add hm

lemma farHeadBox_spec {h : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {a b : Knot} {xs : List Knot} (ha : a.pos = scale) (hc' : farChain a b xs = true)
    (hf : Fits (a::(xs++[b])) h) :
    (farHeadBox a b xs).Holds (headMoment h (xval b.pos)) := by
  have hm := (farMomSum_spec hh hc ha.ge hc' hf).2
  rw [ha,xval_scale] at hm
  have hq : (boxRat 1 3).Holds (1/3) := by
    simpa using boxRat_spec 1 (show (0:ℤ)<3 by decide)
  exact hq.add hm

end Scout072.Cert
end

section
namespace Scout072.Cert
open MeasureTheory Filter Set
open scoped Topology

def farRoughBox (β D : Box) (a b : Knot) :=
  (envBox a b).mul ((β.mul (farVolumeBox a.pos b.pos)).add
    (D.mul ((sliceBall scale b.pos).sub (sliceBall scale a.pos))))

def farFineBox (β d D : Box) (a b : Knot) :=
  let A := exactBox a.pos
  let B := exactBox b.pos
  let top := (β.mul B.sq).sub (d.mul (sliceK scale b.pos))
  let bot := (D.mul (sliceK scale a.pos)).sub (A.sq.add A.sq)
  ((B.sub A).mul (top.vmax bot)).mul (envBox a b)

def farCost (β d D : Box) (a b : Knot) : ℤ :=
  if scale < a.pos then (farFineBox β d D a b).hi else (farRoughBox β D a b).hi

def farCosts (β d D : Box) (a b : Knot) : List Knot → ℤ
  | [] => farCost β d D a b
  | c::xs => farCost β d D a c + farCosts β d D c b xs

lemma farRoughBox_spec {h g : ℝ → ℝ} {a : Knot} (b : Knot)
    {u w : ℝ} {β D : Box} (hβ : β.Holds u) (hD : D.Holds w)
    (ha : 0 < a.pos) (hh : a.Fits h) (hg : a.Fits g) :
    (farRoughBox β D a b).Holds (roughCell h g u w (xval a.pos) (xval b.pos)) :=
  (envBox_spec ha hh hg b).mul ((hβ.mul (farVolumeBox_spec _ _)).add
    (hD.mul ((farBall_one _).sub (farBall_one _))))

lemma farFineBox_spec {h g : ℝ → ℝ} {a : Knot} (b : Knot)
    {u v w : ℝ} {β d D : Box} (hβ : β.Holds u) (hd : d.Holds v) (hD : D.Holds w)
    (ha : 0 < a.pos) (hh : a.Fits h) (hg : a.Fits g) :
    (farFineBox β d D a b).Holds (fineCell h g u v w (xval a.pos) (xval b.pos)) := by
  have hA : (exactBox a.pos).Holds (xval a.pos) := exactBox_spec _
  have hB : (exactBox b.pos).Holds (xval b.pos) := exactBox_spec _
  have hl := (hβ.mul hB.sq).sub (hd.mul (farK_one b.pos))
  have hr := (hD.mul (farK_one a.pos)).sub (hA.sq.add hA.sq)
  rw [← two_mul] at hr
  exact ((hB.sub hA).mul (hl.vmax hr)).mul (envBox_spec ha hh hg b)

lemma farCost_spec {h g : ℝ → ℝ} {a b : Knot}
    {u v w : ℝ} {β d D : Box} (hβ : β.Holds u) (hd : d.Holds v) (hD : D.Holds w)
    (ha : scale ≤ a.pos) (hab : a.pos ≤ b.pos) (hh : a.Fits h) (hg : a.Fits g) :
    FarLedger h g u v w (xval a.pos) (xval b.pos) (tick (farCost β d D a b)) := by
  have hp := scale_nat_pos.trans_le ha
  rw [farCost]
  split
  · rename_i h
    exact .inside (xval_gt_one h) (xval_mono hab) (farFineBox_spec b hβ hd hD hp hh hg).2
  · exact .edge (xval_mono hab) (farRoughBox_spec b hβ hD hp hh hg).2

lemma farCosts_spec {h g : ℝ → ℝ} {a b : Knot} {xs : List Knot}
    {u v w : ℝ} {β d D : Box} (hβ : β.Holds u) (hd : d.Holds v) (hD : D.Holds w)
    (ha : scale ≤ a.pos) (hs : farChain a b xs = true)
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g) :
    FarLedger h g u v w (xval a.pos) (xval b.pos) (tick (farCosts β d D a b xs)) := by
  induction xs generalizing a with
  | nil =>
    simp only [farChain,decide_eq_true_eq] at hs
    exact farCost_spec hβ hd hD ha hs (fits_cons.mp hh).1 (fits_cons.mp hg).1
  | cons c xs ih =>
    simp only [farChain,Bool.and_eq_true,decide_eq_true_eq] at hs
    rw [fits_cons,List.cons_append] at hh hg
    rw [farCosts,tick_add]
    exact .join (farCost_spec hβ hd hD ha hs.1 hh.1 hg.1)
      (ih (ha.trans hs.1) hs.2 hh.2 hg.2)

end Scout072.Cert
end

section
namespace Scout072.Cert
open MeasureTheory Filter Set
open scoped Topology

def farPay (Rbox Sbox : Box) (T : ℕ) (a : Knot) (xs : List Knot) (b : Knot) : Box :=
  let H := farHeadBox a b xs
  let β := farRatioBox T b.pos
  let d := Rbox.mul (H.add H)
  let D := Rbox.mul ((β.mul H).add ((boxRat 125 27).mul (farFeeBox T b.pos)))
  let fee := farCosts β d D a b xs
  Sbox.mul ((exactBox fee).add (farRemBox T b.pos D))

def farCheck (Rbox Sbox : Box) (T : ℕ) (a : Knot) (xs : List Knot) (b : Knot) : Bool :=
  decide (a.pos = scale) && decide (scale < b.pos) && decide (b.pos < T) &&
    farChain a b xs && decide ((farPay Rbox Sbox T a xs b).hi ≤ (farLimitBox T).lo)

lemma farHead_nonneg {h : ℝ → ℝ} (hh : shape h) {b : ℝ} : 0 ≤ headMoment h b := by
  apply add_nonneg (by norm_num)
  apply setIntegral_nonneg measurableSet_Ioc
  intro s hs
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (hh.1 s hs.1.le).1 _)

lemma farCheck_base {h g : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {R S : ℝ} {Rbox Sbox : Box} {T : ℕ} {a b : Knot} {xs : List Knot}
    (hR0 : 0 < R)
    (hf : ∀ s, 1 ≤ s → s^2*h s ≤ 5/3) (hj : ∀ s, 1 ≤ s → s^2*g s ≤ 5/3)
    (hR : Rbox.Holds (R/Real.pi)) (hS : Sbox.Holds (S/Real.pi))
    (hh' : Fits (a::(xs++[b])) h) (hg' : Fits (a::(xs++[b])) g)
    (hcheck : farCheck Rbox Sbox T a xs b = true) :
    farCertificate R S h g (xval T) := by
  simp only [farCheck,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨ha,hb⟩,hT⟩,hseq⟩,hprice⟩ := hcheck
  have hb0 := scale_nat_pos.trans hb
  have ht0 := hb0.trans hT
  have hb' := xval_gt_one hb
  have hT' := xval_lt_iff.mpr hT
  have hH := farHeadBox_spec hh hc ha hseq hh'
  have hβ := farRatioBox_spec hT
  have hd := hR.mul (hH.add hH)
  rw [← two_mul] at hd
  have hW : (boxRat 125 27).Holds ((5/3)^3) := by
    convert boxRat_spec 125 (show (0:ℤ) < 27 by decide) using 1
    norm_num
  have hD := hR.mul ((hβ.mul hH).add (hW.mul (farFeeBox_spec hb0 ht0)))
  have hledger := farCosts_spec hβ hd hD ha.ge hseq hh' hg'
  rw [ha,xval_scale] at hledger
  refine ⟨xval b.pos,5/3,5/3,_,_,_,hb',hT',by norm_num,fun s hs => hf s (hb'.trans hs).le,
    fun s hs => hj s (hb'.trans hs).le,?_,le_rfl,le_rfl,hledger,?_⟩
  · exact mul_nonneg (div_pos hR0 Real.pi_pos).le (mul_nonneg zero_le_two (farHead_nonneg hh))
  · exact (hS.mul ((exactBox_spec _).add
      (farRemBox_spec hb0 ht0 hD))).le (farLimitBox_spec ht0) hprice

theorem farCheck_spec {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hc : contact u R) (hd : contact v S) {e : X} (he : ‖e‖ = 1)
    {Rbox Sbox : Box} {T : ℕ} {a b : Knot} {xs : List Knot}
    (hR : Rbox.Holds (R/Real.pi)) (hS : Sbox.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) (ray u R e)) (hg : Fits (a::(xs++[b])) (ray v S e))
    (hcheck : farCheck Rbox Sbox T a xs b = true) :
    farCertificate R S (ray u R e) (ray v S e) (xval T) :=
  farCheck_base (ray_shape hu hc he) (ray_contD hu R e) hc.1
    (fun _ hs => cap_upper_decay_sharp hu hc he hs)
    (fun _ hs => cap_upper_decay_sharp hv hd he hs) hR hS hh hg hcheck

end Scout072.Cert
end

section
namespace Scout072.Cert

def zpoint (n : ℤ) : Box := ⟨n,n⟩
lemma zpoint_spec (n : ℤ) : (zpoint n).Holds (tick n) := ⟨le_rfl,le_rfl⟩

structure BandBill where
  cash : Box
  risk : ℤ
deriving Repr

def BandBill.merge (u v : BandBill) : BandBill :=
  ⟨u.cash.add v.cash,max u.risk v.risk⟩

def bandPrice (t l : ℕ) (a b : Knot) : BandBill :=
  let x := b.val.lo
  let y := a.val.hi
  let A := (sliceBall t b.pos).sub (sliceBall t a.pos)
  let B := (exactBox l).mul ((sliceBall scale b.pos).sub (sliceBall scale a.pos))
  let C : Box := ⟨x,y⟩
  let width := (zpoint y).cube.sub (zpoint x).cube
  ⟨C.cube.mul (A.sub B), (width.mul (A.vmin B)).hi⟩

def bandOrder (a b : Knot) : Bool := decide (scale ≤ a.pos ∧ a.pos ≤ b.pos ∧ 0 ≤ b.val.lo)

lemma band_cell_endpoints {p q x y t l a b : ℝ}
    (hx : p ≤ x^3*bDelta t l a b ∧ x^3*bDelta t l a b ≤ q)
    (hy : p ≤ y^3*bDelta t l a b ∧ y^3*bDelta t l a b ≤ q) :
    p ≤ bMid t l a b x y - bRad t l a b x y ∧
      bMid t l a b x y + bRad t l a b x y ≤ q := by
  unfold bMid bRad
  rcases le_total 0 (bDelta t l a b) with h|h
  · rw [abs_of_nonneg h]
    constructor <;> linarith only [hx.1,hy.2]
  · rw [abs_of_nonpos h]
    constructor <;> linarith only [hy.1,hx.2]

lemma bandPrice_spec {h : ℝ → ℝ} (hh : shape h) {t : ℕ} (ht : 0 < t) (l : ℕ)
    {a b : Knot} (ha : a.Fits h) (hb : b.Fits h) (ho : bandOrder a b = true)
    {C : ℝ} (hc : tick (bandPrice t l a b).risk ≤ C) :
    BandLedger h (xval t) (xval l) C (xval a.pos) (xval b.pos)
      (tick (bandPrice t l a b).cash.lo) (tick (bandPrice t l a b).cash.hi) := by
  obtain ⟨ha',hab,hx⟩ := of_decide_eq_true ho
  have hs := xval_ge_one ha'
  have hu := xval_mono hab
  have hx' := tick_mono hx
  rw [tick_zero] at hx'
  have hxy := hb.1.trans ((hh.2 hs (hs.trans hu) hu).trans ha.2)
  let D : Box := ⟨b.val.lo,a.val.hi⟩
  have hxD : D.Holds (tick b.val.lo) := ⟨le_rfl,hxy⟩
  have hyD : D.Holds (tick a.val.hi) := ⟨hxy,le_rfl⟩
  have hA := (sliceBall_spec ht b.pos).sub (sliceBall_spec ht a.pos)
  have hB := (exactBox_spec l).mul ((sliceBall_spec scale_nat_pos b.pos).sub
    (sliceBall_spec scale_nat_pos a.pos))
  rw [xval_scale,show tick (l:ℤ) = xval l by rfl] at hB
  have hδ := hA.sub hB
  rw [show ballK (xval t) (xval b.pos) - ballK (xval t) (xval a.pos) -
      xval l * (ballK 1 (xval b.pos) - ballK 1 (xval a.pos)) =
      bDelta (xval t) (xval l) (xval a.pos) (xval b.pos) by
      unfold bDelta bandBall; ring] at hδ
  have hpay := band_cell_endpoints (hxD.cube.mul hδ) (hyD.cube.mul hδ)
  have hr := ((zpoint_spec a.val.hi).cube.sub (zpoint_spec b.val.lo).cube).mul (hA.vmin hB)
  exact .cell hu hx' hb.1 ha.2 hpay.1 hpay.2 (hr.2.trans hc)

def bandRows (t l : ℕ) (b : Knot) : Knot → List Knot → BandBill
  | a, [] => bandPrice t l a b
  | a, c::xs => (bandPrice t l a c).merge (bandRows t l b c xs)

def bandOrdered (b : Knot) : Knot → List Knot → Bool
  | a, [] => bandOrder a b
  | a, c::xs => bandOrder a c && bandOrdered b c xs

lemma bandRows_spec {h : ℝ → ℝ} (hh : shape h) {t : ℕ} (ht : 0 < t) (l : ℕ)
    {a b : Knot} {xs : List Knot} (ha : a.Fits h) (hb : b.Fits h) (hf : Fits xs h)
    (ho : bandOrdered b a xs = true) {C : ℝ} (hc : tick (bandRows t l b a xs).risk ≤ C) :
    BandLedger h (xval t) (xval l) C (xval a.pos) (xval b.pos)
      (tick (bandRows t l b a xs).cash.lo) (tick (bandRows t l b a xs).cash.hi) := by
  induction xs generalizing a with
  | nil => exact bandPrice_spec hh ht l ha hb ho hc
  | cons c xs ih =>
    rw [bandOrdered,Bool.and_eq_true] at ho
    rw [fits_cons] at hf
    simp only [bandRows,BandBill.merge,Box.add,tick_add,tick_max, max_le_iff] at hc ⊢
    exact .join (bandPrice_spec hh ht l ha hf.1 ho.1 hc.1) (ih hf.1 hf.2 ho.2 hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def bandExtra (t l b : ℕ) : Box :=
  let E := boxRat (25*(scale:ℤ)^5) (27*(b:ℤ)^5)
  let u := ((sliceK t b).sub ((exactBox l).add (exactBox l))).mul E
  ⟨0,max 0 u.hi⟩

lemma bandExtra_spec {t b : ℕ} (ht : 0 < t) (hb : 0 < b) (l : ℕ) :
    (bandExtra t l b).Holds 0 ∧
    (K (xval t) (xval b)-2*xval l)*(25/(27*xval b^5)) ≤ tick (bandExtra t l b).hi := by
  have hbp : (0:ℤ) < b := by exact_mod_cast hb
  have he := boxRat_spec (25*(scale:ℤ)^5) (show (0:ℤ)<27*(b:ℤ)^5 by positivity)
  push_cast at he
  have hz := scale_pos
  rw [show (25:ℝ)*scale^5/(27*b^5) = 25/(27*xval b^5) by
      rw [xval_eq]; field_simp] at he
  have hm := ((sliceK_spec ht b).sub ((exactBox_spec l).add (exactBox_spec l))).mul he
  rw [← two_mul] at hm
  simp only [bandExtra,Box.Holds,tick_max,tick_zero]
  exact ⟨⟨le_rfl,le_max_left _ _⟩,hm.2.trans (le_max_right _ _)⟩

def bandResult (r : Box) (t l : ℕ) (a : Knot) (xs : List Knot) (b : Knot) : Box :=
  let d := bandRows t l b a xs
  let X := bandExtra t l b.pos
  let k := exactBox l
  let base := (sliceBall t scale).sub k
  let fee := zpoint (max 0 d.risk)
  let low := k.add (r.mul ((base.add (zpoint d.cash.lo)).sub fee))
  let high := k.add (r.mul (((base.add (zpoint d.cash.hi)).add fee).add (zpoint X.hi)))
  ⟨low.lo,high.hi⟩

theorem bandResult_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {r : Box} (hr : r.Holds (R/Real.pi))
    {a b : Knot} {xs : List Knot} (ha : a.Fits (ray u R e))
    (hb : b.Fits (ray u R e)) (hf : Fits xs (ray u R e))
    (ho : bandOrdered b a xs = true) (ha' : a.pos = scale)
    {t l : ℕ} (ht : scale < t) (hl : l ≤ scale) (hb' : t < b.pos) :
    (bandResult r t l a xs b).Holds (ray u R e (xval t)) := by
  have hp := scale_nat_pos.trans ht
  have hbp := hp.trans hb'
  let v := bandRows t l b a xs
  have ho' := bandRows_spec (ray_shape hu hc he) hp l ha hb hf ho
    (tick_mono (le_max_right (0:ℤ) v.risk))
  rw [ha',xval_scale] at ho'
  have hL : 0 ≤ xval l := by rw [xval_eq]; have := scale_pos; positivity
  have hL' := (xval_mono hl).trans_eq xval_scale
  have hC : 0 ≤ tick (max 0 v.risk) := by rw [tick_max,tick_zero]; exact le_max_left _ _
  have hTail := cap_cube_decay_sharp hu hc he (xval_ge_one (ht.trans hb').le)
  have hd := cap_band_step hu hc he (xval_gt_one ht) hL hL' (xval_lt_iff.mpr hb') hC hTail ho'
  have hbase := (sliceBall_spec hp scale).sub (exactBox_spec l)
  rw [xval_scale, show tick (l:ℤ) = xval l by rfl] at hbase
  have hfee := zpoint_spec (max 0 v.risk)
  have hLow := (exactBox_spec l).add (hr.mul ((hbase.add (zpoint_spec v.cash.lo)).sub hfee))
  have hHigh := (exactBox_spec l).add (hr.mul (((hbase.add (zpoint_spec v.cash.hi)).add
    hfee).add (zpoint_spec (bandExtra t l b.pos).hi)))
  refine ⟨hLow.1.trans hd.1,hd.2.trans (le_trans ?_ hHigh.2)⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (bandExtra_spec hp hbp l).2 _) (div_pos hc.1 Real.pi_pos).le) _

end Scout072.Cert
end

section
namespace Scout072.Cert

def basicRadius : Box := ⟨564800000000000,613000000000000⟩

lemma basicRadius_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    basicRadius.Holds (R/Real.pi) := by
  have h := cap_radius_interval hu hc
  constructor <;> norm_num [basicRadius,tick,scale] <;> linarith only [h.1,h.2]

def sqDecay (p q : ℤ) (t : ℕ) : Box := boxRat (p*(scale:ℤ)^2) (q*(t:ℤ)^2)

lemma sqDecay_spec (p : ℤ) {q : ℤ} (hq : 0 < q) {t : ℕ} (ht : 0 < t) :
    (sqDecay p q t).Holds (((p:ℝ)/q)/(xval t)^2) := by
  have htp : 0 < (t:ℤ) := by exact_mod_cast ht
  have h := boxRat_spec (p*(scale:ℤ)^2) (show 0 < q*(t:ℤ)^2 by positivity)
  push_cast at h
  rw [xval_eq,div_pow,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  exact h

def basicRange (t : ℕ) : Box :=
  let line := unitBox.sub (((exactBox t).sub unitBox).byRat 10 1)
  ⟨max line.lo (sqDecay 3 8 t).lo,min scale (sqDecay 5 3 t).hi⟩

lemma basicRange_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℕ} (ht : scale ≤ t) :
    (basicRange t).Holds (ray u R e (xval t)) := by
  have hp := scale_nat_pos.trans_le ht
  have hs := xval_ge_one ht
  have ht' := pow_pos (xval_pos hp) 2
  have hh := ray_shape hu hc he
  have hline : 1-10*(xval t-1) ≤ ray u R e (xval t) := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,contact_one hc he]; norm_num
    have hl := slope_uniform hc.1 (radius_upper hu hc) (cap_model hu hc he) hh
      (edge_ray_cont hu R e) (cap_lip_at_one hu hc he) h
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hl]
  have hl := unitBox_spec.sub (((exactBox_spec t).sub unitBox_spec).byRat 10
    (show (0:ℤ) < 1 by decide))
  norm_num only [Int.cast_ofNat,Int.cast_one,div_one] at hl
  have hlo := sqDecay_spec 3 (show (0:ℤ)<8 by decide) hp
  have hhi := sqDecay_spec 5 (show (0:ℤ)<3 by decide) hp
  norm_num only [Int.cast_ofNat] at hlo hhi
  simp only [basicRange,Box.Holds,tick_max,tick_min,tick_scale]
  refine ⟨max_le (hl.1.trans hline) (hlo.1.trans ?_),le_min (hh.1 _ hs).2
    (le_trans ?_ hhi.2)⟩
  · rw [div_le_iff₀ ht',mul_comm (ray u R e _)]
    linarith only [(cap_radius_interval hu hc).1,cap_lower_decay hu hc he hs]
  · rw [le_div_iff₀ ht',mul_comm]
    exact cap_upper_decay_sharp hu hc he hs

def basicKnot (t : ℕ) : Knot := ⟨t,basicRange t⟩
def basicTable (ts : List ℕ) : List Knot := ts.map basicKnot

lemma basicTable_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {ts : List ℕ} (ht : ts.all (fun t => decide (scale ≤ t)) = true) :
    Fits (basicTable ts) (ray u R e) := by
  rw [List.all_eq_true] at ht
  intro k hk
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hk
  exact basicRange_spec hu hc he (of_decide_eq_true (ht t hm))

end Scout072.Cert
end

section
namespace Scout072.Cert

structure Net where
  first : Knot
  last : Knot
  inner : List Knot
deriving Repr, DecidableEq

def Net.nodes (n : Net) : List Knot := n.first::(n.inner++[n.last])

structure Panel where
  cells : Net
  slabs : Net
deriving Repr, DecidableEq

def Panel.nodes (p : Panel) := p.cells.nodes++p.slabs.nodes

def Panel.check (p : Panel) (S : Box) :=
  gridCheck S p.cells.first p.cells.last p.cells.inner
    p.slabs.first p.slabs.last p.slabs.inner

def panelNodes : List Panel → List Knot
  | [] => []
  | p::ps => p.nodes++panelNodes ps

def panelCheck (B : Box) (T U : ℕ) (ps : List Panel) : Bool :=
  match ps with
  | [] => false
  | p::ys => decide (T = p.slabs.first.pos) && p.check B &&
      (if ys.isEmpty then decide (p.slabs.last.pos = U)
       else panelCheck B p.slabs.last.pos U ys)

lemma Panel.check_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {p : Panel}
    (hB : B.Holds (S/Real.pi)) (hh : Fits p.nodes h) (hg : Fits p.nodes g)
    (hc : p.check B = true) :
    middleCertificate S h g (xval p.slabs.first.pos) (xval p.slabs.last.pos) := by
  have h := fits_append.mp hh
  exact gridCheck_spec hB h.1 (fits_append.mp hg).1 h.2 hc

theorem panelCheck_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {ps : List Panel} {T U : ℕ}
    (hB : B.Holds (S/Real.pi)) (hh : Fits (panelNodes ps) h) (hg : Fits (panelNodes ps) g)
    (hc : panelCheck B T U ps = true) : middleCertificate S h g (xval T) (xval U) := by
  induction ps generalizing T with
  | nil => simp [panelCheck] at hc
  | cons p ps ih =>
    rw [panelNodes,fits_append] at hh hg
    rw [panelCheck,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨⟨hs,hc⟩,hj⟩ := hc
    rw [of_decide_eq_true hs]
    have h₁ := Panel.check_spec hB hh.1 hg.1 hc
    split at hj
    · rw [← of_decide_eq_true hj]
      exact h₁
    · exact .join h₁ (ih hh.2 hg.2 hj)

end Scout072.Cert
end

section
namespace Scout072.Cert

structure Chart where
  T : ℕ
  U : ℕ
  slope : Net
  near : Net
  middle : List Panel
  far : Net
deriving Repr, DecidableEq

def Chart.nodes (c : Chart) : List Knot :=
  c.slope.nodes++(c.near.nodes++(panelNodes c.middle++c.far.nodes))

def Chart.nearOK (c : Chart) (A B : Box) : Bool :=
  nearCheck A B c.T c.slope.first c.slope.last c.slope.inner
    c.near.first c.near.last c.near.inner

def Chart.middleOK (c : Chart) (B : Box) : Bool :=
  panelCheck B c.T c.U c.middle

def Chart.farOK (c : Chart) (A B : Box) : Bool :=
  farCheck A B c.U c.far.first c.far.inner c.far.last

def Chart.check (c : Chart) (A B : Box) : Bool :=
  c.nearOK A B && c.middleOK B && c.farOK A B

theorem Chart.check_spec {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hr : contact u R) (hs : contact v S) {e : X} (he : ‖e‖=1)
    {A B : Box} (hA : A.Holds (R/Real.pi)) (hB : B.Holds (S/Real.pi))
    {c : Chart} (hh : Fits c.nodes (ray u R e)) (hg : Fits c.nodes (ray v S e))
    (hc : c.check A B = true) :
    wholeCertificate R S (ray u R e) (ray v S e) := by
  simp only [Chart.check,Bool.and_eq_true] at hc
  simp only [Chart.nodes,fits_append] at hh hg
  refine ⟨xval c.T,xval c.U,?_,?_,?_⟩
  · exact nearCheck_spec hu hv hr hs he hA hB hh.1 hh.2.1 hg.2.1 hc.1.1
  · exact panelCheck_spec hB hh.2.2.1 hg.2.2.1 hc.1.2
  · exact farCheck_spec hu hv hr hs he hA hB hh.2.2.2 hg.2.2.2 hc.2

def Chart.Universal (c : Chart) : Prop :=
  ∀ (u : X → ℝ), cap u → ∀ R : ℝ, contact u R → Fits c.nodes (ray u R pole)

def Chart.paid (c : Chart) := c.check basicRadius basicRadius

theorem Chart.all_cases {c : Chart} (hf : c.Universal) (hc : c.paid = true) :
    WholeRowChecks := by
  intro u v hu hv R S hr hs
  exact Chart.check_spec hu hv hr hs pole_norm (basicRadius_spec hu hr)
    (basicRadius_spec hv hs) (hf u hu R hr) (hf v hv S hs) hc

theorem chart_raw {c : Chart} (hf : c.Universal) (hc : c.paid = true) : RawTF072 :=
  checked_raw (Chart.all_cases hf hc)

end Scout072.Cert
end

section
namespace Scout072.Cert

def RadiusBound (A : Box) : Prop :=
  ∀ (u : X → ℝ), cap u → ∀ R : ℝ, contact u R → A.Holds (R/Real.pi)

lemma basicRadius_bound : RadiusBound basicRadius :=
  fun _ hu _ hr => basicRadius_spec hu hr

theorem chart_raw_radius {c : Chart} {A B : Box} (hA : RadiusBound A) (hB : RadiusBound B)
    (hf : c.Universal) (hc : c.check A B = true) : RawTF072 := by
  apply checked_raw
  intro u v hu hv R S hr hs
  exact Chart.check_spec hu hv hr hs pole_norm (hA u hu R hr)
    (hB v hv S hs) (hf u hu R hr) (hf v hv S hs) hc

end Scout072.Cert
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma K_out_deriv {s t : ℝ} (ht : 0 < t) (hs : t < s) :
    HasDerivAt (K t) (K t s/s-2*s/(s^2-t^2)) s := by
  have hp := ht.trans hs
  have hm := sub_pos.mpr hs
  have hsq := sub_pos.mpr (pow_lt_pow_left₀ hs ht.le (by decide : (2:ℕ) ≠ 0))
  have h₁ := ((hasDerivAt_id' s).add_const t).log (by positivity)
  have h₂ := ((hasDerivAt_id' s).sub_const t).log hm.ne'
  have hd := ((hasDerivAt_id' s).div_const t).mul (h₁.sub h₂)
  apply HasDerivAt.congr_of_eventuallyEq
    (f:=fun z : ℝ => z/t*(Real.log (z+t)-Real.log (z-t)))
  · rw [K_logdiff ht hp.le hs.ne']
    convert hd using 1
    dsimp only [Pi.sub_apply]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hs] with y hy
    exact K_logdiff ht (ht.trans (mem_Ioi.mp hy)).le (mem_Ioi.mp hy).ne'

lemma Kout_pos {s : ℝ} (hs : 1 < s) : 0 < K 1 s :=
  lt_of_lt_of_le zero_lt_two (K1_lb hs)

lemma Kout_ball {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    (s^2-t^2)*K t s = 2*s*(ballK t s-s) := by
  rw [ballK_log ht hs,K]
  ring

lemma Kout_pair {s t : ℝ} (ht : 1 < t) (hs : t < s) :
    (s^2-t^2)*K t s ≤ (s^2-1^2)*K 1 s := by
  have h := (zero_lt_one.trans ht).trans hs
  rw [Kout_ball (zero_lt_one.trans ht) h.le,Kout_ball zero_lt_one h.le]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (ballK_anti h.le zero_lt_one ht.le) le_rfl)
    (by positivity)

def kratio (t s : ℝ) := K t s / K 1 s

def kslope (t s : ℝ) :=
  ((K t s/s-2*s/(s^2-t^2))*K 1 s-K t s*(K 1 s/s-2*s/(s^2-1^2)))/(K 1 s)^2

lemma kratio_deriv {s t : ℝ} (ht : 1 < t) (hs : t < s) :
    HasDerivAt (kratio t) (kslope t s) s :=
  (K_out_deriv (zero_lt_one.trans ht) hs).div (K_out_deriv zero_lt_one (ht.trans hs))
    (Kout_pos (ht.trans hs)).ne'

lemma kslope_nonpos {s t : ℝ} (ht : 1 < t) (hs : t < s) :
    kslope t s ≤ 0 := by
  have hp := zero_lt_one.trans ht
  have hs' := hp.trans hs
  have hd := sub_pos.mpr (pow_lt_pow_left₀ hs hp.le (by decide : (2:ℕ) ≠ 0))
  have hd' := sub_pos.mpr (pow_lt_pow_left₀ (ht.trans hs) zero_le_one
    (by decide : (2:ℕ) ≠ 0))
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left (Kout_pair ht hs) (by positivity : 0 ≤ 2*s)
  rw [one_pow] at hd'
  field_simp
  have hh := mul_le_mul_of_nonneg_left hb hs'.le
  linarith only [hh,hb,Kout_pair ht hs]

theorem kratio_anti {t : ℝ} (ht : 1 < t) : AntitoneOn (kratio t) (Ioi t) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := kslope t) (convex_Ioi _) ?_ ?_ ?_
  · intro x hx
    exact (kratio_deriv ht hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (kratio_deriv ht (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact kslope_nonpos ht (interior_subset hx)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma kratio_nonneg {t b : ℝ} (ht : 1 < t) (hb : t < b) : 0 ≤ kratio t b :=
  div_nonneg (K_nonneg072 (zero_lt_one.trans ht) ((zero_lt_one.trans ht).trans hb).le)
    (Kout_pos (ht.trans hb)).le

lemma band_before {t b s : ℝ} (ht : 1 < t) (hs : t < s) (hb : s ≤ b) :
    0 ≤ bandK t (kratio t b) s :=
  sub_nonneg.mpr ((le_div_iff₀ (Kout_pos (ht.trans hs))).mp
    (kratio_anti ht hs (hs.trans_le hb) hb))

lemma band_after {t b s : ℝ} (ht : 1 < t) (hb : t < b) (hs : b ≤ s) :
    bandK t (kratio t b) s ≤ 0 :=
  sub_nonpos.mpr ((div_le_iff₀ (Kout_pos ((ht.trans hb).trans_le hs))).mp
    (kratio_anti ht hb (hb.trans_le hs) hs))

theorem chord_cross {t b : ℝ} (ht : 1 < t) (hb : t < b) :
    ∃ d, 1 ≤ d ∧ d ≤ t ∧ (∀ x, 1 < x → x < d → bandK t (kratio t b) x ≤ 0) ∧
      ∀ x, d < x → x ≤ b → x ≠ t → 0 ≤ bandK t (kratio t b) x := by
  let l := kratio t b
  let S := {x : ℝ | x = 1 ∨ (1 < x ∧ x < t ∧ bandK t l x < 0)}
  have h1 : (1:ℝ) ∈ S := .inl rfl
  have hne : S.Nonempty := ⟨1,h1⟩
  have hmax : ∀ x ∈ S, x ≤ t := by
    rintro x (hx|hx)
    · exact hx.trans_le ht.le
    · exact hx.2.1.le
  have hbd : BddAbove S := ⟨t,hmax⟩
  have hlo := le_csSup hbd h1
  refine ⟨sSup S,hlo,csSup_le hne hmax,?_,?_⟩
  · intro x hx hxc
    by_contra! hl
    apply (not_le_of_gt hxc)
    refine csSup_le hne ?_
    rintro y (hy|⟨hy,hyt,hyl⟩)
    · exact hy.trans_le hx.le
    · by_contra! hxy
      have hm := L_mono072 (h:=fun _ => l) (kratio_nonneg ht hb) hx hxy.le hyt
      exact (not_lt_of_ge (hl.le.trans hm)) hyl
  · intro x hx hxb hxt
    rcases hxt.lt_or_gt with hz|hz
    · by_contra! hl
      exact (not_le_of_gt hx) (le_csSup hbd (.inr ⟨hlo.trans_lt hx,hz,hl⟩))
    · exact band_before ht hz hxb

theorem chord_block {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t b c : ℝ} (ht : 1 < t) (hb : t < b) (hc : 1 ≤ c) (hcb : c ≤ b) :
    (∫ s in Ioc c b, bandWork h t (kratio t b) s) ≤ max 0 (bDelta t (kratio t b) c b) := by
  let l := kratio t b
  obtain ⟨d,hd,hdt,hlo,hhi⟩ := chord_cross ht hb
  have hp := zero_lt_one.trans ht
  have H : IntegrableOn (bandK t l) (Ioc c b) :=
    L_Ioc_int (fun _ => l) hp (zero_le_one.trans hc) hcb
  have hs : (∫ s in Ioc c b, bandWork h t l s) ≤ (∫ s in Ioc c b, bandK t l s * h d^3) := by
    apply integral_mono_ae (band_cell_int hm ht.le l hc) (H.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ x : ℝ ∂volume, x ≠ t by rw [ae_iff]; simp)] with s hs hn
    have hs' := hc.trans_lt hs.1
    unfold bandWork
    rcases lt_trichotomy s d with h|h|h
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (hh.1 _ hd).1
        (hh.2 hs'.le hd h.le) 3) (hlo s hs' h)
    · rw [h]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh.1 _ hs'.le).1
        (hh.2 hd hs'.le h.le) 3) (hhi s h hs.2 hn)
  have he : (∫ s in Ioc c b, bandK t l s) = bDelta t l c b :=
    L_Ioc_eq (fun _ => l) hp (zero_le_one.trans hc) hcb
  rw [integral_mul_const,he] at hs
  have hd₀ := pow_nonneg (hh.1 d hd).1 3
  have hd₁ := pow_le_one₀ (hh.1 d hd).1 (hh.1 d hd).2 (n:=3)
  exact hs.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd₀).trans
    (mul_le_of_le_one_right (le_max_left _ _) hd₁))

theorem chord_tail {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t b c : ℝ} (ht : 1 < t) (hb : t < b) (hc : 1 ≤ c) (hcb : c ≤ b) :
    (∫ s in Ioi c, bandWork h t (kratio t b) s) ≤ max 0 (bDelta t (kratio t b) c b) := by
  have hi := (band_int hm ht.le (kratio t b)).mono_set (Ioi_subset_Ioi hc)
  have hz : (∫ s in Ioi b, bandWork h t (kratio t b) s) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioi
    intro s hs
    exact mul_nonpos_of_nonpos_of_nonneg (band_after ht hb (mem_Ioi.mp hs).le)
      (pow_nonneg (hh.1 s ((ht.trans hb).trans (mem_Ioi.mp hs)).le).1 3)
  have hd : Disjoint (Ioc c b) (Ioi b) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  rw [← Ioc_union_Ioi_eq_Ioi hcb,setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hcb))]
  exact (add_le_of_nonpos_right hz).trans (chord_block hm hh ht hb hc hcb)

end
end Scout072
end

section
namespace Scout072.Cert

def ratioBox (t c : ℕ) : Box := (sliceK t c).divPos (sliceK scale c)
def signedBall (t c : ℕ) (l : Box) : Box :=
  (sliceBall t c).sub (l.mul (sliceBall scale c))

lemma ratioBox_spec {t c : ℕ} (ht : 0 < t) (hc : 0 < (sliceK scale c).lo) :
    (ratioBox t c).Holds (kratio (xval t) (xval c)) := by
  have h := (sliceK_spec ht c).divPos (sliceK_spec scale_nat_pos c) hc
  rw [xval_scale] at h
  exact h

lemma signedBall_spec {t : ℕ} (ht : 0 < t) (c : ℕ) {l : Box} {v : ℝ} (hl : l.Holds v) :
    (signedBall t c l).Holds (bandBall (xval t) v (xval c)) := by
  have h := (sliceBall_spec ht c).sub (hl.mul (sliceBall_spec scale_nat_pos c))
  rw [xval_scale] at h
  exact h

def chordLow (r : Box) (t c : ℕ) : ℤ :=
  let l := ratioBox t c
  (l.add (r.mul (signedBall t c l))).lo

def chordLowOK (t c : ℕ) : Bool :=
  decide (scale < c ∧ c < t ∧ 0 < (sliceK scale c).lo ∧ (ratioBox t c).hi ≤ scale)

theorem chordLow_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {r : Box} (hr : r.Holds (R/Real.pi))
    {t c : ℕ} (hok : chordLowOK t c = true) :
    tick (chordLow r t c) ≤ ray u R e (xval t) := by
  obtain ⟨hs,ht,hp,hl⟩ := of_decide_eq_true hok
  have htp := scale_nat_pos.trans (hs.trans ht)
  have hL := ratioBox_spec htp hp
  have hL' := hL.2.trans ((tick_mono hl).trans_eq tick_scale)
  have hsc := xval_gt_one hs
  have hst := xval_gt_one (hs.trans ht)
  have h₀ : 0 ≤ kratio (xval t) (xval c) := div_nonneg
    (K_nonneg072 (zero_lt_one.trans hst) (zero_lt_one.trans hsc).le) (Kout_pos hsc).le
  have hcross := band_exact_cross hst hsc (xval_lt_iff.mpr ht) h₀ hL'
    (div_mul_cancel₀ _ (Kout_pos hsc).ne').symm
  exact (hL.add (hr.mul (signedBall_spec htp c hL))).1.trans
    (band_free_lower hc.1 (cap_model hu hc he) (ray_shape hu hc he) hst hcross)

end Scout072.Cert
end

section
namespace Scout072
open MeasureTheory Filter Set

lemma chord_cell {h : ℝ → ℝ} {R : ℝ} (hm : model R h) (hh : shape h)
    {t l a b c x : ℝ} (ht : 1 < t) (hl : 0 ≤ l) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c < t) (hL : K t c ≤ l*K 1 c) (hx : 0 ≤ x) (hx' : x ≤ h b) :
    (∫ s in Ioc a b, bandWork h t l s) ≤ bDelta t l a b * x^3 := by
  have hp := zero_lt_one.trans ht
  have hh' : IntegrableOn (bandK t l) (Ioc a b) :=
    L_Ioc_int (fun _ => l) hp (zero_le_one.trans ha) hab
  have he : (∫ s in Ioc a b, bandK t l s) = bDelta t l a b :=
    L_Ioc_eq (fun _ => l) hp (zero_le_one.trans ha) hab
  rw [← he,← integral_mul_const]
  apply setIntegral_mono_on (band_cell_int hm ht.le l ha) (hh'.mul_const _) measurableSet_Ioc
  intro s hs
  have hs' := ha.trans_lt hs.1
  have hlo := hx'.trans (hh.2 hs'.le (ha.trans hab) hs.2)
  have hm' := L_mono072 (h:=fun _ => l) hl hs' (hs.2.trans hbc) hc
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hlo 3) (hm'.trans (sub_nonpos.mpr hL))

namespace Cert

def chordPrice (t : ℕ) (l : Box) (a b : Knot) : ℤ :=
  let p := (signedBall t b.pos l).sub (signedBall t a.pos l)
  (p.mul (zpoint b.val.lo).cube).hi

def chordPay (t : ℕ) (l : Box) (c : Knot) : Knot → List Knot → ℤ
  | a, [] => chordPrice t l a c
  | a, d::xs => chordPrice t l a d + chordPay t l c d xs

lemma chordPrice_spec {h : ℝ → ℝ} {R : ℝ} (hm : model R h) (hh : shape h)
    {t : ℕ} (ht : scale < t) {l : Box} {v : ℝ} (hl : l.Holds v) (hv : 0 ≤ v)
    {a b c : Knot} (ho : bandOrder a b = true) (hb : b.Fits h)
    (hbc : b.pos ≤ c.pos) (hc : c.pos < t) (hL : K (xval t) (xval c.pos) ≤ v*K 1 (xval c.pos)) :
    (∫ s in Ioc (xval a.pos) (xval b.pos), bandWork h (xval t) v s) ≤ tick (chordPrice t l a b) := by
  obtain ⟨ha,hab,hx⟩ := of_decide_eq_true ho
  have hp := scale_nat_pos.trans ht
  have hδ := (signedBall_spec hp b.pos hl).sub (signedBall_spec hp a.pos hl)
  have h₀ := tick_mono hx
  rw [tick_zero] at h₀
  exact (chord_cell hm hh (xval_gt_one ht) hv (xval_ge_one ha) (xval_mono hab)
    (xval_mono hbc) (xval_lt_iff.mpr hc) hL h₀ hb.1).trans
    (hδ.mul (zpoint_spec b.val.lo).cube).2

lemma bandOrdered_ends {a c : Knot} {xs : List Knot} (ho : bandOrdered c a xs = true) :
    scale ≤ a.pos ∧ a.pos ≤ c.pos := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨h₁,h₂,_⟩ := of_decide_eq_true (show bandOrder a c = true from ho)
    exact ⟨h₁,h₂⟩
  | cons d xs ih =>
    rw [bandOrdered,Bool.and_eq_true] at ho
    obtain ⟨h₁,h₂,_⟩ := of_decide_eq_true ho.1
    exact ⟨h₁,h₂.trans (ih ho.2).2⟩

theorem chordPay_spec {h : ℝ → ℝ} {R : ℝ} (hm : model R h) (hh : shape h)
    {t : ℕ} (ht : scale < t) {l : Box} {v : ℝ} (hl : l.Holds v) (hv : 0 ≤ v)
    {a c : Knot} {xs : List Knot} (ho : bandOrdered c a xs = true) (hf : Fits xs h)
    (hc : c.Fits h) (hc' : c.pos < t) (hL : K (xval t) (xval c.pos) ≤ v*K 1 (xval c.pos)) :
    (∫ s in Ioc (xval a.pos) (xval c.pos), bandWork h (xval t) v s) ≤ tick (chordPay t l c a xs) := by
  induction xs generalizing a with
  | nil => exact chordPrice_spec hm hh ht hl hv ho hc le_rfl hc' hL
  | cons d xs ih =>
    rw [bandOrdered,Bool.and_eq_true] at ho
    rw [fits_cons] at hf
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ho.1
    have hd := bandOrdered_ends ho.2
    have h₄ := xval_gt_one ht
    have hA := band_cell_int hm h₄.le v (xval_ge_one h₁) (b:=xval d.pos)
    have hB := band_cell_int hm h₄.le v (xval_ge_one hd.1) (b:=xval c.pos)
    have hDis : Disjoint (Ioc (xval a.pos) (xval d.pos)) (Ioc (xval d.pos) (xval c.pos)) :=
      Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
    rw [chordPay,tick_add,← Ioc_union_Ioc_eq_Ioc (xval_mono h₂) (xval_mono hd.2),
      setIntegral_union hDis measurableSet_Ioc hA hB]
    exact add_le_add (chordPrice_spec hm hh ht hl hv ho.1 hf.1 hd.2 hc' hL) (ih ho.2 hf.2)

end Cert
end Scout072
end

section
namespace Scout072.Cert

def chordHigh (r : Box) (t b : ℕ) (a : Knot) (xs : List Knot) (c : Knot) : ℤ :=
  let l := ratioBox t b
  let X := zpoint (chordPay t l c a xs)
  let D := (signedBall t b l).sub (signedBall t c.pos l)
  let W := ((sliceBall t scale).sub l).add X
  (l.add (r.mul (W.add (nilBox.vmax D)))).hi

def chordHighOK (t b : ℕ) (a : Knot) (xs : List Knot) (c : Knot) : Bool :=
  bandOrdered c a xs && decide (a.pos = scale ∧ c.pos < t ∧ t < b ∧
    0 < (sliceK scale b).lo ∧ (sliceK t c.pos).hi ≤
      ((ratioBox t b).mul (sliceK scale c.pos)).lo)

theorem chordHigh_spec {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {r : Box} (hr : r.Holds (R/Real.pi))
    {a c : Knot} {xs : List Knot} (hfc : c.Fits (ray u R e)) (hf : Fits xs (ray u R e))
    {t b : ℕ} (hok : chordHighOK t b a xs c = true) :
    ray u R e (xval t) ≤ tick (chordHigh r t b a xs c) := by
  rw [chordHighOK,Bool.and_eq_true] at hok
  obtain ⟨ha,hct,htb,hp,hL⟩ := of_decide_eq_true hok.2
  have h₁ := (bandOrdered_ends hok.1).2
  rw [ha] at h₁
  have h₂ := xval_ge_one h₁
  have ht := h₁.trans_lt hct
  have ht' := xval_gt_one ht
  have hb' := xval_lt_iff.mpr htb
  have htp := scale_nat_pos.trans ht
  have hl := ratioBox_spec htp hp
  have h₃ := (sliceK_spec htp c.pos).le (hl.mul (sliceK_spec scale_nat_pos c.pos)) hL
  rw [xval_scale] at h₃
  have hm := cap_model hu hc he
  have hh := ray_shape hu hc he
  have hx := chordPay_spec hm hh ht hl (kratio_nonneg ht' hb') hok.1 hf hfc hct h₃
  rw [ha,xval_scale] at hx
  have htai := chord_tail hm hh ht' hb' h₂ (xval_mono (hct.trans htb).le)
  have hD := nilBox_spec.vmax ((signedBall_spec htp b hl).sub (signedBall_spec htp c.pos hl))
  have hbase := (sliceBall_spec htp scale).sub hl
  rw [xval_scale] at hbase
  have hz := hl.add (hr.mul ((hbase.add (zpoint_spec (chordPay t (ratioBox t b) c a xs))).add hD))
  rw [band_split hm ht'.le (kratio (xval t) (xval b)) h₂]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hx _) htai)
    (div_pos hc.1 Real.pi_pos).le) _).trans hz.2

end Scout072.Cert
end

section
namespace Scout072.Cert

def TableBound (xs : List Knot) : Prop :=
  ∀ (u : X → ℝ), cap u → ∀ R : ℝ, contact u R → Fits xs (ray u R pole)

theorem TableBound.append {xs ys : List Knot} (hx : TableBound xs) (hy : TableBound ys) :
    TableBound (xs++ys) := fun u hu R hr => fits_append.mpr ⟨hx u hu R hr,hy u hu R hr⟩

lemma TableBound.basic {ts : List ℕ} (h : ts.all (fun t => decide (scale ≤ t)) = true) :
    TableBound (basicTable ts) := fun _ hu _ hr => basicTable_spec hu hr pole_norm h

lemma Fits.mono {xs ys : List Knot} {h : ℝ → ℝ} (hf : Fits ys h) (hs : xs ⊆ ys) :
    Fits xs h := fun k hk => hf k (hs hk)

def Knot.orders (x y : Knot) : Bool := decide (scale ≤ x.pos ∧ x.pos ≤ y.pos)

def entails (xs : List Knot) (y : Knot) : Bool :=
  xs.any (fun x => x.orders y && decide (x.val.hi ≤ y.val.hi)) &&
  xs.any (fun z => y.orders z && decide (y.val.lo ≤ z.val.lo))

lemma entails_spec {xs : List Knot} {y : Knot} {h : ℝ → ℝ} (hh : shape h) (hf : Fits xs h)
    (hp : entails xs y = true) : y.Fits h := by
  simp only [entails,Bool.and_eq_true,List.any_eq_true,Knot.orders,decide_eq_true_eq] at hp
  obtain ⟨⟨x,hx,⟨hx₁,hx₂⟩,hx₃⟩,⟨z,hz,⟨hz₁,hz₂⟩,hz₃⟩⟩ := hp
  have h1 := xval_ge_one hx₁
  have h2 := xval_ge_one hz₁
  have h3 := xval_ge_one (hz₁.trans hz₂)
  exact ⟨(tick_mono hz₃).trans ((hf z hz).1.trans (hh.2 h2 h3 (xval_mono hz₂))),
    (hh.2 h1 h2 (xval_mono hx₂)).trans ((hf x hx).2.trans (tick_mono hx₃))⟩

theorem TableBound.project {xs ys : List Knot} (h : TableBound xs)
    (hp : ys.all (entails xs) = true) : TableBound ys := by
  rw [List.all_eq_true] at hp
  intro u hu R hr y hy
  exact entails_spec (ray_shape hu hr pole_norm) (h u hu R hr) (hp y hy)

lemma Chart.project {c : Chart} {xs : List Knot} (h : TableBound xs)
    (hp : c.nodes.all (entails xs) = true) : c.Universal := h.project hp

def narrowCheck (old new : Box) : Bool := decide (new.lo ≤ old.lo ∧ old.hi ≤ new.hi)

lemma narrowCheck_spec {x : ℝ} {old new : Box} (h : old.Holds x)
    (ho : narrowCheck old new = true) : new.Holds x :=
  h.widen (of_decide_eq_true ho).1 (of_decide_eq_true ho).2

def meet (a b : Box) : Box := ⟨max a.lo b.lo,min a.hi b.hi⟩

lemma meet_spec {a b : Box} {x : ℝ} (ha : a.Holds x) (hb : b.Holds x) :
    (meet a b).Holds x := by
  simp only [meet,Box.Holds,tick_max,tick_min]
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

structure KnotUpdate where
  prev : Knot
  out : Box
  tag : ℕ
deriving Repr, DecidableEq

def KnotUpdate.next (q : KnotUpdate) : Knot := ⟨q.prev.pos,q.out⟩

def extendOK (pred : KnotUpdate → Bool) (ws : List KnotUpdate) := ws.all pred

theorem table_update {pred : KnotUpdate → Bool} {ws : List KnotUpdate}
    (step : ∀ (u : X → ℝ), cap u → ∀ R : ℝ, contact u R → ∀ q,
      q.prev.Fits (ray u R pole) → pred q = true → q.next.Fits (ray u R pole))
    (hp : TableBound (ws.map KnotUpdate.prev)) (hok : extendOK pred ws = true) :
    TableBound (ws.map KnotUpdate.next) := by
  rw [extendOK,List.all_eq_true] at hok
  intro u hu R hr k hk
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
  exact step u hu R hr q (hp u hu R hr _ (List.mem_map_of_mem hq)) (hok q hq)

end Scout072.Cert
end

section
namespace Scout072.Cert

def lowStep (r : Box) (q : KnotUpdate) : Bool :=
  chordLowOK q.prev.pos q.tag &&
  narrowCheck (meet q.prev.val ⟨chordLow r q.prev.pos q.tag,scale⟩) q.out

lemma lowStep_spec {r : Box} (hr : RadiusBound r)
    (u : X → ℝ) (hu : cap u) (R : ℝ) (hc : contact u R) (q : KnotUpdate)
    (hp : q.prev.Fits (ray u R pole)) (hok : lowStep r q = true) :
    q.next.Fits (ray u R pole) := by
  rw [lowStep,Bool.and_eq_true] at hok
  have h₁ := chordLow_spec hu hc pole_norm (hr u hu R hc) hok.1
  obtain ⟨ha,hb,_⟩ := of_decide_eq_true (show chordLowOK q.prev.pos q.tag = true from hok.1)
  have h₂ := ((ray_shape hu hc pole_norm).1 _ (xval_gt_one (ha.trans hb)).le).2
  have hz : Box.Holds ⟨chordLow r q.prev.pos q.tag,scale⟩ (ray u R pole (xval q.prev.pos)) :=
    ⟨h₁,h₂.trans_eq tick_scale.symm⟩
  exact narrowCheck_spec (meet_spec hp hz) hok.2

theorem TableBound.low {r : Box} (hr : RadiusBound r) {ws : List KnotUpdate}
    (hp : TableBound (ws.map KnotUpdate.prev)) (hok : extendOK (lowStep r) ws = true) :
    TableBound (ws.map KnotUpdate.next) := table_update (lowStep_spec hr) hp hok

def highStep (r : Box) (n : Net) (q : KnotUpdate) : Bool :=
  chordHighOK q.prev.pos q.tag n.first n.inner n.last &&
  narrowCheck (meet q.prev.val ⟨0,chordHigh r q.prev.pos q.tag n.first n.inner n.last⟩) q.out

lemma highStep_spec {r : Box} (hr : RadiusBound r) {n : Net} (hn : TableBound n.nodes)
    (u : X → ℝ) (hu : cap u) (R : ℝ) (hc : contact u R) (q : KnotUpdate)
    (hp : q.prev.Fits (ray u R pole)) (hok : highStep r n q = true) :
    q.next.Fits (ray u R pole) := by
  rw [highStep,Bool.and_eq_true] at hok
  have h₁ := hn u hu R hc
  simp only [Net.nodes,fits_cons,fits_append] at h₁
  have h₂ := chordHigh_spec hu hc pole_norm (hr u hu R hc) h₁.2.2.1 h₁.2.1 hok.1
  have h₃ : tick 0 ≤ ray u R pole (xval q.prev.pos) := by
    rw [tick_zero]
    exact pot_nonneg _ _
  have hz : Box.Holds ⟨0,chordHigh r q.prev.pos q.tag n.first n.inner n.last⟩
      (ray u R pole (xval q.prev.pos)) := ⟨h₃,h₂⟩
  exact narrowCheck_spec (meet_spec hp hz) hok.2

theorem TableBound.high {r : Box} (hr : RadiusBound r) {n : Net} (hn : TableBound n.nodes)
    {ws : List KnotUpdate} (hp : TableBound (ws.map KnotUpdate.prev))
    (hok : extendOK (highStep r n) ws = true) :
    TableBound (ws.map KnotUpdate.next) := table_update (highStep_spec hr hn) hp hok

def bandStep (r : Box) (n : Net) (q : KnotUpdate) : Bool :=
  decide (scale < q.prev.pos ∧ q.tag ≤ scale ∧ q.prev.pos < n.last.pos) &&
  narrowCheck (meet q.prev.val (bandResult r q.prev.pos q.tag n.first n.inner n.last)) q.out

def Net.good (n : Net) : Bool := decide (n.first.pos = scale) &&
  bandOrdered n.last n.first n.inner

lemma bandStep_spec {r : Box} (hr : RadiusBound r) {n : Net} (hn : TableBound n.nodes)
    (hg : n.good = true) (u : X → ℝ) (hu : cap u) (R : ℝ) (hc : contact u R)
    (q : KnotUpdate) (hp : q.prev.Fits (ray u R pole)) (hok : bandStep r n q = true) :
    q.next.Fits (ray u R pole) := by
  rw [Net.good,Bool.and_eq_true] at hg
  rw [bandStep,Bool.and_eq_true] at hok
  obtain ⟨ht,hl,hb⟩ := of_decide_eq_true hok.1
  have h₁ := hn u hu R hc
  simp only [Net.nodes,fits_cons,fits_append] at h₁
  have h₂ := bandResult_spec hu hc pole_norm (hr u hu R hc) h₁.1 h₁.2.2.1 h₁.2.1
    hg.2 (of_decide_eq_true hg.1) ht hl hb
  exact narrowCheck_spec (meet_spec hp h₂) hok.2

theorem TableBound.band {r : Box} (hr : RadiusBound r) {n : Net} (hn : TableBound n.nodes)
    (hg : n.good = true) {ws : List KnotUpdate} (hp : TableBound (ws.map KnotUpdate.prev))
    (hok : extendOK (bandStep r n) ws = true) :
    TableBound (ws.map KnotUpdate.next) := table_update (bandStep_spec hr hn hg) hp hok

end Scout072.Cert
end
end

end TF075Prior
