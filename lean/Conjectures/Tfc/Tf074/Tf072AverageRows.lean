import Conjectures.Tfc.Tf074.Tf072CellTables
import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Conjectures.Tfc.Tf074.Tf072Pressure
import Conjectures.Tfc.Tf074.Tf072Profile
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.AverageRows
section
/- Crossing corrections, monotone exterior differences and average cell weights. -/

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def guardNeg (h : ℝ → ℝ) (T U a : ℝ) := max 0 (h T * K 1 a - K U a)
def guardPos (h : ℝ → ℝ) (T U b : ℝ) := max 0 (K T b - h U * K 1 b)

lemma guard_neg_at {h : ℝ → ℝ} (hh : shape h) {T U a s t : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 < a) (hs : a ≤ s) (hst : s < t) :
    -(guardNeg h T U a) ≤ L h t s := by
  have ht' := hT.le.trans ht.1
  have hap := zero_lt_one.trans ha
  apply le_trans _ (L_mono072 (hh.1 t ht').1 ha hs hst)
  rw [guardNeg,L,neg_le,neg_sub]
  exact le_max_of_le_right (sub_le_sub
    (mul_le_mul_of_nonneg_right (hh.2 hT.le ht' ht.1) (K_nonneg072 zero_lt_one hap.le))
    (K_before hap (hs.trans_lt hst) ht.2))

lemma guard_pos_at {h : ℝ → ℝ} (hh : shape h) {T U b s t : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (hs : 1 < s) (hsb : s ≤ b) (hb : b < T) :
    L h t s ≤ guardPos h T U b := by
  have ht' := hT.le.trans ht.1
  have hbp := (zero_lt_one.trans hs).trans_le hsb
  apply (L_mono072 (hh.1 t ht').1 hs hsb (hb.trans_le ht.1)).trans
  rw [guardPos,L]
  exact le_max_of_le_right (sub_le_sub (K_before hbp hb ht.1)
    (mul_le_mul_of_nonneg_right (hh.2 ht' (ht'.trans ht.2) ht.2) (K_nonneg072 zero_lt_one hbp.le)))

lemma guard_neg_turn {h : ℝ → ℝ} (hh : shape h) {T U a c t : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 < a) (hac : a ≤ c) (hc : c ≤ t) :
    -(c-a)*guardNeg h T U a ≤ turn h t a c := by
  have hi := L_Ioc_int h ((zero_lt_one.trans hT).trans_le ht.1)
    (zero_le_one.trans ha.le) hac
  have hj : IntegrableOn (fun _ : ℝ => -guardNeg h T U a) (Ioc a c) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hv : -(c-a)*guardNeg h T U a = ∫ _s in Ioc a c, -guardNeg h T U a := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hac,mul_neg,neg_mul]
  rw [turn,← L_Ioc_eq h ((zero_lt_one.trans hT).trans_le ht.1) (zero_le_one.trans ha.le) hac,hv]
  apply integral_mono_ae hj hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne c)]
    with s hs hn
  exact guard_neg_at hh hT ht ha hs.1.le ((lt_of_le_of_ne hs.2 hn).trans_le hc)

lemma guard_pos_turn {h : ℝ → ℝ} (hh : shape h) {T U b c t : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (hc : 1 ≤ c) (hcb : c ≤ b) (hb : b < T) :
    turn h t c b ≤ (b-c)*guardPos h T U b := by
  have hi := L_Ioc_int h ((zero_lt_one.trans hT).trans_le ht.1) (zero_le_one.trans hc) hcb
  have hj : IntegrableOn (fun _ : ℝ => guardPos h T U b) (Ioc c b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hv : (b-c)*guardPos h T U b = ∫ _s in Ioc c b, guardPos h T U b := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hcb]
  rw [turn,← L_Ioc_eq h ((zero_lt_one.trans hT).trans_le ht.1) (zero_le_one.trans hc) hcb,hv]
  apply setIntegral_mono_on hi hj measurableSet_Ioc
  exact fun s hs => guard_pos_at hh hT ht (hc.trans_lt hs.1) hs.2 hb

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def guardPenalty (h g : ℝ → ℝ) (a b L₀ : ℝ) :=
  envelope h g a b * (2*(b-a)*L₀)

def clippedReserve (h g : ℝ → ℝ) (T U a b : ℝ) :=
  if U ≤ a then 0 else
    let r := gridReserve h g T U a b
    let r' := if 1 < a then min r (guardPenalty h g a b (guardNeg h T U a)) else r
    if b < T then min r' (guardPenalty h g a b (guardPos h T U b)) else r'

theorem clipped_cell {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {T U a b c t : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a)
    (hc : cross h t c) (hac : a < c) (hcb : c < b) :
    (∫ s in Ioc a b, row h g t s) - fee h g t a b ≤ clippedReserve h g T U a b := by
  have hU := (hac.trans_le hc.2.1).trans_le ht.2
  have ht' := hT.trans_le ht.1
  have hab := hac.le.trans hcb.le
  have hrow := row_cell hh hg hr ht' ha hab
  have henv := envelope_nonneg h g ha hab
  have hp : crossClip a b c = c := by
    rw [crossClip,min_eq_right hcb.le,max_eq_right hac.le]
  rw [L_abs_Ioc_eq ht' hc ha hab,hp] at hrow
  have hneg (ha' : 1 < a) : (∫ s in Ioc a b, row h g t s) - fee h g t a b ≤
      guardPenalty h g a b (guardNeg h T U a) := by
    have hl := guard_neg_turn hh hT ht ha' hac.le hc.2.1
    have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hcb.le a)
      (show 0 ≤ guardNeg h T U a from le_max_left _ _)
    rw [sub_le_iff_le_add,guardPenalty,fee,← mul_add]
    apply hrow.trans
    apply mul_le_mul_of_nonneg_left _ henv
    unfold turn at hl ⊢
    linarith only [hl,hu,le_abs_self (ballL h t b-ballL h t a)]
  have hpos (hb : b < T) : (∫ s in Ioc a b, row h g t s) - fee h g t a b ≤
      guardPenalty h g a b (guardPos h T U b) := by
    have hl := guard_pos_turn hh hT ht hc.1 hcb.le hb
    have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hac.le b)
      (show 0 ≤ guardPos h T U b from le_max_left _ _)
    rw [sub_le_iff_le_add,guardPenalty,fee,← mul_add]
    apply hrow.trans
    apply mul_le_mul_of_nonneg_left _ henv
    unfold turn at hl ⊢
    linarith only [hl,hu,neg_le_abs (ballL h t b-ballL h t a)]
  have hbase := (sub_le_iff_le_add.mpr
    ((row_cell_any hh hg hr ht' ha hab).trans_eq (add_comm _ _))).trans
      (grid_cell_bound (g:=g) hh hT ht ha hab).2
  simp only [clippedReserve,ite_eq_right hU.not_ge]
  split_ifs <;> repeat' first | apply le_min | exact hbase | apply hpos; assumption | apply hneg; assumption

end
end Scout072
end

section
namespace Scout072.Cert

def guardNegBox (T U : Knot) (a : ℕ) :=
  nilBox.vmax ((T.val.mul (sliceK scale a)).sub (sliceK U.pos a))
def guardPosBox (T U : Knot) (b : ℕ) :=
  nilBox.vmax ((sliceK T.pos b).sub (U.val.mul (sliceK scale b)))

def guardPenaltyBox (a b : Knot) (L₀ : Box) :=
  (envBox a b).mul ((((exactBox b.pos).sub (exactBox a.pos)).byRat 2 1).mul L₀)

def clipReserveBox (T U a b : Knot) : Box :=
  if U.pos ≤ a.pos then nilBox else
    let r := gridReserveBox T U a b
    let r' := if scale < a.pos then r.vmin (guardPenaltyBox a b (guardNegBox T U a.pos)) else r
    if b.pos < T.pos then r'.vmin (guardPenaltyBox a b (guardPosBox T U b.pos)) else r'

lemma guardNegBox_spec {h : ℝ → ℝ} {T U : Knot} (hU : 0 < U.pos) (ht : T.Fits h) (a : ℕ) :
    (guardNegBox T U a).Holds (guardNeg h (xval T.pos) (xval U.pos) (xval a)) := by
  unfold Knot.Fits at ht
  have h1 := sliceK_spec scale_nat_pos a
  rw [xval_scale] at h1
  exact nilBox_spec.vmax ((ht.mul h1).sub (sliceK_spec hU a))

lemma guardPosBox_spec {h : ℝ → ℝ} {T U : Knot} (hT : 0 < T.pos) (hu : U.Fits h) (b : ℕ) :
    (guardPosBox T U b).Holds (guardPos h (xval T.pos) (xval U.pos) (xval b)) := by
  unfold Knot.Fits at hu
  have h1 := sliceK_spec scale_nat_pos b
  rw [xval_scale] at h1
  exact nilBox_spec.vmax ((sliceK_spec hT b).sub (hu.mul h1))

lemma guardPenaltyBox_spec {h g : ℝ → ℝ} {a : Knot} (ha : 0 < a.pos)
    (hh : a.Fits h) (hg : a.Fits g) (b : Knot) {u : Box} {x : ℝ} (hu : u.Holds x) :
    (guardPenaltyBox a b u).Holds (guardPenalty h g (xval a.pos) (xval b.pos) x) := by
  have h₁ := ((exactBox_spec b.pos).sub (exactBox_spec a.pos)).byRat 2
    (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at h₁
  exact (envBox_spec ha hh hg b).mul (h₁.mul hu)

lemma clipReserveBox_spec {T U a : Knot} {h g : ℝ → ℝ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ha : 0 < a.pos)
    (ht : T.Fits h) (hu : U.Fits h) (hh : a.Fits h) (hg : a.Fits g) (b : Knot) :
    (clipReserveBox T U a b).Holds
      (clippedReserve h g (xval T.pos) (xval U.pos) (xval a.pos) (xval b.pos)) := by
  have hr := gridReserveBox_spec hT hU ha ht hh hg b
  have hn := guardPenaltyBox_spec ha hh hg b (guardNegBox_spec hU ht a.pos)
  have hp := guardPenaltyBox_spec ha hh hg b (guardPosBox_spec hT hu b.pos)
  have he : 1 < xval a.pos ↔ scale < a.pos := by
    rw [← xval_scale,xval_lt_iff]
  simp only [clipReserveBox,clippedReserve,xval_le_iff,xval_lt_iff,he]
  split
  · exact nilBox_spec
  split
  · split
    · exact (hr.vmin hn).vmin hp
    · exact hr.vmin hp
  · split
    · exact hr.vmin hn
    · exact hr

end Scout072.Cert
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma slope_slice_sub {s t z : ℝ} (ht : 1 < t) (hs : t < s)
    (hz : z ∈ Icc (0:ℝ) 1) :
    sliceK t s z - sliceK 1 s z = sliceK t s z * ((t^2-1)*z^2/(s^2-z^2)) := by
  have h₁ := slice_den_pos zero_lt_one (ht.trans hs) hz
  have h₂ := slice_den_pos (zero_lt_one.trans ht) hs hz
  have h₃ : 0 < s^2-z^2*t^2 := by rw [mul_comm (z^2)]; exact h₂
  unfold sliceK
  simp only [one_pow,one_mul] at h₁ ⊢
  field_simp [h₁.ne',h₂.ne',h₃.ne']
  ring

lemma slope_slice_anti {s m t z : ℝ} (ht : 1 < t) (hm : t < m) (hs : m ≤ s)
    (hz : z ∈ Icc (0:ℝ) 1) :
    sliceK t s z - sliceK 1 s z ≤ sliceK t m z - sliceK 1 m z := by
  have hp := zero_lt_one.trans ht
  have hm' := hp.trans hm
  have hs' := hm'.trans_le hs
  have h₁ := slice_den_pos zero_lt_one (ht.trans hm) hz
  simp only [one_pow,one_mul] at h₁
  have h₂ := slice_den_pos hp hm hz
  have h₃ := slice_den_pos hp (hm.trans_le hs) hz
  have hsq := pow_le_pow_left₀ hm'.le hs 2
  have hpos : 0 ≤ (t^2-1)*z^2 := mul_nonneg (by nlinarith) (sq_nonneg z)
  have hle : sliceK t s z ≤ sliceK t m z := by
    rw [sliceK,sliceK,div_le_div_iff₀ h₃ h₂]
    linarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ t^2*z^2 by positivity)]
  rw [slope_slice_sub ht (hm.trans_le hs) hz,slope_slice_sub ht hm hz]
  exact mul_le_mul hle (div_le_div_of_nonneg_left hpos h₁ (sub_le_sub_right hsq _))
    (div_nonneg hpos (h₁.le.trans (sub_le_sub_right hsq _)))
    (div_nonneg (by positivity) h₂.le)

lemma K_difference_anti {s m t : ℝ} (ht : 1 < t) (hm : t < m) (hs : m ≤ s) :
    K t s - K 1 s ≤ K t m - K 1 m := by
  have hp := zero_lt_one.trans ht
  have h₁ := sliceK_int hp (hm.trans_le hs)
  have h₂ := sliceK_int zero_lt_one ((ht.trans hm).trans_le hs)
  have h₃ := sliceK_int hp hm
  have h₄ := sliceK_int zero_lt_one (ht.trans hm)
  have hle := setIntegral_mono_on (h₁.sub h₂) (h₃.sub h₄) measurableSet_Ioc
    (fun _ hz => slope_slice_anti ht hm hs ⟨hz.1.le,hz.2⟩)
  simp only [Pi.sub_apply,integral_sub h₁ h₂,integral_sub h₃ h₄,
    K_as_slice hp (hm.trans_le hs),K_as_slice zero_lt_one ((ht.trans hm).trans_le hs),
    K_as_slice hp hm,K_as_slice zero_lt_one (ht.trans hm)] at hle
  exact hle

lemma L_far_anti {h : ℝ → ℝ} (hh : shape h) {s m t U : ℝ}
    (ht : 1 < t) (ht' : t ≤ U) (hm : U < m) (hs : m ≤ s) : L h t s ≤ L h U m := by
  have hp := zero_lt_one.trans ht
  have hU := ht.trans_le ht'
  have hms := hU.trans hm
  have hss := hms.trans_le hs
  have hmon := hh.2 ht.le hU.le ht'
  have h₁ := K_after hp ht' (hm.trans_le hs)
  have h₂ := K_difference_anti hU hm hs
  have h₃ := mul_le_mul_of_nonneg_right hmon
    (K_nonneg072 zero_lt_one (zero_le_one.trans hss.le))
  have h₄ := mul_le_mul_of_nonneg_left (K1_anti hms hss hs)
    (sub_nonneg.mpr (hh.1 U hU.le).2)
  unfold L
  linarith only [h₁,h₂,h₃,h₄]

def correctedTail (h g : ℝ → ℝ) (U m : ℝ) :=
  L h U m * Q h g m * (1/m - 1/(2*m^2))

theorem row_corrected_tail {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t U m : ℝ} (ht : 1 < t) (ht' : t ≤ U) (hm : U < m) :
    (∫ s in Ioi m, row h g t s) ≤ correctedTail h g U m := by
  have hU := ht.trans_le ht'
  have h1 := hU.trans hm
  have hmp := zero_lt_one.trans h1
  rw [correctedTail,← w_far_mass hmp,← integral_const_mul]
  apply setIntegral_mono_on ((hr t ht).mono_set (Ioi_subset_Ioi h1.le))
    ((w_far_int hmp).const_mul _) measurableSet_Ioi
  intro s hs
  have hs' := mem_Ioi.mp hs
  have hL : |L h t s| ≤ L h U m := by
    rw [abs_of_nonneg (L_far_nonneg072 (hh.1 t ht.le).2 ht (ht'.trans_lt (hm.trans hs')))]
    exact L_far_anti hh ht ht' hm hs'.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul hL
    (Q_anti hh hg h1.le (h1.trans hs').le hs'.le) (Q_pos _ _ _)
    ((abs_nonneg _).trans hL)) (weight_pos (h1.trans hs')).le

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def TurnBound (h g : ℝ → ℝ) (t C c a b p : ℝ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ (∫ s in Ioc a b, row h g t s) ≤ p + spent C c a b

lemma TurnBound.edge {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {T U t c C a b p : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) (hc : cross h t c)
    (ha : 1 ≤ a) (hab : a ≤ b) (hp : gridFee h g T U a b ≤ p)
    (hC : clippedReserve h g T U a b ≤ C) : TurnBound h g t C c a b p := by
  refine ⟨ha,hab,?_⟩
  have hf := (grid_cell_bound (g:=g) hh hT ht ha hab).1.trans hp
  rw [spent]
  split_ifs with hs
  · have hb := (clipped_cell hh hg hr hT ht ha hc hs.1 hs.2).trans hC
    linarith only [hf,hb]
  rw [add_zero]
  have hside : b ≤ c ∨ c ≤ a := by
    rcases le_or_gt b c with h|h
    · exact .inl h
    exact .inr (le_of_not_gt fun h' => hs ⟨h',h⟩)
  exact (row_cell_side hh hg hr (hT.trans_le ht.1) ha hab hc hside).trans hf

lemma TurnBound.join {h g : ℝ → ℝ} (hr : regularRow h g)
    {t c C a b d p q : ℝ} (ht : 1 < t) (hC : 0 ≤ C)
    (hl : TurnBound h g t C c a b p) (hu : TurnBound h g t C c b d q) :
    TurnBound h g t C c a d (p+q) := by
  refine ⟨hl.1,hl.2.1.trans hu.2.1,?_⟩
  have hd : Disjoint (Ioc a b) (Ioc b d) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
  rw [← Ioc_union_Ioc_eq_Ioc hl.2.1 hu.2.1,setIntegral_union hd measurableSet_Ioc
    (row_Ioc_int hr ht hl.1) (row_Ioc_int hr ht hu.1)]
  linarith only [hl.2.2,hu.2.2,spent_join hC hl.2.1 hu.2.1 c]

def SlabBound (S : ℝ) (h g : ℝ → ℝ) (T U : ℝ) : Prop :=
  ∀ t ∈ Icc T U, 1 < t → (S/Real.pi)/w t * (∫ s in Ioi (1:ℝ), row h g t s) ≤ 1589/1600

lemma SlabBound.join {S : ℝ} {h g : ℝ → ℝ} {T U V : ℝ} (hl : SlabBound S h g T U)
    (hr : SlabBound S h g U V) : SlabBound S h g T V := by
  intro t ht hp
  rcases le_total t U with h|h
  · exact hl t ⟨ht.1,h⟩ hp
  exact hr t ⟨h,ht.2⟩ hp

theorem turn_budget {S : ℝ} (hS : 0 < S) {h g : ℝ → ℝ} (hh : shape h)
    (hg : shape g) (hr : regularRow h g) {T U m p C c t : ℝ} (hT : 1 < T)
    (ht : t ∈ Icc T U) (hm : U < m) (hC : 0 ≤ C)
    (hl : TurnBound h g t C c 1 m p)
    (hpay : S/Real.pi*(p+C+correctedTail h g U m) ≤ (1589/1600)*min (w T) (w U)) :
    (S/Real.pi)/w t * (∫ s in Ioi (1:ℝ), row h g t s) ≤ 1589/1600 := by
  have ht' := hT.trans_le ht.1
  have ib := hr t ht'
  have ha := ht'.trans (ht.2.trans_lt hm)
  have hd : Disjoint (Ioc (1:ℝ) m) (Ioi m) :=
    Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv)
  rw [div_mul_eq_mul_div,div_le_iff₀ (weight_pos ht')]
  apply le_trans _ (hpay.trans (mul_le_mul_of_nonneg_left (w_band hT ht) (by norm_num)))
  apply mul_le_mul_of_nonneg_left _ (div_pos hS Real.pi_pos).le
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union hd measurableSet_Ioi
    (ib.mono_set Ioc_subset_Ioi_self) (ib.mono_set (Ioi_subset_Ioi ha.le))]
  exact add_le_add (hl.2.2.trans (add_le_add le_rfl (spent_le hC c 1 m)))
    (row_corrected_tail hh hg hr ht' ht.2 hm)

end
end Scout072
end

section
namespace Scout072.Cert

open Set

def turnInvoice (T U a b : Knot) : Invoice :=
  ⟨decide (scale ≤ a.pos ∧ a.pos ≤ b.pos),
    (gridFeeBox T U a b).hi,(clipReserveBox T U a b).hi⟩

def turnPack (T U : Knot) (a b : Knot) (xs : List Knot) : Invoice :=
  match xs with
  | [] => turnInvoice T U a b
  | c::ys => (turnInvoice T U a c).join (turnPack T U c b ys)

lemma turnInvoice_spec {T U a b : Knot} {h g : ℝ → ℝ} {C : ℤ}
    (sh : shape h) (sg : shape g) (hr : regularRow h g) {t z : ℝ}
    (h₁ : 1 < xval T.pos) (h₂ : t ∈ Icc (xval T.pos) (xval U.pos)) (h₃ : cross h t z)
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : a.Fits h) (hg : a.Fits g)
    (ho : (turnInvoice T U a b).ordered = true) (hc : (turnInvoice T U a b).reserve ≤ C) :
    TurnBound h g t (tick C) z (xval a.pos) (xval b.pos)
      (tick (turnInvoice T U a b).cost) := by
  have hord : scale ≤ a.pos ∧ a.pos ≤ b.pos := of_decide_eq_true ho
  have ha := scale_nat_pos.trans_le hord.1
  exact .edge sh sg hr h₁ h₂ h₃ (xval_ge_one hord.1) (xval_mono hord.2)
    (gridFeeBox_spec hT hU ha ht hu hh hg b).2
    ((clipReserveBox_spec hT hU ha ht hu hh hg b).2.trans (tick_mono hc))

theorem turnPack_spec {T U a b : Knot} {xs : List Knot} {h g : ℝ → ℝ} {C : ℤ}
    (sh : shape h) (sg : shape g) (hr : regularRow h g) {t z : ℝ}
    (h₁ : 1 < xval T.pos) (h₂ : t ∈ Icc (xval T.pos) (xval U.pos)) (h₃ : cross h t z)
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (hC : 0 ≤ tick C) (ho : (turnPack T U a b xs).ordered = true) (hc : (turnPack T U a b xs).reserve ≤ C) :
    TurnBound h g t (tick C) z (xval a.pos) (xval b.pos)
      (tick (turnPack T U a b xs).cost) := by
  induction xs generalizing a with
  | nil =>
    exact turnInvoice_spec sh sg hr h₁ h₂ h₃ hT hU ht hu (fits_cons.mp hh).1 (fits_cons.mp hg).1 ho hc
  | cons c xs ih =>
    simp only [turnPack,Invoice.join,Bool.and_eq_true,max_le_iff] at ho hc
    obtain ⟨hh₁,hh₂⟩ := fits_cons.mp hh
    obtain ⟨hg₁,hg₂⟩ := fits_cons.mp hg
    simp only [turnPack,Invoice.join,tick_add]
    exact .join hr (h₁.trans_le h₂.1) hC
      (turnInvoice_spec sh sg hr h₁ h₂ h₃ hT hU ht hu hh₁ hg₁ ho.1 hc.1) (ih hh₂ hg₂ ho.2 hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def tailSharpBox (U m : Knot) : Box :=
  let l := (sliceK U.pos m.pos).sub (U.val.mul (sliceK scale m.pos))
  (l.mul (qBox m)).mul (wTailBox m.pos)

lemma tailSharpBox_spec {h g : ℝ → ℝ} {m U : Knot} (hU : 0 < U.pos)
    (hm : 0 < m.pos) (hu : U.Fits h) (hh : m.Fits h) (hg : m.Fits g) :
    (tailSharpBox U m).Holds (correctedTail h g (xval U.pos) (xval m.pos)) := by
  have h1 := sliceK_spec scale_nat_pos m.pos
  rw [xval_scale] at h1
  unfold Knot.Fits at hu
  exact (((sliceK_spec hU m.pos).sub (hu.mul h1)).mul (qBox_spec hh hg)).mul (wTailBox_spec hm)

def turnLeft (S : Box) (b U : Knot) (v : Invoice) : Box :=
  S.mul ((exactBox (v.cost+reserveSafe v)).add (tailSharpBox U b))
def turnSlab (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) : Bool :=
  let v := turnPack T U a b xs
  decide (a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
    v.ordered = true ∧ (turnLeft S b U v).hi ≤ (slabRight T U).lo)

def turnCheck (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) (ts : List Knot) : Bool :=
  match ts with
  | [] => turnSlab S a b xs T U
  | V::ys => turnSlab S a b xs T V && turnCheck S a b xs V U ys

lemma turnLeft_spec {S : ℝ} {A : Box} {b U : Knot} {h g : ℝ → ℝ}
    (hA : A.Holds (S/Real.pi)) (hU : 0 < U.pos) (hb : 0 < b.pos)
    (hu : U.Fits h) (hh : b.Fits h) (hg : b.Fits g) (v : Invoice) :
    (turnLeft A b U v).Holds (S/Real.pi*(tick v.cost + tick (reserveSafe v) +
      correctedTail h g (xval U.pos) (xval b.pos))) := by
  rw [← tick_add]
  exact hA.mul ((exactBox_spec _).add (tailSharpBox_spec hU hb hu hh hg))

theorem turnSlab_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs : List Knot}
    {h g : ℝ → ℝ} (hS : 0 < S) (sh : shape h) (sg : shape g)
    (hr : regularRow h g) (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : T.Fits h) (hu : U.Fits h) (hc : turnSlab A a b xs T U = true) :
    SlabBound S h g (xval T.pos) (xval U.pos) := by
  let v := turnPack T U a b xs
  have hc' : a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
      v.ordered = true ∧ (turnLeft A b U v).hi ≤ (slabRight T U).lo :=
    of_decide_eq_true hc
  obtain ⟨ha,hT,hTU,hb,ho,hprice⟩ := hc'
  have hT' := scale_nat_pos.trans hT
  have hU := hT'.trans_le hTU
  have hb' := hU.trans hb
  have hC : 0 ≤ tick (reserveSafe v) :=
    tick_zero.symm.trans_le (tick_mono (le_max_left _ _))
  have hs : v.reserve ≤ reserveSafe v := le_max_right _ _
  intro t hτ hp
  obtain ⟨c,hc⟩ := exists_cross hp (sh.1 t hp.le).1 (sh.1 t hp.le).2
  have hl := turnPack_spec sh sg hr (xval_gt_one hT) hτ hc hT' hU ht hu hh hg hC ho hs
  rw [ha,xval_scale] at hl
  apply turn_budget hS sh sg hr (xval_gt_one hT) hτ (xval_lt_iff.mpr hb) hC hl
  exact (turnLeft_spec hA hU hb' hu (fits_last hh) (fits_last hg) v).le
    (slabRight_spec hT' hU) hprice

theorem turnCheck_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs ts : List Knot}
    {h g : ℝ → ℝ} (hS : 0 < S) (sh : shape h) (sg : shape g)
    (hr : regularRow h g) (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : Fits (T::(ts++[U])) h) (hc : turnCheck A a b xs T U ts = true) :
    SlabBound S h g (xval T.pos) (xval U.pos) := by
  induction ts generalizing T with
  | nil =>
    exact (turnSlab_spec hS sh sg hr hA hh hg (fits_cons.mp ht).1 (fits_last ht) hc)
  | cons V ts ih =>
    rw [turnCheck,Bool.and_eq_true] at hc
    obtain ⟨ht₁,ht₂⟩ := fits_cons.mp ht
    exact .join ((turnSlab_spec hS sh sg hr hA hh hg ht₁ (fits_cons.mp ht₂).1 hc.1)) (ih ht₂ hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def Panel.guarded (p : Panel) (S : Box) :=
  turnCheck S p.cells.first p.cells.last p.cells.inner
    p.slabs.first p.slabs.last p.slabs.inner

def guardedPanels (B : Box) (T U : ℕ) (ps : List Panel) : Bool :=
  match ps with
  | [] => false
  | p::ys => decide (T = p.slabs.first.pos) && p.guarded B &&
      (if ys.isEmpty then decide (p.slabs.last.pos = U)
       else guardedPanels B p.slabs.last.pos U ys)

lemma Panel.guarded_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {p : Panel}
    (hS : 0 < S) (sh : shape h) (sg : shape g) (hr : regularRow h g)
    (hB : B.Holds (S/Real.pi)) (hh : Fits p.nodes h) (hg : Fits p.nodes g)
    (hc : p.guarded B = true) :
    SlabBound S h g (xval p.slabs.first.pos) (xval p.slabs.last.pos) := by
  have h := fits_append.mp hh
  exact turnCheck_spec hS sh sg hr hB h.1 (fits_append.mp hg).1 h.2 hc

theorem guardedPanels_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {ps : List Panel} {T U : ℕ}
    (hS : 0 < S) (sh : shape h) (sg : shape g) (hr : regularRow h g)
    (hB : B.Holds (S/Real.pi)) (hh : Fits (panelNodes ps) h) (hg : Fits (panelNodes ps) g)
    (hc : guardedPanels B T U ps = true) : SlabBound S h g (xval T) (xval U) := by
  induction ps generalizing T with
  | nil => simp [guardedPanels] at hc
  | cons p ps ih =>
    rw [panelNodes,fits_append] at hh hg
    rw [guardedPanels,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨⟨hs,hc⟩,hj⟩ := hc
    rw [of_decide_eq_true hs]
    have h₁ := Panel.guarded_spec hS sh sg hr hB hh.1 hg.1 hc
    split at hj
    · rw [← of_decide_eq_true hj]
      exact h₁
    · exact .join h₁ (ih hh.2 hg.2 hj)

end Scout072.Cert
end

section
namespace Scout072.Cert

def Chart.guarded (c : Chart) (A B : Box) : Bool :=
  c.nearOK A B && guardedPanels B c.T c.U c.middle && c.farOK A B

def Chart.guardPaid (c : Chart) := c.guarded basicRadius basicRadius

theorem Chart.guarded_spec {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hr : contact u R) (hs : contact v S) {e : X} (he : ‖e‖=1)
    {A B : Box} (hA : A.Holds (R/Real.pi)) (hB : B.Holds (S/Real.pi))
    {c : Chart} (hh : Fits c.nodes (ray u R e)) (hg : Fits c.nodes (ray v S e))
    (hc : c.guarded A B = true) :
    rowBound S (ray u R e) (ray v S e) := by
  simp only [Chart.guarded,Bool.and_eq_true] at hc
  simp only [Chart.nodes,fits_append] at hh hg
  intro t ht
  rcases le_total t (xval c.T) with h|h
  · exact cap_near_bound hu hv hr hs he
      (nearCheck_spec hu hv hr hs he hA hB hh.1 hh.2.1 hg.2.1 hc.1.1) ht h
  rcases le_total (xval c.U) t with h'|h'
  · exact cap_far_bound hu hv hr hs he
      (farCheck_spec hu hv hr hs he hA hB hh.2.2.2 hg.2.2.2 hc.2) h'
  exact guardedPanels_spec hs.1 (ray_shape hu hr he) (ray_shape hv hs he)
    (ray_regular hr hs he (pot_cont hu) (pot_cont hv)) hB hh.2.2.1 hg.2.2.1 hc.1.2
    t ⟨h,h'⟩ ht

theorem guarded_raw {c : Chart} {A B : Box} (hA : RadiusBound A) (hB : RadiusBound B)
    (hf : c.Universal) (hc : c.guarded A B = true) : RawTF072 := by
  apply raw_iff_row.mpr
  intro u v hu hv R S e hr hs he
  rw [ray_to_pole hu R he,ray_to_pole hv S he]
  exact Chart.guarded_spec hu hv hr hs pole_norm (hA u hu R hr)
    (hB v hv S hs) (hf u hu R hr) (hf v hv S hs) hc

theorem guard_basic_raw {c : Chart} (hf : c.Universal) (hc : c.guardPaid = true) : RawTF072 :=
  guarded_raw basicRadius_bound basicRadius_bound hf hc

end Scout072.Cert
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def peakWeight (a b : ℝ) :=
  if b ≤ 3/2 then w b else if 3/2 ≤ a then w a else 4/27

def meanWeight (a b : ℝ) := (2*a*b-a-b)/(2*a^2*b^2)

lemma w_left {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/2) : w a ≤ w b := by
  have hap := zero_lt_one.trans_le ha
  have hbp := hap.trans_le hab
  have hsgn : 0 ≤ (b-a)*((a-b)^2+a*b*(3-a-b)) :=
    mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_pos hap hbp).le (by linarith only [hab,hb])))
  rw [w,w,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hsgn]

lemma w_right {a b : ℝ} (ha : 3/2 ≤ a) (hab : a ≤ b) : w b ≤ w a := by
  have hap : 0 < a := by linarith
  have hbp := hap.trans_le hab
  have hsgn : 0 ≤ (b-a)*((a-b)^2/2+a^2*(b-3/2)+b^2*(a-3/2)) :=
    mul_nonneg (sub_nonneg.mpr hab) (add_nonneg
      (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ha.trans hab))))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)))
  rw [w,w,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hsgn]

lemma w_peak {s : ℝ} (hs : 1 ≤ s) : w s ≤ 4/27 := by
  have hm : w (3/2) = 4/27 := by norm_num [w]
  rw [← hm]
  rcases le_total s (3/2) with h|h
  · exact w_left hs h le_rfl
  exact w_right le_rfl h

lemma peakWeight_bound {a b s : ℝ} (ha : 1 ≤ a) (hs : s ∈ Icc a b) :
    w s ≤ peakWeight a b := by
  unfold peakWeight
  split_ifs with hl hr
  · exact w_left (ha.trans hs.1) hs.2 hl
  · exact w_right hr hs.1
  exact w_peak (ha.trans hs.1)

lemma meanWeight_nonneg {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ meanWeight a b := by
  have hap := zero_lt_one.trans_le ha
  have hbp := hap.trans_le hab
  unfold meanWeight
  apply div_nonneg _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right ha hbp.le,mul_le_mul_of_nonneg_left
    (ha.trans hab) hap.le]

set_option maxHeartbeats 500000 in
lemma meanWeight_cut {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 3/2) :
    ∃ y ∈ Ioc a b, w y = meanWeight a b := by
  have hap := zero_lt_one.trans_le ha
  have hbp := hap.trans hab
  have hpos := sub_pos.mpr hab
  have hj := mul_le_mul_of_nonneg_left hb hap.le
  have h₁ : w a < meanWeight a b := by
    rw [w,meanWeight,div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt : 0 < a^2*(b-a)*(a+2*b-2*a*b) :=
      mul_pos (mul_pos (sq_pos_of_pos hap) hpos) (by linarith only [hj,hab])
    linarith only [hlt]
  have h₂ : meanWeight a b ≤ w b := by
    rw [w,meanWeight,div_le_div_iff₀ (by positivity) (by positivity)]
    have hlt : 0 < b^2*(b-a)*(2*a+b-2*a*b) :=
      mul_pos (mul_pos (sq_pos_of_pos hbp) hpos) (by linarith only [hj,hab])
    linarith only [hlt]
  have hw : ContinuousOn w (Icc a b) := by
    unfold w
    exact ContinuousOn.div (f:=fun s : ℝ => s-1) (g:=fun s : ℝ => s^3)
      (by fun_prop) (by fun_prop)
      (fun _ hx => pow_ne_zero _ (hap.trans_le hx.1).ne')
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hab.le hw ⟨h₁.le,h₂⟩
  refine ⟨y,⟨lt_of_le_of_ne hy.1 ?_,hy.2⟩,he⟩
  exact fun h => h₁.ne ((congrArg w h).trans he)

lemma meanWeight_int {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, w s) = (b-a)*meanWeight a b := by
  have hap := zero_lt_one.trans_le ha
  have hbp := hap.trans_le hab
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv)
  have hx := w_far_mass hap
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union hd measurableSet_Ioi
    ((w_far_int hap).mono_set Ioc_subset_Ioi_self) (w_far_int hbp),w_far_mass hbp] at hx
  rw [eq_sub_of_add_eq hx,meanWeight]
  field_simp
  ring

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma mean_pair {a b y : ℝ} (ha : 1 ≤ a) (hb : b ≤ 3/2)
    (hy : y ∈ Ioc a b) (he : w y = meanWeight a b)
    {F : ℝ → ℝ} (hf : AntitoneOn F (Ioc a b)) {s : ℝ} (hs : s ∈ Ioc a b) :
    F s * w s ≤ meanWeight a b * F s + F y * (w s - meanWeight a b) := by
  rw [← he]
  rcases le_total s y with h|h
  · have hw := w_left (ha.trans hs.1.le) h (hy.2.trans hb)
    linarith only [mul_nonneg (sub_nonneg.mpr (hf hs hy h)) (sub_nonneg.mpr hw)]
  have hw := w_left (ha.trans hy.1.le) h (hs.2.trans hb)
  linarith only [mul_nonneg (sub_nonneg.mpr (hf hy hs h)) (sub_nonneg.mpr hw)]

theorem row_mean {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {a b t : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/2) (ht : 1 < t)
    (hf : AntitoneOn (fun s => |L h t s|) (Ioc a b)) :
    (∫ s in Ioc a b, row h g t s) ≤
      (Q h g a * meanWeight a b) * (∫ s in Ioc a b, |L h t s|) := by
  rcases hab.eq_or_lt with hab|hab
  · simp [hab]
  obtain ⟨y,hy,he⟩ := meanWeight_cut ha hab hb
  have hp := zero_lt_one.trans_le ha
  let m := meanWeight a b
  have hi := (L_Ioc_int h (zero_lt_one.trans ht) hp.le hab.le).abs
  have hw : IntegrableOn w (Ioc a b) := (w_far_int hp).mono_set Ioc_subset_Ioi_self
  have hc : IntegrableOn (fun _ : ℝ => m) (Ioc a b) := integrableOn_const measure_Ioc_lt_top.ne
  have hsub : IntegrableOn (fun s => w s - m) (Ioc a b) := hw.sub hc
  have hj := ((hi.const_mul m).add (hsub.const_mul |L h t y|)).const_mul (Q h g a)
  have h₁ : (∫ s in Ioc a b, row h g t s) ≤
      ∫ s in Ioc a b, Q h g a * (m*|L h t s| + |L h t y| *(w s - m)) := by
    apply setIntegral_mono_on (row_Ioc_int hr ht ha) hj measurableSet_Ioc
    intro s hs
    rw [row,mul_comm |L h t s|,mul_assoc]
    refine (mul_le_mul_of_nonneg_right (Q_anti hh hg ha (ha.trans hs.1.le) hs.1.le)
      (mul_nonneg (abs_nonneg _) (weight_pos (ha.trans_lt hs.1)).le)).trans ?_
    exact mul_le_mul_of_nonneg_left (mean_pair ha hb hy he hf hs) (Q_pos _ _ _)
  apply h₁.trans_eq
  rw [integral_const_mul,integral_add (hi.const_mul m) (hsub.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hw hc,meanWeight_int ha hab.le,
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab.le]
  dsimp only [m]
  ring

lemma L_abs_far_anti {h : ℝ → ℝ} (hh : shape h) {t a b : ℝ}
    (ht : 1 < t) (ha : t ≤ a) :
    AntitoneOn (fun s => |L h t s|) (Ioc a b) := by
  intro x hx y hy hxy
  dsimp only
  rw [abs_of_nonneg (L_far_nonneg072 (hh.1 t ht.le).2 ht (ha.trans_lt hy.1)),
    abs_of_nonneg (L_far_nonneg072 (hh.1 t ht.le).2 ht (ha.trans_lt hx.1))]
  exact L_far_anti hh ht le_rfl (ha.trans_lt hx.1) hxy

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def canAverage (h : ℝ → ℝ) (T U a b : ℝ) :=
  b ≤ 3/2 ∧ (U ≤ a ∨ (b < T ∧ K T b ≤ h U * K 1 b))

def cellWeight (avg : Bool) (a b : ℝ) :=
  if avg then meanWeight a b else peakWeight a b

lemma cellWeight_nonneg (avg : Bool) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ cellWeight avg a b := by
  rw [cellWeight]
  split
  · exact meanWeight_nonneg ha hab
  apply le_trans _ (peakWeight_bound ha (show a ∈ Icc a b from ⟨le_rfl,hab⟩))
  exact div_nonneg (sub_nonneg.mpr ha) (pow_nonneg (zero_le_one.trans ha) _)

lemma L_abs_left_anti {h : ℝ → ℝ} (hh : shape h) {T U t a b : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b < T) (hneg : K T b ≤ h U * K 1 b) :
    AntitoneOn (fun s => |L h t s|) (Ioc a b) := by
  have ht' := hT.trans_le ht.1
  have hb' := hb.trans_le ht.1
  have hbp := (zero_lt_one.trans_le ha).trans_le hab
  have hL : L h t b ≤ 0 := sub_nonpos.mpr ((K_before hbp hb ht.1).trans (hneg.trans
    (mul_le_mul_of_nonneg_right (hh.2 ht'.le (ht'.le.trans ht.2) ht.2)
      (K_nonneg072 zero_lt_one hbp.le))))
  intro x hx y hy hxy
  have hxy' := L_mono072 (hh.1 t ht'.le).1 (ha.trans_lt hx.1) hxy (hy.2.trans_lt hb')
  have hy' := (L_mono072 (hh.1 t ht'.le).1 (ha.trans_lt hy.1) hy.2 hb').trans hL
  dsimp only
  rw [abs_of_nonpos hy',abs_of_nonpos (hxy'.trans hy')]
  exact neg_le_neg hxy'

theorem weighted_cell {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {T U t a b : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a) (hab : a ≤ b)
    {avg : Bool} (havg : avg = true → canAverage h T U a b) :
    (∫ s in Ioc a b, row h g t s) ≤
      (Q h g a * cellWeight avg a b) * ∫ s in Ioc a b, |L h t s| := by
  have ht' := hT.trans_le ht.1
  rw [cellWeight]
  split_ifs with hflag
  · obtain ⟨hb,hside⟩ := havg hflag
    apply row_mean hh hg hr ha hab hb ht'
    rcases hside with hright|⟨hl,hn⟩
    · exact L_abs_far_anti hh ht' (ht.2.trans hright)
    exact L_abs_left_anti hh hT ht ha hab hl hn
  have hi := L_Ioc_int h (zero_lt_one.trans ht') (zero_le_one.trans ha) hab
  rw [← integral_const_mul]
  apply setIntegral_mono_on (row_Ioc_int hr ht' ha) (hi.abs.const_mul _) measurableSet_Ioc
  intro s hs
  rw [row,mul_assoc,mul_comm (Q h g a * _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact mul_le_mul (Q_anti hh hg ha (ha.trans hs.1.le) hs.1.le)
    (peakWeight_bound ha ⟨hs.1.le,hs.2⟩) (weight_pos (ha.trans_lt hs.1)).le (Q_pos _ _ _)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def unitCost (h : ℝ → ℝ) (T U a b high : ℝ) := max
  (high - h U*cellK 1 a b)
  (h T*cellK 1 a b - lowCellK T U a b)

def unitHold (h : ℝ → ℝ) (T U a b high : ℝ) :=
  if U ≤ a then 0 else
    let r := 2 * min high (h T*cellK 1 a b)
    let r' := if 1 < a then min r (2*(b-a)*guardNeg h T U a) else r
    if b < T then min r' (2*(b-a)*guardPos h T U b) else r'

lemma unitCost_bound {h : ℝ → ℝ} (hh : shape h) {T U t a b high : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a) (hab : a ≤ b)
    (hhigh : cellK t a b ≤ high) : |turn h t a b| ≤ unitCost h T U a b high := by
  have hp := zero_lt_one.trans hT
  have ha' := zero_lt_one.trans_le ha
  have htp := hT.le.trans ht.1
  have hK := cellK_nonneg zero_lt_one ha'.le hab
  have h₁ := mul_le_mul_of_nonneg_right (hh.2 htp (htp.trans ht.2) ht.2) hK
  have h₂ := mul_le_mul_of_nonneg_right (hh.2 hT.le htp ht.1) hK
  rw [turn_cell,abs_le,unitCost]
  constructor
  · rw [neg_le,neg_sub]
    exact (sub_le_sub h₂ (cellK_band hp ht ha' hab).1).trans (le_max_right _ _)
  exact (sub_le_sub hhigh h₁).trans (le_max_left _ _)

lemma unitHold_full {h : ℝ → ℝ} (hh : shape h) {T t a b high : ℝ}
    (hT : 1 < T) (ht : T ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hhigh : cellK t a b ≤ high) :
    (∫ s in Ioc a b, |L h t s|) - |turn h t a b| ≤ 2 * min high (h T*cellK 1 a b) := by
  have htp := hT.le.trans ht
  have hK := cellK_nonneg zero_lt_one (zero_le_one.trans ha) hab
  have h₂ := mul_le_mul_of_nonneg_right (hh.2 hT.le htp ht) hK
  have hle : (∫ s in Ioc a b, |L h t s|) ≤ cellK t a b + h t * cellK 1 a b :=
    band_surcharged (hT.trans_le ht) (hh.1 t htp).1 ha hab
  rw [turn_cell]
  apply le_trans _ (mul_le_mul_of_nonneg_left (min_le_min hhigh h₂) (by norm_num))
  rcases le_total (cellK t a b) (h t * cellK 1 a b) with hl|hl
  · rw [min_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hle]
  rw [min_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hle]

theorem unitHold_bound {h : ℝ → ℝ} (hh : shape h)
    {T U a b c t high : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a)
    (hc : cross h t c) (hac : a < c) (hcb : c < b) (hhigh : cellK t a b ≤ high) :
    (∫ s in Ioc a b, |L h t s|) - |turn h t a b| ≤ unitHold h T U a b high := by
  have hU := (hac.trans_le hc.2.1).trans_le ht.2
  have ht' := hT.trans_le ht.1
  have hab := hac.le.trans hcb.le
  have hp : crossClip a b c = c := by
    rw [crossClip,min_eq_right hcb.le,max_eq_right hac.le]
  have hneg (ha' : 1 < a) : (∫ s in Ioc a b, |L h t s|) - |turn h t a b| ≤
      2*(b-a)* (guardNeg h T U a) := by
    have hl := guard_neg_turn hh hT ht ha' hac.le hc.2.1
    have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hcb.le a)
      (show 0 ≤ guardNeg h T U a from le_max_left _ _)
    rw [L_abs_Ioc_eq ht' hc ha hab,hp]
    unfold turn at hl ⊢
    linarith only [hl,hu,le_abs_self (ballL h t b-ballL h t a)]
  have hpos (hb : b < T) : (∫ s in Ioc a b, |L h t s|) - |turn h t a b| ≤
      2*(b-a)* (guardPos h T U b) := by
    have hl := guard_pos_turn hh hT ht hc.1 hcb.le hb
    have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hac.le b)
      (show 0 ≤ guardPos h T U b from le_max_left _ _)
    rw [L_abs_Ioc_eq ht' hc ha hab,hp]
    unfold turn at hl ⊢
    linarith only [hl,hu,neg_le_abs (ballL h t b-ballL h t a)]
  have hbase := unitHold_full hh hT ht.1 ha hab hhigh
  simp only [unitHold,ite_eq_right hU.not_ge]
  split_ifs <;> repeat' first | apply le_min | exact hbase | apply hpos; assumption | apply hneg; assumption

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma unweighted_side {h : ℝ → ℝ} {t a b c : ℝ} (ht : 1 < t) (ha : 1 ≤ a)
    (hab : a ≤ b) (hc : cross h t c) (hs : b ≤ c ∨ c ≤ a) :
    (∫ s in Ioc a b, |L h t s|) ≤ |turn h t a b| := by
  rw [L_abs_Ioc_eq ht hc ha hab]
  unfold turn crossClip
  rcases hs with hx|hx
  · rw [min_eq_left hx,max_eq_right hab]
    linarith only [neg_le_abs (ballL h t b - ballL h t a)]
  rw [max_eq_left ((min_le_right b c).trans hx)]
  linarith only [le_abs_self (ballL h t b - ballL h t a)]

def rowCoeff (h g : ℝ → ℝ) (avg : Bool) (a b : ℝ) := Q h g a * cellWeight avg a b

theorem weighted_guard {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {T U t c C a b high p : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) (hc : cross h t c)
    (ha : 1 ≤ a) (hab : a ≤ b) (hhigh : cellK t a b ≤ high)
    {avg : Bool} (havg : avg = true → canAverage h T U a b)
    (hp : rowCoeff h g avg a b * unitCost h T U a b high ≤ p)
    (hC : rowCoeff h g avg a b * unitHold h T U a b high ≤ C) :
    TurnBound h g t C c a b p := by
  refine ⟨ha,hab,(weighted_cell hh hg hr hT ht ha hab havg).trans ?_⟩
  have hcoef : 0 ≤ rowCoeff h g avg a b := mul_nonneg (Q_pos _ _ _) (cellWeight_nonneg avg ha hab)
  have hf := unitCost_bound hh hT ht ha hab hhigh
  rw [spent]
  split_ifs with hs
  · have hb := sub_le_iff_le_add.mp (unitHold_bound hh hT ht ha hc hs.1 hs.2 hhigh)
    apply le_trans (mul_le_mul_of_nonneg_left (hb.trans (add_le_add le_rfl hf)) hcoef)
    rw [mul_add,add_comm]
    exact add_le_add hp hC
  rw [add_zero]
  have hside : b ≤ c ∨ c ≤ a := by
    rcases le_or_gt b c with h|h
    · exact .inl h
    exact .inr (le_of_not_gt fun h' => hs ⟨h',h⟩)
  exact (mul_le_mul_of_nonneg_left ((unweighted_side (hT.trans_le ht.1) ha hab hc hside).trans hf)
    hcoef).trans hp

end
end Scout072
end

section
namespace Scout072.Cert

def peakNode : ℕ := 1500000000000000
lemma peakNode_eq : xval peakNode = 3/2 := by norm_num [xval_eq,peakNode,scale]

def peakWeightBox (a b : ℕ) : Box :=
  if b ≤ peakNode then wBox b else if peakNode ≤ a then wBox a else boxRat 4 27

def meanWeightBox (a b : ℕ) : Box :=
  boxRat ((scale:ℤ)^2*(2*a*b-(a:ℤ)*scale-(b:ℤ)*scale)) (2*(a:ℤ)^2*(b:ℤ)^2)

def avgFlag (T U : Knot) (a b : ℕ) : Bool :=
  decide (b ≤ peakNode ∧ (U.pos ≤ a ∨ (b < T.pos ∧ (guardPosBox T U b).hi ≤ 0)))

def cellWeightBox (avg : Bool) (a b : ℕ) : Box :=
  if avg then meanWeightBox a b else peakWeightBox a b

def rowCoeffBox (avg : Bool) (a b : Knot) := (qBox a).mul (cellWeightBox avg a.pos b.pos)

lemma peakWeightBox_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (peakWeightBox a b).Holds (peakWeight (xval a) (xval b)) := by
  simp only [peakWeightBox,peakWeight,← peakNode_eq,xval_le_iff]
  split_ifs
  · exact wBox_spec hb
  · exact wBox_spec ha
  have h := boxRat_spec 4 (show (0:ℤ)<27 by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat] at h
  exact h

lemma meanWeightBox_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (meanWeightBox a b).Holds (meanWeight (xval a) (xval b)) := by
  have ha' : 0 < (a:ℤ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℤ) := by exact_mod_cast hb
  have hs := scale_pos
  unfold meanWeightBox
  convert boxRat_spec _ (show 0 < 2*(a:ℤ)^2*(b:ℤ)^2 by positivity) using 1
  rw [meanWeight,xval_eq,xval_eq]
  push_cast
  field_simp

lemma avgFlag_spec {h : ℝ → ℝ} {T U : Knot} (hT : 0 < T.pos) (hu : U.Fits h)
    (a b : ℕ) (hf : avgFlag T U a b = true) :
    canAverage h (xval T.pos) (xval U.pos) (xval a) (xval b) := by
  have hz : b ≤ peakNode ∧ (U.pos ≤ a ∨ (b < T.pos ∧ (guardPosBox T U b).hi ≤ 0)) :=
    of_decide_eq_true hf
  refine ⟨(xval_mono hz.1).trans_eq peakNode_eq,?_⟩
  rcases hz.2 with hs|⟨hb,hk⟩
  · exact .inl (xval_mono hs)
  refine .inr ⟨xval_lt_iff.mpr hb,?_⟩
  have hpos := ((guardPosBox_spec hT hu b).2.trans (tick_mono hk)).trans_eq tick_zero
  exact sub_nonpos.mp ((le_max_right _ _).trans hpos)

lemma cellWeightBox_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (avg : Bool) :
    (cellWeightBox avg a b).Holds (cellWeight avg (xval a) (xval b)) := by
  simp only [cellWeightBox,cellWeight]
  split
  · exact meanWeightBox_spec ha hb
  exact peakWeightBox_spec ha hb

lemma rowCoeffBox_spec {h g : ℝ → ℝ} {a b : Knot} (ha : 0 < a.pos) (hb : 0 < b.pos)
    (hh : a.Fits h) (hg : a.Fits g) (avg : Bool) :
    (rowCoeffBox avg a b).Holds (rowCoeff h g avg (xval a.pos) (xval b.pos)) :=
  (qBox_spec hh hg).mul (cellWeightBox_spec ha hb avg)

end Scout072.Cert
end

section
namespace Scout072.Cert

def unitCostBox (T U : Knot) (a b : ℕ) (high : Box) : Box :=
  let z := cellBox scale a b
  let low := lowCellBox T.pos U.pos a b
  (high.sub (U.val.mul z)).vmax ((T.val.mul z).sub low)

def unitHoldBox (T U : Knot) (a b : ℕ) (high : Box) : Box :=
  if U.pos ≤ a then nilBox else
    let d := ((exactBox b).sub (exactBox a)).byRat 2 1
    let r := (high.vmin (T.val.mul (cellBox scale a b))).byRat 2 1
    let r' := if scale < a then r.vmin (d.mul (guardNegBox T U a)) else r
    if b < T.pos then r'.vmin (d.mul (guardPosBox T U b)) else r'

lemma unitCostBox_spec {T U : Knot} {h : ℝ → ℝ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h) (a b : ℕ)
    {high : Box} {v : ℝ} (hv : high.Holds v) :
    (unitCostBox T U a b high).Holds (unitCost h (xval T.pos) (xval U.pos) (xval a) (xval b) v) := by
  unfold Knot.Fits at ht hu
  have hz := cellBox_one a b
  exact (hv.sub (hu.mul hz)).vmax ((ht.mul hz).sub (lowCellBox_spec hT hU a b))

lemma unitHoldBox_spec {T U : Knot} {h : ℝ → ℝ}
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h) (a b : ℕ)
    {high : Box} {v : ℝ} (hv : high.Holds v) :
    (unitHoldBox T U a b high).Holds (unitHold h (xval T.pos) (xval U.pos) (xval a) (xval b) v) := by
  have hn := guardNegBox_spec hU ht a
  have hp := guardPosBox_spec hT hu b
  unfold Knot.Fits at ht
  have hd := ((exactBox_spec b).sub (exactBox_spec a)).byRat 2 (show (0:ℤ)<1 by decide)
  have hr := (hv.vmin (ht.mul (cellBox_one a b))).byRat 2 (show (0:ℤ)<1 by decide)
  rw [Int.cast_ofNat,Int.cast_one,div_one] at hd hr
  have he : 1 < xval a ↔ scale < a := by rw [← xval_scale,xval_lt_iff]
  simp only [unitHoldBox,unitHold,xval_le_iff,xval_lt_iff,he]
  split
  · exact nilBox_spec
  split
  · split
    · exact (hr.vmin (hd.mul hn)).vmin (hd.mul hp)
    · exact hr.vmin (hd.mul hp)
  · split
    · exact hr.vmin (hd.mul hn)
    · exact hr

def weightedInvoice (T U a b : Knot) (high : Box) : Invoice :=
  let avg := avgFlag T U a.pos b.pos
  let r := rowCoeffBox avg a b
  ⟨decide (scale ≤ a.pos ∧ a.pos ≤ b.pos),
    (r.mul (unitCostBox T U a.pos b.pos high)).hi,
    (r.mul (unitHoldBox T U a.pos b.pos high)).hi⟩

open Set

theorem weightedInvoice_spec {T U a b : Knot} {h g : ℝ → ℝ} {C : ℤ}
    (sh : shape h) (sg : shape g) (hr : regularRow h g) {t z : ℝ}
    (h₁ : 1 < xval T.pos) (h₂ : t ∈ Icc (xval T.pos) (xval U.pos)) (h₃ : cross h t z)
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : a.Fits h) (hg : a.Fits g) {high : Box} {v : ℝ} (hv : high.Holds v)
    (hhi : cellK t (xval a.pos) (xval b.pos) ≤ v)
    (ho : (weightedInvoice T U a b high).ordered = true)
    (hc : (weightedInvoice T U a b high).reserve ≤ C) :
    TurnBound h g t (tick C) z (xval a.pos) (xval b.pos)
      (tick (weightedInvoice T U a b high).cost) := by
  have hord : scale ≤ a.pos ∧ a.pos ≤ b.pos := of_decide_eq_true ho
  have ha := scale_nat_pos.trans_le hord.1
  have hb := ha.trans_le hord.2
  have hr' := rowCoeffBox_spec ha hb hh hg (avgFlag T U a.pos b.pos)
  exact weighted_guard sh sg hr h₁ h₂ h₃ (xval_ge_one hord.1) (xval_mono hord.2) hhi
    (avgFlag_spec hT hu a.pos b.pos) (hr'.mul (unitCostBox_spec hT hU ht hu a.pos b.pos hv)).2
    ((hr'.mul (unitHoldBox_spec hT hU ht hu a.pos b.pos hv)).2.trans (tick_mono hc))

end Scout072.Cert
end

section
namespace Scout072.Cert

open Set

def weightInvoice (T U a b : Knot) : Invoice :=
  weightedInvoice T U a b (highCellBox T.pos U.pos a.pos b.pos)

def weightPack (T U : Knot) (a b : Knot) (xs : List Knot) : Invoice :=
  match xs with
  | [] => weightInvoice T U a b
  | c::ys => (weightInvoice T U a c).join (weightPack T U c b ys)

lemma weightInvoice_spec {T U a b : Knot} {h g : ℝ → ℝ} {C : ℤ}
    (sh : shape h) (sg : shape g) (hr : regularRow h g) {t z : ℝ}
    (h₁ : 1 < xval T.pos) (h₂ : t ∈ Icc (xval T.pos) (xval U.pos)) (h₃ : cross h t z)
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : a.Fits h) (hg : a.Fits g)
    (ho : (weightInvoice T U a b).ordered = true) (hc : (weightInvoice T U a b).reserve ≤ C) :
    TurnBound h g t (tick C) z (xval a.pos) (xval b.pos)
      (tick (weightInvoice T U a b).cost) := by
  have hord : scale ≤ a.pos ∧ a.pos ≤ b.pos := of_decide_eq_true ho
  have ha := scale_nat_pos.trans_le hord.1
  have hhi := (cellK_band (xval_pos hT) h₂ (xval_pos ha) (xval_mono hord.2)).2
  exact weightedInvoice_spec sh sg hr h₁ h₂ h₃ hT hU ht hu hh hg
    (highCellBox_spec hT hU a.pos b.pos) hhi ho hc

theorem weightPack_spec {T U a b : Knot} {xs : List Knot} {h g : ℝ → ℝ} {C : ℤ}
    (sh : shape h) (sg : shape g) (hr : regularRow h g) {t z : ℝ}
    (h₁ : 1 < xval T.pos) (h₂ : t ∈ Icc (xval T.pos) (xval U.pos)) (h₃ : cross h t z)
    (hT : 0 < T.pos) (hU : 0 < U.pos) (ht : T.Fits h) (hu : U.Fits h)
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (hC : 0 ≤ tick C) (ho : (weightPack T U a b xs).ordered = true) (hc : (weightPack T U a b xs).reserve ≤ C) :
    TurnBound h g t (tick C) z (xval a.pos) (xval b.pos)
      (tick (weightPack T U a b xs).cost) := by
  induction xs generalizing a with
  | nil =>
    exact weightInvoice_spec sh sg hr h₁ h₂ h₃ hT hU ht hu (fits_cons.mp hh).1 (fits_cons.mp hg).1 ho hc
  | cons c xs ih =>
    simp only [weightPack,Invoice.join,Bool.and_eq_true,max_le_iff] at ho hc
    obtain ⟨hh₁,hh₂⟩ := fits_cons.mp hh
    obtain ⟨hg₁,hg₂⟩ := fits_cons.mp hg
    simp only [weightPack,Invoice.join,tick_add]
    exact .join hr (h₁.trans_le h₂.1) hC
      (weightInvoice_spec sh sg hr h₁ h₂ h₃ hT hU ht hu hh₁ hg₁ ho.1 hc.1) (ih hh₂ hg₂ ho.2 hc.2)

def weightSlab (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) : Bool :=
  let v := weightPack T U a b xs
  decide (a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
    v.ordered = true ∧ (turnLeft S b U v).hi ≤ (slabRight T U).lo)

def weightCheck (S : Box) (a b : Knot) (xs : List Knot) (T U : Knot) (ts : List Knot) : Bool :=
  match ts with
  | [] => weightSlab S a b xs T U
  | V::ys => weightSlab S a b xs T V && weightCheck S a b xs V U ys

theorem weightSlab_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs : List Knot}
    {h g : ℝ → ℝ} (hS : 0 < S) (sh : shape h) (sg : shape g)
    (hr : regularRow h g) (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : T.Fits h) (hu : U.Fits h) (hc : weightSlab A a b xs T U = true) :
    SlabBound S h g (xval T.pos) (xval U.pos) := by
  let v := weightPack T U a b xs
  have hc' : a.pos = scale ∧ scale < T.pos ∧ T.pos ≤ U.pos ∧ U.pos < b.pos ∧
      v.ordered = true ∧ (turnLeft A b U v).hi ≤ (slabRight T U).lo :=
    of_decide_eq_true hc
  obtain ⟨ha,hT,hTU,hb,ho,hprice⟩ := hc'
  have hT' := scale_nat_pos.trans hT
  have hU := hT'.trans_le hTU
  have hb' := hU.trans hb
  have hC : 0 ≤ tick (reserveSafe v) :=
    tick_zero.symm.trans_le (tick_mono (le_max_left _ _))
  have hs : v.reserve ≤ reserveSafe v := le_max_right _ _
  intro t hτ hp
  obtain ⟨c,hc⟩ := exists_cross hp (sh.1 t hp.le).1 (sh.1 t hp.le).2
  have hl := weightPack_spec sh sg hr (xval_gt_one hT) hτ hc hT' hU ht hu hh hg hC ho hs
  rw [ha,xval_scale] at hl
  apply turn_budget hS sh sg hr (xval_gt_one hT) hτ (xval_lt_iff.mpr hb) hC hl
  exact (turnLeft_spec hA hU hb' hu (fits_last hh) (fits_last hg) v).le
    (slabRight_spec hT' hU) hprice

theorem weightCheck_spec {S : ℝ} {A : Box} {a b T U : Knot} {xs ts : List Knot}
    {h g : ℝ → ℝ} (hS : 0 < S) (sh : shape h) (sg : shape g)
    (hr : regularRow h g) (hA : A.Holds (S/Real.pi))
    (hh : Fits (a::(xs++[b])) h) (hg : Fits (a::(xs++[b])) g)
    (ht : Fits (T::(ts++[U])) h) (hc : weightCheck A a b xs T U ts = true) :
    SlabBound S h g (xval T.pos) (xval U.pos) := by
  induction ts generalizing T with
  | nil =>
    exact (weightSlab_spec hS sh sg hr hA hh hg (fits_cons.mp ht).1 (fits_last ht) hc)
  | cons V ts ih =>
    rw [weightCheck,Bool.and_eq_true] at hc
    obtain ⟨ht₁,ht₂⟩ := fits_cons.mp ht
    exact .join ((weightSlab_spec hS sh sg hr hA hh hg ht₁ (fits_cons.mp ht₂).1 hc.1)) (ih ht₂ hc.2)

end Scout072.Cert
end

section
namespace Scout072.Cert

def Panel.averaged (p : Panel) (S : Box) :=
  weightCheck S p.cells.first p.cells.last p.cells.inner
    p.slabs.first p.slabs.last p.slabs.inner

def averagedPanels (B : Box) (T U : ℕ) (ps : List Panel) : Bool :=
  match ps with
  | [] => false
  | p::ys => decide (T = p.slabs.first.pos) && p.averaged B &&
      (if ys.isEmpty then decide (p.slabs.last.pos = U)
       else averagedPanels B p.slabs.last.pos U ys)

lemma Panel.averaged_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {p : Panel}
    (hS : 0 < S) (sh : shape h) (sg : shape g) (hr : regularRow h g)
    (hB : B.Holds (S/Real.pi)) (hh : Fits p.nodes h) (hg : Fits p.nodes g)
    (hc : p.averaged B = true) :
    SlabBound S h g (xval p.slabs.first.pos) (xval p.slabs.last.pos) := by
  have h := fits_append.mp hh
  exact weightCheck_spec hS sh sg hr hB h.1 (fits_append.mp hg).1 h.2 hc

theorem averagedPanels_spec {S : ℝ} {B : Box} {h g : ℝ → ℝ} {ps : List Panel} {T U : ℕ}
    (hS : 0 < S) (sh : shape h) (sg : shape g) (hr : regularRow h g)
    (hB : B.Holds (S/Real.pi)) (hh : Fits (panelNodes ps) h) (hg : Fits (panelNodes ps) g)
    (hc : averagedPanels B T U ps = true) : SlabBound S h g (xval T) (xval U) := by
  induction ps generalizing T with
  | nil => simp [averagedPanels] at hc
  | cons p ps ih =>
    rw [panelNodes,fits_append] at hh hg
    rw [averagedPanels,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨⟨hs,hc⟩,hj⟩ := hc
    rw [of_decide_eq_true hs]
    have h₁ := Panel.averaged_spec hS sh sg hr hB hh.1 hg.1 hc
    split at hj
    · rw [← of_decide_eq_true hj]
      exact h₁
    · exact .join h₁ (ih hh.2 hg.2 hj)

def Chart.averaged (c : Chart) (A B : Box) : Bool :=
  c.nearOK A B && averagedPanels B c.T c.U c.middle && c.farOK A B

def Chart.averagePaid (c : Chart) := c.averaged basicRadius basicRadius

theorem Chart.averaged_spec {u v : X → ℝ} (hu : cap u) (hv : cap v) {R S : ℝ}
    (hr : contact u R) (hs : contact v S) {e : X} (he : ‖e‖=1)
    {A B : Box} (hA : A.Holds (R/Real.pi)) (hB : B.Holds (S/Real.pi))
    {c : Chart} (hh : Fits c.nodes (ray u R e)) (hg : Fits c.nodes (ray v S e))
    (hc : c.averaged A B = true) :
    rowBound S (ray u R e) (ray v S e) := by
  simp only [Chart.averaged,Bool.and_eq_true] at hc
  simp only [Chart.nodes,fits_append] at hh hg
  intro t ht
  rcases le_total t (xval c.T) with h|h
  · exact cap_near_bound hu hv hr hs he
      (nearCheck_spec hu hv hr hs he hA hB hh.1 hh.2.1 hg.2.1 hc.1.1) ht h
  rcases le_total (xval c.U) t with h'|h'
  · exact cap_far_bound hu hv hr hs he
      (farCheck_spec hu hv hr hs he hA hB hh.2.2.2 hg.2.2.2 hc.2) h'
  exact averagedPanels_spec hs.1 (ray_shape hu hr he) (ray_shape hv hs he)
    (ray_regular hr hs he (pot_cont hu) (pot_cont hv)) hB hh.2.2.1 hg.2.2.1 hc.1.2
    t ⟨h,h'⟩ ht

theorem averaged_raw {c : Chart} {A B : Box} (hA : RadiusBound A) (hB : RadiusBound B)
    (hf : c.Universal) (hc : c.averaged A B = true) : RawTF072 := by
  apply raw_iff_row.mpr
  intro u v hu hv R S e hr hs he
  rw [ray_to_pole hu R he,ray_to_pole hv S he]
  exact Chart.averaged_spec hu hv hr hs pole_norm (hA u hu R hr)
    (hB v hv S hs) (hf u hu R hr) (hf v hv S hs) hc

theorem average_basic_raw {c : Chart} (hf : c.Universal) (hc : c.averagePaid = true) : RawTF072 :=
  averaged_raw basicRadius_bound basicRadius_bound hf hc

end Scout072.Cert
end
end

end TF075Prior
