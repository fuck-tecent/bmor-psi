import Conjectures.Tfc.Tf074.Tf072NearRows
import Conjectures.Tfc.Tf074.Tf072Pressure
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.Profile
section
/- Bootstrap enclosures, weighted decay and a sharper lower radius. -/

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def bandK (t l s : ℝ) := K t s - l*K 1 s
def bandBall (t l s : ℝ) := ballK t s - l*ballK 1 s
def bandWork (h : ℝ → ℝ) (t l s : ℝ) := bandK t l s*(h s)^3

lemma band_int {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t : ℝ}
    (ht : 1 ≤ t) (l : ℝ) : IntegrableOn (bandWork h t l) (Ioi 1) := by
  apply ((hm.2 t ht).1.sub ((hm.2 1 le_rfl).1.const_mul l)).congr
  refine Eventually.of_forall fun s => ?_
  dsimp only [Pi.sub_apply,bandWork,bandK]
  ring

lemma band_cell_int {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t a b : ℝ}
    (ht : 1 ≤ t) (l : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (bandWork h t l) (Ioc a b) := (band_int hm ht l).mono_set
      (fun _ hs => ha.trans_lt hs.1)

lemma band_identity {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t : ℝ}
    (ht : 1 ≤ t) (l : ℝ) :
    h t = l + R/Real.pi*(ballK t 1-l+(∫ s in Ioi 1, bandWork h t l s)) := by
  have he : (∫ s in Ioi 1, bandWork h t l s) = exterior h t - l*exterior h 1 := by
    rw [exterior,exterior,← integral_const_mul,
      ← integral_sub (hm.2 t ht).1 ((hm.2 1 le_rfl).1.const_mul l)]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    dsimp only [bandWork,bandK]
    ring
  have h₁ := (hm.2 1 le_rfl).2
  rw [hm.1,core_one] at h₁
  rw [he,(hm.2 t ht).2,core_eq (zero_lt_one.trans_le ht)]
  linear_combination -l*h₁

lemma band_split {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t b : ℝ}
    (ht : 1 ≤ t) (l : ℝ) (hb : 1 ≤ b) :
    h t = l + R/Real.pi*(ballK t 1-l+(∫ s in Ioc 1 b, bandWork h t l s)+
      (∫ s in Ioi b, bandWork h t l s)) := by
  have hi := band_int hm ht l
  have hd : Disjoint (Ioc 1 b) (Ioi b) :=
    disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu
  rw [band_identity hm ht l,← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb)),add_assoc (ballK t 1-l)]

lemma band_free_lower {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h) (hh : shape h)
    {t l c : ℝ} (ht : 1 < t) (hc : cross (fun _ => l) t c) :
    l + R/Real.pi*bandBall t l c ≤ h t := by
  have hp := zero_lt_one.trans ht
  have h₁ : (∫ s in Ioc 1 c, bandK t l s) ≤ (∫ s in Ioc 1 c, bandWork h t l s) := by
    apply integral_mono_ae (L_Ioc_int (fun _ => l) hp zero_le_one hc.1)
      (band_cell_int hm ht.le l le_rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne c)]
      with s hs he
    have hn : bandK t l s ≤ 0 := hc.2.2.1 s hs.1 (lt_of_le_of_ne hs.2 he)
    have hs' := hh.1 s hs.1.le
    simpa only [mul_one,bandWork,bandK,L] using
      mul_le_mul_of_nonpos_left (pow_le_one₀ hs'.1 hs'.2 (n:=3)) hn
  have h₂ : 0 ≤ ∫ s in Ioi c, bandWork h t l s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne t)]
      with s hs he
    exact mul_nonneg (hc.2.2.2 s hs he) (pow_nonneg (hh.1 s (hc.1.trans (le_of_lt hs))).1 _)
  have hs : (∫ s in Ioc 1 c, bandK t l s) = bandBall t l c - (ballK t 1-l) := by
    change (∫ s in Ioc 1 c, L (fun _ => l) t s) = _
    rw [L_Ioc_eq _ hp zero_le_one hc.1,ballL,ballL,ballK_diag,mul_one]
    rfl
  rw [hs] at h₁
  rw [band_split hm ht.le l hc.1]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by linarith only [h₁,h₂]) (div_pos hR Real.pi_pos).le) l

lemma band_exact_cross {l t c : ℝ} (ht : 1 < t) (hc : 1 < c) (hct : c < t)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (he : K t c = l*K 1 c) :
    cross (fun _ => l) t c := by
  have hz : L (fun _ => l) t c = 0 := sub_eq_zero.mpr he
  refine ⟨hc.le,hct.le,?_,?_⟩
  · intro s hs hsc
    exact (L_mono072 (h:=fun _ => l) hl hs hsc.le hct).trans_eq hz
  · intro s hs hst
    rcases hst.lt_or_gt with h|h
    · exact hz.symm.trans_le (L_mono072 (h:=fun _ => l) hl hc hs.le h)
    · exact L_far_nonneg072 hl' ht h

theorem cap_free_lower {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t l : ℝ} (ht : 1 < t) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ t ∧ l + R/Real.pi*bandBall t l c ≤ ray u R e t := by
  obtain ⟨c,hc'⟩ := exists_cross (h:=fun _ => l) ht hl hl'
  exact ⟨c,hc'.1,hc'.2.1,band_free_lower hc.1 (cap_model hu hc he) (ray_shape hu hc he) ht hc'⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def bDelta (t l a b : ℝ) := bandBall t l b-bandBall t l a
def bMid (t l a b x y : ℝ) := (x^3+y^3)/2*bDelta t l a b
def bRad (t l a b x y : ℝ) := (y^3-x^3)/2* |bDelta t l a b|
def bSlack (t l a b x y : ℝ) :=
  (y^3-x^3)*min (ballK t b-ballK t a) (l*(ballK 1 b-ballK 1 a))

lemma band_limit {h : ℝ → ℝ} (hh : shape h) {a b x y s : ℝ}
    (ha : 1 ≤ a) (hx : 0 ≤ x) (hl : x ≤ h b) (hu : h a ≤ y) (hs : s ∈ Ioc a b) :
    |(h s)^3-(x^3+y^3)/2| ≤ (y^3-x^3)/2 := by
  have hs' := ha.trans hs.1.le
  have hb := hs'.trans hs.2
  have hL := pow_le_pow_left₀ hx (hl.trans (hh.2 hs' hb hs.2)) 3
  have hU := pow_le_pow_left₀ (hh.1 s hs').1 ((hh.2 ha hs' hs.1.le).trans hu) 3
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma band_cost {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t l a b x y : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hl : x ≤ h b) (hu : h a ≤ y) :
    |(∫ s in Ioc a b, bandWork h t l s)-bMid t l a b x y| ≤
      (y^3-x^3)/2*(∫ s in Ioc a b, |bandK t l s|) := by
  have hp := zero_lt_one.trans ht
  have ha' := zero_le_one.trans ha
  have hi : IntegrableOn (bandK t l) (Ioc a b) := L_Ioc_int (fun _ => l) hp ha' hab
  have hj := band_cell_int (b:=b) hm ht.le l ha
  have he : bDelta t l a b = ∫ s in Ioc a b, bandK t l s :=
    (L_Ioc_eq (fun _ => l) hp ha' hab).symm
  rw [bMid,he,← integral_const_mul,← integral_sub hj (hi.const_mul _),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (hj.sub (hi.const_mul _)).abs (hi.abs.const_mul _) measurableSet_Ioc ?_)
  intro s hs
  dsimp only [Pi.sub_apply,bandWork]
  rw [mul_comm ((x^3+y^3)/2),← mul_sub,abs_mul,mul_comm ((y^3-x^3)/2)]
  exact mul_le_mul_of_nonneg_left (band_limit hh ha hx hl hu hs) (abs_nonneg _)

lemma band_surcharged {t l a b : ℝ} (ht : 1 < t) (hl : 0 ≤ l)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, |bandK t l s|) ≤ (ballK t b-ballK t a)+l*(ballK 1 b-ballK 1 a) := by
  have hp := zero_lt_one.trans ht
  have ha' := zero_le_one.trans ha
  have hi := K_Ioc_int hp ha' hab
  have hj := (K_Ioc_int zero_lt_one ha' hab).const_mul l
  rw [← K_ball_set hp ha' hab,← K_ball_set zero_lt_one ha' hab,← integral_const_mul,
    ← integral_add hi hj]
  apply setIntegral_mono_on (L_Ioc_int (fun _ => l) hp ha' hab).abs (hi.add hj) measurableSet_Ioc
  intro s hs
  have hz := ha'.trans hs.1.le
  have h₁ := K_nonneg072 hp hz
  have h₂ := mul_nonneg hl (K_nonneg072 zero_lt_one hz)
  exact (abs_sub (K t s) (l*K 1 s)).trans_eq (by rw [abs_of_nonneg h₁,abs_of_nonneg h₂];rfl)

lemma band_reserve (t l a b x y : ℝ) :
    bRad t l a b x y + bSlack t l a b x y =
    (y^3-x^3)/2*((ballK t b-ballK t a)+l*(ballK 1 b-ballK 1 a)) := by
  have hd : bDelta t l a b = (ballK t b-ballK t a)-l*(ballK 1 b-ballK 1 a) := by
    unfold bDelta bandBall; ring
  rw [bRad,bSlack,hd]
  rcases le_total (ballK t b-ballK t a) (l*(ballK 1 b-ballK 1 a)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma band_sided {t l a b c : ℝ} (ht : 1 < t)
    (hc : cross (fun _ => l) t c) (ha : 1 ≤ a) (hab : a ≤ b) (hs : b ≤ c ∨ c ≤ a) :
    (∫ s in Ioc a b, |bandK t l s|) ≤ |bDelta t l a b| := by
  change (∫ s in Ioc a b, |L (fun _ => l) t s|) ≤ |ballL (fun _ => l) t b-ballL (fun _ => l) t a|
  rw [L_abs_Ioc_eq ht hc ha hab]
  unfold crossClip
  rcases hs with h|h
  · rw [min_eq_left h,max_eq_right hab]
    linarith only [neg_le_abs (ballL (fun _ => l) t b-ballL (fun _ => l) t a)]
  · rw [max_eq_left ((min_le_right b c).trans h)]
    linarith only [le_abs_self (ballL (fun _ => l) t b-ballL (fun _ => l) t a)]

lemma band_cell {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t l a b x y c C : ℝ} (ht : 1 < t) (hl : 0 ≤ l) (ha : 1 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hL : x ≤ h b) (hU : h a ≤ y)
    (hc : cross (fun _ => l) t c) (hr : bSlack t l a b x y ≤ C) :
    |(∫ s in Ioc a b, bandWork h t l s)-bMid t l a b x y| ≤
      bRad t l a b x y + spent C c a b := by
  apply (band_cost hm hh ht ha hab hx hL hU).trans
  have hxy := hL.trans ((hh.2 ha (ha.trans hab) hab).trans hU)
  have hp : 0 ≤ (y^3-x^3)/2 := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 3)) zero_le_two
  unfold spent
  split_ifs with hs
  · apply le_trans _ (add_le_add_right hr _)
    rw [band_reserve]
    exact mul_le_mul_of_nonneg_left (band_surcharged ht hl ha hab) hp
  · rw [add_zero]
    have hside : b ≤ c ∨ c ≤ a := by
      rcases le_or_gt b c with h|h
      · exact .inl h
      · exact .inr (le_of_not_gt (fun h' => hs ⟨h',h⟩))
    exact mul_le_mul_of_nonneg_left (band_sided ht hc ha hab hside) hp

inductive BandLedger (h : ℝ → ℝ) (t l C : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
  | cell {a b x y p q : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (hl : x ≤ h b) (hu : h a ≤ y)
      (hp : p ≤ bMid t l a b x y - bRad t l a b x y)
      (hq : bMid t l a b x y + bRad t l a b x y ≤ q)
      (hr : bSlack t l a b x y ≤ C) : BandLedger h t l C a b p q
  | join {a b d p q r s : ℝ} (left : BandLedger h t l C a b p q)
      (right : BandLedger h t l C b d r s) : BandLedger h t l C a d (p+r) (q+s)

lemma BandLedger.ordered {h : ℝ → ℝ} {t l C a b p q : ℝ}
    (hl : BandLedger h t l C a b p q) : a ≤ b := by
  induction hl with
  | cell h _ _ _ _ _ _ => exact h
  | join _ _ ih ij => exact ih.trans ij

theorem BandLedger.bracket {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t l C c a b p q : ℝ} (ht : 1 < t) (hl : 0 ≤ l)
    (hC : 0 ≤ C) (hc : cross (fun _ => l) t c)
    (hd : BandLedger h t l C a b p q) (ha : 1 ≤ a) :
    p - spent C c a b ≤ (∫ s in Ioc a b, bandWork h t l s) ∧
      (∫ s in Ioc a b, bandWork h t l s) ≤ q + spent C c a b := by
  induction hd with
  | @cell a b x y p q hab hx hL hU hp hq hr =>
    obtain ⟨h₁,h₂⟩ := abs_le.mp (band_cell hm hh ht hl ha hab hx hL hU hc hr)
    exact ⟨by linarith only [h₁,hp],by linarith only [h₂,hq]⟩
  | @join a b d p q r s hl hr ih ij =>
    have hab := hl.ordered
    have hbd := hr.ordered
    have hb := ha.trans hab
    have hD : Disjoint (Ioc a b) (Ioc b d) :=
      disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu.1
    rw [← Ioc_union_Ioc_eq_Ioc hab hbd,setIntegral_union hD measurableSet_Ioc
      (band_cell_int hm ht.le l ha) (band_cell_int hm ht.le l hb)]
    have hs' := spent_join hC hab hbd c
    exact ⟨by linarith only [(ih ha).1,(ij hb).1,hs'],by linarith only [(ih ha).2,(ij hb).2,hs']⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def cubeTail (h : ℝ → ℝ) (b : ℝ) := ∫ s in Ioi b, (h s)^3

lemma bandK_tail {t l b s : ℝ} (ht : 1 < t) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hb : t < b) (hs : b ≤ s) : 0 ≤ bandK t l s ∧ bandK t l s ≤ K t b-2*l := by
  have hp := zero_lt_one.trans ht
  have hs' := hb.trans_le hs
  refine ⟨L_far_nonneg072 (h:=fun _ => l) hl' ht hs',?_⟩
  rw [bandK,mul_comm 2 l]
  exact sub_le_sub (K_far_anti hp hb hs)
    (mul_le_mul_of_nonneg_left (K1_lower (ht.trans hs')) hl)

lemma band_tail {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    (hi : IntegrableOn (fun s => (h s)^3) (Ioi 1))
    {t l b A : ℝ} (ht : 1 < t) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hb : t < b) (hA : cubeTail h b ≤ A) :
    0 ≤ (∫ s in Ioi b, bandWork h t l s) ∧
      (∫ s in Ioi b, bandWork h t l s) ≤ (K t b-2*l)*A := by
  have h1 := ht.trans hb
  have hs := Ioi_subset_Ioi h1.le
  have hk := bandK_tail ht hl hl' hb le_rfl
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi (fun s hsb => ?_)
    exact mul_nonneg (bandK_tail ht hl hl' hb (mem_Ioi.mp hsb).le).1
      (pow_nonneg (hh.1 s (h1.le.trans (mem_Ioi.mp hsb).le)).1 3)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hA (hk.1.trans hk.2))
    rw [cubeTail,← integral_const_mul]
    refine setIntegral_mono_on ((band_int hm ht.le l).mono_set hs)
      ((hi.mono_set hs).const_mul _) measurableSet_Ioi ?_
    intro s hsb
    exact mul_le_mul_of_nonneg_right (bandK_tail ht hl hl' hb (mem_Ioi.mp hsb).le).2
      (pow_nonneg (hh.1 s (h1.le.trans (mem_Ioi.mp hsb).le)).1 3)

theorem band_step {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h) (hh : shape h)
    (hi : IntegrableOn (fun s => (h s)^3) (Ioi 1)) {t l b C p q A : ℝ}
    (ht : 1 < t) (hl : 0 ≤ l) (hl' : l ≤ 1) (hb : t < b) (hC : 0 ≤ C)
    (hA : cubeTail h b ≤ A) (hd : BandLedger h t l C 1 b p q) :
    l + R/Real.pi*(ballK t 1-l+p-C) ≤ h t ∧
      h t ≤ l + R/Real.pi*(ballK t 1-l+q+C+(K t b-2*l)*A) := by
  obtain ⟨c,hc⟩ := exists_cross (h:=fun _ => l) ht hl hl'
  obtain ⟨hi₁,hi₂⟩ := hd.bracket hm hh ht hl hC hc le_rfl
  obtain ⟨ht₁,ht₂⟩ := band_tail hm hh hi ht hl hl' hb hA
  have hn := (div_pos hR Real.pi_pos).le
  have hs := spent_le hC c 1 b
  rw [band_split hm ht.le l (ht.trans hb).le]
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left
    (by linarith only [hi₁,ht₁,hs]) hn) l,add_le_add_right (mul_le_mul_of_nonneg_left
    (by linarith only [hi₂,ht₂,hs]) hn) l⟩

theorem cap_band_step {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t l b C p q A : ℝ}
    (ht : 1 < t) (hl : 0 ≤ l) (hl' : l ≤ 1) (hb : t < b) (hC : 0 ≤ C)
    (hA : cubeTail (ray u R e) b ≤ A) (hd : BandLedger (ray u R e) t l C 1 b p q) :
    l + R/Real.pi*(ballK t 1-l+p-C) ≤ ray u R e t ∧
      ray u R e t ≤ l + R/Real.pi*(ballK t 1-l+q+C+(K t b-2*l)*A) :=
  band_step hc.1 (cap_model hu hc he) (ray_shape hu hc he) (extCube_int hu hc he)
    ht hl hl' hb hC hA hd

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def quarticBlock (h : ℝ → ℝ) (a b : ℝ) := ∫ s in Ioc a b, s^2*(h s)^4

lemma quartic_join {h : ℝ → ℝ} (hi : IntegrableOn (fun s => s^2*(h s)^4) (Ioi 1))
    {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    quarticBlock h a c = quarticBlock h a b + quarticBlock h b c := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr
    (fun _ hs hu => not_lt_of_ge hs.2 hu.1)
  unfold quarticBlock
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (fun _ hs => ha.trans_lt hs.1))
    (hi.mono_set (fun _ hs => (ha.trans hab).trans_lt hs.1))]

lemma quartic_floor {h : ℝ → ℝ} (hh : shape h)
    (hi : IntegrableOn (fun s => s^2*(h s)^4) (Ioi 1))
    {a b x : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) (hb : x ≤ h b) :
    (b^3-a^3)/3*x^4 ≤ quarticBlock h a b := by
  have hk : IntegrableOn (fun t : ℝ => t^2) (Ioc a b) :=
    (show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← square_mass hab,← integral_mul_const,quarticBlock]
  apply setIntegral_mono_on (hk.mul_const _) (hi.mono_set (fun _ hs => ha.trans_lt hs.1))
    measurableSet_Ioc
  intro s hs
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx
    (hb.trans (hh.2 (ha.trans hs.1.le) (ha.trans hab) hs.2)) 4) (sq_nonneg _)

lemma cube_neg6 {b : ℝ} (hb : 0 < b) :
    (∫ s in Ioi b, s^(-6:ℝ)) = 1/(5*b^5) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1) hb,
    show (-6:ℝ)+1 = -5 by norm_num, Real.rpow_neg hb.le,
    show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp

lemma cube_young {h : ℝ → ℝ} (hi : IntegrableOn (fun s => (h s)^3) (Ioi 1))
    (hj : IntegrableOn (fun s => s^2*(h s)^4) (Ioi 1)) {b : ℝ} (hb : 1 ≤ b) (d : ℝ) :
    32*d*cubeTail h b ≤ 15*(extFourth h-quarticBlock h 1 b)+(8*d/5)^4/b^5 := by
  have hp := zero_lt_one.trans_le hb
  have hs := Ioi_subset_Ioi hb
  have h₁ := (hi.mono_set hs).const_mul (32*d)
  have h₂ := (hj.mono_set hs).const_mul (15:ℝ)
  have h₃ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6:ℝ)< -1) hp).const_mul (5*(8*d/5)^4)
  have hD : Disjoint (Ioc 1 b) (Ioi b) :=
    disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu
  have he : extFourth h=quarticBlock h 1 b+(∫ s in Ioi b, s^2*(h s)^4) := by
    rw [extFourth,quarticBlock,← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union hD measurableSet_Ioi
      (hj.mono_set Ioc_subset_Ioi_self) (hj.mono_set hs)]
  have hc := setIntegral_mono_on h₁ (h₂.add h₃) measurableSet_Ioi
    (fun s hsb => young_pressure_point d _ (hp.trans hsb))
  simp only [Pi.add_apply,integral_add h₂ h₃,integral_const_mul,cube_neg6 hp] at hc
  rw [cubeTail,he,add_sub_cancel_left]
  exact hc.trans_eq (by ring)

theorem cap_cube_young {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b : ℝ} (hb : 1 ≤ b) (d : ℝ) :
    32*d*cubeTail (ray u R e) b ≤
      15*(23/75-quarticBlock (ray u R e) 1 b)+(8*d/5)^4/b^5 := by
  have hy := cube_young (extCube_int hu hc he) (exterior_energy hu hc he).1 hb d
  linarith only [hy,ext_strong hu hc he]

lemma cube_decay {h : ℝ → ℝ} (hh : shape h) (hi : IntegrableOn (fun s => (h s)^3) (Ioi 1))
    {b D : ℝ} (hb : 1 ≤ b) (hD : ∀ s, b < s → h s ≤ D/s^2) :
    cubeTail h b ≤ D^3/(5*b^5) := by
  have hp := zero_lt_one.trans_le hb
  rw [cubeTail,← mul_one_div (D^3),← cube_neg6 hp,← integral_const_mul]
  refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hb))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-6:ℝ)< -1) hp).const_mul _)
    measurableSet_Ioi ?_
  intro s hs
  have hs' := hp.trans hs
  apply (pow_le_pow_left₀ (hh.1 s (hb.trans (le_of_lt hs))).1 (hD s hs) 3).trans_eq
  rw [Real.rpow_neg hs'.le,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow,
    ← pow_mul,div_eq_mul_inv]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def sqLog (x : ℝ) := Real.log (x+1)-Real.log (x-1)
def sqPrim (x : ℝ) :=
  ((x^3-1)*(sqLog x)^2+2*(x-1)*(x+3)*sqLog x+4*x+4-4*(max (1-x) 0)^2)/3
def sqRate (x : ℝ) :=
  x^2*(sqLog x)^2+(4*(x*sqLog x-2)/(x+1)+8*max (1-x) 0)/3

lemma sqLog_gt {x : ℝ} (hx : 1 < x) :
    sqLog x = Real.log ((x+1)/(x-1)) := by
  have hp := zero_lt_one.trans hx
  rw [sqLog,Real.log_div (by positivity) (sub_pos.mpr hx).ne']

lemma sqLog_lt {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    sqLog x = Real.log ((1+x)/(1-x)) := by
  rw [sqLog,Real.log_div (by positivity) (sub_pos.mpr hx').ne',
    ← Real.log_neg_eq_log (x-1),neg_sub,add_comm x]

lemma sqLog_le {x : ℝ} (hx : 1 < x) : sqLog x ≤ 2*x/(x^2-1) := by
  rw [sqLog_gt hx]
  simpa only [mul_one,one_pow] using (log_ratio_bound zero_le_one hx).2

lemma sqLog_sq {x : ℝ} (hx : 1 < x) : (sqLog x)^2 ≤ 4/(x^2-1) := by
  have hp := zero_lt_one.trans hx
  have hm := sub_pos.mpr hx
  have hsq : 0 < x^2-1 := by nlinarith
  let z := Real.sqrt ((x+1)/(x-1))
  have Hz : 1 < (x+1)/(x-1) := (one_lt_div hm).mpr (by linarith)
  have hrat := zero_lt_one.trans Hz
  have hz : 1 < z := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one Hz
  have hz' := zero_lt_one.trans hz
  have hze : z^2=(x+1)/(x-1) := Real.sq_sqrt hrat.le
  have hlog := (log_ratio_bound (sub_pos.mpr hz).le (by linarith : z-1 < z+1)).2
  rw [show (z+1+(z-1))/(z+1-(z-1))=z by
    rw [show z+1-(z-1)=2 by ring];ring,
    show (z+1)^2-(z-1)^2=4*z by ring] at hlog
  have he : sqLog x=2*Real.log z := by
    rw [sqLog_gt hx,← hze,Real.log_pow]
    norm_num
  have hu : sqLog x ≤ (z^2-1)/z := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left hlog zero_le_two).trans_eq ?_
    field_simp
    ring
  have hn : 0 ≤ sqLog x := by rw [he]; exact mul_nonneg zero_le_two (Real.log_nonneg hz.le)
  refine (pow_le_pow_left₀ hn hu 2).trans_eq ?_
  rw [div_pow,hze]
  field_simp
  ring

lemma sqPrim_ceiling {x : ℝ} (hx : 1 < x) : sqPrim x ≤ 4*x+4 := by
  have hp := zero_lt_one.trans hx
  have hm := sub_pos.mpr hx
  have hsq : 0 < x^2-1 := by nlinarith
  have h₁ : (x^3-1)*(sqLog x)^2 ≤ 4*x+4/(x+1) := by
    refine (mul_le_mul_of_nonneg_left (sqLog_sq hx)
      (sub_nonneg.mpr (one_le_pow₀ hx.le))).trans_eq ?_
    field_simp
    ring
  have h₂ : 2*(x-1)*(x+3)*sqLog x ≤ 4*x+8-8/(x+1) := by
    refine (mul_le_mul_of_nonneg_left (sqLog_le hx) (by positivity :
      0 ≤ 2*(x-1)*(x+3))).trans_eq ?_
    field_simp
    ring
  unfold sqPrim
  rw [max_eq_right (sub_nonpos.mpr hx.le),zero_pow (by decide : (2:ℕ) ≠ 0)]
  linarith only [h₁,h₂,show 4/(x+1) ≤ 8/(x+1) from div_le_div_of_nonneg_right (by norm_num) (by positivity)]

lemma sqRate_major {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) : (K 1 x)^2 ≤ sqRate x := by
  rw [K_logdiff zero_lt_one hx.le hn,div_one,mul_pow,sqRate]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by norm_num)
  rcases hn.lt_or_gt with hl|hl
  · rw [max_eq_left (sub_nonneg.mpr hl.le)]
    have h₁ := (zlog_bound hx.le hl).1
    rw [← sqLog_lt hx hl] at h₁
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₁ hx.le]
  · have h₁ := (log_ratio_bound zero_le_one hl).1
    rw [← sqLog_gt hl,mul_one,div_le_iff₀ hx,mul_comm] at h₁
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) (by positivity))
      (mul_nonneg (by norm_num) (le_max_right _ _))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma scaled_core_low {t s : ℝ} (ht : 1 < t) (hs : s ∈ Ioc (0:ℝ) 1) :
    2*s^2 ≤ t^2*K t s := by
  have hp := zero_lt_one.trans ht
  have hs' := hs.1
  have hst := hs.2.trans_lt ht
  rw [K,abs_of_neg (sub_neg.mpr hst),neg_sub,add_comm s t,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_ratio_bound hs'.le hst).1 (by positivity))
  exact le_of_eq (by field_simp)

lemma scaled_core_high {t s : ℝ} (ht : 2 ≤ t) (hs : s ∈ Ioc (0:ℝ) 1) :
    t^2*K t s ≤ 8/3*s^2 := by
  have hp := zero_lt_two.trans_le ht
  have hs' := hs.1
  have hst := hs.2.trans_lt (show 1 < t by linarith)
  have hd : 0 < t^2-s^2 := by nlinarith
  rw [K,abs_of_neg (sub_neg.mpr hst),neg_sub,add_comm s t,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (log_ratio_bound hs'.le hst).2 (by positivity))
  field_simp
  nlinarith [hs.2]

lemma scaled_core_upper {t : ℝ} (ht : 2 ≤ t) : t^2*core t ≤ 8/9 := by
  have hp := zero_lt_two.trans_le ht
  have hi := (K_Ioc_int hp (le_refl 0) zero_le_one).const_mul (t^2)
  have hj : IntegrableOn (fun s : ℝ => s^2) (Ioc 0 1) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb := setIntegral_mono_on hi (hj.const_mul (8/3:ℝ)) measurableSet_Ioc
    (fun _ hs => scaled_core_high ht hs)
  rw [integral_const_mul,integral_const_mul,square_mass zero_le_one] at hb
  exact hb.trans_eq (by norm_num)

lemma scaled_core_lower {t : ℝ} (ht : 1 < t) : 2/3 ≤ t^2*core t := by
  have hp := zero_lt_one.trans ht
  have hi := (K_Ioc_int hp (le_refl 0) zero_le_one).const_mul (t^2)
  have hj : IntegrableOn (fun s : ℝ => s^2) (Ioc 0 1) :=
    (show Continuous (fun s : ℝ => s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb := setIntegral_mono_on (hj.const_mul (2:ℝ)) hi measurableSet_Ioc
    (fun _ hs => scaled_core_low ht hs)
  rw [integral_const_mul,integral_const_mul,square_mass zero_le_one] at hb
  exact le_trans (by norm_num) hb

lemma energy_scaled {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖ = 1) :
    (R/Real.pi)^2*extFourth (ray u R e) ≤ 1/10 := by
  have ha := (cap_radius_interval hu hc).1
  have hb := load_scaled_strong hu hc he
  have hp := div_pos hc.1 Real.pi_pos
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 353/625) ha.le 3
  apply le_of_mul_le_mul_left _ hp
  unfold radialLoad at hb
  unfold extFourth
  linarith only [h₁,ha,hb]

theorem cap_lower_decay {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) :
    2/3*(R/Real.pi) ≤ s^2*ray u R e s := by
  rcases hs.eq_or_lt with hz|hz
  · rw [← hz,contact_one hc he,one_pow,mul_one]
    linarith [(cap_radius_interval hu hc).2]
  have hm := (cap_model hu hc he).2 s hs
  rw [hm.2]
  have hE : 0 ≤ exterior (ray u R e) s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (K_nonneg072 (zero_lt_one.trans hz) (zero_lt_one.trans hx).le)
      (pow_nonneg (pot_nonneg _ _) _)
  have hp := (div_pos hc.1 Real.pi_pos).le
  have ha := mul_le_mul_of_nonneg_right (scaled_core_lower hz) hp
  linarith only [ha,mul_nonneg (mul_nonneg (sq_nonneg s) hp) hE]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma quartic_small_power {x s c z : ℝ} (hs : 0 ≤ s) (hxs : (s^3-1)*x^4 ≤ 23/25)
    (hc : 0 ≤ c) (hb : s ≤ z) (ht : s^3 ≤ c*(s^3-1)) :
    (s^2*x)^4 ≤ z^5*(c*(23/25)) := by
  have h₁ := mul_le_mul_of_nonneg_right ht (pow_nonneg (sq_nonneg x) 2)
  rw [← pow_mul,show 2*2=4 by decide] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hxs hc
  have h₃ : s^3*x^4 ≤ c*(23/25) := by linarith only [h₁,h₂]
  rw [show (s^2*x)^4=s^5*(s^3*x^4) by ring]
  exact mul_le_mul (pow_le_pow_left₀ hs hb 5) h₃
    (mul_nonneg (pow_nonneg hs 3) (by positivity)) (pow_nonneg (hs.trans hb) 5)

lemma small_bound_point {s x : ℝ} (hs : 1 ≤ s) (hb : s ≤ 2)
    (hx : x ≤ 1) (hxs : (s^3-1)*x^4 ≤ 23/25) : s^2*x ≤ 5/2 := by
  have hp := zero_le_one.trans hs
  rcases le_or_gt s (3/2) with h|h
  · exact (mul_le_of_le_one_right (sq_nonneg _) hx).trans
      ((pow_le_pow_left₀ hp h 2).trans (by norm_num))
  have h₄ : (s^2*x)^4 ≤ (5/2:ℝ)^4 := by
    rcases le_or_gt s (9/5) with h'|h'
    · have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) h.le 3
      exact (quartic_small_power hp hxs (by norm_num : (0:ℝ) ≤ 3/2) h'
        (by linarith only [h₃])).trans (by norm_num)
    · have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5) h'.le 3
      exact (quartic_small_power hp hxs (by norm_num : (0:ℝ) ≤ 5/4) hb
        (by linarith only [h₃])).trans (by norm_num)
  by_contra! hn
  exact not_lt_of_ge h₄ (pow_lt_pow_left₀ hn (by norm_num) (by decide))

lemma cap_small_decay {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) (hb : s ≤ 2) :
    s^2*ray u R e s ≤ 5/2 := by
  have hh := ray_shape hu hc he
  have hi := (exterior_energy hu hc he).1
  have hj := quartic_floor hh hi le_rfl hs (hh.1 s hs).1 le_rfl
  have hk : quarticBlock (ray u R e) 1 s ≤ extFourth (ray u R e) :=
    setIntegral_mono_set hi (Eventually.of_forall (fun t => by dsimp; positivity))
      (Eventually.of_forall fun _ hx => hx.1)
  rw [one_pow] at hj
  exact small_bound_point hs hb (hh.1 s hs).2 (by linarith only [hj,hk,ext_strong hu hc he])

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma sqLog_continuous : Continuous (fun x : ℝ => x*(Real.log x)^2) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,zero_mul,tendsto_zero_iff_abs_tendsto_zero]
    simp only [Function.comp_def]
    have he (y : ℝ) : |y*(Real.log y)^2| =
        4*(Real.sqrt |y| * Real.log (Real.sqrt |y|))^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.log y)),mul_pow,Real.sq_sqrt (abs_nonneg _),
        Real.log_sqrt (abs_nonneg _),Real.log_abs]
      ring
    simp_rw [he]
    have hc : Continuous (fun y : ℝ => 4*(Real.sqrt |y| * Real.log (Real.sqrt |y|))^2) :=
      continuous_const.mul ((Real.continuous_mul_log.comp continuous_abs.sqrt).pow 2)
    simpa using hc.tendsto 0
  · exact continuousAt_id.mul ((Real.continuousAt_log hx).pow 2)

lemma sqPrim_cont {x : ℝ} (hx : 0 ≤ x) : ContinuousAt sqPrim x := by
  have hl : ContinuousAt (fun y : ℝ => Real.log (y+1)) x :=
    (continuousAt_id.add continuousAt_const).log (by change x+1 ≠ 0; positivity)
  have hg : ContinuousAt (fun y : ℝ => (y-1)*Real.log (y-1)) x :=
    (Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).continuousAt
  have hd : ContinuousAt (fun y : ℝ => (y-1)*(Real.log (y-1))^2) x :=
    (sqLog_continuous.comp (continuous_id.sub continuous_const)).continuousAt
  have h₁ : ContinuousAt (fun y => (y-1)*sqLog y) x := by
    have eq : (fun y => (y-1)*sqLog y) =
        (fun y => (y-1)*Real.log (y+1)-(y-1)*Real.log (y-1)) := by
      funext y; rw [sqLog,mul_sub]
    rw [eq]
    exact ((continuousAt_id.sub continuousAt_const).mul hl).sub hg
  have h₂ : ContinuousAt (fun y => (y-1)*(sqLog y)^2) x := by
    have eq : (fun y => (y-1)*(sqLog y)^2) =
        (fun y => (y-1)*(Real.log (y+1))^2 - 2*((y-1)*Real.log (y-1))*Real.log (y+1)
          +(y-1)*(Real.log (y-1))^2) := by
      funext y; unfold sqLog; ring
    rw [eq]
    exact (((continuousAt_id.sub continuousAt_const).mul (hl.pow 2)).sub
      ((continuousAt_const.mul hg).mul hl)).add hd
  have eq : sqPrim = fun y =>
      ((y^2+y+1)*((y-1)*(sqLog y)^2)+2*(y+3)*((y-1)*sqLog y)+4*y+4-4*(max (1-y) 0)^2)/3 := by
    funext y; unfold sqPrim; ring
  rw [eq]
  have hc : ContinuousAt (fun y : ℝ => y^2+y+1) x := by fun_prop
  have hf : ContinuousAt (fun y : ℝ => 2*(y+3)) x := by fun_prop
  have hm : ContinuousAt (fun y : ℝ => 4*(max (1-y) 0)^2) x := by fun_prop
  exact (((((hc.mul h₂).add (hf.mul h₁)).add (continuousAt_const.mul continuousAt_id)).add
    continuousAt_const).sub hm).div_const _

lemma sqPrim_zero : sqPrim 0 = 0 := by norm_num [sqPrim,sqLog]

lemma sqCut_deriv {x : ℝ} (hn : x ≠ 1) :
    HasDerivAt (fun y : ℝ => (max (1-y) 0)^2) (-2*max (1-x) 0) x := by
  rcases hn.lt_or_gt with h|h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun y => (1-y)^2)
    · convert (((hasDerivAt_id' x).const_sub 1).pow 2) using 1
      norm_num
    · filter_upwards [gt_mem_nhds h] with y hy
      rw [max_eq_left (sub_nonneg.mpr hy.le)]
  · rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_right (sub_nonpos.mpr hy.le),zero_pow (by decide : (2:ℕ) ≠ 0)]

set_option maxHeartbeats 600000 in
lemma sqPrim_deriv {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) : HasDerivAt sqPrim (sqRate x) x := by
  have h₀ := hasDerivAt_id' x
  have hL : HasDerivAt sqLog (1/(x+1)-1/(x-1)) x :=
    ((h₀.add_const 1).log (by positivity)).sub ((h₀.sub_const 1).log (sub_ne_zero.mpr hn))
  have h₁ := ((h₀.pow 3).sub_const 1).mul (hL.pow 2)
  have h₂ := (((h₀.sub_const 1).const_mul 2).mul (h₀.add_const 3)).mul hL
  have hd := (((((h₁.add h₂).add (h₀.const_mul 4)).add_const 4).sub
    ((sqCut_deriv hn).const_mul 4)).div_const 3)
  convert hd using 1
  · rfl
  · have hx' := sub_ne_zero.mpr hn
    dsimp only [sqRate,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply]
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

def sqShell (t s : ℝ) := -sqPrim (t/s)/t
def sqBill (t s : ℝ) := sqRate (t/s)/s^2

lemma sqShell_cont {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : ContinuousAt (sqShell t) s :=
  ((sqPrim_cont (div_pos ht hs).le).comp (continuousAt_const.div continuousAt_id hs.ne')).neg.div_const _

lemma sqShell_limit (t : ℝ) : Tendsto (sqShell t) atTop (𝓝 0) := by
  have hz : Tendsto (fun s : ℝ => t/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hf := ((sqPrim_cont (le_refl 0)).tendsto.comp hz).neg.div_const t
  rw [sqPrim_zero,neg_zero,zero_div] at hf
  exact hf

lemma sqShell_deriv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hn : s ≠ t) :
    HasDerivAt (sqShell t) (sqBill t s) s := by
  have hq : t/s ≠ 1 := fun h => hn ((div_eq_one_iff_eq hs.ne').mp h).symm
  have hf := ((sqPrim_deriv (div_pos ht hs) hq).comp s
    ((hasDerivAt_const s t).div (hasDerivAt_id' s) hs.ne')).neg.div_const t
  convert hf using 1
  · rfl
  · dsimp only [sqBill]
    field_simp
    ring

lemma sqBill_bound {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hn : s ≠ t) :
    (t^2*K t s/s^2)^2/s^2 ≤ sqBill t s := by
  have hq : t/s ≠ 1 := fun h => hn ((div_eq_one_iff_eq hs.ne').mp h).symm
  have he : t^2*K t s/s^2 = K 1 (t/s) := by
    unfold K
    rw [show t/s+1 = (t+s)/s by field_simp,show t/s-1 = (t-s)/s by field_simp,
      abs_div,abs_of_pos hs,div_div_div_cancel_right₀ hs.ne',abs_sub_comm t s,add_comm t s]
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (sqRate_major (div_pos ht hs) hq) (sq_nonneg s)

lemma sqBill_nn {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hn : s ≠ t) : 0 ≤ sqBill t s :=
  (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans (sqBill_bound ht hs hn)

lemma sqBill_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (sqBill t) (Ioi t) ∧ (∫ s in Ioi t, sqBill t s) = -sqShell t t := by
  have hc : ContinuousWithinAt (sqShell t) (Ici t) t := (sqShell_cont ht ht).continuousWithinAt
  have hd : ∀ s ∈ Ioi t, HasDerivAt (sqShell t) (sqBill t s) s :=
    fun _ hs => sqShell_deriv ht (ht.trans hs) (mem_Ioi.mp hs).ne'
  have hn : ∀ s ∈ Ioi t, 0 ≤ sqBill t s :=
    fun _ hs => sqBill_nn ht (ht.trans hs) (mem_Ioi.mp hs).ne'
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn (sqShell_limit t),
    (integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn (sqShell_limit t)).trans (zero_sub _)⟩

lemma sqBill_head {t : ℝ} (ht : 1 < t) :
    IntegrableOn (sqBill t) (Ioc 1 t) ∧
      (∫ s in Ioc 1 t, sqBill t s) = sqShell t t-sqShell t 1 := by
  have hp := zero_lt_one.trans ht
  have hc : ContinuousOn (sqShell t) (Icc 1 t) := fun _ hs =>
    (sqShell_cont hp (zero_lt_one.trans_le hs.1)).continuousWithinAt
  have hd : ∀ s ∈ Ioo 1 t, HasDerivAt (sqShell t) (sqBill t s) s :=
    fun _ hs => sqShell_deriv hp (zero_lt_one.trans hs.1) hs.2.ne
  have hn : ∀ s ∈ Ioo 1 t, 0 ≤ sqBill t s :=
    fun _ hs => sqBill_nn hp (zero_lt_one.trans hs.1) hs.2.ne
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le ht.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 hi)

lemma sqBill_total {t : ℝ} (ht : 1 < t) :
    IntegrableOn (sqBill t) (Ioi 1) ∧ (∫ s in Ioi 1, sqBill t s) ≤ 4+4/t := by
  have hp := zero_lt_one.trans ht
  obtain ⟨hi,he⟩ := sqBill_head ht
  obtain ⟨hj,hf⟩ := sqBill_tail hp
  have hd : Disjoint (Ioc 1 t) (Ioi t) :=
    disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,setIntegral_union hd measurableSet_Ioi hi hj,he,hf]
  refine ⟨hi.union hj,?_⟩
  rw [show sqShell t 1 = -(sqPrim t/t) by rw [sqShell,div_one,neg_div]]
  linarith only [div_le_div_of_nonneg_right (sqPrim_ceiling ht) hp.le,
    show (4*t+4)/t = 4+4/t by field_simp]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma sq_young {a t s D y : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hn : s ≠ t)
    (hD : 0 ≤ D) (hy : s^2*y ≤ D) :
    a*t^2*(K t s*y^3) ≤ D*(4*a^2*(s^2*y^4)+(1/16)*sqBill t s) := by
  let Z := t^2*K t s/s^2
  have hZ : 0 ≤ Z := div_nonneg (mul_nonneg (sq_nonneg _) (K_nonneg072 ht hs.le))
    (sq_nonneg s)
  have h₂ := sqBill_bound ht hs hn
  have hr := sq_nonneg (8*a*s*y^2-Z/s)
  rw [sub_sq,div_pow (Z:ℝ)] at hr
  have he : 2*(8*a*s*y^2)*(Z/s) = 16*a*Z*y^2 := by field_simp; ring
  rw [he] at hr
  have hb : a*Z*y^2 ≤ 4*a^2*(s^2*y^4)+(1/16)*sqBill t s := by
    change Z^2/s^2 ≤ sqBill t s at h₂
    linarith only [hr,h₂]
  calc
    _ = (s^2*y)*(a*Z*y^2) := by unfold Z; field_simp
    _ ≤ _ := mul_le_mul hy hb (mul_nonneg (mul_nonneg ha.le hZ) (sq_nonneg _)) hD

theorem sq_young_total {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h)
    (hi : IntegrableOn (fun s => s^2*(h s)^4) (Ioi 1))
    (hE : (R/Real.pi)^2*extFourth h ≤ 1/10) {D t : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s, 1 ≤ s → s^2*h s ≤ D) (ht : 2 ≤ t) :
    R/Real.pi*t^2*exterior h t ≤ D*(31/40) := by
  have ht' : 1 < t := by linarith
  have hp := zero_lt_one.trans ht'
  have ha := div_pos hR Real.pi_pos
  obtain ⟨hj,hb⟩ := sqBill_total ht'
  have hi₁ := (hm.2 t ht'.le).1.const_mul (R/Real.pi*t^2)
  have hi₂ := hi.const_mul (4*(R/Real.pi)^2)
  have hi₃ := hj.const_mul (1/16:ℝ)
  have hx := (hi₂.add hi₃).const_mul D
  have he := integral_mono_ae hi₁ hx (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne t)]
      with s hs hn
    exact sq_young ha hp (zero_lt_one.trans hs) hn hD (hf s (le_of_lt hs)))
  simp only [Pi.add_apply,integral_const_mul,integral_add hi₂ hi₃] at he
  have h₀ : 4/t ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold extFourth at hE
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hD
  linarith only [hb,hE,h₀]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma upper_decay_step {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s, 1 ≤ s → s^2*ray u R e s ≤ D) {t : ℝ} (ht : 2 ≤ t) :
    t^2*ray u R e t ≤ 11/20 + D*(31/40) := by
  have hm := cap_model hu hc he
  have h₁ := sq_young_total hc.1 hm (exterior_energy hu hc he).1
    (energy_scaled hu hc he) hD hf ht
  have h₂ := mul_le_mul_of_nonneg_left (scaled_core_upper ht) (div_pos hc.1 Real.pi_pos).le
  have h₃ := (cap_radius_interval hu hc).2
  rw [(hm.2 t (by linarith)).2]
  linarith only [h₁,h₂,h₃]

theorem cap_upper_decay {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) :
    s^2*ray u R e s ≤ 5/2 := by
  let F (t : ℝ) := t^2*ray u R e t
  let A := F '' Ici 1
  let M := sSup A
  have hb : BddAbove A := by
    obtain ⟨B,_,hB⟩ := cap_slow_tail hu hc he
    refine ⟨max (5/2) B,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t 2 with h|h
    · exact (cap_small_decay hu hc he ht h).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      have hp := zero_lt_two.trans_le h
      have ht' := (le_abs_self _).trans (hB t h)
      exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos hp 2)).mp ht')
  have hA : F s ∈ A := mem_image_of_mem F hs
  have hf (t : ℝ) (ht : 1 ≤ t) : F t ≤ M := le_csSup hb (mem_image_of_mem F ht)
  apply (le_csSup hb hA).trans
  change M ≤ 5/2
  by_contra! hM
  have h0 : 0 ≤ M := by linarith
  have hmax : M ≤ max (5/2) (11/20 + M*(31/40)) := by
    apply csSup_le ⟨F s,hA⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t 2 with h|h
    · exact (cap_small_decay hu hc he ht h).trans (le_max_left _ _)
    · exact (upper_decay_step hu hc he h0 hf h).trans (le_max_right _ _)
  exact not_lt_of_ge hmax (max_lt hM (by linarith))

theorem cap_cube_decay {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b : ℝ} (hb : 1 ≤ b) :
    cubeTail (ray u R e) b ≤ 25/(8*b^5) := by
  have hb' := zero_lt_one.trans_le hb
  apply le_trans (cube_decay (ray_shape hu hc he) (extCube_int hu hc he) (D:=5/2) hb ?_)
  · exact le_of_eq (by field_simp; ring)
  intro s hs
  rw [le_div_iff₀ (pow_pos (hb'.trans hs) 2),mul_comm]
  exact cap_upper_decay hu hc he (hb.trans hs.le)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma sqRate_at {x : ℝ} (hx : 1 < x) :
    sqRate x = (K 1 x)^2 + (4*(K 1 x - 2)/(x+1))/3 := by
  rw [K_logdiff zero_lt_one (zero_le_one.trans hx.le) hx.ne', div_one, mul_pow, sqRate,
    max_eq_right (sub_nonpos.mpr hx.le), mul_zero, add_zero]
  rfl

lemma sqRate_decreasing : AntitoneOn sqRate (Ioi 1) := by
  intro x hx y hy hxy
  have h := K1_anti hx hy hxy
  have hk := K1_lower hy
  have hp := zero_lt_one.trans (mem_Ioi.mp hx)
  rw [sqRate_at hx, sqRate_at hy]
  exact add_le_add (pow_le_pow_left₀ (zero_le_two.trans hk) h _)
    (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h 2) (show (0:ℝ) ≤ 4 by norm_num))
        (show 0 ≤ y+1 by linarith)).trans (div_le_div_of_nonneg_left
          (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sub_nonneg.mpr (hk.trans h)))
          (by positivity) (show x+1 ≤ y+1 by linarith)))
      (show (0:ℝ) ≤ 3 by norm_num))

lemma sqPrim_tangent {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    sqPrim y ≤ sqPrim x + sqRate x * (y-x) := by
  have hs {a b : ℝ} (ha : 1 < a) (hab : a < b) : ∃ c ∈ Ioo a b,
      sqRate c * (b-a) = sqPrim b - sqPrim a := by
    obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope sqPrim sqRate hab
      (fun z hz => (sqPrim_cont (zero_le_one.trans (ha.le.trans hz.1))).continuousWithinAt)
      (fun z hz => sqPrim_deriv (zero_lt_one.trans (ha.trans hz.1)) (ha.trans hz.1).ne')
    exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp h⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,he⟩ := hs hx h
    have hle := sqRate_decreasing hx (hx.trans hc.1) hc.1.le
    linarith only [he, mul_le_mul_of_nonneg_right hle (sub_pos.mpr h).le]
  · simp [h]
  · obtain ⟨c,hc,he⟩ := hs hy h
    have hle := sqRate_decreasing (hy.trans hc.1) hx hc.2.le
    linarith only [he, mul_le_mul_of_nonneg_right hle (sub_pos.mpr h).le]

lemma log_11_3 : (1299:ℝ)/1000 ≤ sqLog (7/4) ∧ sqLog (7/4) ≤ 13/10 := by
  have h := log_ratio_bound zero_le_one (show (1:ℝ) < 23 by norm_num)
  have heq : sqLog (7/4) = 2 * Real.log 2 - Real.log ((23+1)/(23-1)) := by
    rw [sqLog_gt (by norm_num), show ((7:ℝ)/4+1)/(7/4-1) = 2^2/((23+1)/(23-1)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [heq]
  constructor <;> linarith only [h.1,h.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma sqRate_anchor :
    sqPrim (7/4) ≤ sqRate (7/4) * (7/4) ∧ sqRate (7/4) ≤ 16/3 := by
  obtain ⟨ha,hb⟩ := log_11_3
  have hz : 0 ≤ sqLog (7/4) := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num) ha 2
  have h₂ := pow_le_pow_left₀ hz hb 2
  unfold sqPrim sqRate
  rw [max_eq_right (show (1:ℝ)-7/4 ≤ 0 by norm_num)]
  rw [show ((7:ℝ)/4 + 1) = 11 / 4 by norm_num, div_div_eq_mul_div _ (11:ℝ) 4]
  constructor <;> linarith only [ha,hb,h₁,h₂]

lemma sqPrim_sharp {x : ℝ} (hx : 1 < x) : sqPrim x ≤ (16/3)*x := by
  have ht := sqPrim_tangent (show (1:ℝ) < 7/4 by norm_num) hx
  have hp := mul_le_mul_of_nonneg_right sqRate_anchor.2 (zero_le_one.trans hx.le)
  linarith only [sqRate_anchor.1,hp,ht]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma sqBill_sharp {t : ℝ} (ht : 1 < t) :
    IntegrableOn (sqBill t) (Ioi 1) ∧ (∫ s in Ioi 1, sqBill t s) ≤ 16/3 := by
  have hp := zero_lt_one.trans ht
  obtain ⟨hi,he⟩ := sqBill_head ht
  obtain ⟨hj,hf⟩ := sqBill_tail hp
  have hd : Disjoint (Ioc 1 t) (Ioi t) :=
    disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,setIntegral_union hd measurableSet_Ioi hi hj,he,hf]
  refine ⟨hi.union hj,?_⟩
  rw [show sqShell t 1 = -(sqPrim t/t) by rw [sqShell,div_one,neg_div]]
  linarith only [(div_le_iff₀ hp).mpr (sqPrim_sharp ht)]

lemma kernel_square_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    t^2*K t s = s^2*K 1 (t/s) := by
  unfold K
  rw [show t/s+1 = (t+s)/s by field_simp,show t/s-1 = (t-s)/s by field_simp,
    abs_div,abs_of_pos hs,div_div_div_cancel_right₀ hs.ne',abs_sub_comm t s,add_comm t s]
  field_simp

lemma core_square_decreasing : AntitoneOn (fun t => t^2*core t) (Ioi 1) := by
  intro x hx y hy hxy
  have h₁ := zero_lt_one.trans (mem_Ioi.mp hx)
  have h₂ := zero_lt_one.trans (mem_Ioi.mp hy)
  have hi := (K_Ioc_int h₁ (le_refl 0) zero_le_one).const_mul (x^2)
  have hj := (K_Ioc_int h₂ (le_refl 0) zero_le_one).const_mul (y^2)
  dsimp only [core]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_mono_on hj hi measurableSet_Ioc
  intro s hs
  rw [kernel_square_eq h₁ hs.1, kernel_square_eq h₂ hs.1]
  exact mul_le_mul_of_nonneg_left (K1_anti ((one_lt_div hs.1).mpr (hs.2.trans_lt hx))
    ((one_lt_div hs.1).mpr (hs.2.trans_lt hy))
    (div_le_div_of_nonneg_right hxy hs.1.le)) (sq_nonneg _)

lemma log_nine_lower : (219:ℝ)/100 ≤ Real.log 9 := by
  have h := (log_ratio_bound zero_le_one (show (1:ℝ)<17 by norm_num)).1
  rw [show (9:ℝ)=2^3*((17+1)/(17-1)) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  linarith only [h, Real.log_two_gt_d9]

lemma scaled_core_sharp {t : ℝ} (ht : 5/4 ≤ t) : t^2*core t ≤ 4/5 := by
  have hx : (1:ℝ)<5/4 := by norm_num
  apply (core_square_decreasing hx (hx.trans_le ht) ht).trans
  dsimp only
  rw [core_eq (by norm_num),ballK_log (by norm_num) zero_le_one,
    show ((1:ℝ)+5/4)/|1-5/4| = 9 by norm_num,
    show ((1:ℝ)^2-(5/4)^2)/(2*(5/4)) = -9/40 by norm_num]
  linarith only [log_nine_lower]

lemma sq_young_sharp {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h)
    (hi : IntegrableOn (fun s => s^2*(h s)^4) (Ioi 1))
    {D t : ℝ} (hD : 0 ≤ D) (hf : ∀ s, 1 ≤ s → s^2*h s ≤ D) (ht : 1 < t) :
    R/Real.pi*t^2*exterior h t ≤ D*(4*(R/Real.pi)^2*extFourth h + 1/3) := by
  have hp := zero_lt_one.trans ht
  have ha := div_pos hR Real.pi_pos
  obtain ⟨hj,hb⟩ := sqBill_sharp ht
  have hi₁ := (hm.2 t ht.le).1.const_mul (R/Real.pi*t^2)
  have hi₂ := hi.const_mul (4*(R/Real.pi)^2)
  have hi₃ := hj.const_mul (1/16:ℝ)
  have hx := (hi₂.add hi₃).const_mul D
  have he := integral_mono_ae hi₁ hx (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne t)]
      with s hs hn
    exact sq_young ha hp (zero_lt_one.trans hs) hn hD (hf s (le_of_lt hs)))
  simp only [Pi.add_apply,integral_const_mul,integral_add hi₂ hi₃] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith only [hb])) hD)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma scaled_load_bound {a E : ℝ} (ha : 353/625 < a)
    (hE : (1 + 3*E)*a^3 ≤ 216/625) :
    4*a^2*E ≤ 4/3*(216/353-a^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
  linarith only [ha,hE]

lemma sharp_barrier {a E M : ℝ} (ha : 353/625 < a)
    (hE : (1 + 3*E)*a^3 ≤ 216/625) (hM : 5/3 < M) :
    (4/5)*a + M * (4*a^2*E + 1/3) < M := by
  have hh := scaled_load_bound ha hE
  have ht : (4/5)*a + (5/3)*(4*a^2*E + 1/3) < 5/3 := by
    linarith only [ha,hh,sq_nonneg (a-353/625)]
  have hq : 4*a^2*E + 1/3 < 1 := by linarith only [ha,ht]
  linarith only [ht,mul_pos (sub_pos.mpr hM) (sub_pos.mpr hq)]

lemma sharp_step {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s, 1 ≤ s → s^2*ray u R e s ≤ D) {t : ℝ} (ht : 5/4 ≤ t) :
    t^2*ray u R e t ≤ (4/5)*(R/Real.pi) +
      D*(4*(R/Real.pi)^2*extFourth (ray u R e) + 1/3) := by
  have hm := cap_model hu hc he
  have ht' : 1 < t := by linarith
  have h₁ := sq_young_sharp hc.1 hm (exterior_energy hu hc he).1 hD hf ht'
  have h₂ := mul_le_mul_of_nonneg_left (scaled_core_sharp ht) (div_pos hc.1 Real.pi_pos).le
  rw [(hm.2 t ht'.le).2]
  linarith only [h₁,h₂]

theorem cap_upper_decay_sharp {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) :
    s^2*ray u R e s ≤ 5/3 := by
  let F (t : ℝ) := t^2*ray u R e t
  let A := F '' Ici 1
  let M := sSup A
  have hb : BddAbove A := by
    refine ⟨5/2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact cap_upper_decay hu hc he ht
  have hA : F s ∈ A := mem_image_of_mem F hs
  have hf (t : ℝ) (ht : 1 ≤ t) : F t ≤ M := le_csSup hb (mem_image_of_mem F ht)
  apply (le_csSup hb hA).trans
  change M ≤ 5/3
  by_contra! hM
  have h0 : 0 ≤ M := by linarith
  let c := (4/5)*(R/Real.pi) + M*(4*(R/Real.pi)^2*extFourth (ray u R e) + 1/3)
  have hmax : M ≤ max (5/3) c := by
    apply csSup_le ⟨F s,hA⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t (5/4) with h|h
    · apply le_trans _ (le_max_left _ _)
      exact (mul_le_of_le_one_right (sq_nonneg _) ((ray_shape hu hc he).1 t ht).2).trans
        ((pow_le_pow_left₀ (zero_le_one.trans ht) h 2).trans (by norm_num))
    · exact (sharp_step hu hc he h0 hf h).trans (le_max_right _ _)
  have hE : (1+3*extFourth (ray u R e))*(R/Real.pi)^3 ≤ 216/625 :=
    load_scaled_strong hu hc he
  exact not_lt_of_ge hmax (max_lt hM (sharp_barrier (cap_radius_interval hu hc).1 hE hM))

theorem cap_cube_decay_sharp {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b : ℝ} (hb : 1 ≤ b) :
    cubeTail (ray u R e) b ≤ 25/(27*b^5) := by
  have hb' := zero_lt_one.trans_le hb
  apply le_trans (cube_decay (ray_shape hu hc he) (extCube_int hu hc he) (D:=5/3) hb ?_)
  · exact le_of_eq (by field_simp; ring)
  intro s hs
  rw [le_div_iff₀ (pow_pos (hb'.trans hs) 2),mul_comm]
  exact cap_upper_decay_sharp hu hc he (hb.trans hs.le)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


/-- Difference of potentials of a ball of variable radius, measured at contact and t. -/
def dropK (t b : ℝ) := ballK 1 b - ballK t b
def credit (h : ℝ → ℝ) (t b : ℝ) :=
  dropK t b * (h b)^3 - ∫ s in Ioi b, bandWork h t 1 s

lemma dropK_nonneg {t b : ℝ} (ht : 1 ≤ t) (hb : 1 ≤ b) : 0 ≤ dropK t b :=
  sub_nonneg.mpr (ballK_anti (zero_le_one.trans hb) zero_lt_one ht)

lemma shape_cube {h : ℝ → ℝ} (hh : shape h) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (h b)^3 ≤ (h a)^3 :=
  pow_le_pow_left₀ (hh.1 b (ha.trans hab)).1 (hh.2 ha (ha.trans hab) hab) _

/-- Clamp the unique sign change to [a,b]. Against a decreasing density, replacing the
density by its value at that clamped point can only increase the signed integral. -/
lemma dropK_clamped {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t a b : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ m ∈ Icc a b, (∫ s in Ioc a b, bandWork h t 1 s) ≤
      (dropK t a - dropK t b)*(h m)^3 := by
  obtain ⟨c,hc⟩ := exists_cross (h:=fun _ => 1) ht zero_le_one le_rfl
  let m := max a (min c b)
  have ham : a ≤ m := le_max_left _ _
  have hmb : m ≤ b := max_le hab (min_le_right _ _)
  have hp := zero_lt_one.trans ht
  have ha0 := zero_le_one.trans ha
  refine ⟨m,⟨ham,hmb⟩,?_⟩
  have he : (∫ s in Ioc a b, L (fun _ => 1) t s) = dropK t a - dropK t b := by
    rw [L_Ioc_eq _ hp ha0 hab]
    unfold dropK ballL
    ring
  rw [← he, ← integral_mul_const]
  apply integral_mono_ae (band_cell_int hm ht.le 1 ha)
    ((L_Ioc_int (fun _ => 1) hp ha0 hab).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne c),
      ae_restrict_of_ae (volume.ae_ne t)] with s hs hsc hst
  rcases hsc.lt_or_gt with h|h
  · have hsm : s ≤ m := le_max_of_le_right (le_min h.le hs.2)
    exact mul_le_mul_of_nonpos_left (shape_cube hh (ha.trans hs.1.le) hsm)
      (hc.2.2.1 s (ha.trans_lt hs.1) h)
  · have hms : m ≤ s := max_le hs.1.le ((min_le_left _ _).trans h.le)
    exact mul_le_mul_of_nonneg_left (shape_cube hh (ha.trans ham) hms) (hc.2.2.2 s h hst)

lemma dropK_cell {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t a b d : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hda : d ≤ dropK t a) (hdb : d ≤ dropK t b) :
    (∫ s in Ioc a b, bandWork h t 1 s) ≤
      dropK t a * (h a)^3 - dropK t b * (h b)^3 - d * ((h a)^3 - (h b)^3) := by
  obtain ⟨m,hm',he⟩ := dropK_clamped hm hh ht ha hab
  have h₁ := mul_nonneg (sub_nonneg.mpr hda)
    (sub_nonneg.mpr (shape_cube hh ha hm'.1))
  have h₂ := mul_nonneg (sub_nonneg.mpr hdb)
    (sub_nonneg.mpr (shape_cube hh (ha.trans hm'.1) hm'.2))
  linarith only [he,h₁,h₂]

lemma credit_step {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t a b d : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hda : d ≤ dropK t a) (hdb : d ≤ dropK t b) :
    d * ((h a)^3 - (h b)^3) + credit h t b ≤ credit h t a := by
  have hi := (band_int hm ht.le 1).mono_set (Ioi_subset_Ioi ha)
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k
  unfold credit
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hab))]
  linarith only [dropK_cell hm hh ht ha hab hda hdb]

lemma credit_nonneg {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h)
    {t a : ℝ} (ht : 1 < t) (ha : 1 ≤ a) : 0 ≤ credit h t a := by
  have hi := (band_int hm ht.le 1).mono_set (Ioi_subset_Ioi ha)
  have he : (⋃ b : ℝ, Ioc a b) = Ioi a := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).elim fun _ h => h.1,
      fun hx => mem_iUnion.mpr ⟨x,hx,le_rfl⟩⟩
  have hi' : IntegrableOn (bandWork h t 1) (⋃ b : ℝ, Ioc a b) := he.symm ▸ hi
  have hlim := tendsto_setIntegral_of_monotone (s:=fun b : ℝ => Ioc a b)
    (fun _ => measurableSet_Ioc) (fun _ _ h => Ioc_subset_Ioc_right h) hi'
  rw [he] at hlim
  apply sub_nonneg.mpr
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop a] with b hb
  have hn := dropK_nonneg ht.le (ha.trans hb)
  have h₁ := dropK_cell hm hh ht ha hb (dropK_nonneg ht.le ha) hn
  have h₂ := mul_nonneg hn (pow_nonneg (hh.1 _ (ha.trans hb)).1 3)
  linarith only [h₁,h₂]

lemma credit_exact {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t : ℝ} (ht : 1 < t) :
    h t = 1 - (R/Real.pi) * credit h t 1 := by
  rw [credit,dropK,ballK_diag,hm.1,one_pow,mul_one]
  rw [band_identity hm ht.le 1]
  ring

theorem contact_envelope {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h) (hh : shape h)
    {t b : ℝ} (ht : 1 < t) (hb : 1 ≤ b) :
    h t ≤ 1 - (R/Real.pi) * (min (dropK t 1) (dropK t b) * (1-(h b)^3)) := by
  have hs := credit_step hm hh ht le_rfl hb (min_le_left _ _) (min_le_right _ _)
  rw [hm.1, one_pow] at hs
  rw [credit_exact hm ht]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (credit_nonneg hm hh ht hb)).trans hs)
    (div_pos hR Real.pi_pos).le) _

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def pressureG (s : ℝ) := s^2 * ballK s 1

lemma pressureK_swap (s t : ℝ) : t^2 * K t s = s^2 * K s t := by
  by_cases ht : t = 0
  · simp [ht,K]
  by_cases hs : s = 0
  · simp [hs,K]
  unfold K
  rw [abs_sub_comm t s,add_comm t s]
  field_simp

lemma pressureK_inner (h : ℝ → ℝ) {s : ℝ} (hs : 1 < s) :
    (∫ t in Ioc (0:ℝ) 1, t^2 * (K t s * (h s)^3)) = pressureG s * (h s)^3 := by
  simp_rw [← mul_assoc ( _ ^ 2) (K _ s), pressureK_swap]
  rw [integral_mul_const,integral_const_mul,K_ball_set (zero_lt_one.trans hs) le_rfl zero_le_one,
    ballK_zero,sub_zero,pressureG]

lemma pressureT_int : IntegrableOn (fun t : ℝ => t^2) (Ioc 0 1) :=
  (show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma pressureK_cross {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    let h := ray u R e
    IntegrableOn (fun t => t^2 * exterior h t) (Ioc (0:ℝ) 1) ∧
    IntegrableOn (fun s => pressureG s * (h s)^3) (Ioi (1:ℝ)) ∧
    (∫ t in Ioc (0:ℝ) 1, t^2 * exterior h t) =
      ∫ s in Ioi (1:ℝ), pressureG s * (h s)^3 := by
  intro h
  have hm : Measurable h := (ray_contD hu R e).measurable
  let F := fun t s : ℝ => t^2 * (K t s * (h s)^3)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (1:ℝ)))) := by
    apply (pressureT_int.mul_prod (model_all hu hc he zero_lt_one).1).mono'
    · apply Measurable.aestronglyMeasurable
      unfold F Function.uncurry K
      fun_prop
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
      obtain ⟨ht,hs⟩ := hp
      have hh : 0 ≤ (h p.2)^3 := pow_nonneg (pot_nonneg _ _) _
      have hk := K_nonneg072 ht.1 (zero_le_one.trans hs.le)
      dsimp only [Function.uncurry,F]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hk hh))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (interior_K ht.1 ht.2 hs) hh) (sq_nonneg _)
  have hleft (t : ℝ) : (∫ s in Ioi (1:ℝ), F t s) = t^2 * exterior h t :=
    integral_const_mul _ _
  have hright : (fun s => ∫ t in Ioc (0:ℝ) 1, F t s) =ᵐ[volume.restrict (Ioi (1:ℝ))]
      (fun s => pressureG s * (h s)^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact pressureK_inner h hs
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall hleft),
    hi.integral_prod_right.congr hright,?_⟩
  exact (integral_congr_ae (Eventually.of_forall hleft)).symm.trans
    ((integral_integral_swap hi).trans (integral_congr_ae hright))

theorem pressureG_exact {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    let h := ray u R e
    let a := R/Real.pi
    3+extFourth h = 4*a+8*a*(∫ s in Ioi (1:ℝ), pressureG s * (h s)^3) := by
  intro h a
  obtain ⟨hi,_,heq⟩ := pressureK_cross hu hc he
  have h₁ := pressure_kernel_int.const_mul a
  have h₂ := pressureT_int.const_mul (a-1)
  have h₃ := hi.const_mul a
  have h₄ : IntegrableOn (fun t : ℝ => a*(t^2*(ballK t 1-1))+(a-1)*t^2) (Ioc 0 1) :=
    h₁.add h₂
  have hp : radialLoad h/24 = a*(1/6)+(a-1)*((1^3-0^3)/3) +
      a*(∫ s in Ioi (1:ℝ), pressureG s * (h s)^3) := by
    rw [show radialLoad h/24 = _ from pressure_mass_id hu hc he,← heq,
      ← pressure_kernel_mass,← square_mass (zero_le_one : (0:ℝ) ≤ 1),
      ← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add h₁ h₂,← integral_add h₄ h₃]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [pressureRay,max_eq_left (sub_nonneg.mpr (core_pressure_nonneg hc he ht.1 ht.2)),
      (model_all hu hc he ht.1).2]
    dsimp only [a]
    ring
  unfold radialLoad at hp
  unfold extFourth
  linarith only [hp]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def pGap (s : ℝ) := 31/100 + (9/50)*K 1 s - pressureG s

def pAux (x : ℝ) := Real.log (1+x) - Real.log (1-x) -
    (2*x*(1-31/100*x^2))/(1-16/25*x^2)
def pRate (x : ℝ) := 2*x^2*(1/100-197/2500*x^2+124/625*x^4) /
    ((1+x)*(1-x)*(1-16/25*x^2)^2)

lemma pAux_deriv {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt pAux (pRate x) x := by
  have h₀ := hx.1
  have hm := sub_pos.mpr hx.2
  have hp : 0 < 1+x := by positivity
  have hd : 0 < 1-16/25*x^2 := by nlinarith [mul_nonneg h₀ hm.le]
  have i := hasDerivAt_id' x
  have h := (((i.const_add 1).log hp.ne').sub ((i.const_sub 1).log hm.ne')).sub
    (((i.const_mul 2).mul (((i.pow 2).const_mul (31/100)).const_sub 1)).div
      (((i.pow 2).const_mul (16/25)).const_sub 1) hd.ne')
  convert h using 1
  · rfl
  · simp only [pRate, Pi.pow_apply, Pi.mul_apply]
    generalize hdx : 1-16/25*x^2 = d at hd ⊢
    field_simp
    subst d
    ring

lemma pAux_nonneg {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ pAux x := by
  have hm : MonotoneOn pAux (Ico (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=pRate) (convex_Ico 0 1)
      (fun _ hy => (pAux_deriv hy).continuousAt.continuousWithinAt)
      (fun _ hy => (pAux_deriv (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hq : 0 ≤ 1/100-197/2500*y^2+124/625*y^4 := by
      nlinarith only [sq_nonneg (y^2-197/992)]
    have h₀ := (interior_subset hy).1
    have h₁ := sub_pos.mpr (interior_subset hy).2
    unfold pRate
    positivity
  simpa [pAux] using hm (left_mem_Ico.mpr zero_lt_one) hx hx.1

lemma pGap_formula {s : ℝ} (hs : 1 < s) :
    pGap s = (s^2/2-8/25)*s*Real.log ((s+1)/(s-1))-s^2+31/100 := by
  have hp := zero_lt_one.trans hs
  rw [pGap,pressureG,ballK_log hp zero_le_one,K,abs_sub_comm 1 s,
    abs_of_pos (sub_pos.mpr hs),add_comm 1 s]
  field_simp
  ring

lemma pGap_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ pGap s := by
  have hp := zero_lt_one.trans hs
  have hx : 1/s ∈ Ico (0:ℝ) 1 := ⟨by positivity,(div_lt_one hp).mpr hs⟩
  have h := pAux_nonneg hx
  rw [pAux,← Real.log_div (by positivity) (sub_pos.mpr hx.2).ne',
    show (1+1/s)/(1-1/s) = (s+1)/(s-1) by
      rw [show 1+1/s=(s+1)/s by field_simp,show 1-1/s=(s-1)/s by field_simp,
        div_div_div_cancel_right₀ hp.ne']] at h
  have hd : 0 < 1-16/25*(1/s)^2 := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2.le)]
  have h' := (div_le_iff₀ hd).mp (sub_nonneg.mp h)
  rw [pGap_formula hs]
  field_simp at h'
  linarith only [h']

def pPrim (s : ℝ) := ((s^2-7/25)/4)*(ballK 1 s-s) - s^3/4 + 6*s/25

lemma pPrim_deriv {s : ℝ} (hs : 1 < s) : HasDerivAt pPrim (pGap s) s := by
  have i := hasDerivAt_id' s
  have h := (((((i.pow 2).sub_const (7/25)).div_const 4).mul
    ((ballK_deriv zero_lt_one (zero_le_one.trans hs.le) hs.ne').sub i)).sub
      ((i.pow 3).div_const 4)).add ((i.const_mul 6).div_const 25)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.sub_apply]
    rw [pGap_formula hs,ballK_log zero_lt_one (zero_le_one.trans hs.le),K,
      abs_of_pos (sub_pos.mpr hs)]
    ring

lemma pGap_mass {b : ℝ} (hb : 1 ≤ b) : IntegrableOn pGap (Ioc 1 b) ∧
    (∫ s in Ioc 1 b, pGap s) = pPrim b + 1/100 := by
  have hc : ContinuousOn pPrim (Icc 1 b) := by
    have hc := ballK_cont 1
    unfold pPrim
    fun_prop
  have hd : ∀ s ∈ Ioo 1 b, HasDerivAt pPrim (pGap s) s := fun _ hs => pPrim_deriv hs.1
  have hn : ∀ s ∈ Ioo 1 b, 0 ≤ pGap s := fun _ hs => pGap_nonneg hs.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 hi)]
  norm_num [pPrim,ballK_diag]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def pWhole (h : ℝ → ℝ) := ∫ s in Ioi (1:ℝ), pGap s * (h s)^3
def pPart (h : ℝ → ℝ) (b : ℝ) := ∫ s in Ioc 1 b, pGap s * (h s)^3

lemma pWhole_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    let h := ray u R e
    IntegrableOn (fun s => pGap s * (h s)^3) (Ioi (1:ℝ)) ∧
    pWhole h = (31/100)*extCube h + (9/50)*exterior h 1 -
      ∫ s in Ioi (1:ℝ), pressureG s * (h s)^3 := by
  intro h
  have h₁ := (extCube_int hu hc he).const_mul (31/100:ℝ)
  have h₂ := (model_all hu hc he zero_lt_one).1.const_mul (9/50:ℝ)
  have h₃ := (pressureK_cross hu hc he).2.1
  have hi := (h₁.add h₂).sub h₃
  have eqn (s : ℝ) : pGap s * (h s)^3 =
      (31/100)*(h s)^3+(9/50)*(K 1 s * (h s)^3) - pressureG s * (h s)^3 := by
    unfold pGap
    ring
  unfold pWhole extCube exterior
  simp_rw [eqn]
  refine ⟨hi,?_⟩
  have h₄ : IntegrableOn (fun s => (31/100)*(h s)^3+(9/50)*(K 1 s * (h s)^3))
      (Ioi (1:ℝ)) := h₁.add h₂
  rw [integral_sub h₄ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul]

lemma pPart_le {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (b : ℝ) : pPart (ray u R e) b ≤ pWhole (ray u R e) := by
  apply setIntegral_mono_set (pWhole_int hu hc he).1 _
    (show Ioc 1 b ≤ᵐ[(volume : Measure ℝ)] Ioi 1 from
      Eventually.of_forall (fun _ hs => hs.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (pGap_nonneg hs) (pow_nonneg (pot_nonneg _ _) _)

lemma pPart_one (h : ℝ → ℝ) : pPart h 1 = 0 := by simp [pPart]

lemma pPrim_one : pPrim 1 = -1/100 := by norm_num [pPrim,ballK_diag]

lemma pPart_step {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {a b m : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hm : 0 ≤ m)
    (hmb : m ≤ ray u R e b) : pPart (ray u R e) a + (pPrim b-pPrim a)*m^3 ≤
      pPart (ray u R e) b := by
  let h := ray u R e
  have hi := (pWhole_int hu hc he).1
  have hi₁ := hi.mono_set (Ioc_subset_Ioi_self : Ioc 1 a ⊆ Ioi 1)
  have hi₂ := hi.mono_set ((Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a).trans (Ioi_subset_Ioi ha))
  have hd : Disjoint (Ioc 1 a) (Ioc a b) :=
    disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k.1
  have hi₃ := (pGap_mass ha).1
  have hi₄ := (pGap_mass (ha.trans hab)).1.mono_set (Ioc_subset_Ioc_left ha)
  have heq : pPrim b-pPrim a = ∫ s in Ioc a b, pGap s := by
    have h₁ := (pGap_mass ha).2
    have h₂ := (pGap_mass (ha.trans hab)).2
    rw [← Ioc_union_Ioc_eq_Ioc ha hab,setIntegral_union hd measurableSet_Ioc hi₃ hi₄] at h₂
    linarith only [h₁,h₂]
  unfold pPart
  rw [← Ioc_union_Ioc_eq_Ioc ha hab,setIntegral_union hd measurableSet_Ioc hi₁ hi₂,heq,
    ← integral_mul_const]
  apply add_le_add le_rfl
  apply setIntegral_mono_on (hi₄.mul_const _) hi₂ measurableSet_Ioc
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (pGap_nonneg (ha.trans_lt hs.1))
  apply pow_le_pow_left₀ hm
  exact hmb.trans ((ray_shape hu hc he).2 (ha.trans hs.1.le) (ha.trans hab) hs.2)

theorem pressure_dual_constraint {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    let h := ray u R e
    let a := R/Real.pi
    39/25 ≤ (64/25-8*pWhole h)*a + (93/50*a)^4/15 := by
  intro h a
  have h₁ := pressureG_exact hu hc he
  have h₂ := (pWhole_int hu hc he).2
  have h₃ := contact_eq hu hc he
  have h₄ := extCube_young hu hc he (93/80*a)
  have h₅ := congrArg (fun z => a*z) h₂
  dsimp only [a,h] at *
  linarith only [h₁,h₃,h₄,h₅]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


def pressureDrop (b : ℝ) :=
  (b-1)*(1+(1+(b^2-1)/(2*b))*Real.log ((b+1)/(b-1)))

lemma pressureDrop_formula {b : ℝ} (hb : 1 < b) :
    pressureDrop b = ballK 1 b - ballK b 1 - (b-1)*K b 1 := by
  have hp := zero_lt_one.trans hb
  rw [pressureDrop,ballK_log zero_lt_one hp.le,ballK_log hp zero_le_one,K,
    abs_sub_comm 1 b,abs_of_pos (sub_pos.mpr hb),add_comm 1 b]
  field_simp
  ring

lemma pressureDrop_bound {b c : ℝ} (hb : 1 < b) (hc : 1 ≤ c) (hcb : c ≤ b) :
    -pressureDrop b ≤ bandBall b 1 c := by
  have hp := zero_lt_one.trans hb
  have h₁ : (c-1)*K b 1 ≤ ballK b c - ballK b 1 := by
    rw [← K_ball_set hp zero_le_one hc,← max_eq_left (sub_nonneg.mpr hc)]
    rw [← Real.volume_real_Ioc,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrableOn_const (by simp [Real.volume_Ioc])) (K_Ioc_int hp zero_le_one hc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne b)] with s hs hn
    exact K_peak_left zero_lt_one hs.1.le (lt_of_le_of_ne (hs.2.trans hcb) hn)
  have h₂ : (b-c)*K b 1 ≤ ballK 1 b - ballK 1 c := by
    rw [← K_ball_set zero_lt_one (zero_le_one.trans hc) hcb,
      ← max_eq_left (sub_nonneg.mpr hcb),← Real.volume_real_Ioc,← smul_eq_mul,
      ← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      (K_Ioc_int zero_lt_one (zero_le_one.trans hc) hcb) measurableSet_Ioc
    intro s hs
    apply le_trans _ (K1_anti (hc.trans_lt hs.1) hb hs.2)
    have h := pressureK_swap b 1
    rw [one_pow,one_mul] at h
    rw [h]
    exact le_mul_of_one_le_left (K_nonneg072 hp zero_le_one) (by nlinarith)
  rw [pressureDrop_formula hb,bandBall]
  linarith only [h₁,h₂]

theorem pressureDrop_floor {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {b : ℝ} (hb : 1 < b) :
    1 - R/Real.pi * pressureDrop b ≤ ray u R e b := by
  obtain ⟨c,h₁,h₂,h₃⟩ := cap_free_lower hu hc he hb zero_le_one le_rfl
  have h := mul_le_mul_of_nonneg_left (pressureDrop_bound hb h₁ h₂)
    (div_pos hc.1 Real.pi_pos).le
  linarith only [h,h₃]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


lemma pDyadic {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000)
    {b d m : ℝ} (hb : 1 < b) (hd : 0 ≤ d) (hdrop : pressureDrop b ≤ d)
    (hm : m ≤ 1-(591/1000)*d) : m ≤ ray u R e b := by
  have h₁ := pressureDrop_floor hu hc he hb
  have h₂ := mul_le_mul_of_nonneg_left hdrop (div_pos hc.1 Real.pi_pos).le
  have h₃ := mul_le_mul_of_nonneg_right ha hd
  linarith only [hm,h₁,h₂,h₃]

lemma pDyadic_pair {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000)
    {b c m : ℝ} (hb : 1 < b) (hm : m ≤ 1)
    (hd : pressureDrop b ≤ (1-m)*1000/591)
    (hp : c ≤ pPrim b+1/100) : m ≤ ray u R e b ∧ c ≤ pPrim b+1/100 :=
  ⟨pDyadic hu hc he ha hb (by have := sub_nonneg.mpr hm; positivity) hd
    (by linarith only),hp⟩


lemma pCell8 {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000) :
    969/1000 ≤ ray u R e (257/255) ∧ 398/100000 ≤ pPrim (257/255)+1/100 := by
  have hl : Real.log (((257/255:ℝ)+1)/(257/255-1)) = 8*Real.log 2 := by
    rw [show ((257/255:ℝ)+1)/(257/255-1) = 2^(8:ℕ) by norm_num,Real.log_pow]
    norm_num
  refine pDyadic_pair hu hc he ha (by norm_num) (by norm_num) ?_ ?_
  · rw [pressureDrop,hl]
    linarith only [Real.log_two_lt_d9]
  · rw [pPrim,ballK_log zero_lt_one (by norm_num),abs_of_pos (by norm_num),hl]
    linarith only [Real.log_two_gt_d9]

lemma pCell6 {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000) :
    900/1000 ≤ ray u R e (65/63) ∧ 935/100000 ≤ pPrim (65/63)+1/100 := by
  have hl : Real.log (((65/63:ℝ)+1)/(65/63-1)) = 6*Real.log 2 := by
    rw [show ((65/63:ℝ)+1)/(65/63-1) = 2^(6:ℕ) by norm_num,Real.log_pow]
    norm_num
  refine pDyadic_pair hu hc he ha (by norm_num) (by norm_num) ?_ ?_
  · rw [pressureDrop,hl]
    linarith only [Real.log_two_lt_d9]
  · rw [pPrim,ballK_log zero_lt_one (by norm_num),abs_of_pos (by norm_num),hl]
    linarith only [Real.log_two_gt_d9]

lemma pCell5 {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000) :
    821/1000 ≤ ray u R e (33/31) ∧ 1313/100000 ≤ pPrim (33/31)+1/100 := by
  have hl : Real.log (((33/31:ℝ)+1)/(33/31-1)) = 5*Real.log 2 := by
    rw [show ((33/31:ℝ)+1)/(33/31-1) = 2^(5:ℕ) by norm_num,Real.log_pow]
    norm_num
  refine pDyadic_pair hu hc he ha (by norm_num) (by norm_num) ?_ ?_
  · rw [pressureDrop,hl]
    linarith only [Real.log_two_lt_d9]
  · rw [pPrim,ballK_log zero_lt_one (by norm_num),abs_of_pos (by norm_num),hl]
    linarith only [Real.log_two_gt_d9]

lemma pCell4 {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000) :
    675/1000 ≤ ray u R e (17/15) ∧ 1709/100000 ≤ pPrim (17/15)+1/100 := by
  have hl : Real.log (((17/15:ℝ)+1)/(17/15-1)) = 4*Real.log 2 := by
    rw [show ((17/15:ℝ)+1)/(17/15-1) = 2^(4:ℕ) by norm_num,Real.log_pow]
    norm_num
  refine pDyadic_pair hu hc he ha (by norm_num) (by norm_num) ?_ ?_
  · rw [pressureDrop,hl]
    linarith only [Real.log_two_lt_d9]
  · rw [pPrim,ballK_log zero_lt_one (by norm_num),abs_of_pos (by norm_num),hl]
    linarith only [Real.log_two_gt_d9]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section


theorem pWhole_floor {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (ha : R/Real.pi ≤ 591/1000) :
    27/2500 ≤ pWhole (ray u R e) := by
  obtain ⟨hm8,hc8⟩ := pCell8 hu hc he ha
  have hs8 := pPart_step hu hc he (a:=1) (by norm_num) (by norm_num)
    (by norm_num) hm8
  obtain ⟨hm6,hc6⟩ := pCell6 hu hc he ha
  have hs6 := pPart_step hu hc he (a:=257/255) (by norm_num) (by norm_num)
    (by norm_num) hm6
  obtain ⟨hm5,hc5⟩ := pCell5 hu hc he ha
  have hs5 := pPart_step hu hc he (a:=65/63) (by norm_num) (by norm_num)
    (by norm_num) hm5
  obtain ⟨hm4,hc4⟩ := pCell4 hu hc he ha
  have hs4 := pPart_step hu hc he (a:=33/31) (by norm_num) (by norm_num)
    (by norm_num) hm4
  rw [pPart_one,pPrim_one] at hs8
  linarith only [hs8,hc8,hs6,hc6,hs5,hc5,hs4,hc4,pPart_le hu hc he (17/15)]

theorem radius_lower_sharp {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    591/1000 < R/Real.pi := by
  by_contra! ha
  obtain ⟨e,he⟩ := unit_exists
  have hp := div_pos hc.1 Real.pi_pos
  have h₁ := pressure_dual_constraint hu hc he
  have h₂ := mul_le_mul_of_nonneg_right (pWhole_floor hu hc he ha) hp.le
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 93/50*(R/Real.pi) by positivity)
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 93/50)) 4
  dsimp only at h₁
  linarith only [h₁,h₂,h₃,ha]

end
end Scout072
end
end

end TF075Prior
