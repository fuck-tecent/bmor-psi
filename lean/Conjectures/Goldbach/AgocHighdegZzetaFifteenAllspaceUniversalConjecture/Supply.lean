import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Ready
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Mid
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Strip

/- Adapted from @zhengjieji, Seven, 19 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- SignalSupply
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection
variable {m n : ℕ} {t K₀ C C' c A : ℝ} {z : O} {r : ℚ}

def Good (t : ℝ) : Prop :=
  ∃ r : ℚ, |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den:ℝ)^2 ∧ scaleLength r.den = t^100

theorem ready_all (hm : 0 < m) (hz : z ≠ 0) (hc : 0 < c) (ha : 1 ≤ A) :
    ∀ᶠ t : ℝ in atTop, ∀ i j : Fin 5, i ≠ j → Ready m (z*direction i j) t c A := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ h => (h hij).elim)
  exact (ready_eventually hm (mul_ne_zero hz (positions_units realPeriod period_equation i j hij).ne_zero)
    hc ha).mono fun _ hh _ => hh

theorem singleton_table (m : ℕ) (ht : 1 ≤ log t) :
    Table m t 1 ({()} : Finset Unit) (fun _ _ => 1) := by
  refine ⟨by rw [card_singleton,Nat.cast_one,high_log]; linarith,
    fun _ _ _ _ => by simp,?_⟩
  intro d hd
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,rankSize]
  linarith only [Nat.cast_nonneg (α := ℝ) (baseBox m t).card]

lemma lowMax_small (ht : 0 < t) (hl : 1 ≤ log t) : lowMax t ≤ t^5 := by
  have hh : log t ≤ t := by linarith only [log_le_sub_one_of_pos ht]
  have hn := hl.trans hh
  have hs : sqrt (log t) ≤ t := sqrt_le_iff.mpr ⟨ht.le, hh.trans (le_self_pow₀ hn (by decide))⟩
  exact (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hl) hh 2) hs
    (sqrt_nonneg _) (sq_nonneg _)).trans
    ((pow_succ t 2).symm.le.trans (pow_le_pow_right₀ hn (by decide)))

structure Range (m : ℕ) (t K₀ C C' : ℝ) : Prop where
  pos : 0 < t
  log_one : 1 ≤ Real.log t
  low : ∀ v, K₀ ≤ v → v ≤ t^5 → LowBand t v C m
  high : ∀ v, t^5 ≤ v → v*highWidth t^40 ≤ t^100 → HighBand t v C'
  scale : HighScale t 1 1

theorem range_exists (hm : 0 < m) :
    ∃ K₀ C C' : ℝ, 1 ≤ K₀ ∧ ∀ᶠ t in atTop, Range m t K₀ C C' := by
  obtain ⟨B,K,hB,hK,hb⟩ := lowBand_eventually hm
  obtain ⟨D,hD,hd⟩ := highBand_eventually
  refine ⟨K,B,D,hK,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hb,hd,highScale_eventually 1 1] with t ht hl h₁ h₂ h₃
  exact ⟨ht,hl,h₁,h₂,h₃⟩

variable (a : Range m t K₀ C C') (h : Good t)
include a h

set_option maxRecDepth 4096 in
theorem Range.tables (hn : 0 < n) {R : ℕ} (hR : (R:ℝ) ≤ log (t^100))
    (hready : ∀ i j : Fin 5, i ≠ j → Ready m (z*direction i j) t c A) :
    SlideSupply n c t (exp (-C)/64) K₀ m z R A := by
  obtain ⟨r,hr,ht⟩ := h
  intro v hv hv' i j hij α s u hs hu hV
  have w : Table m t A s u := ⟨(Nat.cast_le.mpr hs).trans hR,hu,hV⟩
  exact (a.low v hv (hv'.trans (lowMax_small a.pos a.log_one))).slide (hready i j hij) w hr ht hn

set_option maxRecDepth 4096 in
theorem Range.middle (hn : 0 < n)
    (hready : ∀ i j : Fin 5, i ≠ j → Ready m (z*direction i j) t c 1) :
    MidSupply n c t (exp (-C)/64) (exp (-C')/64) K₀ m z := by
  obtain ⟨r,hr,ht⟩ := h
  intro v hv hv' i j hij
  have w := singleton_table m a.log_one
  rw [midGain]
  split
  · exact (a.low v hv (by assumption)).slide (hready i j hij) w hr ht hn
  · exact (a.high v (le_of_not_ge (by assumption)) hv').slide (hready i j hij) w hr ht a.scale hn

omit a h in
set_option maxRecDepth 4096 in
theorem good_late {P : ℝ → Prop} (hp : ∀ᶠ t in atTop, P t) : ∃ t, Good t ∧ P t := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hp
  obtain ⟨n,hn⟩ := exists_nat_gt (B^100)
  obtain ⟨u,hu,ha⟩ := large_den logRatio_irrational n
  have hh : B^100 ≤ scaleLength u.den :=
    hn.le.trans ((Nat.cast_le.mpr hu.le).trans (scaleLength_ge u.pos))
  let x := (scaleLength u.den) ^ ((1:ℝ)/100)
  have hs : 0 ≤ scaleLength u.den := (by positivity : 0 ≤ B^100).trans hh
  have he : x^100 = scaleLength u.den := by
    unfold x
    rw [← rpow_mul_natCast hs]
    norm_num
  refine ⟨x,⟨u,ha,he.symm⟩,hB _ ?_⟩
  exact le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (rpow_nonneg hs _)
    (hh.trans_eq he.symm)

end Aux
end
end Fifteen
end

-- StripUnits
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

namespace Strip
variable {m : ℕ} {t h L : ℝ} {r : ℚ}

def blockC := 100 * unitStripC
def rowSize (m : ℕ) (L h : ℝ) := blockC*h*L/(m:ℝ)^2
def nearSize (m : ℕ) (L h : ℝ) := blockC*exp (-h)*L/(m:ℝ)^2
def cellSize (m : ℕ) (h : ℝ) := blockC*h^2/(m:ℝ)^2

lemma blockC_pos : 0 < blockC := mul_pos (by norm_num) unitStripC_pos

structure Length (m : ℕ) (L h : ℝ) : Prop where
  step : 0 < m
  large : 8 ≤ h
  upper : h ≤ L
  small : exp (-h) ≤ 1/2
  broad : ∃ d : ℚ, |logBeta / logAlpha - (d:ℝ)| < 1/(d.den:ℝ)^2 ∧
    (m:ℝ) ≤ d.den*h ∧ (m:ℝ)*d.den ≤ h
  narrow : ∃ r : ℚ, |logBeta / logAlpha - (r:ℝ)| < 1/(r.den:ℝ)^2 ∧
    (m:ℝ) ≤ r.den*(8*exp (-h)) ∧ (m:ℝ)*r.den ≤ 3*L

set_option maxRecDepth 4096 in
lemma scale_den (ht : 0 < t) (hr : scaleLength r.den = t^100) :
    (r.den:ℝ) = t^98 := by
  have h₁ := scaleLength_div r.pos
  rw [hr,← Real.rpow_natCast_mul ht.le,show (↑(100:ℕ):ℝ)*(1/50) = 2 by norm_num,
    Real.rpow_two] at h₁
  have h₂ : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  apply mul_right_cancel₀ (show t^2 ≠ 0 by positivity)
  rw [mul_comm (r.den:ℝ),← (div_eq_iff h₂.ne').mp h₁]
  ring

set_option maxRecDepth 4096 in
lemma length_late (hm : 0 < m) :
    ∀ᶠ t in atTop, Good t → Length m (t^100) (log t) := by
  obtain ⟨d,hd,hd'⟩ := large_den logRatio_irrational m
  filter_upwards [eventually_ge_atTop (m:ℝ),eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((m:ℝ)*d.den))]
      with t ht ht' hl hd₁
  rintro ⟨r,ha,hr⟩
  have hp : 0 < t := by linarith
  have h1 : 1 ≤ t := by linarith
  refine ⟨hm,hl,(show log t ≤ t by linarith only [log_le_sub_one_of_pos hp]).trans
    (le_self_pow₀ h1 (by decide)),?_,⟨d,hd',?_,hd₁⟩,r,ha,?_,?_⟩
  · rw [exp_neg,exp_log hp,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht'
  · exact (Nat.cast_le.mpr hd.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  · rw [scale_den hp hr,exp_neg,exp_log hp,← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_right ht hp.le).trans
    rw [← sq]
    linarith only [pow_le_pow_right₀ h1 (by decide : 2 ≤ 98),sq_nonneg t]
  rw [scale_den hp hr]
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^98)).trans
  rw [← pow_succ',show 98+1 = 99 by decide]
  linarith only [pow_le_pow_right₀ h1 (by decide : 99 ≤ 100),pow_pos hp 100]

variable (d : Length m L h)
include d

lemma Length.pos : 0 < h := by linarith only [d.large]
lemma Length.lpos : 0 < L := d.pos.trans_le d.upper

lemma Length.strip (f : ℤ × ℤ → ℝ) (S : Finset (ℤ × ℤ))
    (hx : ∀ i ∈ S, f i ∈ Set.Icc (-2*L) L)
    (hf : ∀ {r : ℚ}, |logBeta / logAlpha - (r:ℝ)| < 1/(r.den:ℝ)^2 →
      ∀ W ⊆ S, ∀ a w : ℝ, 0 ≤ w → w ≤ 3*L → (∀ i ∈ W, f i ∈ Set.Icc a (a+w)) →
        (W.card:ℝ) ≤ unitStripBound m r.den w (3*L)) :
    Axis S f L h (rowSize m L h) (nearSize m L h) := by
  have hh := d.pos
  have hl := d.lpos
  have hc := blockC_pos
  have hu := unitStripC_pos
  obtain ⟨r,hr,hr₁,hr₂⟩ := d.narrow
  have h₁ : 8*exp (-h) ≤ h := by linarith only [d.small,d.large]
  refine ⟨hh,d.small,by unfold rowSize; positivity,by unfold nearSize; positivity,hx,?_,?_⟩
  · intro W hW a ha
    apply (hf hr W hW a h hh.le (by linarith only [d.upper,hl]) ha).trans
    apply (unitStripBound_dense d.step r.pos (hr₁.trans
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))) hr₂).trans
    unfold rowSize blockC
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_pos (mul_pos hu hh) hl]
  intro W hW a ha
  apply (hf hr W hW a _ (by positivity : 0 ≤ 8*exp (-h)) (by linarith only [h₁,d.upper,hl]) ha).trans
  apply (unitStripBound_dense d.step r.pos hr₁ hr₂).trans
  unfold nearSize blockC
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_pos (mul_pos hu (exp_pos (-h))) hl]

variable {S : Finset (ℤ × ℤ)}

theorem Length.first (hx : ∀ i ∈ S, cubicHeight (unitScale m i) ≤ exp L) :
    Axis S (uLog₁ m) L h (rowSize m L h) (nearSize m L h) := by
  refine d.strip _ _ (fun i hi => (cubicHeight_box (hx i hi)).1) ?_
  intro r hr W hW a w h₁ h₂ ha
  apply unitStrip_count₁ (b := -2*L) hr d.step W h₁ h₂ ha
  rw [show -2*L+3*L = L by ring]
  exact fun i hi => (cubicHeight_box (hx i (hW hi))).2

theorem Length.second (hx : ∀ i ∈ S, cubicHeight (unitScale m i) ≤ exp L) :
    Axis S (uLog₂ m) L h (rowSize m L h) (nearSize m L h) := by
  refine d.strip _ _ (fun i hi => (cubicHeight_box (hx i hi)).2) ?_
  intro r hr W hW a w h₁ h₂ ha
  refine unitStrip_count₂ (a := -2*L) hr d.step W h₁ h₂ ?_ ha
  rw [show -2*L+3*L = L by ring]
  exact fun i hi => (cubicHeight_box (hx i (hW hi))).1

theorem Length.cell (hx : ∀ i ∈ S, cubicHeight (unitScale m i) ≤ exp L) (i j : ℕ) :
    ((row (row S (label L h (uLog₁ m)) i) (label L h (uLog₂ m)) j).card:ℝ) ≤
      cellSize m h := by
  have hp := d.pos
  obtain ⟨a,ha,ha₁,ha₂⟩ := d.broad
  have hx₁ := (d.first hx).place
  have hx₂ := (d.second hx).place
  apply le_trans _ ((unitStripBound_dense d.step a.pos ha₁ ha₂).trans
    (show 4*unitStripC*h*h/(m:ℝ)^2 ≤ cellSize m h from ?_))
  · apply unitStrip_count₁ (a := base L h i) (b := base L h j) ha d.step _ hp.le le_rfl
    · exact fun u hu => label_row hp hx₁ u (mem_filter.mp hu).1
    exact label_row hp (fun u hu => hx₂ u (mem_filter.mp hu).1)
  unfold cellSize blockC
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_nonneg unitStripC_pos.le (sq_nonneg h)]

variable {Γ : Type*} [AddCommGroup Γ] {z : O} {D : ℕ}
omit d in
lemma unit_sum (m : ℕ) (z : O) (p : Multiset (ℤ × ℤ)) :
    (p.map (unitFrequency m z)).sum =
      z * (p.map (fun i => (unitScale m i:O))).sum := by
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons i p ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      unitFrequency, ih,mul_add]

omit d in
theorem preserves_second (q : O →+ Γ) (hz : z ≠ 0)
    (hq : Set.InjOn q (shortWindow S (unitFrequency m z) D)) :
    shortPreserves S (fun i => q (unitFrequency m z i)) (fun i => exp (uLog₂ m i)) D := by
  intro p n hp hn hpd hnd he
  have heq : q (p.map (unitFrequency m z)).sum = q (n.map (unitFrequency m z)).sum := by
    rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact he
  have h₀ := hq ⟨p,hp,hpd,rfl⟩ ⟨n,hn,hnd,rfl⟩ heq
  rw [unit_sum,unit_sum] at h₀
  have hh := congrArg (embedO.comp periodRotate) (mul_left_cancel₀ hz h₀)
  apply Complex.ofReal_injective
  have cast_sum (w : Multiset ℝ) : (↑w.sum:ℂ) = (w.map (fun x : ℝ => (↑x:ℂ))).sum :=
    map_multiset_sum Complex.ofRealHom w
  simpa only [map_multiset_sum,Multiset.map_map,Function.comp_def,unitScale_embedded₂,
    cast_sum] using hh

variable [Fintype Γ]

set_option maxHeartbeats 800000 in
theorem Length.tail (q : O →+ Γ) (hz : z ≠ 0)
    (hx : ∀ i ∈ S, cubicHeight (unitScale m i) ≤ exp L)
    (hq : Set.InjOn q (shortWindow S (unitFrequency m z) (slots L h).card))
    {a δ T : ℝ} {k : ℕ} (ha : 0 ≤ a) (hd : 0 < δ) (hk : 1 ≤ a*k)
    (he : rowSize m L h*nearSize m L h ≤ exp (-16*a)*δ^2)
    (hs : ((slots L h).card:ℝ)*exp (-a) ≤ a*k)
    (ht : 2*(slots L h).card*δ + k*(k*cellSize m h) < T) :
    chance (fun χ => T ≤ ‖wave (fun i => q (unitFrequency m z i)) S χ‖) ≤ exp (-3*a*k) := by
  have h₁ := d.first hx
  have h₂ := d.second hx
  have hc : 0 ≤ cellSize m h := by
    have hh := blockC_pos
    unfold cellSize
    positivity
  exact wave_bound (fun i hi => label_mem d.pos (h₁.place i hi))
    (fun i hi => label_mem d.pos (h₂.place i hi)) hd.le hc (d.cell hx) ht ha hk hs
    (h₁.event (unit_preserves q m hz S _ hq) le_rfl ha hd he hs S Subset.rfl)
    (h₂.event (preserves_second q hz hq) le_rfl ha hd he hs)

end Strip

end Aux
end
end Fifteen
end

-- StripRate
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection
namespace Strip

def cellBase : ℝ := 1 / (2 * unitIndexCost 1)^2
lemma cellBase_pos : 0 < cellBase := by
  have hp := unitIndexCost_pos (by decide : 0 < 1)
  unfold cellBase
  positivity

lemma choose_width : ∃ d : ℝ, 0 < d ∧ 8*d + 4*d^2*blockC < cellBase := by
  have hp := blockC_pos
  have hc := cellBase_pos
  let d := min 1 (cellBase / (16+8*blockC))
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₂ : d*(16+8*blockC) ≤ cellBase :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ hd.le) hp.le
  exact ⟨d,hd,by linarith only [hd₂,hc,he]⟩

def num (L h d s : ℝ) := ⌈d * sqrt s * L / h⌉₊
def minimum (m : ℕ) (L h d s : ℝ) := d*s*h*L/(m:ℝ)^2
def major : ℝ := max 256 blockC

variable {L h d s t : ℝ} {m : ℕ}

structure Rates (d L h s : ℝ) : Prop where
  pos : 0 < d
  fit : 8*d + 4*d^2*blockC < cellBase
  large : 64 ≤ h
  size : L = exp (100*h)
  cheap : major * exp (-(h/64)) ≤ d*s
  one : s ≤ 1

variable (g : Rates d L h s)
include g

lemma Rates.hpos : 0 < h := by linarith only [g.large]
lemma Rates.lpos : 0 < L := (exp_pos _).trans_eq g.size.symm

lemma Rates.floor : 256 * exp (-(h/64)) ≤ d*s :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le).trans g.cheap

lemma Rates.spos : 0 < s := pos_of_mul_pos_right
  ((mul_pos (by norm_num) (exp_pos _)).trans_le g.floor) g.pos.le

lemma Rates.root : s ≤ sqrt s := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_of_le_one_right g.spos.le g.one

lemma Rates.num_lo : d*sqrt s*L ≤ num L h d s * h :=
  (div_le_iff₀ g.hpos).mp (Nat.le_ceil _)

lemma Rates.num_one : 1 ≤ d * sqrt s * L / h := by
  have hh := g.hpos
  have hp := g.lpos
  have hu : h ≤ exp (-(h/64))*L := by
    rw [g.size,← exp_add]
    linarith only [add_one_le_exp (-(h/64)+100*h),hh]
  rw [one_le_div hh]
  apply hu.trans
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (exp_pos _).le
    (show (1:ℝ) ≤ 256 by norm_num)).trans
      (g.floor.trans (mul_le_mul_of_nonneg_left g.root g.pos.le))) hp.le

lemma Rates.num_hi : (num L h d s:ℝ)*h ≤ 2*d*sqrt s*L := by
  have hx := g.num_one
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  rw [← le_div_iff₀ g.hpos]
  unfold num
  rw [show 2*d*sqrt s*L/h = 2*(d*sqrt s*L/h) by ring]
  linarith only [hx,hu]

lemma Rates.enough : 1 ≤ (h/64) * num L h d s := by
  exact one_le_mul_of_one_le_of_one_le (by linarith only [g.large]) (g.num_one.trans (Nat.le_ceil _))

lemma Rates.pay :
    ((slots L h).card:ℝ)*exp (-(h/64)) ≤ h/64*num L h d s := by
  have hh := g.hpos
  have hp := g.lpos
  have hl : h ≤ L := by rw [g.size]; linarith only [hh,add_one_le_exp (100*h)]
  apply (mul_le_mul_of_nonneg_right (slot_count hh hl) (exp_pos _).le).trans
  have hx := g.floor.trans (mul_le_mul_of_nonneg_left g.root g.pos.le)
  have he : 4*L/h ≤ 4*L := div_le_self (by positivity) (by linarith only [g.large])
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  linarith only [g.num_lo,mul_le_mul_of_nonneg_right hx hp.le]

lemma Rates.price (m : ℕ) :
    rowSize m L h*nearSize m L h ≤ exp (-16*(h/64))*(minimum m L h d s)^2 := by
  have hp := g.hpos
  have h₁ : blockC * exp (-(h/64)) ≤ d*s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le).trans g.cheap
  have h₂ : blockC^2 * exp (-h) ≤ exp (-16*(h/64)) * (d*s)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg blockC_pos.le (exp_pos _).le) h₁ 2) (exp_pos _).le)
    rw [mul_pow, mul_left_comm _ (blockC^2),sq (exp _),← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hp])) (sq_nonneg _)
  have h₃ : h ≤ h^2 := le_self_pow₀ (by linarith only [g.large]) (by decide)
  unfold rowSize nearSize minimum
  have h₄ := mul_le_mul h₂ h₃ hp.le (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ L^2/((m:ℝ)^2)^2 by positivity)
  simp only [div_eq_mul_inv,← inv_pow] at h₅ ⊢
  linarith only [h₅]

lemma Rates.sufficient (hm : 0 < m) {J : ℝ}
    (hj : cellBase * L^2/(m:ℝ)^2 ≤ J) :
    2*(slots L h).card*minimum m L h d s +
      num L h d s*(num L h d s*cellSize m h) < s*J := by
  have ht := g.hpos
  have hl := g.lpos
  have hd := g.pos
  have hp := g.spos
  have hc := blockC_pos
  have hu : h ≤ L := by rw [g.size]; linarith only [add_one_le_exp (100*h),ht]
  have h₁ : 2*(slots L h).card*minimum m L h d s ≤ 8*d*(s*L^2/(m:ℝ)^2) := by
    unfold minimum
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (slot_count ht hu)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ d*s*h*L/(m:ℝ)^2)).trans_eq
    field_simp
    ring
  have h₂ : num L h d s*(num L h d s*cellSize m h) ≤
      4*d^2*blockC*(s*L^2/(m:ℝ)^2) := by
    have he := pow_le_pow_left₀ (by positivity) g.num_hi 2
    rw [mul_pow (2*d*sqrt s),mul_pow (2*d),sq_sqrt hp.le] at he
    unfold cellSize
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ blockC/(m:ℝ)^2 by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  apply (add_le_add h₁ h₂).trans_lt
  rw [← add_mul]
  exact (mul_lt_mul_of_pos_right g.fit (by positivity)).trans_le
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hj hp.le))

lemma Rates.decay : exp (-3*(h/64)*num L h d s) ≤ exp (-(d/64)*sqrt s*L) := by
  rw [exp_le_exp]
  have hd := g.pos
  have hp := g.lpos
  linarith only [g.num_lo,show 0 ≤ d*sqrt s*L by positivity]

omit g in
lemma major_pos : 0 < major := lt_of_lt_of_le (by norm_num : (0:ℝ)<256) (le_max_left _ _)

omit g in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
lemma late_rates (hd : 0 < d) (hf : 8*d + 4*d^2*blockC < cellBase) :
    ∀ᶠ t in atTop, ∀ s, midCut t/1000 ≤ s → s ≤ 1 → Rates d (t^100) (log t) s := by
  have ht : Tendsto (fun t : ℝ => log t / 64) atTop atTop :=
    tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 64),
    ((tendsto_exp_div_pow_atTop 400).comp ht).eventually
      (eventually_ge_atTop (1000*major*64^400/d))] with t hp hl he s hs hs'
  have h₀ : 0 < log t := by linarith
  refine ⟨hd,hf,hl,?_,?_,hs'⟩
  · rw [← high_log,exp_log (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hd.le)
  rw [midCut,highWidth,← pow_mul,show 10*40=400 by decide,exp_neg,← div_eq_mul_inv]
  change 1000*major*64^400/d ≤ exp (log t/64)/(log t/64)^400 at he
  rw [div_pow] at he
  field_simp at he
  field_simp
  linarith only [he]

omit g in
set_option maxRecDepth 4096 in
lemma rank_lower {m : ℕ} (hm : 0 < m)
    (h : t^100/(2 * unitIndexCost m) ≤ sqrt (rankSize m t)) :
    cellBase*(t^100)^2/(m:ℝ)^2 ≤ rankSize m t := by
  have hc := unitIndexCost_pos hm
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_sqrt (by unfold rankSize; positivity)] at he
  apply le_trans _ he
  have hp := unitGridConst_pos
  unfold cellBase unitIndexCost
  push_cast
  field_simp
  exact le_of_eq (by ring)

omit g in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem tail :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ᶠ t : ℝ in atTop, Good t →
      ∀ z : O, z ≠ 0 → ∀ s, midCut t/1000 ≤ s → s ≤ 1 →
      ∀ (n : ℕ) [Fintype (GridGroup n)], Set.InjOn (gridMap n)
        (shortWindow (baseBox m t) (unitFrequency m z) (slots (t^100) (log t)).card) →
      chance (fun ξ : AddChar (GridGroup n) ℂ =>
        s * rankSize m t ≤ ‖waveSum (baseBox m t) m z (fun _ => 1) ξ‖) ≤
          exp (-c*sqrt s*t^100) := by
  obtain ⟨d,hd,hf⟩ := choose_width
  refine ⟨d/64,by positivity,?_⟩
  intro m hm
  filter_upwards [late_rates hd hf,length_late hm,scaleT_card hm] with t ht hl hc h z hz s hs hs' n hn hi
  have g := ht s hs hs'
  have h₁ := hl h
  have hh := g.hpos
  have hp := g.spos
  have hw := g.lpos
  have hu : ∀ i ∈ baseBox m t, cubicHeight (unitScale m i) ≤ exp (t^100) :=
    fun i h => hc.2.2.2 i (unitSquare_sub _ _ h)
  have he := h₁.tail (gridMap n) hz hu hi (div_nonneg hh.le (by norm_num))
    (by unfold minimum; positivity : 0 < minimum m (t^100) (log t) d s)
    g.enough (g.price m) g.pay (g.sufficient hm (rank_lower hm hc.1))
  simpa only [waveSum,wave,one_mul,unitQ] using he.trans g.decay

end Strip

end Aux
end
end Fifteen
end

-- ChargeBand
section
open Finset Filter Real
open scoped Classical
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

def bandRoof (d s t : ℝ) := d * sqrt s * t^100
def bandQuota (C S : ℝ) := 16*(C+1)*S
def bandSpeed (s t : ℝ) := 4*s/lowBase t

structure ChargedBand (C d t : ℝ) : Prop where
  cap : 1 ≤ C
  pos : 0 < d
  tiny : d ≤ 1/100000
  start : 1 < t
  size : 1 ≤ d*t
  pre : exp (C+1) ≤ highStart t
  top : highStart t ≤ t
  major : 1000 * highWidth t^40 ≤ t
  average : BandAverage C (highStart t)
  small : ∃ C', HighBand t (t^5) C'

variable {C d t s : ℝ}

lemma band_cheap : ∀ᶠ t : ℝ in atTop, 1000 * highWidth t^40 ≤ t := by
  filter_upwards [eventually_gt_atTop 1,
    ((tendsto_exp_div_pow_atTop 400).comp tendsto_log_atTop).eventually
      (eventually_ge_atTop 1000)] with t ht he
  change 1000 ≤ exp (log t) / (log t)^400 at he
  rw [exp_log (zero_lt_one.trans ht),le_div_iff₀ (pow_pos (log_pos ht) _)] at he
  rw [highWidth, ← pow_mul]
  exact he

theorem chargedBand_eventually :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d, 0 < d → d ≤ 1/100000 → ∀ᶠ t in atTop, ChargedBand C d t := by
  obtain ⟨C,hC,h⟩ := band_average_top
  obtain ⟨C',_,h'⟩ := highBand_eventually
  refine ⟨C,hC,?_⟩
  intro d hd hu
  filter_upwards [h,h',band_cheap,highStart_top.eventually (eventually_ge_atTop (exp (C+1))),
    eventually_ge_atTop (1/d), eventually_gt_atTop 1, tendsto_log_atTop.eventually
      (eventually_ge_atTop 1),((tendsto_exp_div_pow_atTop 2).comp tendsto_log_atTop).eventually
      (eventually_ge_atTop 80000000000)] with t ha hb h₀ hp hs ht hl he
  have ht' := zero_lt_one.trans ht
  change 80000000000 ≤ exp (log t) / (log t)^2 at he
  rw [exp_log ht',le_div_iff₀ (by positivity)] at he
  refine ⟨hC,hd,hu,ht,?_,hp,(highStart_bounds hl).2.trans he,h₀,ha,C',hb _ le_rfl ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hs
  have hm : highWidth t ^ 40 ≤ t :=
    le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 1000)) h₀
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg ht'.le 5)).trans
    ((pow_succ t 5).symm.trans_le (pow_le_pow_right₀ ht.le (by decide)))

namespace ChargedBand
variable (h : ChargedBand C d t)
include h

lemma loglarge : 1000000 ≤ log t := by obtain ⟨_,hh⟩ := h.small; exact hh.large

lemma logone : 1 ≤ log t := by linarith only [h.loglarge]

lemma rpos : 0 < highStart t := (exp_pos _).trans_le h.pre

lemma slow (hs : midCut t/1000 ≤ s) : 1/t ≤ s := by
  have hl : 0 < log t := log_pos h.start
  have hw : 0 < highWidth t^40 := by unfold highWidth; positivity
  refine le_trans ?_ hs
  rw [midCut,← one_div,div_div,mul_comm (highWidth t ^ 40)]
  exact one_div_le_one_div_of_le (by positivity) h.major

lemma spos (hs : midCut t/1000 ≤ s) : 0 < s :=
  (one_div_pos.mpr (zero_lt_one.trans h.start)).trans_le (h.slow hs)

lemma lower (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    t^98 ≤ bandRoof d s t := by
  have ht := zero_lt_one.trans h.start
  have he : 1 ≤ sqrt s * t := (div_le_iff₀ ht).mp
    ((h.slow hs).trans (le_sqrt_of_sq_le (by nlinarith only [hu,h.spos hs])))
  have hb := one_le_mul_of_one_le_of_one_le h.size he
  refine (le_mul_of_one_le_left (pow_nonneg ht.le 98) hb).trans_eq ?_
  rw [bandRoof, show 100=98+2 by rfl,pow_add]
  ring

lemma upper (hu : s ≤ 1) : bandRoof d s t ≤ t^100/100000 := by
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_one.mpr hu) h.pos.le
  rw [bandRoof]
  refine (mul_le_mul_of_nonneg_right (hh.trans (by simpa using h.tiny :
    d * 1 ≤ 1/100000)) (pow_nonneg (zero_lt_one.trans h.start).le 100)).trans_eq ?_
  ring

lemma order (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    highStart t ≤ bandRoof d s t :=
  h.top.trans ((le_self_pow₀ h.start.le (by decide : 98 ≠ 0)).trans (h.lower hs hu))

set_option maxRecDepth 4096 in
lemma speed_base (s : ℝ) :
    bandSpeed s t * lowBase t = 4*s := by
  rw [bandSpeed,div_mul_cancel₀ _ (lowBase_pos h.start).ne']

set_option maxRecDepth 4096 in
lemma speed (hs : midCut t/1000 ≤ s) : t^55 ≤ bandSpeed s t := by
  have ht := zero_lt_one.trans h.start
  have hl : sqrt (log t) ≤ t :=
    sqrt_le_iff.mpr ⟨ht.le, by nlinarith only [log_le_sub_one_of_pos ht,h.start]⟩
  rw [bandSpeed,le_div_iff₀ (lowBase_pos h.start),lowBase,← mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.slow hs) (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
    ht.le).trans ?_
  rw [← pow_succ,← pow_succ,mul_one]
  exact (pow_le_pow_right₀ h.start.le (by decide : 57 ≤ 100)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma speed_one (hs : midCut t/1000 ≤ s) : 1 ≤ bandSpeed s t :=
  (one_le_pow₀ h.start.le).trans (h.speed hs)

set_option maxRecDepth 4096 in
lemma speed_gap (hs : midCut t/1000 ≤ s) (m : ℕ) :
    sqrt (t^100) * threshold m t (t^5) ≤ threshold m t (bandSpeed s t) := by
  have ht := zero_lt_one.trans h.start
  have hb : sqrt (t^100) = t^50 := by
    rw [show t^100 = (t^50)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [threshold,threshold,hb,← mul_assoc,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.speed hs)
    (lowBase_pos h.start).le) (Nat.cast_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma bounds (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    1 ≤ bandSum (highStart t) (bandRoof d s t) ∧
    bandSum (highStart t) (bandRoof d s t) + 1 ≤ log (t^100) := by
  have hq := abs_le.mp (h.average _ le_rfl _ (h.order hs hu))
  have hh := h.rpos.trans_le (h.order hs hu)
  rw [log_div hh.ne' h.rpos.ne'] at hq
  have hp := log_le_log (exp_pos _) h.pre
  rw [log_exp] at hp
  have ht := zero_lt_one.trans h.start
  have h₀ := log_le_log h.rpos h.top
  have h₁ := log_le_log (pow_pos ht _) (h.lower hs hu)
  rw [log_pow, Nat.cast_ofNat] at h₁
  have h₂ := log_le_log hh ((h.upper hu).trans
    (div_le_self (pow_pos ht _).le (by norm_num)))
  constructor <;> linarith only [h₀,h₁,h₂,hp,hq.1,hq.2,h.logone]

variable [∀ p : Index (highStart t) (bandRoof d s t), Fintype (residue p)]

lemma region (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    Region (t^100) (sieveB (residue (R:=highStart t) (S:=bandRoof d s t)))
      (highStart t) (bandRoof d s t) (highK t) := by
  obtain ⟨_,a⟩ := h.small
  have hl : 2000 ≤ log (t^100) := by linarith only [h.loglarge,high_log t]
  have hc : 2 * bandSum (highStart t) (bandRoof d s t) ≤ highStart t := by
    linarith only [hl,(highStart_bounds h.logone).1,(h.bounds hs hu).2]
  have h₁ := (h.bounds hs hu).1.trans (mass (R:=highStart t) (S:=bandRoof d s t)).1
  have h₂ := (band_mass_sharp hc).trans (h.bounds hs hu).2
  obtain ⟨hk,hk',hk''⟩ := highK_bounds h.logone
  refine ⟨hl,a.thin,h₁,h₂,?_,?_,hk'',le_rfl,h.order hs hu,h.upper hu⟩
  · exact Nat.cast_pos.mp (zero_lt_one.trans_le hk)
  · linarith only [h₂,hk',hl]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma gain (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    exp (-C) / 64 * (bandRoof d s t / highStart t) ≤
      gainRate (residue (R:=highStart t) (S:=bandRoof d s t)) := by
  have hq := (abs_le.mp (h.average _ le_rfl _ (h.order hs hu))).1
  have hp := div_pos (h.rpos.trans_le (h.order hs hu)) h.rpos
  rw [gainRate,sieveSaving, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← exp_log hp,← exp_add,exp_le_exp]
  exact le_trans (by linarith only [hq]) (mass (R:=highStart t) (S:=bandRoof d s t)).1

lemma quota (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) :
    4 * (∑ p : Index (highStart t) (bandRoof d s t), sieveW residue p * charge residue p) ≤
      bandQuota C (bandRoof d s t) :=
  h.average.bill (zero_le_one.trans h.cap) h.rpos (h.order hs hu)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma count_budget (hs : midCut t/1000 ≤ s) (hu : s ≤ 1) {c : ℝ}
    (hc : (40*(C+1))*d ≤ c) {M : ℕ} (hM : (M:ℝ) ≤ (t^100)^(highK t)) :
    M * exp (-c*sqrt s*t^100) ≤
      exp (-(2*(bandQuota C (bandRoof d s t) + bandRoof d s t) +
        sieveB (residue (R:=highStart t) (S:=bandRoof d s t)) + 4*bandRoof d s t)) := by
  have ht := zero_lt_one.trans h.start
  have hm : (M:ℝ) ≤ exp (highStart t) := by
    refine hM.trans ?_
    rw [← exp_log (pow_pos ht 100), ← exp_nat_mul, exp_le_exp]
    have hq := (h.region hs hu).start
    have hh := (h.region hs hu).large
    have hg : 0 ≤ (highK t:ℝ) * log (t^100) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith only [hg, hq]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hq : sieveB (residue (R:=highStart t) (S:=bandRoof d s t)) ≤ highStart t := by
    linarith only [(highStart_bounds h.logone).1,(h.region hs hu).few,(h.region hs hu).large]
  have hx := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sqrt_nonneg s) (pow_pos ht 100).le)
  have hy := mul_le_mul_of_nonneg_right h.cap
    (h.rpos.trans_le (h.order hs hu)).le
  have hz := h.order hs hu
  have hh := h.rpos.le
  unfold bandQuota bandRoof at *
  linarith only [hx,hy,hz,hq,hh]

end ChargedBand
end Aux
end
end Fifteen
end

-- ChargeWide
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection

section
variable {L R S : ℝ}
variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]
    [Fintype P] [∀ p, Nontrivial (F p)]
    {n k : ℕ} [NeZero n] [Fintype (GridGroup n)]
    (γ : ∀ p, GridGroup n →+ F p)
    {g : AddChar (GridGroup n) ℂ → ℝ}

set_option maxHeartbeats 900000 in
theorem Level.wideCertificate {T : ℝ} (hT : 0 < T)
    (hT' : 4 * (∑ p, sieveW F p * charge F p) ≤ T) (hk' : 4 * sieveB F ≤ k + 1)
    (s : Level L (sieveB F) (penaltyRate F k) R S)
    (hk : 0 < k) (hs : (k:ℝ)+1 ≤ 8*log L) (hm : 2*sieveB F ≤ k+1)
    (hl : ∀ p, R ≤ charge F p) (hu : ∀ p, charge F p ≤ S)
    (hw : ∀ p, sieveW F p ≤ 2*exp (-R))
    (hf : ∀ β, SectorEstimate F γ (fun x => 1 ≤ g x) β (feeRank L) k (log L ^ (10*k))⁻¹)
    (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, γ p (gridMap n y) = 0 → y ∈ J p)
    (hg : CMGold.geoConst K ≤ exp L)
    (hd : ∀ i x, |g x - g (x+gridStep n i)| ≤ exp L / n)
    (hrare : chance (fun x => 1/4 ≤ g x) ≤ exp (-(2*(T+S) + sieveB F + 4*S)))
    {l : ℝ} (hy : l ≤ 0) :
    ∃ U, RowCertificate F γ (chargeSet F (L/1000+S)) (fun x => rampDiag g (gainRate F) x - l)
      (penaltyRate F k) (chargedMask F γ T g) (exp (-0.1*(L/1000))^2) U := by
  have ha := s.sector hk hs (by linarith only [s.mass_le,s.large]) hm
  refine charged_ramp_certificate F γ hT hT' hk' ha s.conditions hl hu hw hf J hcop hsize hπ (exp_pos _)
    (grid_cover s.size hg) (exp_pos _).le hd (exp_pos (-4*S)).le (exp_pos _).le hrare ?_
    (s.price F (divisor_upper L) rfl) (s.variation F rfl hu) hy
  rw [← exp_add,exp_le_exp]
  linarith

end

variable {t v c R S : ℝ} {m k n : ℕ} {z : O} {α : Type} {s : Finset α}
    {u : α → ℤ × ℤ → ℂ} {r : ℚ}

variable [∀ p : Index R S, Fintype (residue p)] [∀ p : Index R S, Nontrivial (residue p)]
    (a : Ready m z t c 1) 
    (g : Region (t^100) (sieveB (residue (R := R) (S := S))) R S k)

include a g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem Ready.wideSector {v₀ : ℝ}
    (hw : (s.card:ℝ) ≤ (t^100)^k) (hpoint : ∀ d ∈ s, ∀ i ∈ baseBox m t, ‖u d i‖ ≤ 1)
    (hτ : sqrt (t^100) * threshold m t v₀ ≤ threshold m t v) [Fintype (GridGroup n)]
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : scaleLength r.den = t^100)
    (hv : 1 ≤ v₀) (hp : Paid (t^100) (threshold m t v₀) k)
    (hj : ∀ p : Index R S, principalGrid n ≤ ideal p)
    (hi : Set.InjOn (gridMap n)
      (testSet m z (2*sampleOrder (t^100) k) (wideBox m t)))
    (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate residue (slideMap ideal hj)
      (fun x => 1 ≤ tableSignal (baseBox m t) m z s u (threshold m t v) x)
      β (feeRank (t^100)) k (log (t^100)^(10*k))⁻¹ := by
  have he : angleGap R = angleRad R ^ 2 := by
    rw [angleGap,angleRad,sq,← exp_add]
    congr 1
    ring
  refine signal_wide residue (slideMap ideal hj) ideal (fun _ _ h => coprime h) norm_lower
    (slide_zero hj) hr a.moments ht a.index a.unit (unitSquare_sub _ _)
    (fun _ hb _ hi => unitSquare_add hb hi) le_rfl a.cubic (exp_pos _).le a.house g.sample
    (g.moment_room rfl) (hi.mono Set.subset_union_left) (hi.mono Set.subset_union_right)
    (g.scale a.count a.gain (a.thresh hv) hp) g.moment_cover g.level.mass
    (by positivity : 0 ≤ 2*exp (-R)) tiny g.gap_price (exp_pos _)
    he g.gap_small g.radius_small (Nat.lt_succ_self _) (g.angle_price (g.units a.count))
    (low_price_paid a.total) (top_price_paid a.count) a.weight hpoint ?_ ?_ hτ β
  · intro d hd
    have he := sum_le_sum (s := baseBox m t) fun i hi => pow_le_one₀ (norm_nonneg _) (hpoint d hd i hi)
      (n:=2)
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    change (∑ i ∈ baseBox m t, ‖u d i‖^2) ≤ 3 * (baseBox m t).card / 2
    linarith only [he, Nat.cast_nonneg (α:=ℝ) (baseBox m t).card]
  simpa only [one_pow,mul_one] using hw.trans
    (pow_le_pow_right₀ (by linarith only [g.big] : 1 ≤ t^100) (by omega : k ≤ 100*k))



end Aux
end
end Fifteen
end

-- ChargeGrid
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace ConeSelection

def WideSlideInput (n : ℕ) (c t r v : ℝ) (m : ℕ) (z' : O)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ) : Prop :=
  ∃ (N : ℕ) (_ : Fintype (Γ N)) (P : Type) (_ : Fintype P)
    (J : P → Ideal O) (_ : ∀ p, Fintype (O ⧸ J p)) (_ : ∀ p, Nontrivial (O ⧸ J p))
    (hj : ∀ p, principalGrid N ≤ J p) (R₁ : ℝ) (f : AddChar (Γ N) ℂ → ℝ) (k : ℕ) (T : ℝ),
      principalGrid N ≤ principalGrid n ∧ n ≤ N ∧
      (∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8) ∧
      Pairwise (Function.onFun IsCoprime J) ∧ R₁ ≤ 0.01 * slideBudget t ∧
      sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t ∧
      0 < sieveB (fun p => O ⧸ J p) ∧ gainRate (fun p => O ⧸ J p) ≤ t^100 ∧
      r ≤ gainRate (fun p => O ⧸ J p) ∧
      (∀ ξ ∈ tableEvent N z' m (scaleT t) s u (2*(v * lowBase t)), 2 ≤ f ξ) ∧
      ∀ y ≤ (0:ℝ), ∃ U, RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (chargedMask (fun p => O ⧸ J p) (slideMap J hj) T f)
        (exp (-0.1 * slideBudget t)^2) U

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

variable (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) {n : ℕ} [Fintype (Γ n)]
    {N : ℕ} [Fintype (Γ N)] {P : Type*} [Fintype P] (J : P → Ideal O)
    [∀ p, Fintype (O ⧸ J p)] [∀ p, Nontrivial (O ⧸ J p)]
    (hj : ∀ p, principalGrid N ≤ J p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem wide_slide_grid (hn : g.n ≤ n) (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hl : principalGrid N ≤ principalGrid n)
    (hN : n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)
    {v : ℝ} (hv : 1 ≤ v) (i j j₀ : Fin 5) {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ)
    (hu : ∀ r ∈ s, ∑ w ∈ unitSquare m (scaleT t), ‖u r w‖^2 ≤ 3 * (unitSquare m (scaleT t)).card / 2)
    (f : AddChar (Γ N) ℂ → ℝ)
    (hf : ∀ ξ ∈ tableEvent N (z * direction i j) m (scaleT t) s u (2*(v * lowBase t)), 2 ≤ f ξ)
    (k : ℕ) (T : ℝ) (hcert : ∀ y ≤ (0:ℝ), ∃ U,
      RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (chargedMask (fun p => O ⧸ J p) (slideMap J hj) T f)
        (exp (-0.1 * slideBudget t)^2) U) :
    gainRate (fun p => O ⧸ J p) *
      fiberWeight (q.slideSource n j₀)
        (tableEvent n (z * direction i j) m (scaleT t) s u (4*v*lowBase t)) ≤
      4 * totalMass (q.F n) := by
  let A := slideBudget t
  let F := fun p => O ⧸ J p
  have hA : 1000000 ≤ A := ht.budget
  have hA₀ : 0 ≤ A := by linarith
  have h₀ : gridSide δ (scaleT t) + 2*slideScale A < n := by
    refine Nat.cast_lt (α:=ℝ) |>.mp ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact lt_of_le_of_lt (by gcongr; exact ht.room) (g.lo.trans_le (Nat.cast_le.mpr hn))
  have hN' : slideScale A < N := by omega
  have hd := (slide_control_floor hA).1
  have hr₀ := (gainRate_pos F).le
  have hM := q.slide_room (n:=n) hA hr₀ (hr.trans ht.large) (ht.price q)
    ht.centers ht.scale he he'
  have hq : ∀ I ∈ chargeSet F (A+R₁), ∀ I' ∈ chargeSet F (A+R₁),
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^8 := by
    intro I hi I' hi'
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (union_volume F hA₀ hR hi hi').trans_lt (slide_crt_size hA).1
  have hL : ((realLabels F (chargeSet F (A+R₁))).card:ℝ) * exp (-4*A) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (labels_bound F hA₀ hR hb) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  have hw := slide_window_bound ht.pos ht.loglarge ht.large hv
  rw [mul_assoc 4 v]
  exact q.slide_final hl J hj h₀ hN' hc hJ hcop hd (slide_control_floor hA).2.1
    (slide_control hA ht.geo) hq (exp_pos _).le (slide_crt_size hA).2 hL hr₀
    (exp_pos _) (exp_le_one_iff.mpr (by unfold A; linarith [ht.budget])) hM _ _ _
    (ramp_lower f hr₀) (penaltyRate_pos F hb₀ k).le (charged_fixed F (slideMap J hj) T f)
    (fun y hy => hcert y hy.2) j₀ _ _ (ramp_upper f hr₀ hf)
    (slide_table hl hN' hd ((exp_pos _).trans_le hw) (slide_window_cost hA hw)
      m (scaleT t) _ (ht.labels i j) s u hu _)

def widePhase (m : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) (w : ℤ × ℤ) :=
  (-χ) (unitQ (gridMap n) m z w)

lemma widePhase_norm (m : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) (w : ℤ × ℤ) :
    ‖widePhase m z χ w‖ = 1 := AddChar.norm_apply _ _

lemma widePhase_energy (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ∑ w ∈ unitSquare m T, ‖widePhase m z χ w‖^2 ≤ 3*(unitSquare m T).card/2 := by
  simp only [widePhase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m T).card]

omit [Fintype (Γ n)] [Fintype (Γ N)] in
lemma widePhase_sum (hl : principalGrid N ≤ principalGrid n)
    (m : ℕ) (z : O) (s : Finset (ℤ × ℤ)) (χ : AddChar (Γ n) ℂ) (ξ : AddChar (Γ N) ℂ) :
    waveSum s m z (widePhase m z χ) ξ =
      waveSum s m z (fun _ => 1) (ξ - χ.compAddMonoidHom (gridDown hl)) := by
  apply sum_congr rfl
  intro i _
  rw [widePhase,one_mul,sub_eq_add_neg,AddChar.add_apply,mul_comm]
  rfl

def wideEvent (m T : ℕ) (z : O) (i j : Fin 5) (W : Finset (AddChar (Γ n) ℂ)) (a : ℝ) :=
  univ.filter fun ξ => ∃ χ ∈ W,
    a ≤ ‖edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m T) (ξ-χ) i j‖

lemma widePhase_event (hm : 0 < m) (T : ℕ) (z : O) (i j : Fin 5)
    (W : Finset (AddChar (Γ n) ℂ)) (a : ℝ) :
    tableEvent n (z * direction i j) m T W (widePhase m (z * direction i j)) a =
      wideEvent m T z i j W a := by
  ext ξ
  simp only [wideEvent,mem_filter,mem_univ,true_and,tableEvent,
    edge_label_norm _ _ _ (unitPoolEquiv hm T)]
  apply exists_congr
  intro χ
  apply and_congr_right
  intro _
  have hm' : a ≤ ‖fiberMultiplier (edgeLabels (gridMap n) z (positions realPeriod)
        (unitPoolEquiv hm T) i j) (ξ-χ)‖ ↔ ξ-χ ∈ fiberEvent
        (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j) a := by
    simp only [fiberEvent,mem_filter,mem_univ,true_and]
  rw [hm',← table_singleton hm]
  simp only [tableEvent,mem_filter,mem_univ,true_and,mem_singleton,exists_const,one_mul]
  have he : waveSum (unitSquare m T) m (z*direction i j) (widePhase m (z*direction i j) χ) ξ =
      waveSum (unitSquare m T) m (z*direction i j) (fun _ => 1) (ξ-χ) := by
    apply sum_congr rfl
    intro i _
    rw [widePhase,one_mul,sub_eq_add_neg,AddChar.add_apply,mul_comm]
  simp only [waveSum,one_mul] at he
  rw [he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
lemma widePhase_grid (hn : g.n ≤ n) (ht : SlideReady m z δ t)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 ≤ c)
    (hm : 0 < m) (i j j₀ : Fin 5) (W : Finset (AddChar (Γ n) ℂ)) {r v : ℝ}
    (hv : 1 ≤ v) (hs : WideSlideInput n c t r v m (z * direction i j) W
      (widePhase m (z*direction i j))) :
    r * fiberWeight (q.slideSource n j₀) (wideEvent m (scaleT t) z i j W (4*v*lowBase t)) ≤
      4 * totalMass (q.F n) := by
  obtain ⟨M,_,P,_,J,_,_,hj,R₁,f,k,T,hl,hN,hJ,hcop,hR,hb,hb₀,hr,hg,hf,hcert⟩ := hs
  rw [← widePhase_event hm]
  refine (mul_le_mul_of_nonneg_right hg (fiber_weight_nonneg _ _)).trans ?_
  exact q.wide_slide_grid g J hj hn ht he he' hc hl hN hJ hcop hR hb hb₀ hr hv
    i j j₀ W _ (fun χ _ => widePhase_energy m _ _ χ) f hf k T hcert

end ConeSelection
end
end Fifteen
end

-- ChargeProjection
section
open Finset Filter Real
open scoped Classical
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

def StripSupply (m : ℕ) (t b : ℝ) : Prop :=
  ∀ z : O, z ≠ 0 → ∀ s, midCut t/1000 ≤ s → s ≤ 1 →
    ∀ (N : ℕ) [Fintype (GridGroup N)], Set.InjOn (gridMap N)
      (shortWindow (baseBox m t) (unitFrequency m z) (Strip.slots (t^100) (log t)).card) →
    chance (fun ξ : AddChar (GridGroup N) ℂ =>
      s * rankSize m t ≤ ‖waveSum (baseBox m t) m z (fun _ => 1) ξ‖) ≤
        exp (-b*sqrt s*t^100)

variable {C d t s c b : ℝ} {m n N : ℕ} {z : O}
    (h : ChargedBand C d t) (a : Ready m z t c 1) (hs : midCut t/1000 ≤ s) (hu : s ≤ 1)
    (w : StripSupply m t b) (hc : (40*(C+1))*d ≤ b)
    [Fintype (Γ n)] (W : Finset (AddChar (Γ n) ℂ)) (hW : (W.card:ℝ) ≤ (t^100)^(highK t))
include h a hs hu w hc hW

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
omit [Fintype (Γ n)] in
lemma ChargedBand.rare [Fintype (GridGroup N)]
    [∀ p : Index (highStart t) (bandRoof d s t), Fintype (residue p)]
    (hl : principalGrid N ≤ principalGrid n)
    (hi : Set.InjOn (gridMap N)
      (shortWindow (baseBox m t) (unitFrequency m z) (Strip.slots (t^100) (log t)).card)) :
    chance (fun x : AddChar (GridGroup N) ℂ =>
      1/4 ≤ tableSignal (baseBox m t) m z W (widePhase m z) (threshold m t (bandSpeed s t)) x) ≤
      exp (-(2*(bandQuota C (bandRoof d s t) + bandRoof d s t) +
        sieveB (residue (R:=highStart t) (S:=bandRoof d s t)) + 4*bandRoof d s t)) := by
  refine le_trans (signal_chance (a.thresh (h.speed_one hs)) ?_) (h.count_budget hs hu hc hW)
  intro χ _
  have ht : threshold m t (bandSpeed s t) / 4 = s * rankSize m t := by
    rw [threshold,h.speed_base s]
    ring
  simp_rw [widePhase_sum hl,ht]
  exact (chance_shift (fun x => s * rankSize m t ≤ ‖waveSum (baseBox m t) m z (fun _ => 1) x‖)
    (χ.compAddMonoidHom (gridDown hl))).trans_le (w z a.unit s hs hu N hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
theorem ChargedBand.slide (hn : 0 < n) (hg : Good t) :
    WideSlideInput n c t (exp (-C) / 64 * (bandRoof d s t / highStart t)) (bandSpeed s t)
      m z W (widePhase m z) := by
  obtain ⟨r,hr,ht⟩ := hg
  let R := highStart t
  let S := bandRoof d s t
  let k := highK t
  let _ : ∀ p : Index R S, Fintype (residue p) := finiteType
  let _ : ∀ p : Index R S, Nontrivial (residue p) := nontrivial
  let v := bandSpeed s t
  have hv : 1 ≤ v := h.speed_one hs
  have g := h.region hs hu
  obtain ⟨N,hN,hN',hj,hf,hi⟩ := compatible_grid hn R S
    ((shortWindow_finite (baseBox m t) (unitFrequency m z) (Strip.slots (t^100) (log t)).card).union
      (test_finite m z (2*sampleOrder (t^100) k) (wideBox m t)))
  let _ : NeZero N := ⟨(hn.trans_le hN).ne'⟩
  let _ : Fintype (GridGroup N) := Fintype.ofFinite _
  let f := tableSignal (n:=N) (baseBox m t) m z W (widePhase m z) (threshold m t v)
  refine ⟨N,inferInstance,Index R S,inferInstance,ideal,inferInstance,inferInstance,hj,
    S,f,k,bandQuota C S,hN',hN,?_,fun _ _ he => coprime he,g.level.conditions.room,
    g.level.conditions.size,g.level.mass,?_,h.gain hs hu,
    fun ξ hξ => signal_event (a.base hv) hξ,?_⟩
  · intro p
    exact ⟨nontop p,((data p).2.2.trans (exp_le_exp.mpr g.last)).trans_lt a.width⟩
  · exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans g.level.ele
  intro y hy
  have hS : 0 < S := h.rpos.trans_le (h.order hs hu)
  have hp : 0 < bandQuota C S := by
    have hC := h.cap
    unfold bandQuota
    positivity
  have hk : 4 * sieveB (residue (R:=R) (S:=S)) ≤ k+1 := by
    unfold k R S
    linarith only [g.few, (highK_bounds h.logone).2.1]
  have hw (χ : AddChar (Γ n) ℂ) (_ : χ ∈ W) (i) (_ : i ∈ baseBox m t) :
      ‖widePhase m z χ i‖ ≤ 1 := (widePhase_norm _ _ _ _).le
  obtain ⟨_,hpaid⟩ := h.small
  refine Level.wideCertificate residue (slideMap ideal hj) hp (h.quota hs hu) hk
    g.level g.index g.upper g.lower (fun p => (charge_range p).1)
    (fun p => (charge_range p).2) Aux.tiny
    (a.wideSector g hW hw (h.speed_gap hs m) hr ht hpaid.v_one (hpaid.paid a) hj
      (hi.mono Set.subset_union_right)) ideal (fun _ _ he => coprime he)
    norm_lower (slide_zero hj) a.geo ?_
    (h.rare a hs hu w hc W hW hN' (hi.mono Set.subset_union_left)) hy
  exact signal_step (a.thresh hv) (exp_pos _).le
    (fun χ he => a.derivative g hv (widePhase m z χ) (hw χ he))

end Aux
end
end Fifteen
end

-- ChargeEndpoint
section
open Finset Filter Real
open scoped Classical
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection

def WideBound {m : ℕ} {z : O} {ε δ c C t : ℝ}
    (q : FiberShell m z ε δ c C t) (D : ℝ) : Prop :=
  ∀ (g : UnitGridChoice q) (n : ℕ) [Fintype (Γ n)], g.n ≤ n →
    ∀ W : Finset (AddChar (Γ n) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) →
    ∀ a, midCut t / 50 ≤ a → a ≤ 1 → ∀ i j : Fin 5, i ≠ j → ∀ j₀ : Fin 5,
      fiberWeight (q.slideSource n j₀) (wideEvent m (scaleT t) z i j W a) ≤
        D * (highStart t / (sqrt a * t^100)) * totalMass (q.F n)

set_option maxRecDepth 4096 in
lemma wide_divide {X M R C d t a : ℝ} (hR : 0 < R) (hd : 0 < d) (ht : 0 < t) (ha : 0 < a)
    (h : exp (-C) / 64 * (bandRoof d (a/16) t / R) * X ≤ 4 * M) :
    X ≤ 1024 / (exp (-C) * d) * (R / (sqrt a * t^100)) * M := by
  have hp : 0 < bandRoof d (a/16) t := by unfold bandRoof; positivity
  apply le_of_mul_le_mul_left _ (by positivity :
    0 < exp (-C) / 64 * (bandRoof d (a/16) t / R))
  apply h.trans_eq
  rw [bandRoof, sqrt_div ha.le, show sqrt 16 = 4 by norm_num]
  have hs := sqrt_pos.mpr ha
  field_simp
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
lemma ChargedBand.bound {B b d t : ℝ} {m : ℕ} {z : O} {ε δ c C : ℝ}
    (h : ChargedBand B d t) (hb : (40*(B+1))*d ≤ b)
    (hm : 0 < m) (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c)
    (hr : ∀ i j : Fin 5, i ≠ j → Ready m (z*direction i j) t c 1)
    (hs : SlideReady m z δ t) (hw : StripSupply m t b) (hg : Good t)
    (q : FiberShell m z ε δ c C t) :
    WideBound q (1024 / (exp (-B) * d)) := by
  intro g n hn hgn W hW a ha hu i j hij j₀
  have hn₀ : 0 < n := by
    have hx : 0 < (g.n:ℝ) := lt_of_le_of_lt (by positivity) g.lo
    exact (Nat.cast_pos.mp hx).trans_le hgn
  have ha₀ : 0 < midCut t := by
    have hl := log_pos h.start
    unfold midCut highWidth
    positivity
  have ha' : midCut t/1000 ≤ a/16 := by linarith
  have hu' : a/16 ≤ 1 := by linarith
  have hslide := h.slide (hr i j hij) ha' hu' hw hb W hW hn₀ hg
  have heq := q.widePhase_grid g hgn hs he he' hc.le hm i j j₀ W (h.speed_one ha') hslide
  rw [mul_assoc 4, h.speed_base, show 4 * (4 * (a/16)) = a by ring] at heq
  exact wide_divide h.rpos h.pos (zero_lt_one.trans h.start) (by linarith) heq

set_option maxRecDepth 4096 in
theorem wide_bound_eventually :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℕ} {z : O} {ε δ c C : ℝ}, 0 < m → z ≠ 0 →
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t in atTop, Good t → ∀ q : FiberShell m z ε δ c C t, WideBound q D := by
  obtain ⟨b,hb,h⟩ := Strip.tail
  obtain ⟨B,hB,h'⟩ := chargedBand_eventually
  let d := min (1/100000) (b/(40*(B+1)))
  have hbp : 0 < 40*(B+1) := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hx : (40*(B+1))*d ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hbp).mp (min_le_right _ _)
  refine ⟨1024 / (exp (-B) * d),by positivity,?_⟩
  intro m z ε δ c C hm hz he he' hδ hc
  filter_upwards [h m hm,h' d hd (min_le_left _ _),ready_all hm hz hc le_rfl,
    slideReady_eventually hm z hδ] with t hw ha hr hs hg q
  exact ha.bound hx hm he he' hc hr hs (hw hg) hg q

end Aux
end
end Fifteen
end
