import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents

section PartSieveChangeTools

open MeasureTheory Real Set
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

variable {x₀ x₁ y₀ y₁ C : ℝ}

theorem change_swap {f : ℝ → ℝ → ℝ}
    (hf : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (h : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, |f x y| ≤ C) :
    (∫ x in Icc x₀ x₁, ∫ y in Icc y₀ y₁, f x y) =
      ∫ y in Icc y₀ y₁, ∫ x in Icc x₀ x₁, f x y := by
  apply integral_integral_swap
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  rw [Real.norm_eq_abs]
  exact h _ hz.1 _ hz.2

theorem change_bound {f : ℝ → ℝ} (hC : 0 ≤ C) (hspan : x₁-x₀ ≤ 1)
    (h : ∀ x ∈ Icc x₀ x₁, |f x| ≤ C) :
    |∫ x in Icc x₀ x₁, f x| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc])
    (C:=C) (fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)).trans ?_
  rw [Real.volume_real_Icc]
  exact mul_le_of_le_one_right hC (max_le hspan zero_le_one)

theorem change_integrable {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ x ∈ Icc x₀ x₁, |f x| ≤ C) :
    IntegrableOn f (Icc x₀ x₁) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs]
  exact h x hx

theorem change_sub {f g : ℝ → ℝ} {D : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ x ∈ Icc x₀ x₁, |f x| ≤ C) (h₂ : ∀ x ∈ Icc x₀ x₁, |g x| ≤ D) :
    (∫ x in Icc x₀ x₁, f x) - (∫ x in Icc x₀ x₁, g x) =
      ∫ x in Icc x₀ x₁, (f x - g x) :=
  (integral_sub (change_integrable hf h₁) (change_integrable hg h₂)).symm

theorem change_Icc {r s : ℝ} (h : r ≤ s) (f : ℝ → ℝ) :
    (∫ x in r..s, f x) = ∫ x in Icc r s, f x := by
  rw [intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]

theorem change_reflect (f : ℝ → ℝ) :
    (∫ L in Icc (4/7:ℝ) (5/8), f L) = ∫ k in Icc (0:ℝ) (3/56), f (5/8-k) := by
  rw [← change_Icc (by norm_num),← change_Icc (by norm_num),
    intervalIntegral.integral_comp_sub_left,show (5:ℝ)/8-3/56=4/7 by norm_num,sub_zero]

theorem change_support {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (f g : ℝ → ℝ) (h : ∀ x, (if x ∈ s then f x else 0) = if x ∈ t then g x else 0) :
    (∫ x in s, f x) = ∫ x in t, g x := by
  rw [← integral_indicator hs,← integral_indicator ht]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    rw [indicator,indicator]; exact h x)

end
end Tri.LayerPolicy

end PartSieveChangeTools

section PartSieveChangeDensity

open Set MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def densityBox := Icc (1/1000:ℝ) (5/24)
def levelBox := Icc (4/7:ℝ) (5/8)
def densityCap : ℝ := 2/(1/1000:ℝ)^5 + 2/(1/1000:ℝ)^6

theorem densityCap_nonneg : 0 ≤ densityCap := by unfold densityCap; positivity

def netDensity (a b c L x y z : ℝ) : ℝ :=
  continuousThirdDensity a b c L x y z -
    ∫ w in densityBox, continuousFourthDensity a b c L x y z w

variable {a b c L x y z w : ℝ}

theorem third_abs (hx : x ∈ densityBox) (hy : y ∈ densityBox)
    (hz : z ∈ densityBox) :
    |continuousThirdDensity a b c L x y z| ≤ 2/(1/1000:ℝ)^5 := by
  obtain ⟨h,h'⟩ := continuousThirdDensity_bounds (L:=L) (a:=a) (b:=b) (c:=c)
    (by norm_num : (0:ℝ) < 1/1000) hx.1 hy.1 hz.1
  exact (abs_of_nonneg h).le.trans h'

theorem fourth_abs (hx : x ∈ densityBox) (hy : y ∈ densityBox)
    (hz : z ∈ densityBox) (hw : w ∈ densityBox) :
    |continuousFourthDensity a b c L x y z w| ≤ 2/(1/1000:ℝ)^6 := by
  obtain ⟨h,h'⟩ := continuousFourthDensity_bounds (L:=L) (a:=a) (b:=b) (c:=c)
    (by norm_num : (0:ℝ) < 1/1000) hx.1 hy.1 hz.1 hw.1
  exact (abs_of_nonneg h).le.trans h'

theorem netDensity_abs (hx : x ∈ densityBox) (hy : y ∈ densityBox)
    (hz : z ∈ densityBox) : |netDensity a b c L x y z| ≤ densityCap := by
  rw [netDensity,densityCap]
  refine (abs_sub _ _).trans (add_le_add (third_abs hx hy hz) ?_)
  exact change_bound (by positivity) (by norm_num) (fun _ hw => fourth_abs hx hy hz hw)

theorem netDensity_support (h : ¬(z ≤ y ∧ y ≤ x ∧ x+y+3*z ≤ L)) :
    netDensity a b c L x y z = 0 := by
  have h₃ : continuousThirdDensity a b c L x y z = 0 := by
    rw [continuousThirdDensity,thirdLevelKernel]
    split_ifs <;> first | tauto | simp
  have h₄ (w : ℝ) : continuousFourthDensity a b c L x y z w = 0 := by
    rw [continuousFourthDensity]
    split <;> tauto
  simp only [netDensity,h₃,h₄,integral_zero,sub_self]

theorem netDensity_measurable {Ω : Type*} [MeasurableSpace Ω] {S X Y Z : Ω → ℝ}
    (a b c : ℝ) (hS : Measurable S) (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) : Measurable (fun i => netDensity a b c (S i) (X i) (Y i) (Z i)) :=
  (continuousThirdDensity_measurable a b c hS hX hY hZ).sub
    (change_measurable_integral (continuousFourthDensity_measurable a b c
      (hS.comp measurable_fst) (hX.comp measurable_fst)
      (hY.comp measurable_fst) (hZ.comp measurable_fst) measurable_snd))

theorem continuousRaw_bound (a b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ Icc (0:ℝ) (3/56), ∀ p ∈ Icc (0:ℝ) (5/12),
      ∀ d ∈ Icc (0:ℝ) (5/24), ∀ u ∈ Icc (1/1000:ℝ) (1/3),
        |continuousRaw a b c k p d u| ≤ C := by
  refine ⟨densityCap,densityCap_nonneg,?_⟩
  intro k hk p hp d hd u _
  simp only [continuousRaw]
  split
  · rename_i hg
    obtain ⟨hz,hzy,hx⟩ := hg
    have hm : 0 ≤ 5/8-k-p := by linarith only [hk.2,hp.2]
    rw [abs_mul,abs_of_nonneg hm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hk.1,hp.1])).trans
      (netDensity_abs (x:=p/2+d) (y:=p/2-d) (z:=u*(5/8-k-p)) (L:=5/8-k)
        (a:=a) (b:=b) (c:=c)
        ⟨by linarith only [hz,hzy,hd.1],hx⟩
        ⟨hz.trans hzy,by linarith only [hx,hd.1]⟩
        ⟨hz,by linarith only [hx,hzy,hd.1]⟩)
  · simpa only [abs_zero] using densityCap_nonneg

end
end Tri.LayerPolicy

end PartSieveChangeDensity

section PartSieveChangeJoin

open Set MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def thirdAt (a b c x y z : ℝ) :=
  ∫ L in levelBox, continuousThirdDensity a b c L x y z

def fourthAt (a b c x y z : ℝ) :=
  ∫ w in densityBox, ∫ L in levelBox, continuousFourthDensity a b c L x y z w

variable {a b c x y z : ℝ}

theorem thirdAt_abs (hx : x ∈ densityBox) (hy : y ∈ densityBox) (hz : z ∈ densityBox) :
    |thirdAt a b c x y z| ≤ densityCap := by
  unfold thirdAt
  refine change_bound densityCap_nonneg (by norm_num) fun _ _ =>
    (third_abs hx hy hz).trans ?_
  exact le_add_of_nonneg_right (by positivity)

theorem fourthAt_abs (hx : x ∈ densityBox) (hy : y ∈ densityBox) (hz : z ∈ densityBox) :
    |fourthAt a b c x y z| ≤ densityCap := by
  unfold fourthAt
  refine change_bound densityCap_nonneg (by norm_num) fun _ hw =>
    change_bound densityCap_nonneg (by norm_num) fun _ _ => (fourth_abs hx hy hz hw).trans ?_
  exact le_add_of_nonneg_left (by positivity)

theorem thirdAt_measurable {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (a b c : ℝ) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable (fun i => thirdAt a b c (X i) (Y i) (Z i)) :=
  change_measurable_integral (continuousThirdDensity_measurable a b c measurable_snd
    (hX.comp measurable_fst) (hY.comp measurable_fst) (hZ.comp measurable_fst))

theorem fourthAt_measurable {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (a b c : ℝ) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable (fun i => fourthAt a b c (X i) (Y i) (Z i)) :=
  change_measurable_integral (change_measurable_integral
    (continuousFourthDensity_measurable a b c measurable_snd
    ((hX.comp measurable_fst).comp measurable_fst)
    ((hY.comp measurable_fst).comp measurable_fst)
    ((hZ.comp measurable_fst).comp measurable_fst) (measurable_snd.comp measurable_fst)))

theorem join_levels (hx : x ∈ densityBox) (hy : y ∈ densityBox) (hz : z ∈ densityBox) :
    thirdAt a b c x y z - fourthAt a b c x y z =
      ∫ L in levelBox, netDensity a b c L x y z := by
  have hs : fourthAt a b c x y z =
      ∫ L in levelBox, ∫ w in densityBox, continuousFourthDensity a b c L x y z w :=
    change_swap (continuousFourthDensity_measurable a b c measurable_snd
      measurable_const measurable_const measurable_const measurable_fst)
      (fun _ hw _ _ => fourth_abs hx hy hz hw)
  rw [hs,thirdAt]
  unfold netDensity
  refine change_sub (D:=2/(1/1000:ℝ)^6) (continuousThirdDensity_measurable a b c measurable_id'
    measurable_const measurable_const measurable_const) ?_
    (fun _ _ => third_abs hx hy hz) ?_
  · exact change_measurable_integral (continuousFourthDensity_measurable a b c measurable_fst
      measurable_const measurable_const measurable_const measurable_snd)
  · exact fun _ _ => change_bound (by positivity) (by norm_num) (fun _ hw => fourth_abs hx hy hz hw)

private theorem join_last (hx : x ∈ densityBox) (hy : y ∈ densityBox) :
    (∫ z in densityBox, thirdAt a b c x y z) - (∫ z in densityBox, fourthAt a b c x y z) =
      ∫ z in densityBox, ∫ L in levelBox, netDensity a b c L x y z := by
  erw [change_sub (thirdAt_measurable a b c measurable_const measurable_const measurable_id')
    (fourthAt_measurable a b c measurable_const measurable_const measurable_id')
    (fun _ hz => thirdAt_abs hx hy hz) (fun _ hz => fourthAt_abs hx hy hz)]
  exact setIntegral_congr_fun measurableSet_Icc (fun _ hz => join_levels hx hy hz)

private theorem join_second (hx : x ∈ densityBox) :
    (∫ y in densityBox, ∫ z in densityBox, thirdAt a b c x y z) -
    (∫ y in densityBox, ∫ z in densityBox, fourthAt a b c x y z) =
      ∫ y in densityBox, ∫ z in densityBox, ∫ L in levelBox, netDensity a b c L x y z := by
  erw [change_sub (f:=fun y => ∫ z in densityBox, thirdAt a b c x y z)
    (g:=fun y => ∫ z in densityBox, fourthAt a b c x y z) (C:=densityCap) (D:=densityCap)]
  · exact setIntegral_congr_fun measurableSet_Icc (fun _ hy => join_last hx hy)
  · exact change_measurable_integral (thirdAt_measurable a b c measurable_const
      measurable_fst measurable_snd)
  · exact change_measurable_integral (fourthAt_measurable a b c measurable_const
      measurable_fst measurable_snd)
  · exact fun _ hy => change_bound densityCap_nonneg (by norm_num) (fun _ hz => thirdAt_abs hx hy hz)
  · exact fun _ hy => change_bound densityCap_nonneg (by norm_num) (fun _ hz => fourthAt_abs hx hy hz)

theorem continuous_join (a b c : ℝ) :
    continuousSurcharge (1/1000) a b c =
      ∫ x in densityBox, ∫ y in densityBox, ∫ z in densityBox, ∫ L in levelBox,
        netDensity a b c L x y z := by
  unfold continuousSurcharge continuousThird continuousFourth
  simp_rw [change_Icc (by norm_num : (1:ℝ)/1000 ≤ 5/24),
    change_Icc (by norm_num : (4:ℝ)/7 ≤ 5/8)]
  change (∫ x in densityBox, ∫ y in densityBox, ∫ z in densityBox, thirdAt a b c x y z) -
    (∫ x in densityBox, ∫ y in densityBox, ∫ z in densityBox, fourthAt a b c x y z) = _
  erw [change_sub (C:=densityCap) (D:=densityCap)]
  · exact setIntegral_congr_fun measurableSet_Icc (fun _ hx => join_second hx)
  · exact change_measurable_integral (change_measurable_integral
      (thirdAt_measurable a b c (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd))
  · exact change_measurable_integral (change_measurable_integral
      (fourthAt_measurable a b c (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd))
  · exact fun _ hx => change_bound densityCap_nonneg (by norm_num) fun _ hy =>
      change_bound densityCap_nonneg (by norm_num) fun _ hz => thirdAt_abs hx hy hz
  · exact fun _ hx => change_bound densityCap_nonneg (by norm_num) fun _ hy =>
      change_bound densityCap_nonneg (by norm_num) fun _ hz => fourthAt_abs hx hy hz

end
end Tri.LayerPolicy

end PartSieveChangeJoin

section PartSieveChangeFubini

open Set MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def pairDensity (a b c L x y : ℝ) : ℝ :=
  ∫ z in densityBox, netDensity a b c L x y z

variable {a b c L x y : ℝ}

theorem pairDensity_measurable {Ω : Type*} [MeasurableSpace Ω] {S X Y : Ω → ℝ}
    (a b c : ℝ) (hS : Measurable S) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun i => pairDensity a b c (S i) (X i) (Y i)) :=
  change_measurable_integral (netDensity_measurable a b c (hS.comp measurable_fst)
    (hX.comp measurable_fst) (hY.comp measurable_fst) measurable_snd)

theorem pairDensity_bound (hx : x ∈ densityBox) (hy : y ∈ densityBox) :
    |pairDensity a b c L x y| ≤ densityCap :=
  change_bound densityCap_nonneg (by norm_num) (fun _ hz => netDensity_abs hx hy hz)

theorem pairDensity_zero (h : x < y) : pairDensity a b c L x y = 0 := by
  have e (z : ℝ) := netDensity_support (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z) (L:=L)
    (fun hs => (not_le_of_gt h) hs.2.1)
  simp only [pairDensity,e,integral_zero]

private theorem move_level_z (hx : x ∈ densityBox) (hy : y ∈ densityBox) :
    (∫ z in densityBox, ∫ L in levelBox, netDensity a b c L x y z) =
      ∫ L in levelBox, pairDensity a b c L x y :=
  change_swap (netDensity_measurable a b c measurable_snd measurable_const measurable_const
    measurable_fst) (fun _ hz _ _ => netDensity_abs hx hy hz)

private theorem move_level_y (hx : x ∈ densityBox) :
    (∫ y in densityBox, ∫ z in densityBox, ∫ L in levelBox, netDensity a b c L x y z) =
      ∫ L in levelBox, ∫ y in densityBox, pairDensity a b c L x y := by
  calc
    _ = ∫ y in densityBox, ∫ L in levelBox, pairDensity a b c L x y :=
      setIntegral_congr_fun measurableSet_Icc (fun _ hy => move_level_z hx hy)
    _ = _ := change_swap (pairDensity_measurable a b c measurable_snd measurable_const measurable_fst)
      (fun _ hy _ _ => pairDensity_bound hx hy)

theorem continuous_fubini (a b c : ℝ) :
    continuousSurcharge (1/1000) a b c =
      ∫ k in Icc (0:ℝ) (3/56), ∫ x in densityBox, ∫ y in densityBox,
        pairDensity a b c (5/8-k) x y := by
  rw [continuous_join]
  calc
    _ = ∫ x in densityBox, ∫ L in levelBox, ∫ y in densityBox, pairDensity a b c L x y :=
      setIntegral_congr_fun measurableSet_Icc (fun _ hx => move_level_y hx)
    _ = ∫ L in levelBox, ∫ x in densityBox, ∫ y in densityBox, pairDensity a b c L x y :=
      change_swap (change_measurable_integral (pairDensity_measurable a b c
        (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst) measurable_snd))
        (fun _ hx _ _ => change_bound densityCap_nonneg (by norm_num)
          (fun _ hy => pairDensity_bound hx hy))
    _ = _ := change_reflect (fun L => ∫ x in densityBox, ∫ y in densityBox, pairDensity a b c L x y)

end
end Tri.LayerPolicy

end PartSieveChangeFubini

section PartSieveChangePair

open Set MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def lineDensity (a b c L x p : ℝ) : ℝ :=
  if p-x ∈ densityBox then pairDensity a b c L x (p-x) else 0

def centeredDensity (a b c L p d : ℝ) : ℝ :=
  if 1/1000 ≤ p/2-d ∧ p/2+d ≤ 5/24 then
    pairDensity a b c L (p/2+d) (p/2-d) else 0

variable {a b c L x p : ℝ}

private theorem change_translate (f : ℝ → ℝ) (x : ℝ) :
    (∫ y in densityBox, f y) = ∫ p in Icc (1/1000+x) (5/24+x), f (p-x) := by
  rw [densityBox,← change_Icc (by norm_num),← change_Icc (by linarith),
    intervalIntegral.integral_comp_sub_right,add_sub_cancel_right,add_sub_cancel_right]

private theorem change_center (f : ℝ → ℝ) (p : ℝ) :
    (∫ x in densityBox, f x) = ∫ d in Icc (1/1000-p/2) (5/24-p/2), f (p/2+d) := by
  rw [densityBox,← change_Icc (by norm_num),← change_Icc (by linarith),
    intervalIntegral.integral_comp_add_left,add_sub_cancel,add_sub_cancel]

private theorem line_total (hx : x ∈ densityBox) :
    (∫ y in densityBox, pairDensity a b c L x y) =
      ∫ p in Icc (0:ℝ) (5/12), lineDensity a b c L x p := by
  rw [change_translate _ x]
  refine change_support measurableSet_Icc measurableSet_Icc _ _ fun p => ?_
  have h₁ : p ∈ Icc (1/1000+x) (5/24+x) ↔ p-x ∈ densityBox := by
    simp only [densityBox,mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add]
  rw [h₁,lineDensity]
  split_ifs with h h'
  · rfl
  · exact False.elim (h' ⟨by linarith only [hx.1,h.1],by linarith only [hx.2,h.2]⟩)
  all_goals rfl

private theorem line_bound (hx : x ∈ densityBox) :
    |lineDensity a b c L x p| ≤ densityCap := by
  rw [lineDensity]
  split
  · exact pairDensity_bound hx (by assumption)
  · exact (abs_zero.le).trans densityCap_nonneg

private theorem line_measurable (a b c L : ℝ) :
    Measurable (fun z : ℝ × ℝ => lineDensity a b c L z.1 z.2) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.2-z.1) := measurable_snd.sub measurable_fst
  exact Measurable.ite (hm measurableSet_Icc)
    (pairDensity_measurable a b c measurable_const measurable_fst hm) measurable_const

private theorem centered_total (hp : p ∈ Icc (0:ℝ) (5/12)) :
    (∫ x in densityBox, lineDensity a b c L x p) =
      ∫ d in Icc (0:ℝ) (5/24), centeredDensity a b c L p d := by
  rw [change_center _ p]
  refine change_support measurableSet_Icc measurableSet_Icc _ _ fun d => ?_
  rw [lineDensity,centeredDensity,show p-(p/2+d) = p/2-d by ring]
  by_cases hd : d < 0
  · have hzero := pairDensity_zero (a:=a) (b:=b) (c:=c) (L:=L)
      (by linarith : p/2+d < p/2-d)
    simp only [hzero,ite_self]
  have hd' := le_of_not_gt hd
  have he : d ∈ Icc (1/1000-p/2) (5/24-p/2) ∧ p/2-d ∈ densityBox ↔
      d ∈ Icc (0:ℝ) (5/24) ∧ 1/1000 ≤ p/2-d ∧ p/2+d ≤ 5/24 := by
    simp only [mem_Icc,densityBox]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨hd',by linarith only [hp.1,h₂]⟩,h₃,by linarith only [h₂]⟩
    · rintro ⟨⟨_,_⟩,h₁,h₂⟩
      exact ⟨⟨by linarith,by linarith⟩,h₁,by linarith⟩
  simp only [← ite_and,he]
  split_ifs <;> rfl

theorem change_pair (a b c L : ℝ) :
    (∫ x in densityBox, ∫ y in densityBox, pairDensity a b c L x y) =
      ∫ p in Icc (0:ℝ) (5/12), ∫ d in Icc (0:ℝ) (5/24), centeredDensity a b c L p d := by
  calc
    _ = ∫ x in densityBox, ∫ p in Icc (0:ℝ) (5/12), lineDensity a b c L x p :=
      setIntegral_congr_fun measurableSet_Icc (fun _ hx => line_total hx)
    _ = ∫ p in Icc (0:ℝ) (5/12), ∫ x in densityBox, lineDensity a b c L x p :=
      change_swap (line_measurable a b c L) (fun _ hx _ _ => line_bound hx)
    _ = _ := setIntegral_congr_fun measurableSet_Icc (fun _ hp => centered_total hp)

end
end Tri.LayerPolicy

end PartSieveChangePair

section PartSieveChangeScale

open Set MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

variable {a b c k p d : ℝ}

private theorem scale_segment {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ z in densityBox, f z) =
      ∫ u in Icc ((1/1000)/t) ((5/24)/t), t*f (u*t) := by
  rw [densityBox,← change_Icc (by norm_num),
    ← change_Icc (div_le_div_of_nonneg_right (by norm_num) ht.le),
    intervalIntegral.integral_const_mul,intervalIntegral.mul_integral_comp_mul_right,
    div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']

private theorem scaled_support {L x y u : ℝ} (ht : 0 < L-p) (ht' : L-p ≤ 1)
    (hxy : x+y=p) (hx : x ≤ 5/24)
    (hg : u*(L-p) ≤ y ∧ y ≤ x ∧ x+y+3*(u*(L-p)) ≤ L) :
    u ∈ Icc ((1/1000)/(L-p)) ((5/24)/(L-p)) ↔
    u ∈ Icc (1/1000:ℝ) (1/3) ∧ 1/1000 ≤ u*(L-p) ∧ u*(L-p) ≤ y ∧ x ≤ 5/24 := by
  rw [mem_Icc,div_le_iff₀ ht,le_div_iff₀ ht]
  constructor
  · intro h
    have hu : 0 ≤ u := (mul_le_mul_iff_left₀ ht).mp (by rw [zero_mul]; linarith only [h.1])
    refine ⟨⟨h.1.trans (mul_le_of_le_one_right hu ht'),?_⟩,h.1,hg.1,hx⟩
    exact (mul_le_mul_iff_left₀ ht).mp (by linarith only [hxy,hg.2.2])
  · exact fun h => ⟨h.2.1,hg.1.trans (hg.2.1.trans hx)⟩

theorem centeredDensity_eq (hk : k ∈ Icc (0:ℝ) (3/56)) (hp : p ∈ Icc (0:ℝ) (5/12))
    (d : ℝ) :
    centeredDensity a b c (5/8-k) p d =
      ∫ u in Icc (1/1000:ℝ) (1/3), continuousRaw a b c k p d u := by
  let L := 5/8-k
  let x := p/2+d
  let y := p/2-d
  have ht : 0 < L-p := by unfold L; linarith only [hk.2,hp.2]
  have ht' : L-p ≤ 1 := by unfold L; linarith only [hk.1,hp.1]
  change (if 1/1000 ≤ y ∧ x ≤ 5/24 then pairDensity a b c L x y else 0) =
    ∫ u in Icc (1/1000:ℝ) (1/3),
      if 1/1000 ≤ u*(L-p) ∧ u*(L-p) ≤ y ∧ x ≤ 5/24 then
        (L-p)*netDensity a b c L x y (u*(L-p)) else 0
  split
  · rename_i hh
    rw [pairDensity,scale_segment ht]
    refine change_support measurableSet_Icc measurableSet_Icc _ _ fun u => ?_
    by_cases h : u*(L-p) ≤ y ∧ y ≤ x ∧ x+y+3*(u*(L-p)) ≤ L
    · have hs := scaled_support ht ht' (show x+y=p by dsimp [x,y]; ring) hh.2 h
      simp only [← ite_and,hs]
      split_ifs <;> rfl
    · simp only [netDensity_support h,mul_zero,ite_self]
  · rename_i hh
    conv_lhs => rw [← integral_zero (μ:=volume.restrict (Icc (1/1000:ℝ) (1/3))) (G:=ℝ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; split
    · rename_i hh'
      exact (hh ⟨hh'.1.trans hh'.2.1,hh'.2.2⟩).elim
    · rfl

theorem continuousSurcharge_eq (a b c : ℝ) :
    continuousSurcharge (1/1000) a b c =
    ∫ k in Icc (0:ℝ) (3/56), ∫ p in Icc (0:ℝ) (5/12), ∫ d in Icc (0:ℝ) (5/24),
      ∫ u in Icc (1/1000:ℝ) (1/3), continuousRaw a b c k p d u := by
  rw [continuous_fubini]
  refine setIntegral_congr_fun measurableSet_Icc fun k hk => ?_
  rw [change_pair]
  refine setIntegral_congr_fun measurableSet_Icc fun p hp => ?_
  exact setIntegral_congr_fun measurableSet_Icc (fun d _ => centeredDensity_eq hk hp d)

end
end Tri.LayerPolicy

end PartSieveChangeScale
