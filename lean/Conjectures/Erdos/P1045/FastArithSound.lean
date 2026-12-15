import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.FastCore

namespace Conjectures.Erdos.P1045.FastArithSound

open Real Finset

theorem pi_bracket : 3141592653589 / 1000000000000 < Real.pi ∧
    Real.pi < 3141592653590 / 1000000000000 := by
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem half_bracket : 15707963267 / 10000000000 < Real.pi / 2 ∧
    Real.pi / 2 < (15707963267 + 1) / 10000000000 := by
  constructor <;> linarith [pi_bracket.1, pi_bracket.2]

noncomputable def priceM (d : ℝ) := 10 * Real.sin d ^ 2 / (9 * Real.cos d)

noncomputable def priceArg (d tau : ℝ) := 1 - (Real.cos tau - Real.cos d) / priceM d

noncomputable def priceQ (d tau : ℝ) :=
  if tau ≤ d then Real.sin d * (d - tau) + priceM d * Real.log (priceArg d tau) else 0

noncomputable def slopeQ (d tau : ℝ) :=
  if tau ≤ d then Real.sin tau / priceArg d tau - Real.sin d else 0

variable {d tau c x z : ℝ}

theorem Q_clip (d tau : ℝ) :
    priceQ d tau = Real.sin d * (d - min d tau) + priceM d * Real.log (priceArg d (min d tau)) ∧
    slopeQ d tau = Real.sin (min d tau) / priceArg d (min d tau) - Real.sin d := by
  by_cases ht : tau ≤ d
  · simp [priceQ, slopeQ, ht]
  · simp [min_eq_left (le_of_not_ge ht), priceQ, slopeQ, ht, priceArg]

theorem Q_active_deriv (hm : priceM d ≠ 0) (ha : priceArg d tau ≠ 0) :
    HasDerivAt (fun arg => Real.sin d * (d - arg) + priceM d * Real.log (priceArg d arg))
      (Real.sin tau / priceArg d tau - Real.sin d) tau := by
  have harg : HasDerivAt (priceArg d) (Real.sin tau / priceM d) tau := by
    have hg := (((Real.hasDerivAt_cos tau).sub_const (Real.cos d)).div_const (priceM d)).const_sub 1
    rw [neg_div, neg_neg] at hg
    exact hg
  convert (((hasDerivAt_id' tau).const_sub d).const_mul (Real.sin d)).add
    ((harg.log ha).const_mul (priceM d)) using 1
  field_simp
  ring

theorem priceQ_hasDerivAt (ht : 0 ≤ tau) (hd : 0 ≤ d) (hu : d < Real.pi / 2)
    (ha : tau < d → priceArg d tau ≠ 0) : HasDerivAt (priceQ d) (slopeQ d tau) tau := by
  rcases hd.eq_or_lt with he | hp
  · subst d
    have eq : priceQ 0 = fun _ => 0 := by funext arg; simp [priceQ, priceM]
    have es : slopeQ 0 tau = 0 := by
      rcases ht.eq_or_lt with h | h
      · subst tau; simp [slopeQ]
      · simp [slopeQ, not_le.mpr h]
    rw [eq, es]
    exact hasDerivAt_const _ _
  have hm : priceM d ≠ 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
    have hc := Real.cos_pos_of_mem_Ioo (x := d) ⟨by linarith, hu⟩
    unfold priceM
    positivity
  rcases lt_trichotomy tau d with hon | heq | hoff
  · rw [slopeQ, ite_eq_left hon.le]
    apply (Q_active_deriv hm (ha hon)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hon] with arg harg
    exact ite_eq_left (le_of_lt harg)
  · subst tau
    have hz : priceQ d d = 0 := by simp [priceQ, priceArg]
    have hl : HasDerivWithinAt (priceQ d) 0 (Set.Iic d) d := by
      have hleft := Q_active_deriv (tau := d) hm (by simp [priceArg])
      rw [show Real.sin d / priceArg d d - Real.sin d = 0 by simp [priceArg]] at hleft
      exact hleft.hasDerivWithinAt.congr (fun arg harg => ite_eq_left harg) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (priceQ d) 0 (Set.Ici d) d := by
      refine (hasDerivAt_const d (0 : ℝ)).hasDerivWithinAt.congr ?_ hz
      intro arg harg
      rcases (show d ≤ arg from harg).eq_or_lt with rfl | h
      · exact hz
      · exact ite_eq_right (not_le.mpr h)
    have hall := hl.union hr
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hall
    simpa only [show slopeQ d d = 0 by simp [slopeQ, priceArg]] using hall
  · rw [slopeQ, ite_eq_right (not_le.mpr hoff)]
    apply (hasDerivAt_const tau (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hoff] with arg harg
    exact ite_eq_right (not_le.mpr harg)

noncomputable def priceH (c d x z : ℝ) :=
  x * (Real.cos z - Real.cos c) + Real.sin c * (z - c) -
    Real.sin c / Real.sin d * priceQ d (Real.pi / 2 - z)

noncomputable def slopeH (c d x z : ℝ) :=
  Real.sin c - x * Real.sin z + Real.sin c / Real.sin d * slopeQ d (Real.pi / 2 - z)

noncomputable def tangent (c d x z : ℝ) :=
  priceH c d x z + max (-z * slopeH c d x z) ((Real.pi / 2 - z) * slopeH c d x z)

theorem priceH_hasDerivAt (c x : ℝ)
    (hq : HasDerivAt (priceQ d) (slopeQ d (Real.pi / 2 - z)) (Real.pi / 2 - z)) :
    HasDerivAt (priceH c d x) (slopeH c d x z) z := by
  have hcomp := hq.comp z ((hasDerivAt_id' z).const_sub (Real.pi / 2))
  convert ((((Real.hasDerivAt_cos z).sub_const (Real.cos c)).const_mul x).add
    (((hasDerivAt_id' z).sub_const c).const_mul (Real.sin c))).sub
    (hcomp.const_mul (Real.sin c / Real.sin d)) using 1
  · rfl
  · unfold slopeH
    ring

variable {low high arg base lag point : ℝ}

theorem segment {fn slope : ℝ → ℝ} (hl : low ≤ high)
    (hd : ∀ val ∈ Set.Icc low high, HasDerivAt fn (slope val) val) :
    ∃ val ∈ Set.Icc low high, fn high - fn low = slope val * (high - low) := by
  rcases hl.eq_or_lt with rfl | hlt
  · exact ⟨_, Set.left_mem_Icc.mpr le_rfl, by ring⟩
  obtain ⟨val, hv, he⟩ := exists_hasDerivAt_eq_slope fn slope hlt
    (fun val hv => (hd val hv).continuousAt.continuousWithinAt)
    (fun val hv => hd val (Set.Ioo_subset_Icc_self hv))
  exact ⟨val, Set.Ioo_subset_Icc_self hv, ((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm⟩

theorem increasing {fn slope : ℝ → ℝ} (hl : low ≤ high)
    (hd : ∀ val ∈ Set.Icc low high, HasDerivAt fn (slope val) val)
    (hb : ∀ val ∈ Set.Icc low high, 0 ≤ slope val) : fn low ≤ fn high := by
  obtain ⟨val, hv, he⟩ := segment hl hd
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (hb val hv) (sub_nonneg.mpr hl) : 0 ≤ fn high - fn low)

def InteriorAngle (arg : ℝ) := 0 < arg ∧ arg < π / 2

theorem InteriorAngle.sine (ha : InteriorAngle arg) : 0 < Real.sin arg :=
  Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.1, ha.2])

theorem InteriorAngle.cosine (ha : InteriorAngle arg) : 0 < Real.cos arg :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, ha.2], ha.2⟩

theorem InteriorAngle.price_pos (ha : InteriorAngle arg) : 0 < priceM arg :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos ha.sine)) (mul_pos (by norm_num) ha.cosine)

theorem InteriorAngle.arg_pos (ha : InteriorAngle arg) (val : ℝ) : 0 < priceArg arg val := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ ha.price_pos, one_mul, priceM, lt_div_iff₀ (mul_pos (by norm_num) ha.cosine)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.cos_le_one val) ha.cosine.le,
    Real.sin_sq_add_cos_sq arg, sq_pos_of_pos ha.sine, sq_nonneg (1 - Real.cos arg)]

theorem slope_inc (hb : InteriorAngle base) (hl : 0 ≤ low) (hh : low ≤ high) :
    slopeQ base low ≤ slopeQ base high := by
  let fn := fun val => Real.sin val / priceArg base val
  have clip (val : ℝ) : slopeQ base val = fn (min base val) - Real.sin base := (Q_clip base val).2
  rw [clip, clip, sub_le_sub_iff_right]
  let derivFn := fun val => (Real.cos val * priceArg base val -
    Real.sin val * (Real.sin val / priceM base)) / priceArg base val ^ 2
  apply increasing (slope := derivFn) (min_le_min le_rfl hh)
  · intro val _
    have harg : HasDerivAt (priceArg base) (Real.sin val / priceM base) val := by
      have hg := (((Real.hasDerivAt_cos val).sub_const (Real.cos base)).div_const (priceM base)).const_sub 1
      rw [neg_div, neg_neg] at hg
      exact hg
    exact (Real.hasDerivAt_sin val).div harg (hb.arg_pos val).ne'
  · intro val hv
    have hv0 : 0 ≤ val := (le_min hb.1.le hl).trans hv.1
    have hvb : val ≤ base := hv.2.trans (min_le_left _ _)
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hv0 (by linarith [hb.1,hb.2]) hvb
    have hp := hb.price_pos
    have hc0 := hb.cosine
    apply div_nonneg _ (sq_nonneg _)
    have he : priceM base * Real.cos base = 10 / 9 * Real.sin base ^ 2 := by
      unfold priceM
      field_simp
    have hm := mul_le_mul_of_nonneg_right hc (add_pos hp hc0).le
    unfold priceArg
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq val, Real.sin_sq_add_cos_sq base, sq_nonneg (Real.sin base)]

theorem Q_eq (base val : ℝ) : Q_c base val = priceQ base val := by
  rcases lt_trichotomy val base with h | rfl | h
  · simp only [Q_c, priceQ, ite_eq_left h, ite_eq_left h.le, priceArg, priceM, M_c]
    ring
  · simp [Q_c, priceQ, priceArg]
  · simp [Q_c, priceQ, not_lt.mpr h.le, not_le.mpr h]

theorem Q_positive (hb : InteriorAngle base) (hv : 0 ≤ arg) : 0 ≤ Q_c base arg := by
  rw [Q_eq]
  by_cases hc : arg ≤ base
  · obtain ⟨val, hval, he⟩ := segment (fn := priceQ base) (slope := slopeQ base) hc
      (fun val hval => priceQ_hasDerivAt (hv.trans hval.1) hb.1.le hb.2 (fun _ => (hb.arg_pos val).ne'))
    have hneg := slope_inc hb (hv.trans hval.1) hval.2
    rw [show slopeQ base base = 0 by simp [slopeQ, priceArg]] at hneg
    rw [show priceQ base base = 0 by simp [priceQ, priceArg]] at he
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hc)]
  · simp [priceQ, hc]

theorem H_anti (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (ha : 0 ≤ low) (hh : low ≤ high) (ht : high ≤ π / 2) :
    slopeH lag base point high ≤ slopeH lag base point low := by
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht hh
  exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hp) _)
    (mul_le_mul_of_nonneg_left (slope_inc hb (sub_nonneg.mpr ht) (sub_le_sub_left hh _))
      (div_pos hl.sine hb.sine).le)

theorem H_tangent (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (ha : arg ∈ Set.Icc (0 : ℝ) (π / 2)) (hv : high ∈ Set.Icc lag (π / 2)) :
    corrected lag base point high ≤ tangent lag base point arg := by
  have hd (val : ℝ) (ht : val ≤ π / 2) : HasDerivAt (priceH lag base point)
      (slopeH lag base point val) val := priceH_hasDerivAt _ _
    (priceQ_hasDerivAt (sub_nonneg.mpr ht) hb.1.le hb.2 (fun _ => (hb.arg_pos _).ne'))
  have hv0 := hl.1.le.trans hv.1
  have slope : priceH lag base point high - priceH lag base point arg ≤
      (high - arg) * slopeH lag base point arg := by
    rcases le_total arg high with h | h
    · obtain ⟨val, hval, he⟩ := segment h (fun val hval => hd val (hval.2.trans hv.2))
      rw [he, mul_comm]
      exact mul_le_mul_of_nonneg_left (H_anti hl hb hp ha.1 hval.1 (hval.2.trans hv.2)) (sub_nonneg.mpr h)
    · obtain ⟨val, hval, he⟩ := segment h (fun val hval => hd val (hval.2.trans ha.2))
      have mono := H_anti hl hb hp (hv0.trans hval.1) hval.2 ha.2
      linarith [mul_le_mul_of_nonneg_right mono (sub_nonneg.mpr h)]
  unfold corrected D_c tangent
  rw [Q_eq]
  change priceH lag base point high ≤ _
  rw [← sub_le_iff_le_add']
  apply slope.trans
  rcases le_total 0 (slopeH lag base point arg) with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hv.2 _) h)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (by linarith) h)

theorem corrected_drop (hl : InteriorAngle lag) (hb : InteriorAngle base)
    (hv : high ∈ Set.Icc lag (π / 2)) (point : ℝ) :
    corrected lag base point high ≤ D_c lag point high :=
  sub_le_self _ (mul_nonneg (div_pos hl.sine hb.sine).le (Q_positive hb (sub_nonneg.mpr hv.2)))

theorem left_price (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (hv : high ∈ Set.Icc lag (π / 2)) :
    corrected lag base point high ≤ Real.sin lag * (π / 2 - lag) := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hl.1.le (by linarith [hv.2, Real.pi_pos]) hv.1
  apply (corrected_drop hl hb hv _).trans
  exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hc))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 _) hl.sine.le)

theorem F_upper (hl : InteriorAngle lag) {bound : ℝ}
    (h : ∀ val ∈ Set.Icc lag (π / 2), corrected lag base point val ≤ bound) :
    F_cd lag base point ≤ bound := by
  apply csSup_le ((Set.nonempty_Icc.mpr hl.2.le).image _)
  rintro _ ⟨val,hv,rfl⟩
  exact h val hv

theorem phi_deriv (hp : 0 < point) : HasDerivAt Phi (1 - 1 / point) point := by
  simpa only [Phi, one_div] using!
    ((hasDerivAt_id' point).sub_const 1).sub (Real.hasDerivAt_log hp.ne')

theorem phi_anti (hl : 0 < low) (hm : low ≤ high) (hh : high ≤ 1) : Phi high ≤ Phi low := by
  obtain ⟨val, hv, he⟩ := segment (fn := Phi) (slope := fun val => 1 - 1 / val) hm
    (fun _ h => phi_deriv (hl.trans_le h.1))
  have hn : 1 - 1 / val ≤ 0 := sub_nonpos.mpr ((one_le_div (hl.trans_le hv.1)).mpr (hv.2.trans hh))
  exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hm)))

theorem phi_quad (hp : 0 < point) (hu : point ≤ 1) : (1 - point) ^ 2 / 2 ≤ Phi point := by
  let fn := fun val => Phi val - (1 - val) ^ 2 / 2
  have hd (val : ℝ) (hv : val ∈ Set.Icc point 1) :
      HasDerivAt fn (1 - 1 / val + (1 - val)) val := by
    convert (phi_deriv (hp.trans_le hv.1)).sub
      ((((hasDerivAt_id' val).const_sub 1).pow 2).div_const 2) using 1
    ring
  obtain ⟨val,hv,he⟩ := segment hu hd
  have hn : 1 - 1 / val + (1 - val) ≤ 0 := by
    have hvp := hp.trans_le hv.1
    field_simp
    nlinarith [sq_nonneg (1 - val)]
  have hh := he.trans_le (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hu))
  have h1 : fn 1 = 0 := by simp [fn, Phi]
  rw [h1] at hh
  dsimp only [fn] at hh
  linarith

theorem D_deriv (lag point val : ℝ) : HasDerivAt (D_c lag point)
    (Real.sin lag - point * Real.sin val) val := by
  convert (((Real.hasDerivAt_cos val).sub_const (Real.cos lag)).const_mul point).add
    (((hasDerivAt_id' val).sub_const lag).const_mul (Real.sin lag)) using 1
  · rfl
  · ring

theorem cutoff (hl : InteriorAngle lag) (hp : 0 < point) (hu : point ≤ 1)
    (hv : high ∈ Set.Icc lag (π / 2)) :
    ∃ mid ∈ Set.Icc lag high, point * Real.sin mid ≤ Real.sin lag ∧
      D_c lag point high ≤ D_c lag point mid := by
  by_cases hs : point * Real.sin high ≤ Real.sin lag
  · exact ⟨high, ⟨hv.1,le_rfl⟩,hs,le_rfl⟩
  have hstart := mul_le_of_le_one_left hl.sine.le hu
  obtain ⟨mid,hm,he⟩ := intermediate_value_Icc hv.1
    (show ContinuousOn (fun val => point * Real.sin val) _ from
      (continuous_const.mul Real.continuous_sin).continuousOn)
    (show Real.sin lag ∈ Set.Icc (point * Real.sin lag) (point * Real.sin high) from
      ⟨hstart, le_of_not_ge hs⟩)
  refine ⟨mid,hm,le_of_eq he,?_⟩
  obtain ⟨val,hval,hd⟩ := segment hm.2 (fun val _ => D_deriv lag point val)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hl.1, hm.1, Real.pi_pos])
    (hval.2.trans hv.2) hval.1
  have hd0 : Real.sin lag ≤ point * Real.sin val :=
    (le_of_eq he.symm).trans (mul_le_mul_of_nonneg_left hsin hp.le)
  exact sub_nonpos.mp (hd.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd0)
    (sub_nonneg.mpr hm.2)))

theorem right_price (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 < point)
    (hu : point ≤ 1) (hv : high ∈ Set.Icc lag (π / 2))
    (hs : Real.sin lag ^ 2 + 81 / 100 * Real.cos lag ^ 2 < point ^ 2) :
    corrected lag base point high ≤ M_c lag * Phi point := by
  obtain ⟨mid,hm,he,hmax⟩ := cutoff hl hp hu hv
  refine (corrected_drop hl hb hv point).trans (hmax.trans ?_)
  have hc := hl.cosine
  have hmid := hm.2.trans hv.2
  have hmc := Real.cos_nonneg_of_mem_Icc (x := mid) ⟨by linarith [hl.1,hm.1,Real.pi_pos], hmid⟩
  have hms := Real.sin_nonneg_of_nonneg_of_le_pi (hl.1.le.trans hm.1) (by linarith [Real.pi_pos])
  have hsq : 9 / 10 * Real.cos lag ≤ point * Real.cos mid := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hp.le hms) he 2
    have h2 := congrArg (fun num : ℝ => point ^ 2 * num) (Real.sin_sq_add_cos_sq mid)
    nlinarith [mul_nonneg hp.le hmc]
  let penalty := fun val => Real.sin lag * (1 - point) * (val - lag) -
    9 / 20 * Real.cos lag * (val - lag) ^ 2 - D_c lag point val
  have hbound : penalty lag ≤ penalty mid := by
    refine increasing (slope := fun val => point * (Real.sin val - Real.sin lag) -
      9 / 10 * Real.cos lag * (val - lag)) hm.1 ?_ ?_
    · intro val _
      have ht := (hasDerivAt_id' val).sub_const lag
      convert (((ht.const_mul (Real.sin lag * (1 - point))).sub
        ((ht.pow 2).const_mul (9 / 20 * Real.cos lag))).sub (D_deriv lag point val)) using 1
      ring
    · intro val hval
      obtain ⟨aux,ha,heq⟩ := segment hval.1 (fun arg _ => Real.hasDerivAt_sin arg)
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (hl.1.le.trans ha.1)
        (by linarith [Real.pi_pos]) (ha.2.trans hval.2)
      rw [heq, ← mul_assoc]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (hsq.trans (mul_le_mul_of_nonneg_left hcos hp.le)) (sub_nonneg.mpr hval.1))
  have hz : penalty lag = 0 := by simp [penalty, D_c]
  rw [hz] at hbound
  dsimp only [penalty] at hbound
  apply le_trans (sub_nonneg.mp hbound)
  have hpos : 0 < M_c lag := hl.price_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_quad hp hu) hpos.le)
  unfold M_c
  field_simp
  nlinarith [sq_nonneg (10 * Real.sin lag * (1 - point) - 9 * Real.cos lag * (mid - lag))]

theorem good_grid {order count idx : ℕ} (he : order = 2 * count + 1) (hi : idx ∈ Icc 1 count) :
    InteriorAngle (angle order idx) := by
  have hpos : 0 < order := by omega
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hi' : 0 < idx := by omega
  unfold InteriorAngle angle
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : (0 : ℝ) < order)).mpr ?_⟩
  have ht : (2 : ℝ) * idx < order := by exact_mod_cast (show 2 * idx < order by omega)
  linarith [mul_lt_mul_of_pos_right ht Real.pi_pos]

theorem left_ray (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point) :
    F_cd lag base point ≤ Real.sin lag * (Real.pi / 2 - lag) :=
  F_upper hl (fun _ hv => left_price hl hb hp hv)

theorem right_ray (hl : InteriorAngle lag) (hb : InteriorAngle base)
    (hp : point ∈ Set.Ioo (0 : ℝ) 1) (hs : 100 * point ^ 2 + 19 * Real.cos lag ^ 2 > 100) :
    F_cd lag base point ≤ M_c lag * Phi point :=
  F_upper hl (fun _ hv => right_price hl hb hp.1 hp.2.le hv
    (by linarith [Real.sin_sq_add_cos_sq lag]))

theorem tangent_upper (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (ha : arg ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : F_cd lag base point ≤ tangent lag base point arg :=
  F_upper hl (fun _ hv => H_tangent hl hb hp ha hv)

theorem div_bounds (num : ℕ) {den : ℕ} (hd : 0 < den) :
    ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / den ∧
      (num : ℝ) / den < ((num / den : ℕ) : ℝ) + 1 := by
  have hp : (0 : ℝ) < den := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self num den
  · apply (div_lt_iff₀ hp).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (num / den))

noncomputable def logSeries (arg : ℝ) : ℕ → ℝ
  | 0 => 2 / 19
  | idx + 1 => 2 / ((17 - 2 * idx : ℕ) : ℝ) + logSeries arg idx * arg ^ 2

set_option maxHeartbeats 1400000 in
theorem logSeries_eq (arg : ℝ) :
    logSeries arg 9 * arg = 2 * ∑ idx ∈ range 10, arg ^ (2 * idx + 1) / (2 * idx + 1) := by
  norm_num [logSeries, Finset.sum_range_succ]
  ring

noncomputable def logRatio (arg : ℝ) := Real.log ((1 + arg) / (1 - arg))

theorem logSeries_bounds (ha : 0 ≤ arg) (hb : arg ≤ 1 / 3) :
    logSeries arg 9 * arg ≤ logRatio arg ∧
      logRatio arg ≤ logSeries arg 9 * arg + 1 / 10000000000 := by
  have ha1 : arg < 1 := by linarith
  rw [logSeries_eq, logRatio]
  constructor
  · linarith only [Real.sum_range_le_log_div ha ha1 10]
  have he := Real.log_div_le_sum_range_add ha ha1 11
  rw [Finset.sum_range_succ] at he
  have hp : arg ^ (2 * 10 + 1) ≤ (1 / 3 : ℝ) ^ 21 := pow_le_pow_left₀ ha hb _
  have hq : arg ^ (2 * 11 + 1) ≤ (1 / 3 : ℝ) ^ 23 := pow_le_pow_left₀ ha hb _
  have hd : (8 : ℝ) / 9 ≤ 1 - arg ^ 2 := by nlinarith
  have ht := (div_le_div_of_nonneg_right hq (by linarith : 0 ≤ 1 - arg ^ 2)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd)
  have hu := div_le_div_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 2 * (↑(10 : ℕ) : ℝ) + 1)
  linarith only [he, ht, hu]

theorem logRatio_inc (hl : 0 ≤ low) (hm : low ≤ high) (hh : high ≤ 1 / 3) :
    logRatio low ≤ logRatio high ∧ logRatio high ≤ logRatio low + 3 * (high - low) := by
  have hp : 0 < 1 - high := by linarith
  have hq : 0 < 1 - low := by linarith
  have ha : 0 < 1 + low := by linarith
  have hb : 0 < 1 + high := by linarith
  unfold logRatio
  constructor
  · apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hq hp]
    linarith
  · have hv := Real.log_le_sub_one_of_pos (by positivity : 0 < ((1 + high) / (1 - high)) /
        ((1 + low) / (1 - low)))
    rw [Real.log_div (by positivity) (by positivity), div_div_div_eq] at hv
    have hd : 2 / 3 ≤ (1 - high) * (1 + low) := by nlinarith
    have hden := mul_pos hp ha
    have hres : (1 + high) * (1 - low) / ((1 - high) * (1 + low)) ≤ 1 + 3 * (high - low) := by
      rw [div_le_iff₀ hden]
      linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hm)]
    linarith

theorem log_reduce_error {num den mid : ℝ} (hd : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2 * den)
    (hm : 0 ≤ mid) (hm1 : mid ≤ (num - den) / (num + den))
    (hm2 : (num - den) / (num + den) < mid + 1 / 10000000000) :
    logSeries mid 9 * mid ≤ Real.log (num / den) ∧
    Real.log (num / den) ≤ logSeries mid 9 * mid + 4 / 10000000000 := by
  have hn := hd.trans_le hlo
  have hu : (num - den) / (num + den) ≤ 1 / 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 := logRatio_inc hm hm1 hu
  have h2 := logSeries_bounds hm (hm1.trans hu)
  have he : logRatio ((num - den) / (num + den)) = Real.log (num / den) := by
    unfold logRatio
    congr 1
    have hp : 0 < 1 - (num - den) / (num + den) := by linarith
    rw [div_eq_div_iff hp.ne' hd.ne']
    field_simp
    ring
  rw [he] at h1
  exact ⟨h2.1.trans h1.1, by linarith [h1.2,h2.2]⟩

theorem phi_support {arg point : ℝ} (ha : 0 < arg) (hp : 0 < point) :
    Phi arg + (1 - 1 / arg) * (point - arg) ≤ Phi point := by
  have he := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at he
  unfold Phi
  field_simp at he ⊢
  linarith

theorem convex_ceiling {fn : ℝ → ℝ} {left right start stop slope : ℝ}
    (hu : left < right) (hc : ConvexOn ℝ (Set.Icc left right) fn)
    (hs : fn left ≤ start) (ht : fn right ≤ stop) (he : start - stop = slope * (right - left))
    (hx : x ∈ Set.Icc left right) : fn x ≤ start - slope * (x - left) := by
  have hp := sub_pos.mpr hu
  have hl := sub_nonneg.mpr hx.1
  have hr := sub_nonneg.mpr hx.2
  have hw : (right - x) / (right - left) + (x - left) / (right - left) = 1 := by
    rw [← add_div, div_eq_iff hp.ne']
    ring
  have hb := hc.2 (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le)
    (div_nonneg hr hp.le) (div_nonneg hl hp.le) hw
  simp only [smul_eq_mul] at hb
  rw [show (right - x) / (right - left) * left + (x - left) / (right - left) * right = x by
    field_simp; ring] at hb
  apply hb.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hs (div_nonneg hr hp.le))
    (mul_le_mul_of_nonneg_left ht (div_nonneg hl hp.le))).trans
  rw [show stop = start - slope * (right - left) by linarith]
  field_simp
  exact le_of_eq (by ring)

theorem line_support {arg point weight slope start left : ℝ} (ha : 0 < arg)
    (hp : 0 < point) (hw : 0 < weight)
    (hval : start - slope * (arg - left) ≤ weight * Phi arg)
    (hs : 0 ≤ (weight * (1 - 1 / arg) + slope) * (point - arg)) :
    start - slope * (point - left) ≤ weight * Phi point := by
  linarith only [hs, hval, mul_le_mul_of_nonneg_left (phi_support ha hp) hw.le]

theorem line_global {point weight slope start left : ℝ} (hp : 0 < point)
    (hw : 0 < weight) (hs : 0 ≤ slope)
    (ht : start + slope * left ≤ weight * Real.log ((weight + slope) / weight)) :
    start - slope * (point - left) ≤ weight * Phi point := by
  let root := weight / (weight + slope)
  have hr : 0 < root := by unfold root; positivity
  apply line_support hr hp hw
  · unfold Phi
    have he : Real.log root = -Real.log ((weight + slope) / weight) := by
      rw [← Real.log_inv, inv_div]
    rw [he]
    have hroot : (weight + slope) * root = weight := by unfold root; field_simp
    linarith
  · have he : weight * (1 - 1 / root) + slope = 0 := by
      unfold root
      field_simp
      ring
    rw [he, zero_mul]

open FastCore

theorem up_bounds (num : ℕ) {den : ℕ} (hd : 0 < den) : (num : ℝ) / den ≤ (up num den : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < den)).mpr
  unfold up
  have he := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((num + den - 1) / den))
  rw [Nat.succ_mul] at he
  exact_mod_cast (show num ≤ (num + den - 1) / den * den by omega)

theorem unit_cast : (unit : ℝ) = 10000000000 := by norm_num [unit]

theorem unit_pos : 0 < unit := by decide

theorem horner_sound (ratio count : ℕ) (hc : count ≤ 9)
    (hr : (ratio : ℝ) / 10000000000 ≤ 1 / 3) :
    let target := 10000000000 * logSeries ((ratio : ℝ) / 10000000000) count
    (horner (ratio * ratio) count : ℝ) ≤ target ∧
      target ≤ (horner (ratio * ratio) count : ℝ) + 3 := by
  induction count with
  | zero =>
    have hb := div_bounds (2 * unit) (den := 19) (by decide)
    simp only [Nat.cast_mul, Nat.cast_ofNat, unit_cast] at hb
    simp only [horner, logSeries]
    constructor <;> linarith
  | succ count ih =>
    specialize ih (by omega)
    have hq := div_bounds (2 * unit) (den := 17 - 2 * count) (by omega)
    have hp := div_bounds (horner (ratio * ratio) count * (ratio * ratio)) (den := FastCore.sq) (by decide)
    have hfactor : 0 ≤ ((ratio : ℝ) / 10000000000) ^ 2 := sq_nonneg _
    have hl := mul_le_mul_of_nonneg_right ih.1 hfactor
    have hu := mul_le_mul_of_nonneg_right ih.2 hfactor
    have hs := pow_le_pow_left₀ (by positivity) hr 2
    simp only [Nat.cast_mul, Nat.cast_ofNat, show (FastCore.sq : ℝ) = 100000000000000000000 by
      norm_num [FastCore.sq, unit], unit_cast] at hq hp
    simp only [horner, Nat.cast_add, logSeries, mul_add, ← mul_div_assoc]
    constructor <;> linarith only [hl,hu,hq.1,hq.2,hp.1,hp.2,hs]

theorem core_sound {small large : ℕ} (hs : 0 < small) (hl : small ≤ large) (hu : large ≤ 2 * small) :
    (core small large : ℝ) / unit ≤ Real.log ((large : ℝ) / small) ∧
    Real.log ((large : ℝ) / small) ≤ ((core small large : ℝ) + 6) / unit := by
  let ratio := unit * (large - small) / (large + small)
  have hr : (ratio : ℝ) ≤ (10000000000 * ((large : ℝ) - small)) / (large + small : ℝ) ∧
      (10000000000 * ((large : ℝ) - small)) / (large + small : ℝ) < (ratio : ℝ) + 1 := by
    simpa only [ratio, Nat.cast_mul, unit_cast, Nat.cast_add, Nat.cast_sub hl] using
      div_bounds (unit * (large - small)) (den := large + small) (by omega)
  have hr1 : (ratio : ℝ) / 10000000000 ≤ ((large : ℝ) - small) / (large + small : ℝ) := by
    rw [mul_div_assoc] at hr
    linarith [hr.1]
  have hr2 : ((large : ℝ) - small) / (large + small : ℝ) < (ratio : ℝ) / 10000000000 + 1 / 10000000000 := by
    rw [mul_div_assoc] at hr
    linarith [hr.2]
  have hs' : (0 : ℝ) < small := by exact_mod_cast hs
  have hl' : (small : ℝ) ≤ large := by exact_mod_cast hl
  have hu' : (large : ℝ) ≤ 2 * small := by exact_mod_cast hu
  have hb := log_reduce_error hs' hl' hu' (by positivity) hr1 hr2
  have hr3 := hr1.trans (show ((large : ℝ) - small) / (large + small : ℝ) ≤ 1 / 3 by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (large + small : ℝ))]; linarith)
  have hh := horner_sound ratio 9 le_rfl hr3
  have hlower := mul_le_mul_of_nonneg_right hh.1 (Nat.cast_nonneg ratio : (0 : ℝ) ≤ ratio)
  have hupper := mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg ratio : (0 : ℝ) ≤ ratio)
  have hd := div_bounds (horner (ratio * ratio) 9 * ratio) unit_pos
  simp only [Nat.cast_mul, unit_cast] at hd
  rw [unit_cast]
  change ((horner (ratio * ratio) 9 * ratio / unit : ℕ) : ℝ) / 10000000000 ≤ _ ∧
    _ ≤ (((horner (ratio * ratio) 9 * ratio / unit : ℕ) : ℝ) + 6) / 10000000000
  constructor <;> linarith only [hd.1,hd.2,hlower,hupper,hb.1,hb.2,hr3]

theorem log_two_lower : (6931471804 : ℝ) / unit ≤ Real.log 2 := by
  have ht := (core_sound (small := 1) (large := 2) (by decide) (by decide) (by decide)).1
  rw [show core 1 2 = 6931471804 by decide] at ht
  simpa only [Nat.cast_one, div_one, Nat.cast_ofNat] using ht

theorem reduceLog_sound (num den fuel : ℕ) (hd : 0 < den) (hn : den ≤ num) :
    (reduceLog num den fuel : ℝ) / unit ≤ Real.log ((num : ℝ) / den) := by
  induction fuel generalizing den with
  | zero =>
    simp only [reduceLog, Nat.cast_zero, zero_div]
    exact Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < den)).mpr (by exact_mod_cast hn))
  | succ fuel ih =>
    rw [reduceLog]
    split
    · rename_i h
      have hi := add_le_add log_two_lower (ih (2 * den) (by omega) h)
      have hnum : 0 < num := by omega
      rw [← Real.log_mul (by norm_num) (by positivity), ← add_div] at hi
      rw [Nat.cast_add, Nat.cast_ofNat]
      have he : 2 * ((num : ℝ) / ↑(2 * den : ℕ)) = (num : ℝ) / den := by
        push_cast
        field_simp
      rwa [he] at hi
    · exact (core_sound hd hn (by omega)).1

theorem phi_sound {num : ℕ} (hp : 0 < num) (hb : num ≤ unit) :
    (phi num : ℝ) / unit ≤ Phi ((num : ℝ) / unit) := by
  have hu := unit_pos
  have hq := reduceLog_sound unit num 40 hp hb
  rw [show (unit : ℝ) / num = ((num : ℝ) / unit)⁻¹ by rw [inv_div], Real.log_inv] at hq
  unfold phi
  by_cases ht : unit - num ≤ reduceLog unit num 40
  · rw [Nat.cast_sub ht, Nat.cast_sub hb, sub_div, sub_div, div_self (by positivity : (unit : ℝ) ≠ 0)]
    unfold Phi
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht), Nat.cast_zero, zero_div]
    exact Phi_nonneg (by positivity)

noncomputable def scaled (num : ℕ) : ℝ := (num : ℝ) / (unit : ℝ)

theorem scaled_pos {num : ℕ} (hp : 0 < num) : 0 < scaled num :=
  div_pos (by exact_mod_cast hp) (by exact_mod_cast unit_pos)

theorem scaled_lt {num den : ℕ} (hp : num < den) : scaled num < scaled den :=
  div_lt_div_of_pos_right (by exact_mod_cast hp) (by exact_mod_cast unit_pos)

theorem scaled_le {num den : ℕ} (hp : num ≤ den) : scaled num ≤ scaled den :=
  div_le_div_of_nonneg_right (by exact_mod_cast hp) (Nat.cast_nonneg _)

theorem scaled_unit : scaled unit = 1 := by
  unfold scaled
  exact div_self (by have := unit_pos; positivity)

theorem scaled_lam : scaled lam = 9999 / 10000 := by norm_num [scaled, lam, unit]

theorem cost_ok {cost val : ℕ} (hp : 0 < val) (hu : val ≤ unit)
    (h : lam * phi val / unit > cost) : scaled cost ≤ scaled lam * Phi (scaled val) := by
  have hn := unit_pos
  refine (scaled_le h.le).trans ?_
  unfold scaled
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_sound hp hu) (by positivity : 0 ≤ (lam : ℝ) / unit))
  have hd := (div_bounds (lam * phi val) unit_pos).1
  rw [Nat.cast_mul] at hd
  apply (div_le_div_of_nonneg_right hd (Nat.cast_nonneg unit : (0 : ℝ) ≤ unit)).trans
  exact le_of_eq (by ring)

theorem chord_interior {left right first last : ℕ} (hw : left < right)
    (hh : first + up ((first - last) * left) (right - left) <
      lam * reduceLog (lam * (right - left) + unit * (first - last)) (lam * (right - left)) 40 / unit) :
    let slope := ((first - last : ℕ) : ℝ) / ((right - left : ℕ) : ℝ)
    scaled first + slope * scaled left ≤ scaled lam * Real.log ((scaled lam + slope) / scaled lam) := by
  let width := right - left
  let diff := first - last
  let den := lam * width
  let num := den + unit * diff
  have hl : 0 < lam := by decide
  have hu := unit_pos
  have hw' : 0 < width := Nat.sub_pos_of_lt hw
  have hd : 0 < den := Nat.mul_pos hl hw'
  have logarithm := reduceLog_sound num den 40 hd (Nat.le_add_right _ _)
  have rounding := (div_bounds (lam * reduceLog num den 40) unit_pos).1
  rw [Nat.cast_mul] at rounding
  have upper := up_bounds (diff * left) hw'
  rw [Nat.cast_mul] at upper
  have hc : (first : ℝ) + (up (diff * left) width : ℝ) ≤
      ((lam * reduceLog num den 40 / unit : ℕ) : ℝ) := by exact_mod_cast hh.le
  have hab : ((scaled lam + (diff : ℝ) / width) / scaled lam) = (num : ℝ) / den := by
    dsimp only [scaled, num, den]
    push_cast
    field_simp
  change scaled first + (diff : ℝ) / width * scaled left ≤ scaled lam * Real.log _
  rw [hab]
  apply le_trans _ (mul_le_mul_of_nonneg_left logarithm (scaled_pos hl).le)
  have hr := div_le_div_of_nonneg_right (((add_le_add (le_refl (first : ℝ)) upper).trans hc).trans rounding)
    (Nat.cast_nonneg unit : (0 : ℝ) ≤ unit)
  unfold scaled
  convert hr using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem chord_sound {left right first last : ℕ} {fn : ℝ → ℝ}
    (hl : 0 < left) (hw : left < right) (hr : right < unit)
    (hc : ConvexOn ℝ (Set.Icc (scaled left) (scaled right)) fn)
    (hs : fn (scaled left) ≤ scaled first) (ht : fn (scaled right) ≤ scaled last)
    (check : chord left right first last = true) (hx : x ∈ Set.Icc (scaled left) (scaled right)) :
    fn x ≤ 9999 / 10000 * Phi x := by
  rw [← scaled_lam]
  have hp := scaled_pos hl
  have hq := scaled_lt hw
  have hu := hq.trans (scaled_lt hr)
  rw [scaled_unit] at hu
  have hxp := hp.trans_le hx.1
  have hn := unit_pos
  have ha : 0 < lam := by decide
  have hz := scaled_pos ha
  have hwr : 0 < right - left := Nat.sub_pos_of_lt hw
  unfold chord at check
  dsimp only at check
  by_cases hde : first ≤ last
  · rw [Nat.sub_eq_zero_of_le hde, Nat.mul_zero, Nat.add_zero] at check
    have hd : 0 < lam * (right - left) := Nat.mul_pos ha hwr
    rw [ite_eq_right (not_le.mpr (Nat.mul_lt_mul_of_pos_right (hw.trans hr) hd)),
      ite_eq_left (Nat.mul_le_mul_right _ hr.le), decide_eq_true_eq] at check
    have upper := convex_ceiling (slope := 0) hq hc (hs.trans (scaled_le hde)) ht (by ring) hx
    simp only [zero_mul, sub_zero] at upper
    exact upper.trans ((cost_ok (hl.trans hw) hr.le check).trans
      (mul_le_mul_of_nonneg_left (phi_anti hxp hx.2 ((scaled_le hr.le).trans_eq scaled_unit)) hz.le))
  have hfl := le_of_not_ge hde
  let slope := ((first - last : ℕ) : ℝ) / ((right - left : ℕ) : ℝ)
  have he : scaled first - scaled last = slope * (scaled right - scaled left) := by
    unfold scaled slope
    rw [← sub_div, ← sub_div, ← Nat.cast_sub hfl, ← Nat.cast_sub hw.le]
    field_simp
  apply (convex_ceiling hq hc hs ht he hx).trans
  split at check
  · rename_i htest
    refine line_support hp hxp hz ?_ (mul_nonneg ?_ (sub_nonneg.mpr hx.1))
    · simpa using cost_ok hl (hw.trans hr).le (of_decide_eq_true check)
    · have hreal : (unit : ℝ) * (lam * (↑(right - left : ℕ) : ℝ)) ≤
          (left : ℝ) * (lam * (↑(right - left : ℕ) : ℝ) + unit * (↑(first - last : ℕ) : ℝ)) := by
        exact_mod_cast htest
      unfold scaled slope
      field_simp
      linarith only [hreal]
  split at check
  · rename_i htest
    refine line_support (hp.trans hq) hxp hz ?_ (mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.mpr hx.2))
    · rw [← he, sub_sub_cancel]
      exact cost_ok (hl.trans hw) hr.le (of_decide_eq_true check)
    · have hreal : (right : ℝ) * (lam * (↑(right - left : ℕ) : ℝ) + unit * (↑(first - last : ℕ) : ℝ)) ≤
          (unit : ℝ) * (lam * (↑(right - left : ℕ) : ℝ)) := by exact_mod_cast htest
      have hpr := hl.trans hw
      unfold scaled slope
      field_simp
      linarith only [hreal]
  · exact line_global hxp hz (by unfold slope; positivity)
      (chord_interior (first := first) (last := last) hw (of_decide_eq_true check))

theorem unsigned_obstruction (mid : ℕ) :
    let arg := 65 * Real.pi / 128
    arg ∈ Set.Icc (0 : ℝ) 1.6 ∧ 22 < |(mid : ℝ) - 1000000000000 * Real.cos arg| := by
  dsimp only
  have hp := Real.pi_pos
  have h1 := Real.mul_le_sin (x := Real.pi / 128) (by positivity) (by linarith)
  rw [show 2 / Real.pi * (Real.pi / 128) = 1 / 64 by field_simp; ring] at h1
  refine ⟨⟨by positivity, by linarith [Real.pi_lt_d2]⟩, ?_⟩
  rw [show 65 * Real.pi / 128 = Real.pi / 2 + Real.pi / 128 by ring, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  exact lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) mid]) (le_abs_self _)

theorem guard_cast : (guardUnit : ℝ) = 1000000000000 := by norm_num [guardUnit]

theorem guard_pos : 0 < guardUnit := by decide

noncomputable def stepFactor (angle : ℝ) (degree : ℕ) : ℝ :=
  angle ^ 2 / (((degree : ℝ) + 1) * (degree + 2))

noncomputable def powerTail (angle : ℝ) (degree : ℕ) : ℕ → ℝ
  | 0 => 1
  | count + 1 => 1 - stepFactor angle degree * powerTail angle (degree + 2) count

theorem tail_bounds {angle : ℝ} (hl : 0 ≤ angle) (hh : angle ≤ 1.6)
    (degree count : ℕ) (hd : 1 ≤ degree) : powerTail angle degree count ∈ Set.Icc (0 : ℝ) 1 := by
  induction count generalizing degree with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ count ih =>
    have ht := ih (degree + 2) (by omega)
    have hg : (1 : ℝ) ≤ degree := by exact_mod_cast hd
    have factor : stepFactor angle degree ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < ((degree : ℝ) + 1) * (degree + 2))).mpr
      nlinarith
    have hn : 0 ≤ stepFactor angle degree := by unfold stepFactor; positivity
    rw [powerTail]
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left ht.1 factor).trans ht.2), sub_le_self _ (mul_nonneg hn ht.1)⟩

theorem series_le (prodSq term degree count : ℕ) : series prodSq term degree count ≤ term := by
  cases count with
  | zero => exact le_rfl
  | succ count => rw [series]; exact Nat.sub_le _ _

noncomputable def atGuard (num : ℕ) := (num : ℝ) / guardUnit

theorem series_step (num term degree : ℕ) (hd : 1 ≤ degree) (hh : atGuard num ≤ 1.6) :
    let next := term * (num * num) / (guardUnit * guardUnit * (degree + 1) * (degree + 2))
    next ≤ term ∧ (next : ℝ) ≤ term * stepFactor (atGuard num) degree ∧
      (term : ℝ) * stepFactor (atGuard num) degree < (next : ℝ) + 1 := by
  have hg := guard_pos
  have he := div_bounds (term * (num * num))
    (den := guardUnit * guardUnit * (degree + 1) * (degree + 2)) (by positivity)
  have ha : (↑(term * (num * num) : ℕ) : ℝ) / ↑(guardUnit * guardUnit * (degree + 1) * (degree + 2) : ℕ) =
      term * stepFactor (atGuard num) degree := by
    unfold stepFactor atGuard
    push_cast
    field_simp
  rw [ha] at he
  refine ⟨?_,he⟩
  have hf : stepFactor (atGuard num) degree ≤ 1 := by
    have h1 : (1 : ℝ) ≤ degree := by exact_mod_cast hd
    have h2 : 0 ≤ atGuard num := by unfold atGuard; positivity
    apply (div_le_iff₀ (by positivity : 0 < ((degree : ℝ) + 1) * (degree + 2))).mpr
    nlinarith
  exact_mod_cast he.1.trans (mul_le_of_le_one_right (Nat.cast_nonneg term) hf)

theorem series_sound (num term degree count : ℕ) (hd : 1 ≤ degree) (hh : atGuard num ≤ 1.6) :
    |(series (num * num) term degree count : ℝ) - term * powerTail (atGuard num) degree count| ≤ count := by
  induction count generalizing term degree with
  | zero => simp [series, powerTail]
  | succ count ih =>
    let next := term * (num * num) / (guardUnit * guardUnit * (degree + 1) * (degree + 2))
    have hb := series_step num term degree hd hh
    have hl : 0 ≤ atGuard num := by unfold atGuard; positivity
    have ht := tail_bounds hl hh (degree + 2) count (by omega)
    have he := abs_le.mp (ih next (degree + 2) (by omega))
    have hu := (series_le (num * num) next (degree + 2) count).trans hb.1
    have hn : (0 : ℝ) ≤ term * stepFactor (atGuard num) degree - next := sub_nonneg.mpr hb.2.1
    have hm : (term : ℝ) * stepFactor (atGuard num) degree - next ≤ 1 := by
      have hlt : (term : ℝ) * stepFactor (atGuard num) degree < (next : ℝ) + 1 := hb.2.2
      linarith
    rw [series, Nat.cast_sub hu, powerTail, Nat.cast_succ, abs_le]
    constructor <;> linarith only [he.1,he.2, mul_nonneg hn ht.1, (mul_le_of_le_one_left ht.1 hm).trans ht.2]

theorem raw_argument {num den : ℕ} (hd : 0 < den) (hn : 2 * num ≤ den) :
    let exactAngle := angle den num
    let approx := atGuard (num * piG / den)
    0 ≤ approx ∧ approx ≤ exactAngle ∧ exactAngle ≤ Real.pi / 2 ∧
      exactAngle - approx ≤ 2 / 1000000000000 := by
  have hv := div_bounds (num * piG) hd
  rw [Nat.cast_mul, show (piG : ℝ) = 3141592653589 by norm_num [piG]] at hv
  have hp : (0 : ℝ) < den := by exact_mod_cast hd
  have ht : (2 : ℝ) * num ≤ den := by exact_mod_cast hn
  have hs := Nat.cast_nonneg (α := ℝ) num
  have hu := (le_div_iff₀ hp).mp hv.1
  have hw := (div_lt_iff₀ hp).mp hv.2
  dsimp only [angle, atGuard]
  rw [guard_cast]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000) hp]
    linarith [mul_le_mul_of_nonneg_left pi_bracket.1.le hs]
  · rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  · field_simp
    linarith [mul_le_mul_of_nonneg_left pi_bracket.2.le hs]

noncomputable def termAt (val : ℝ) (off idx : ℕ) :=
  val ^ (2 * idx + off) / (Nat.factorial (2 * idx + off) : ℝ)

theorem termAt_anti (ha : 0 ≤ arg) (hb : arg ≤ 1.6) (off : ℕ) :
    Antitone (fun idx => termAt arg off (idx + 1)) := by
  apply antitone_nat_of_succ_le
  intro idx
  dsimp only [termAt]
  rw [show 2 * (idx.succ + 1) + off = 2 * (idx + 1) + off + 2 by omega]
  generalize hn : 2 * (idx + 1) + off = deg
  have hd : (2 : ℝ) ≤ deg := by exact_mod_cast (show 2 ≤ deg by omega)
  rw [pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf := Nat.factorial_pos deg
  have hs : arg ^ 2 ≤ ((deg : ℝ) + 1 + 1) * (deg + 1 : ℝ) := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg ha deg)]

theorem trig_tail (ha : 0 ≤ arg) (hb : arg ≤ 1.6) (off terms : ℕ)
    (hs : Summable (termAt arg off)) :
    |(∑' idx, (-1 : ℝ) ^ idx * termAt arg off idx) -
      ∑ idx ∈ range (1 + terms), (-1 : ℝ) ^ idx * termAt arg off idx| ≤
        termAt arg off (terms + 1) := by
  let signed := fun idx : ℕ => (-1 : ℝ) ^ idx * termAt arg off idx
  have hshift : (fun idx => signed (idx + 1)) =
      (fun idx => -((-1 : ℝ) ^ idx * termAt arg off (idx + 1))) := by
    funext idx
    simp [signed, pow_succ]
  have ht := alternating_series_error_bound _ (termAt_anti ha hb off)
    ((summable_nat_add_iff 1).mpr hs) terms
  change |(∑' idx, signed idx) - ∑ idx ∈ range (1 + terms), signed idx| ≤ _
  rw [← Summable.sum_add_tsum_nat_add 1 (show Summable signed from hs.alternating),
    sum_range_add, add_sub_add_left_eq_sub]
  simp_rw [Nat.add_comm 1]
  rw [hshift, tsum_neg, Finset.sum_neg_distrib, neg_sub_neg, abs_sub_comm]
  exact ht

set_option maxHeartbeats 1200000 in
theorem sin_tail (ha : 0 ≤ arg) (hb : arg ≤ 1.6) :
    |Real.sin arg - arg * powerTail arg 1 7| ≤ 9 / 1000000000000 := by
  have hs : Summable (termAt arg 1) := (Real.hasSum_sinh arg).summable
  have he : Real.sin arg = ∑' idx, (-1 : ℝ) ^ idx * termAt arg 1 idx := by
    rw [Real.sin_eq_tsum]
    exact tsum_congr fun idx => by simp only [termAt, mul_div_assoc]
  have hp : arg * powerTail arg 1 7 = ∑ idx ∈ range (1 + 7), (-1 : ℝ) ^ idx * termAt arg 1 idx := by
    norm_num [sum_range_succ,termAt,powerTail,stepFactor,Nat.factorial]
    ring
  rw [he,hp]
  refine (trig_tail ha hb 1 7 hs).trans ?_
  change arg ^ 17 / (Nat.factorial 17 : ℝ) ≤ _
  exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hb 17) (by positivity))
    (by norm_num [Nat.factorial])

set_option maxHeartbeats 1200000 in
theorem cos_tail (ha : 0 ≤ arg) (hb : arg ≤ 1.6) :
    |Real.cos arg - powerTail arg 0 8| ≤ 9 / 1000000000000 := by
  have hs : Summable (termAt arg 0) := (Real.hasSum_cosh arg).summable
  have he : Real.cos arg = ∑' idx, (-1 : ℝ) ^ idx * termAt arg 0 idx := by
    rw [Real.cos_eq_tsum]
    exact tsum_congr fun idx => by simp only [termAt, Nat.add_zero, mul_div_assoc]
  have hp : powerTail arg 0 8 = ∑ idx ∈ range (1 + 8), (-1 : ℝ) ^ idx * termAt arg 0 idx := by
    norm_num [sum_range_succ,termAt,powerTail,stepFactor,Nat.factorial]
    ring
  rw [he,hp]
  refine (trig_tail ha hb 0 8 hs).trans ?_
  change arg ^ 18 / (Nat.factorial 18 : ℝ) ≤ _
  exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hb 18) (by positivity))
    (by norm_num [Nat.factorial])

theorem trig_move (hl : low ≤ high) (hh : high - low ≤ 2 / 1000000000000) :
    |Real.sin high - Real.sin low| ≤ 2 / 1000000000000 ∧
      |Real.cos high - Real.cos low| ≤ 2 / 1000000000000 := by
  obtain ⟨val,_,hs⟩ := segment hl (fun val _ => Real.hasDerivAt_sin val)
  obtain ⟨arg,_,hc⟩ := segment hl (fun arg _ => Real.hasDerivAt_cos arg)
  rw [hs,hc,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact ⟨(mul_le_of_le_one_left (sub_nonneg.mpr hl) (Real.abs_cos_le_one val)).trans hh,
    (mul_le_of_le_one_left (sub_nonneg.mpr hl) (Real.abs_sin_le_one arg)).trans hh⟩

def rawSin (arg : ℕ) := series (arg * arg) arg 1 7

def rawCos (arg : ℕ) := guardUnit - series (arg * arg)
  (guardUnit * (arg * arg) / (guardUnit * guardUnit * 2)) 2 7

theorem raw_sound {num den : ℕ} (hd : 0 < den) (hn : 2 * num ≤ den) :
    let idx := num * piG / den
    |(rawSin idx : ℝ) - 1000000000000 * Real.sin (angle den num)| < 22 ∧
    |(rawCos idx : ℝ) - 1000000000000 * Real.cos (angle den num)| < 22 := by
  let idx := num * piG / den
  obtain ⟨ha,hb,hc,he⟩ := raw_argument hd hn
  have hu : atGuard idx ≤ 1.6 := by unfold idx; linarith [Real.pi_lt_d2]
  have hs := abs_le.mp (sin_tail ha hu)
  have ht := abs_le.mp (cos_tail ha hu)
  have hmove := trig_move hb he
  have hsm := abs_le.mp hmove.1
  have hcm := abs_le.mp hmove.2
  have hidx : (idx : ℝ) = 1000000000000 * atGuard idx := by unfold atGuard; rw [guard_cast]; ring
  constructor
  · have hp := abs_le.mp (series_sound idx idx 1 7 (by decide) hu)
    have hmul := congrArg (fun val : ℝ => val * powerTail (atGuard idx) 1 7) hidx
    change |(rawSin idx : ℝ) - _| < _
    unfold rawSin
    norm_num only [Nat.cast_ofNat] at hp
    unfold idx at *
    rw [abs_lt]
    constructor <;> linarith only [hp.1,hp.2,hs.1,hs.2,hsm.1,hsm.2,hmul]
  · let first := guardUnit * (idx * idx) / (guardUnit * guardUnit * 2)
    have hstep := div_bounds (guardUnit * (idx * idx)) (den := guardUnit * guardUnit * 2) (by decide)
    have heq : (↑(guardUnit * (idx * idx) : ℕ) : ℝ) / ↑(guardUnit * guardUnit * 2 : ℕ) =
        1000000000000 * stepFactor (atGuard idx) 0 := by
      unfold stepFactor atGuard
      push_cast
      rw [guard_cast]
      ring
    rw [heq] at hstep
    have htail := tail_bounds ha hu 2 7 (by decide)
    have hlow := mul_le_mul_of_nonneg_right hstep.1 htail.1
    have hhigh := mul_le_mul_of_nonneg_right hstep.2.le htail.1
    have hp := abs_le.mp (series_sound idx first 2 7 (by decide) hu)
    norm_num only [Nat.cast_ofNat] at hp
    rw [powerTail] at ht
    have hncos : 0 ≤ Real.cos (angle den num) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos],hc⟩
    change |((guardUnit - series (idx * idx) first 2 7 : ℕ) : ℝ) - _| < _
    rw [abs_lt]
    have hguard := guard_cast
    by_cases hcheck : series (idx * idx) first 2 7 ≤ guardUnit
    · rw [Nat.cast_sub hcheck]
      unfold first idx at *
      constructor <;> linarith only [hguard,hp.1,hp.2,ht.1,ht.2,hcm.1,hcm.2,hlow,hhigh,htail.2]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hcheck), Nat.cast_zero]
      have hbad : (guardUnit : ℝ) ≤ series (idx * idx) first 2 7 := by exact_mod_cast le_of_not_ge hcheck
      unfold first idx at *
      constructor <;> linarith only [hguard,hbad,hncos,hp.1,hp.2,ht.1,ht.2,hcm.1,hcm.2,hlow,hhigh,htail.2]

theorem field_decode {data off width low word high : ℕ}
    (he : data = low + 2 ^ off * (word + 2 ^ width * high))
    (hl : low < 2 ^ off) (hw : word < 2 ^ width) : field data off width = word := by
  unfold field
  rw [he, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]

theorem raw_split (idx den : ℕ) : raw idx den =
    rawSin (idx * piG / den) + 2 ^ 40 * rawCos (idx * piG / den) := by
  dsimp only [raw, rawSin, rawCos]
  rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 40)]

theorem raw_fits {idx den : ℕ} (hd : 0 < den) (hi : 2 * idx ≤ den) :
    rawSin (idx * piG / den) < 2 ^ 40 ∧ rawCos (idx * piG / den) < 2 ^ 40 := by
  obtain ⟨hs,hc⟩ := raw_sound hd hi
  have he := Real.sin_le_one (angle den idx)
  have hf := Real.cos_le_one (angle den idx)
  have hl := (abs_lt.mp hs).2
  have hu := (abs_lt.mp hc).2
  constructor
  · exact_mod_cast (show (rawSin (idx * piG / den) : ℝ) < 2 ^ 40 by linarith)
  · exact_mod_cast (show (rawCos (idx * piG / den) : ℝ) < 2 ^ 40 by linarith)

theorem table_fits (den count : ℕ) (hd : 0 < den) (hc : ∀ idx < count, 2 * idx ≤ den) :
    table den count < 2 ^ (80 * count) := by
  induction count with
  | zero => simp [table]
  | succ count ih =>
    have ht := ih (fun idx hi => hc idx (by omega))
    obtain ⟨hs,hcos⟩ := raw_fits hd (hc count (by omega))
    have hw : raw count den < 2 ^ 80 := by rw [raw_split]; omega
    rw [table, Nat.shiftLeft_eq, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (80 * count))]
    have hres := Nat.mul_le_mul_right (2 ^ (80 * count)) (show raw count den + 1 ≤ 2 ^ 80 from hw)
    rw [Nat.succ_mul] at hres
    omega

theorem table_slot (den count idx : ℕ) (hi : idx < count) :
    ∃ high, table den count = table den idx + 2 ^ (80 * idx) * (raw idx den + 2 ^ 80 * high) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | h
    · subst count
      exact ⟨0, by rw [table, Nat.shiftLeft_eq]; ring⟩
    obtain ⟨high,hh⟩ := ih h
    refine ⟨high + raw count den * 2 ^ (80 * (count - (idx + 1))), ?_⟩
    rw [table, Nat.shiftLeft_eq, hh, show 80 * count = 80 * idx + 80 + 80 * (count - (idx + 1)) by omega,
      pow_add, pow_add]
    ring

theorem table_fields (den count idx : ℕ) (hd : 0 < den) (hi : idx < count) (hb : 2 * idx ≤ den) :
    field (table den count) (80 * idx) 40 = rawSin (idx * piG / den) ∧
      field (table den count) (80 * idx + 40) 40 = rawCos (idx * piG / den) := by
  obtain ⟨high,he⟩ := table_slot den count idx hi
  have hl := table_fits den idx hd (fun arg ha => by omega)
  obtain ⟨hs,hc⟩ := raw_fits hd hb
  rw [raw_split] at he
  constructor
  · refine field_decode (high := rawCos (idx * piG / den) + 2 ^ 40 * high) ?_ hl hs
    rw [he]
    ring
  · refine field_decode (low := table den idx + 2 ^ (80 * idx) * rawSin (idx * piG / den))
      (high := high) ?_ ?_ hc
    · rw [he,pow_add]
      ring
    · rw [pow_add]
      have hs' := Nat.mul_le_mul_left (2 ^ (80 * idx)) (show rawSin (idx * piG / den) + 1 ≤ 2 ^ 40 from hs)
      rw [Nat.mul_succ] at hs'
      omega

theorem round_guard {num : ℕ} (ha : 0 ≤ arg) (hb : arg ≤ 1)
    (he : |(num : ℝ) - 1000000000000 * arg| < 100) :
    scaled (num / 100 - 1) ≤ arg ∧ arg ≤ scaled (min unit (num / 100 + 2)) := by
  have hd := div_bounds num (den := 100) (by decide)
  norm_num only [Nat.cast_ofNat] at hd
  have hn := abs_lt.mp he
  unfold scaled
  rw [Nat.cast_min, Nat.cast_add, Nat.cast_ofNat, unit_cast]
  constructor
  · by_cases hp : 1 ≤ num / 100
    · rw [Nat.cast_sub hp,Nat.cast_one]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp),Nat.cast_zero,zero_div]
      exact ha
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000000000)).mpr
    exact le_min (by linarith) (by linarith)

theorem atIndex_trig (den count idx : ℕ) (hd : 0 < den) (hi : idx < count) (hb : 2 * idx ≤ den) :
    let value := atIndex den (table den count) idx
    scaled value.sn ≤ Real.sin (angle den idx) ∧ Real.sin (angle den idx) ≤ scaled value.sx ∧
    scaled value.cn ≤ Real.cos (angle den idx) ∧ Real.cos (angle den idx) ≤ scaled value.cx := by
  obtain ⟨hl,hm,hu,_⟩ := raw_argument hd hb
  have ha := hl.trans hm
  obtain ⟨hs,hc⟩ := raw_sound hd hb
  obtain ⟨h1,h2⟩ := table_fields den count idx hd hi hb
  dsimp only [atIndex]
  rw [h1,h2]
  have hs' := round_guard (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]))
    (Real.sin_le_one _) (hs.trans (by norm_num : (22 : ℝ) < 100))
  have hc' := round_guard (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu⟩)
    (Real.cos_le_one _) (hc.trans (by norm_num : (22 : ℝ) < 100))
  exact ⟨hs'.1,hs'.2,hc'⟩

theorem pair_error {first second : ℕ} {val ref : ℝ}
    (hv : |val| ≤ 1) (hr : |ref| ≤ 1)
    (ha : |(first : ℝ) - 1000000000000 * val| < 22)
    (hb : |(second : ℝ) - 1000000000000 * ref| < 22) :
    |(first : ℝ) * second - 1000000000000000000000000 * (val * ref)| ≤ 45000000000000 := by
  have hs : (second : ℝ) ≤ 1000000000022 := by linarith [(abs_lt.mp hb).2, (abs_le.mp hr).2]
  have h1 := mul_le_mul ha.le hs (Nat.cast_nonneg second) (by norm_num : (0 : ℝ) ≤ 22)
  have h2 := mul_le_mul hv hb.le (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← abs_of_nonneg (Nat.cast_nonneg second : (0 : ℝ) ≤ second), ← abs_mul] at h1
  rw [← abs_mul] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem mix_round {num : ℕ} (ha : 0 ≤ arg) (hb : arg ≤ 1)
    (he : |(num : ℝ) - 1000000000000000000000000 * arg| ≤ 90000000000000) :
    let mid := num / (100 * guardUnit)
    scaled (mid - 1) ≤ arg ∧ arg ≤ scaled (min unit (mid + 2)) := by
  have hq := div_bounds num (den := 100 * guardUnit) (by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat, guard_cast] at hq
  have hs := abs_le.mp he
  dsimp only [scaled]
  rw [Nat.cast_min,Nat.cast_add,Nat.cast_ofNat,unit_cast]
  constructor
  · by_cases h : 1 ≤ num / (100 * guardUnit)
    · rw [Nat.cast_sub h,Nat.cast_one]
      linarith only [hq.1,hs.2]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
      exact ha
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000000000)).mpr
    exact le_min (by linarith) (by linarith only [hq.2,hs.1])

def InTrig (value : Trial) (theta : ℝ) : Prop :=
  scaled value.sn ≤ Real.sin theta ∧ Real.sin theta ≤ scaled value.sx ∧
    scaled value.cn ≤ Real.cos theta ∧ Real.cos theta ≤ scaled value.cx

theorem mix_sound {sinA sinB cosA cosB : ℕ} {first second : ℝ}
    (hs1 : |(sinA : ℝ) - 1000000000000 * Real.sin first| < 22)
    (hc1 : |(cosA : ℝ) - 1000000000000 * Real.cos first| < 22)
    (hs2 : |(sinB : ℝ) - 1000000000000 * Real.sin second| < 22)
    (hc2 : |(cosB : ℝ) - 1000000000000 * Real.cos second| < 22)
    (hl : 0 ≤ first + second) (hu : first + second ≤ Real.pi / 2) (height : ℕ) :
    let sine := (sinA * cosB + cosA * sinB) / (100 * guardUnit)
    let cosine := (cosA * cosB - sinA * sinB) / (100 * guardUnit)
    InTrig ⟨height,sine - 1,min unit (sine + 2),cosine - 1,min unit (cosine + 2)⟩ (first + second) := by
  have h1 := abs_le.mp (pair_error (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hs1 hc2)
  have h2 := abs_le.mp (pair_error (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hc1 hs2)
  have h3 := abs_le.mp (pair_error (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) hc1 hc2)
  have h4 := abs_le.mp (pair_error (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hs1 hs2)
  have hs : 0 ≤ Real.sin (first + second) := Real.sin_nonneg_of_nonneg_of_le_pi hl (by linarith)
  have hc : 0 ≤ Real.cos (first + second) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,hu⟩
  have hx := mix_round (num := sinA * cosB + cosA * sinB) hs (Real.sin_le_one _) (by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Real.sin_add,abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2])
  have hy := mix_round (num := cosA * cosB - sinA * sinB) hc (Real.cos_le_one _) (by
    rw [Real.cos_add,abs_le]
    by_cases ht : sinA * sinB ≤ cosA * cosB
    · rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul]
      constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2]
    · have hm : (cosA : ℝ) * cosB ≤ sinA * (sinB : ℝ) := by exact_mod_cast le_of_not_ge ht
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht),Nat.cast_zero]
      rw [Real.cos_add] at hc
      constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,hm,hc])
  exact ⟨hx.1,hx.2,hy⟩

set_option maxHeartbeats 1200000 in
theorem snapped_sound {code : ℕ} (hc : code ≤ 16384) : InTrig (snapped code) (angle 32768 code) := by
  rcases hc.eq_or_lt with he | ht
  · subst code
    rw [show angle 32768 16384 = Real.pi / 2 by unfold angle; push_cast; ring]
    simp only [snapped,beq_self_eq_true,ite_true,InTrig,Real.sin_pi_div_two,Real.cos_pi_div_two,scaled_unit]
    simp [scaled]
  have h1 : code / 128 < 128 := by omega
  have h2 : code % 128 < 128 := Nat.mod_lt _ (by decide)
  have h3 : 2 * (code / 128) ≤ 256 := by omega
  have h4 : 2 * (code % 128) ≤ 32768 := by omega
  have ha := table_fields 256 128 _ (by decide) h1 h3
  have hb := table_fields 32768 128 _ (by decide) h2 h4
  have hv := raw_sound (by decide : 0 < 256) h3
  have hw := raw_sound (by decide : 0 < 32768) h4
  have he : angle 32768 code = angle 256 (code / 128) + angle 32768 (code % 128) := by
    have hi : (code : ℝ) = 128 * (↑(code / 128 : ℕ) : ℝ) + ↑(code % 128 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod code 128).symm
    unfold angle
    norm_num only [Nat.cast_ofNat]
    rw [hi]
    ring
  have hg := raw_argument (num := code) (den := 32768) (by decide) (by omega)
  have hl := hg.1.trans hg.2.1
  have hu := hg.2.2.1
  rw [he] at hl hu ⊢
  simp only [snapped,beq_iff_eq,ite_eq_right ht.ne,coarse,fine,ha.1,ha.2,hb.1,hb.2]
  exact mix_sound hv.1 hv.2 hw.1 hw.2 hl hu _

theorem H_line (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (ha : arg ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (hv : high ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    priceH lag base point high - priceH lag base point arg ≤
      (high - arg) * slopeH lag base point arg := by
  have hd (val : ℝ) (ht : val ≤ Real.pi / 2) : HasDerivAt (priceH lag base point)
      (slopeH lag base point val) val := priceH_hasDerivAt _ _
    (priceQ_hasDerivAt (sub_nonneg.mpr ht) hb.1.le hb.2 (fun _ => (hb.arg_pos _).ne'))
  rcases le_total arg high with h | h
  · obtain ⟨val, hval, he⟩ := segment h (fun val hval => hd val (hval.2.trans hv.2))
    rw [he, mul_comm]
    exact mul_le_mul_of_nonneg_left (H_anti hl hb hp ha.1 hval.1 (hval.2.trans hv.2)) (sub_nonneg.mpr h)
  · obtain ⟨val, hval, he⟩ := segment h (fun val hval => hd val (hval.2.trans ha.2))
    have mono := H_anti hl hb hp (hv.1.trans hval.1) hval.2 ha.2
    linarith [mul_le_mul_of_nonneg_right mono (sub_nonneg.mpr h)]

theorem H_neighbors (hl : InteriorAngle lag) (hb : InteriorAngle base) (hp : 0 ≤ point)
    (ha : arg ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    {before after : ℝ} (hlow : 0 ≤ before) (hhigh : 0 ≤ after)
    (hprev : arg - before ≤ lag ∨ 0 ≤ slopeH lag base point (arg - before))
    (hnext : Real.pi / 2 ≤ arg + after ∨ slopeH lag base point (arg + after) ≤ 0) :
    F_cd lag base point ≤ priceH lag base point arg +
      max (before * max 0 (-slopeH lag base point arg)) (after * max 0 (slopeH lag base point arg)) := by
  apply F_upper hl
  intro val hv
  have hv' : val ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hl.1.le.trans hv.1,hv.2⟩
  have hclip : ∃ mid ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      arg - before ≤ mid ∧ mid ≤ arg + after ∧ priceH lag base point val ≤ priceH lag base point mid := by
    rcases lt_or_ge val (arg - before) with h | h
    · have hm : arg - before ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨hv'.1.trans h.le,(sub_le_self _ hlow).trans ha.2⟩
      have hs := hprev.resolve_left (not_le.mpr (hv.1.trans_lt h))
      exact ⟨_,hm,le_rfl,by linarith,sub_nonpos.mp ((H_line hl hb hp hm hv').trans
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hs))⟩
    rcases lt_or_ge (arg + after) val with k | k
    · have hm : arg + after ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨add_nonneg ha.1 hhigh,k.le.trans hv.2⟩
      have hs := hnext.resolve_left (not_le.mpr (k.trans_le hv.2))
      exact ⟨_,hm,by linarith,le_rfl,sub_nonpos.mp ((H_line hl hb hp hm hv').trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k.le) hs))⟩
    exact ⟨_,hv',h,k,le_rfl⟩
  obtain ⟨mid,hm,h1,h2,h3⟩ := hclip
  unfold corrected D_c
  rw [Q_eq]
  apply h3.trans
  rw [← sub_le_iff_le_add']
  apply (H_line hl hb hp ha hm).trans
  rcases le_total 0 (slopeH lag base point arg) with hs | hs
  · apply le_max_of_le_right
    rw [max_eq_right hs]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  · apply le_max_of_le_left
    rw [max_eq_right (neg_nonneg.mpr hs), mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonpos_right (by linarith) hs

theorem snapped_height {code : ℕ} (hc : code ≤ 16384) :
    angle 32768 code ≤ scaled (snapped code).hi ∧ scaled (snapped code).hi ≤ angle 32768 code + 2 / unit := by
  rcases hc.eq_or_lt with he | ht
  · subst code
    rw [show angle 32768 16384 = Real.pi / 2 by unfold angle; push_cast; ring]
    change Real.pi / 2 ≤ scaled (half + 1) ∧ scaled (half + 1) ≤ Real.pi / 2 + 2 / unit
    norm_num [scaled,half,unit]
    constructor <;> linarith [half_bracket.1,half_bracket.2]
  have hn := div_bounds (code * piG) (den := 3276800) (by decide)
  have hl := Nat.cast_nonneg (α := ℝ) code
  have hu : (code : ℝ) ≤ 16384 := by exact_mod_cast ht.le
  rw [Nat.cast_mul,show (piG : ℝ) = 3141592653589 by norm_num [piG],Nat.cast_ofNat] at hn
  simp only [snapped,beq_iff_eq,ite_eq_right ht.ne,angle,scaled,Nat.cast_add,Nat.cast_ofNat,unit_cast]
  constructor <;> linarith only [hn.1,hn.2,hu,mul_le_mul_of_nonneg_left pi_bracket.1.le hl,
    mul_le_mul_of_nonneg_left pi_bracket.2.le hl]

theorem atIndex_price {den count idx : ℕ} (hd : 0 < den) (hi : idx < count) (hb : 2 * idx < den)
    (hl : 0 < idx) (hn : 0 < (atIndex den (table den count) idx).cn) :
    let value := atIndex den (table den count) idx
    scaled value.mn ≤ M_c (angle den idx) ∧ M_c (angle den idx) ≤ scaled value.mx := by
  let value := atIndex den (table den count) idx
  have hg : InteriorAngle (angle den idx) := by
    unfold angle InteriorAngle
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : (0 : ℝ) < den)).mpr ?_⟩
    have ht : (2 : ℝ) * idx < den := by exact_mod_cast hb
    linarith [mul_lt_mul_of_pos_right ht Real.pi_pos]
  obtain ⟨h1,h2,h3,h4⟩ := atIndex_trig den count idx hd hi hb.le
  have hu := unit_pos
  have hx : 0 < value.cx := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    change Real.cos (angle den idx) ≤ scaled value.cx at h4
    rw [he, scaled, Nat.cast_zero,zero_div] at h4
    exact hg.cosine.not_ge h4
  have hc := hg.cosine
  have hs := hg.sine
  have hh : 0 < value.cn := hn
  have h0 : 0 ≤ scaled value.sn := by unfold scaled; positivity
  have hlower := div_bounds (10 * value.sn * value.sn) (den := 9 * value.cx) (by positivity)
  have hupper := up_bounds (10 * value.sx * value.sx) (den := 9 * value.cn) (by positivity)
  constructor
  · apply le_trans (div_le_div_of_nonneg_right hlower.1 (Nat.cast_nonneg unit : (0 : ℝ) ≤ unit))
    apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg (Real.sin (angle den idx)) |>
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 10)) (mul_pos (by norm_num : (0 : ℝ) < 9) hc)
      (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 9)))
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2)
      (by norm_num : (0 : ℝ) ≤ 10)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (hc.le.trans h4)))
    change _ ≤ 10 * scaled value.sn ^ 2 / (9 * scaled value.cx)
    unfold scaled
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  · apply le_trans _ (div_le_div_of_nonneg_right hupper (Nat.cast_nonneg unit : (0 : ℝ) ≤ unit))
    have hcp := scaled_pos hh
    apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10)
      (sq_nonneg (Real.sin (angle den idx)))) (mul_pos (by norm_num : (0 : ℝ) < 9) hcp)
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 9)))
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h2 2)
      (by norm_num : (0 : ℝ) ≤ 10)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hcp.le))
    change 10 * scaled value.sx ^ 2 / (9 * scaled value.cn) ≤ _
    unfold scaled
    push_cast
    field_simp
    ring_nf
    exact le_rfl

end Conjectures.Erdos.P1045.FastArithSound
