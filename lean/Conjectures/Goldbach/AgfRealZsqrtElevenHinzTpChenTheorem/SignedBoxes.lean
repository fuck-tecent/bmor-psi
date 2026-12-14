import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Sectors

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/SignedBoxes.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
/- Sector estimates lifted to rectangles of either sign.
   The polar-coordinate identity adapts the HinzMitsuiPolar proof in Zsqrt2ChenTypeV2. -/

namespace ZS3Mitsui
open Filter MeasureTheory
open scoped Classical BigOperators Topology

noncomputable section

def SignedBoxSpec (neg : Bool) (W H : ℝ) (T : Finset ZS3) : Prop :=
  ∀ z, z ∈ T ↔ 0 < emb1 z ∧ (if neg then z.norm < 0 else 0 < z.norm) ∧
    emb1 z ≤ W ∧ |emb2 z| ≤ H

namespace SignedBoxes

def P : ℝ := 2 * Real.log etaR

theorem one_le_P : 1 ≤ P := by
  have h : Real.log 2 ≤ Real.log etaR :=
    Real.log_le_log (by norm_num) (by linarith [three_lt_etaR])
  unfold P
  linarith [Real.log_two_gt_d9]

theorem P_pos : 0 < P := zero_lt_one.trans_le one_le_P

def cap (X c t : ℝ) : ℝ := X * Real.exp (-P * |t-c|)

theorem cap_bounds {X : ℝ} (hX : 0 ≤ X) (c t : ℝ) :
    0 ≤ cap X c t ∧ cap X c t ≤ X := by
  have he : Real.exp (-P * |t-c|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P_pos.le) (abs_nonneg _))
  exact ⟨mul_nonneg hX (Real.exp_pos _).le, mul_le_of_le_one_right hX he⟩

theorem cap_slope {X : ℝ} (hX : 0 ≤ X) (c t u : ℝ) :
    cap X c t - cap X c u ≤ X * P * |t-u| := by
  have he : 1 - P * |t-u| ≤ Real.exp (-P * |u-c| - (-P * |t-c|)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h : |u-c| ≤ |u-t| + |t-c| := abs_sub_le _ _ _
    rw [abs_sub_comm u t] at h
    linarith only [mul_le_mul_of_nonneg_left h P_pos.le]
  have ht : cap X c t * (1 - P * |t-u|) ≤ cap X c u := by
    refine (mul_le_mul_of_nonneg_left he (cap_bounds hX c t).1).trans_eq ?_
    unfold cap
    rw [mul_assoc, ←Real.exp_add, show -P * |t-c| + (-P * |u-c| - -P * |t-c|) = -P * |u-c| by ring]
  have hle := mul_le_mul_of_nonneg_right (cap_bounds hX c t).2
    (mul_nonneg P_pos.le (abs_nonneg (t-u)))
  linarith only [ht, hle]

set_option maxHeartbeats 600000 in
theorem polar {W H : ℝ} (hW : 0<W) (hH : 0<H) {z : ZS3} (hz : 0 < emb1 z) :
    (emb1 z ≤ W ∧ |emb2 z| ≤ H) ↔
      (qnorm z : ℝ) ≤ cap (W*H) (Real.log (W/H) / P) (theta z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz2 : 0 < |emb2 z| := abs_pos.mpr (emb2_ne_zero hz0)
  have hP := P_pos
  let t := Real.log (W/H) / P
  have he : Real.exp (P*t) = W/H := by
    rw [show P*t = Real.log (W/H) from mul_div_cancel₀ _ hP.ne', Real.exp_log (div_pos hW hH)]
  have hθ : Real.exp (P*theta z) = emb1 z / |emb2 z| := by
    rw [theta_of_emb1_pos hz]
    change Real.exp (P*(Real.log (emb1 z/|emb2 z|)/P)) = _
    rw [mul_div_cancel₀ _ hP.ne', Real.exp_log (div_pos hz hz2)]
  have heq : min (W^2*Real.exp (-(P*theta z))) (H^2*Real.exp (P*theta z)) =
      cap (W*H) t (theta z) := by
    have h₁ : W^2*Real.exp (-(P*theta z)) = W*H*Real.exp (-P*(theta z-t)) := by
      rw [show -P*(theta z-t) = -(P*theta z)+P*t by ring,Real.exp_add,he]
      field_simp
    have h₂ : H^2*Real.exp (P*theta z) = W*H*Real.exp (P*(theta z-t)) := by
      rw [show P*(theta z-t) = P*theta z + -(P*t) by ring,Real.exp_add,Real.exp_neg,he,inv_div]
      field_simp
    rw [h₁,h₂,cap]
    rcases le_or_gt t (theta z) with hh | hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh),min_eq_left]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [mul_nonneg hP.le (sub_nonneg.mpr hh)])) (mul_pos hW hH).le
    · rw [abs_of_neg (sub_neg.mpr hh),min_eq_right]
      · congr 2; ring
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          linarith only [mul_neg_of_pos_of_neg hP (sub_neg.mpr hh)])) (mul_pos hW hH).le
  rw [qnorm_eq_abs_emb, abs_of_pos hz, ←heq, Real.exp_neg, hθ, le_min_iff, inv_div]
  have h₁ : emb1 z * |emb2 z| ≤ W^2*(|emb2 z|/emb1 z) ↔ (emb1 z)^2≤W^2 := by
    rw [←mul_div_assoc,le_div_iff₀ hz]
    constructor <;> intro h
    · have h' : (emb1 z)^2 * |emb2 z| ≤ W^2 * |emb2 z| := by linarith only [h]
      exact le_of_mul_le_mul_right h' hz2
    · linarith only [mul_le_mul_of_nonneg_right h hz2.le]
  have h₂ : emb1 z * |emb2 z| ≤ H^2*(emb1 z/|emb2 z|) ↔ |emb2 z|^2≤H^2 := by
    rw [←mul_div_assoc,le_div_iff₀ hz2]
    constructor <;> intro h
    · have h' : |emb2 z|^2 * emb1 z ≤ H^2 * emb1 z := by linarith only [h]
      exact le_of_mul_le_mul_right h' hz
    · linarith only [mul_le_mul_of_nonneg_right h hz.le]
  rw [h₁,h₂,sq_le_sq₀ hz.le hW.le,sq_le_sq₀ hz2.le hH.le]

def cut (neg : Bool) (d b : ZS3) (k : ℤ) (u v Y : ℝ) : Finset ZS3 :=
  (((qSignedBall neg ⌊Y⌋₊).filter (fun z =>
    u - k ≤ theta z ∧ theta z < v - k ∧ d ∣ z - etaZpow (-k) * b))).image
      (fun z => etaZpow k * z)

set_option maxHeartbeats 700000 in
theorem mem_cut {neg : Bool} {d b z : ZS3} {k : ℤ} {u v Y : ℝ}
    (hu : (k:ℝ) ≤ u) (hv : v ≤ (k:ℝ) + 1) (hY : 0 ≤ Y) :
    z ∈ cut neg d b k u v Y ↔ 0 < emb1 z ∧ (if neg then z.norm < 0 else 0 < z.norm) ∧
      (qnorm z : ℝ) ≤ Y ∧ u ≤ theta z ∧ theta z < v ∧ d ∣ z - b := by
  rw [cut, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hB, hl, hr, hb⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy, hs, hn⟩ := mem_qSignedBall.mp hB
    rw [emb1_mul, norm_etaZpow_mul, qnorm_etaZpow_mul, theta_etaZpow_mul k hy.ne_zero]
    refine ⟨mul_pos (isTP_etaZpow k).emb1_pos hy.emb1_pos, hs,
      (Nat.cast_le.mpr hn).trans (Nat.floor_le hY), by linarith, by linarith, ?_⟩
    have h := dvd_mul_of_dvd_right hb (etaZpow k)
    rwa [mul_sub, ← mul_assoc, etaZpow_mul_neg, one_mul] at h
  · rintro ⟨hz,hs,hn,hl,hr,hb⟩
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have he : theta (etaZpow (-k) * z) = -(k:ℝ) + theta z := by
      rw [theta_etaZpow_mul (-k) hz0, Int.cast_neg]
    refine ⟨etaZpow (-k) * z, Finset.mem_filter.mpr ⟨mem_qSignedBall.mpr ⟨?_,?_,?_⟩,
      by linarith, by linarith, ?_⟩, by rw [←mul_assoc, etaZpow_mul_neg, one_mul]⟩
    · rw [isRep_iff_theta, emb1_mul]
      exact ⟨mul_pos (isTP_etaZpow (-k)).emb1_pos hz, by linarith, by linarith⟩
    · rwa [norm_etaZpow_mul]
    · rw [qnorm_etaZpow_mul]
      exact Nat.le_floor hn
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hb _

theorem sum_cut (neg : Bool) (d b : ZS3) (k : ℤ) (u v Y : ℝ) :
    ∑ z ∈ cut neg d b k u v Y, qLambda z =
      ∑ z ∈ (qSignedBall neg ⌊Y⌋₊).filter
        (fun z => u-k ≤ theta z ∧ theta z < v-k ∧ d ∣ z - etaZpow (-k) * b), qLambda z := by
  rw [cut, Finset.sum_image]
  · refine Finset.sum_congr rfl fun z _ => ?_
    exact qLambda_of_associated (by rw [mul_comm]; exact associated_mul_unit_left z _ (isUnit_etaZpow k))
  · exact fun _ _ _ _ h => mul_left_cancel₀ (isTP_etaZpow k).ne_zero h


def density (d : ZS3) : ℝ := (2 * (qTotient d : ℝ))⁻¹

theorem density_bounds {d : ZS3} (hd : d ≠ 0) : 0 ≤ density d ∧ density d ≤ 1 := by
  have h : (1 : ℝ) ≤ qTotient d := by exact_mod_cast (qTotient_pos hd)
  exact ⟨by unfold density; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

def CutEstimate (neg : Bool) (d b : ZS3) (X E : ℝ) : Prop :=
  ∀ (k : ℤ) (u v Y : ℝ), (k:ℝ) ≤ u → u ≤ v → v ≤ (k:ℝ)+1 → 0 ≤ Y → Y ≤ X →
    |(∑ z ∈ cut neg d b k u v Y, qLambda z) - density d * ((v-u)*Y)| ≤ E

set_option maxHeartbeats 1000000 in
theorem cut_estimate (neg : Bool) (hSiegel : QuadraticSiegelProp) (A B : ℕ) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ (d b : ZS3), d ≠ 0 →
      (qnorm d : ℝ) ≤ (1 + Real.log X)^A → IsCoprime b d →
      CutEstimate neg d b X (D*X/(Real.log X)^B) := by
  have hA' : (0 : ℝ) < ((2*A+1 : ℕ) : ℝ) := by positivity
  have hB' : (0 : ℝ) < (B : ℝ) := by positivity
  obtain ⟨C,hC,hS⟩ := zs3_signed_primary_sector_sw neg hSiegel _ _ hA' hB'
  refine ⟨C*2^B + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (8:ℝ)),
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B:ℝ) (show (0:ℝ)<1/2 by norm_num)]
    with X hX hL hpow
  intro d b hd hN hb k u v Y hu huv hv hY hYX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hsq := Real.sq_sqrt hX0.le
  have hs : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hsX : 2*Real.sqrt X ≤ X := by nlinarith
  let T := max Y (2*Real.sqrt X)
  let m := ⌊T⌋₊
  have hYT : Y ≤ T := le_max_left _ _
  have hT : 2*Real.sqrt X ≤ T := le_max_right _ _
  have hTX : T ≤ X := max_le hYX hsX
  have hm : (m:ℝ) ≤ T := Nat.floor_le (hY.trans hYT)
  have hm' : T < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hsM : Real.sqrt X ≤ (m:ℝ) := by linarith
  have hm2 : 2 ≤ m := by exact_mod_cast hs.trans hsM
  have hlog : Real.log X / 2 ≤ Real.log (m:ℝ) := by
    have h := Real.log_le_log (by linarith : 0 < Real.sqrt X) hsM
    rwa [Real.log_sqrt hX0.le] at h
  have hlm : 1 ≤ Real.log (m:ℝ) := by linarith
  have hNm : (qnorm d : ℝ) ≤ Real.log (m:ℝ) ^ ((2*A+1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ, pow_mul]
    have hbase : 1 + Real.log X ≤ Real.log (m:ℝ)^2 := by
      nlinarith [show 4 ≤ Real.log (m:ℝ) by linarith]
    exact hN.trans ((pow_le_pow_left₀ (by linarith) hbase A).trans
      (le_mul_of_one_le_right (by positivity) hlm))
  have hb' : IsCoprime (etaZpow (-k)*b) d :=
    (show IsCoprime (etaZpow (-k)) d from
      ⟨etaZpow k, 0, by rw [etaZpow_mul_neg, zero_mul, add_zero]⟩).mul_left hb
  have hmain := hS m hm2 d hd hNm _ hb' (u-k) (v-k) (by linarith) (by linarith) (by linarith)
  rw [Real.rpow_natCast, show v-(k:ℝ)-(u-k) = v-u by ring] at hmain
  have hLM : 0 < Real.log (m:ℝ) := by linarith
  have hsc : C * (m:ℝ) / Real.log (m:ℝ)^B ≤ C * 2^B * X / Real.log X^B := by
    calc
      _ ≤ C * X / (Real.log X/2)^B := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hm.trans hTX) hC.le)
          (by positivity) (pow_le_pow_left₀ (by positivity) hlog B)
      _ = _ := by rw [div_pow]; field_simp
  let F (y : ℝ) := ∑ z ∈ cut neg d b k u v y, qLambda z
  have hF : |F T - density d * ((v-u)*(m:ℝ))| ≤ C * 2^B * X / Real.log X^B := by
    unfold F
    rw [sum_cut]
    rw [show density d * ((v-u)*(m:ℝ)) = (v-u)*(m:ℝ)/(2*(qTotient d:ℝ)) by
      unfold density; ring]
    exact hmain.trans hsc
  have hmono : F Y ≤ F T := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => qLambda_nonneg _)
    intro z hz
    rw [mem_cut hu hv hY] at hz
    rw [mem_cut hu hv (hY.trans hYT)]
    exact ⟨hz.1,hz.2.1,hz.2.2.1.trans hYT,hz.2.2.2⟩
  have hF0 : 0 ≤ F Y := Finset.sum_nonneg fun _ _ => qLambda_nonneg _
  have hμ := density_bounds hd
  have hδ : 0 ≤ density d * (v-u) := mul_nonneg hμ.1 (sub_nonneg.mpr huv)
  have hδ1 : density d * (v-u) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr huv) hμ.2).trans (by linarith)
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hpow
  have hbudget : Real.sqrt X ≤ X / Real.log X^B :=
    (le_div_iff₀ (by positivity)).mpr (by
      have h := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg X)
      nlinarith only [h, hsq])
  have hbudget' : 0 ≤ C * 2^B * X / Real.log X^B := by positivity
  have hbudget'' : (C*2^B + 2)*X / Real.log X^B =
      C*2^B * X / Real.log X^B + 2 * (X / Real.log X^B) := by ring
  change |F Y - density d * ((v-u)*Y)| ≤ _
  rw [hbudget'']
  refine abs_le.mpr ⟨?_,?_⟩
  · by_cases hlarge : 2*Real.sqrt X ≤ Y
    · have e : T = Y := max_eq_left hlarge
      rw [e] at hF
      have hmY : Y - (m:ℝ) ≤ 1 := by linarith
      linarith only [(abs_le.mp hF).1, hs, hbudget, hδ1,
        mul_le_mul_of_nonneg_left hmY hδ]
    · have hy : Y ≤ 2*Real.sqrt X := le_of_not_ge hlarge
      linarith only [hF0,hbudget,hbudget',hy,mul_le_mul_of_nonneg_right hδ1 hY]
  · have hmy : (m:ℝ)-Y ≤ 2*Real.sqrt X := by
      have ht' : T ≤ Y + 2*Real.sqrt X := max_le (by linarith) (by linarith)
      linarith
    linarith only [hmono,(abs_le.mp hF).2,hbudget,mul_le_mul_of_nonneg_left hmy hδ,
      mul_le_mul_of_nonneg_right hδ1 (by linarith : 0 ≤ 2*Real.sqrt X)]


def HasCap (neg : Bool) (d b : ZS3) (X c : ℝ) (U : Finset ZS3) : Prop :=
  ∀ z, z ∈ U ↔ 0 < emb1 z ∧ (if neg then z.norm < 0 else 0 < z.norm) ∧
    (qnorm z : ℝ) ≤ cap X c (theta z) ∧ d ∣ z - b

def slab (U : Finset ZS3) (u v : ℝ) : Finset ZS3 :=
  U.filter fun z => u ≤ theta z ∧ theta z < v

def err (U : Finset ZS3) (d : ZS3) (X c u v : ℝ) : ℝ :=
  (∑ z ∈ slab U u v, qLambda z) - density d * ∫ t in u..v, cap X c t

theorem cap_cont (X c : ℝ) : Continuous (cap X c) := by
  unfold cap
  fun_prop

set_option maxHeartbeats 700000 in
theorem err_step {neg : Bool} {d b : ZS3} {X E c u v : ℝ} {U : Finset ZS3} {k : ℤ}
    (hd : d ≠ 0) (hX : 0 ≤ X) (hU : HasCap neg d b X c U) (hE : CutEstimate neg d b X E)
    (hu : (k:ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (k:ℝ)+1) :
    |err U d X c u v| ≤ E + X * P * (v-u)^2 := by
  have hcont := cap_cont X c
  obtain ⟨l, hl, hlo⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huv) hcont.continuousOn
  obtain ⟨r, hr, hhi⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr huv) hcont.continuousOn
  have hem : cap X c l ≤ cap X c r := hlo hr
  have hdiff : cap X c r - cap X c l ≤ X * P * (v-u) := by
    refine (cap_slope hX c r l).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hX P_pos.le))
    exact abs_le.mpr ⟨by linarith [hl.1,hr.2,hl.2,hr.1], by linarith [hl.1,hr.2]⟩
  have hL := cap_bounds hX c l
  have hR := cap_bounds hX c r
  have hsub : cut neg d b k u v (cap X c l) ⊆ slab U u v := by
    intro z hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (mem_cut hu hv hL.1).mp hz
    exact Finset.mem_filter.mpr ⟨(hU z).mpr ⟨h1,h2,h3.trans (hlo ⟨h4,h5.le⟩),h6⟩,h4,h5⟩
  have hsup : slab U u v ⊆ cut neg d b k u v (cap X c r) := by
    intro z hz
    obtain ⟨hz,h4,h5⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1,h2,h3,h6⟩ := (hU z).mp hz
    exact (mem_cut hu hv hR.1).mpr ⟨h1,h2,h3.trans (hhi ⟨h4,h5.le⟩),h4,h5,h6⟩
  have hlm := Finset.sum_le_sum_of_subset_of_nonneg (f := qLambda) hsub (fun _ _ _ => qLambda_nonneg _)
  have hrm := Finset.sum_le_sum_of_subset_of_nonneg (f := qLambda) hsup (fun _ _ _ => qLambda_nonneg _)
  have hlc := (abs_le.mp (hE k u v _ hu huv hv hL.1 hL.2)).1
  have hrc := (abs_le.mp (hE k u v _ hu huv hv hR.1 hR.2)).2
  have hli := intervalIntegral.integral_mono_on (μ := volume) huv
    ((continuous_const (y := cap X c l)).intervalIntegrable u v)
    (hcont.intervalIntegrable u v) (fun _ ht => hlo ht)
  have hri := intervalIntegral.integral_mono_on (μ := volume) huv
    (hcont.intervalIntegrable u v)
    ((continuous_const (y := cap X c r)).intervalIntegrable u v) (fun _ ht => hhi ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hli hri
  have hμ := density_bounds hd
  have hle := mul_le_mul_of_nonneg_left hli hμ.1
  have hre := mul_le_mul_of_nonneg_left hri hμ.1
  have hdis := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr huv)
  have hsmall := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hem)) hμ.2
  unfold err
  apply abs_le.mpr
  constructor
  · linarith only [hlm,hlc,hre,hdis,hsmall]
  · linarith only [hrm,hrc,hle,hdis,hsmall]

theorem err_add (U : Finset ZS3) (d : ZS3) (X c : ℝ) {u v w : ℝ} (hu : u≤v) (hv : v≤w) :
    err U d X c u w = err U d X c u v + err U d X c v w := by
  have hd : Disjoint (slab U u v) (slab U v w) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact not_le_of_gt (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hz').2.1
  have he : slab U u w = slab U u v ∪ slab U v w := by
    ext z
    simp only [slab, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz,h1,h2⟩
      rcases lt_or_ge (theta z) v with ht | ht
      · exact .inl ⟨hz,h1,ht⟩
      · exact .inr ⟨hz,ht,h2⟩
    · rintro (⟨hz,h1,h2⟩ | ⟨hz,h1,h2⟩)
      · exact ⟨hz,h1,h2.trans_le hv⟩
      · exact ⟨hz,hu.trans h1,h2⟩
  have hc := cap_cont X c
  unfold err
  rw [he, Finset.sum_union hd, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable u v) (hc.intervalIntegrable v w)]
  ring

theorem err_grid (U : Finset ZS3) (d : ZS3) (X c : ℝ)
    (g : ℕ → ℝ) (hg : Monotone g) (m : ℕ) (R : ℝ)
    (hb : ∀ i : ℕ, i < m → |err U d X c (g i) (g (i+1))| ≤ R) :
    |err U d X c (g 0) (g m)| ≤ (m:ℝ) * R := by
  induction m with
  | zero =>
    have he : slab U (g 0) (g 0) = ∅ := by
      ext z
      simp only [slab, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      exact (not_le_of_gt h2) h1
    simp [err,he]
  | succ n ih =>
    rw [err_add U d X c (hg (Nat.zero_le n)) (hg (Nat.le_succ n))]
    refine (abs_add_le _ _).trans ?_
    have h1 := ih (fun i hi => hb i (by omega))
    have h2 := hb n (by omega)
    push_cast
    linarith

set_option maxHeartbeats 600000 in
theorem err_integer_grid {neg : Bool} {d b : ZS3} {X E c : ℝ} {U : Finset ZS3}
    (hd : d ≠ 0) (hX : 0 ≤ X) (hU : HasCap neg d b X c U) (hE : CutEstimate neg d b X E)
    (k : ℤ) (n m : ℕ) (hm : 0 < (m:ℝ)) :
    |err U d X c k ((k:ℝ) + n)| ≤ (n:ℝ) * ((m:ℝ)*E + X*P/m) := by
  let G (i : ℕ) := ((k+i : ℤ) : ℝ)
  have hG : Monotone G := by
    intro i j hij
    unfold G
    exact_mod_cast add_le_add_right (show (i:ℤ) ≤ j by exact_mod_cast hij) k
  have hstep (i : ℕ) (_hi : i < n) :
      |err U d X c (G i) (G (i+1))| ≤ (m:ℝ)*E + X*P/m := by
    let g (j : ℕ) := G i + (j:ℝ)/m
    have hg : Monotone g := fun _ _ h => add_le_add_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hm.le) _
    have hb (j : ℕ) (hj : j < m) :
        |err U d X c (g j) (g (j+1))| ≤ E + X*P*(1/(m:ℝ))^2 := by
      have hl : ((k+i : ℤ) : ℝ) ≤ g j := le_add_of_nonneg_right (by positivity)
      have hu : g (j+1) ≤ ((k+i : ℤ) : ℝ)+1 := by
        refine add_le_add_right ((div_le_one hm).mpr ?_) _
        exact_mod_cast (show j+1 ≤ m by omega)
      have hh := err_step hd hX hU hE hl (hg (Nat.le_succ j)) hu
      have he : g (j+1)-g j = 1/(m:ℝ) := by dsimp [g]; push_cast; ring
      rwa [he] at hh
    have hh := err_grid U d X c g hg m _ hb
    have e0 : g 0 = G i := by simp [g]
    have e1 : g m = G (i+1) := by
      dsimp [g, G]
      rw [div_self hm.ne']
      push_cast
      ring
    rw [e0,e1] at hh
    exact hh.trans_eq (by field_simp <;> ring)
  have hh := err_grid U d X c G hG n _ hstep
  simpa only [G, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast] using hh


theorem cap_far {X c t : ℝ} (hX : 0 < X) (ht : Real.log X < |t-c|) :
    cap X c t < 1 := by
  have he : Real.log X < P * |t-c| :=
    ht.trans_le (le_mul_of_one_le_left (abs_nonneg _) one_le_P)
  rw [cap, ← Real.exp_log hX, ← Real.exp_add]
  exact Real.exp_lt_one_iff.mpr (by linarith)

set_option maxHeartbeats 600000 in
theorem integral_cap {X c a b : ℝ} (ha : a ≤ c) (hb : c ≤ b) :
    (∫ t in a..b, cap X c t) = (2*X - cap X c a - cap X c b)/P := by
  let f (t : ℝ) := X * Real.exp (P*(t-c)) / P
  let g (t : ℝ) := X * Real.exp (-P*(t-c)) / (-P)
  have hp := P_pos
  have hc := cap_cont X c
  have hl : (∫ t in a..c, cap X c t) = f c - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) (hc.intervalIntegrable a c)
    rw [Set.uIcc_of_le ha] at ht
    have he : cap X c t = X * (Real.exp (P*(t-c)) * (P*1)) / P := by
      rw [cap, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_mul_neg]
      field_simp
    rw [he]
    exact (((((hasDerivAt_id' t).sub_const c).const_mul P).exp).const_mul X).div_const P
  have hr : (∫ t in c..b, cap X c t) = g b - g c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) (hc.intervalIntegrable c b)
    rw [Set.uIcc_of_le hb] at ht
    have he : cap X c t = X * (Real.exp (-P*(t-c)) * (-P*1)) / (-P) := by
      rw [cap, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      field_simp
    rw [he]
    exact (((((hasDerivAt_id' t).sub_const c).const_mul (-P)).exp).const_mul X).div_const (-P)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a c) (hc.intervalIntegrable c b), hl, hr]
  dsimp [f,g,cap]
  rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb), neg_mul_neg,
    sub_self, mul_zero, mul_zero, Real.exp_zero]
  ring

set_option maxHeartbeats 600000 in
theorem err_global {neg : Bool} {d b : ZS3} {X E c : ℝ} {U : Finset ZS3}
    (hd : d ≠ 0) (hX : 0 < X) (hL : 3 ≤ Real.log X) (hE0 : 0 ≤ E)
    (hU : HasCap neg d b X c U) (hE : CutEstimate neg d b X E)
    (m : ℕ) (hm : 0 < (m:ℝ)) :
    |(∑ z ∈ U, qLambda z) - density d * (2*X/P)| ≤
      4 * Real.log X * ((m:ℝ)*E + X*P/m) + 2 := by
  let n := ⌈Real.log X⌉₊ + 2
  let k := ⌊c⌋ - (n:ℤ)
  let a : ℝ := k
  let w : ℝ := (k:ℝ) + ((2*n:ℕ):ℝ)
  have hn : Real.log X + 2 ≤ (n:ℝ) := by
    dsimp [n]; push_cast; linarith [Nat.le_ceil (Real.log X)]
  have hn' : (n:ℝ) < Real.log X + 3 := by
    dsimp [n]; push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log X)]
  have ha : a < c-Real.log X := by
    dsimp [a,k]; push_cast
    linarith [Int.floor_le c]
  have hw : c+Real.log X < w := by
    dsimp [w,k]; push_cast
    linarith [Int.lt_floor_add_one c]
  have he : slab U a w = U := by
    ext z
    rw [slab, Finset.mem_filter]
    refine and_iff_left_of_imp (fun hz => ?_)
    obtain ⟨h1,_,h3,_⟩ := (hU z).mp hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at h1
    have hnz : (1:ℝ) ≤ qnorm z := by exact_mod_cast (qnorm_pos_iff z).mpr hz0
    have ht : |theta z - c| ≤ Real.log X := le_of_not_gt
      (fun h => (not_lt_of_ge (hnz.trans h3)) (cap_far hX h))
    exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have ht := err_integer_grid hd hX.le hU hE k (2*n) m hm
  change |err U d X c a w| ≤ _ at ht
  have hp := P_pos
  have ht' : |err U d X c a w| ≤ 4 * Real.log X * ((m:ℝ)*E + X*P/m) := by
    exact ht.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
  have hfa : cap X c a < 1 := cap_far hX (by linarith [neg_le_abs (a-c)])
  have hfw : cap X c w < 1 := cap_far hX (by linarith [le_abs_self (w-c)])
  have hsum : 0 ≤ cap X c a + cap X c w := add_nonneg (cap_bounds hX.le c a).1 (cap_bounds hX.le c w).1
  have hμ := density_bounds hd
  have htail : |density d * ((cap X c a + cap X c w) / P)| ≤ 2 := by
    have hh : 0 ≤ (cap X c a + cap X c w)/P := div_nonneg hsum hp.le
    rw [abs_of_nonneg (mul_nonneg hμ.1 hh)]
    exact (mul_le_of_le_one_left hh hμ.2).trans
      ((div_le_iff₀ hp).mpr (by linarith [one_le_P]))
  have heq : (∑ z ∈ U, qLambda z) - density d * (2*X/P) =
      err U d X c a w - density d * ((cap X c a + cap X c w) / P) := by
    rw [err, he, integral_cap (by linarith : a≤c) (by linarith : c≤w)]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add ht' htail)

set_option maxHeartbeats 700000 in
theorem box_estimate (neg : Bool) (hSiegel : QuadraticSiegelProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (d b : ZS3), d ≠ 0 →
      (qnorm d : ℝ) ≤ (1 + Real.log X)^A → IsCoprime b d →
      ∀ (c : ℝ) (U : Finset ZS3), HasCap neg d b X c U →
      |(∑ z ∈ U, qLambda z) - density d * (2*X/P)| ≤ C * X / (Real.log X)^B := by
  obtain ⟨D,hD,hcut⟩ := cut_estimate neg hSiegel A ((B+1)*2) (by omega)
  have hp := P_pos
  refine ⟨4*(2*D+P)+2, by positivity, ?_⟩
  filter_upwards [hcut, eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B:ℝ) (show (0:ℝ)<1 by norm_num)]
    with X hE hX hL hpow
  intro d b hd hN hb c U hU
  let L := Real.log X
  have hl : 0 < L := by unfold L; linarith
  have hl1 : 1 ≤ L := by unfold L; linarith
  have hx : 0 < X := by linarith
  let m := ⌈L^(B+1)⌉₊
  have hm : L^(B+1) ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m:ℝ) := (pow_pos hl _).trans_le hm
  have hm' : (m:ℝ) ≤ 2*L^(B+1) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ L^(B+1))
    dsimp only [m]
    linarith only [h, show 1 ≤ L^(B+1) from one_le_pow₀ hl1]
  have hmain := err_global hd hx hL (E:=D * X / Real.log X^((B+1)*2))
    (by positivity) hU (hE d b hd hN hb) m hm0
  have hmul : (m:ℝ) * (D*X / L^((B+1)*2)) ≤ 2*D*X / L^(B+1) := by
    refine (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ D*X/L^((B+1)*2))).trans_eq ?_
    rw [pow_mul]
    field_simp
  have hdiv : X*P/m ≤ X*P / L^(B+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hm
  rw [Real.rpow_natCast, Real.rpow_one] at hpow
  have hone : 1 ≤ X/L^B := (one_le_div (by positivity)).mpr hpow
  refine hmain.trans ?_
  calc
    _ ≤ 4*L*(2*D*X/L^(B+1) + X*P/L^(B+1)) + 2*(X/L^B) := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hmul hdiv) (by positivity)) (by linarith)
    _ = (4*(2*D+P)+2)*X/L^B := by rw [pow_succ]; field_simp

end SignedBoxes

open SignedBoxes

theorem zs3_signed_box_ap (neg : Bool) (hSiegel : QuadraticSiegelProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (W H : ℝ), 0<W → 0<H → W*H=X →
      ∀ T : Finset ZS3, SignedBoxSpec neg W H T →
      ∀ (d b : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (1 + Real.log X)^A → IsCoprime b d →
      |(∑ z ∈ T.filter (fun z => d ∣ z-b), qLambda z) -
        X/(2*Real.log etaR*(qTotient d:ℝ))| ≤ C*X/(Real.log X)^B := by
  obtain ⟨C,hC,hest⟩ := box_estimate neg hSiegel A B
  refine ⟨C,hC,?_⟩
  filter_upwards [hest] with X hX
  intro W H hW hH heq T hT d b hd hN hb
  subst X
  have hU : HasCap neg d b (W*H) (Real.log (W/H)/P) (T.filter (fun z => d ∣ z-b)) := by
    intro z
    rw [Finset.mem_filter, hT z]
    constructor
    · rintro ⟨⟨h1,h2,h3⟩,h4⟩
      exact ⟨h1,h2,(polar hW hH h1).mp h3,h4⟩
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨h1,h2,(polar hW hH h1).mpr h3⟩,h4⟩
  rw [show W*H/(2*Real.log etaR*(qTotient d:ℝ)) = density d * (2*(W*H)/P) by
    unfold density P; ring]
  exact hX d b hd hN hb _ _ hU


private theorem one_log_budget {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hL : 1 ≤ Real.log X) (B : ℕ) :
    C*X/(Real.log X)^B ≤ C*2^B*X/(1+Real.log X)^B := by
  have hl : 0 < Real.log X := by linarith
  have h : (1 + Real.log X)^B ≤ (2*Real.log X)^B :=
    pow_le_pow_left₀ (by positivity) (by linarith) B
  calc
    _ = C*2^B*X/(2*Real.log X)^B := by rw [mul_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) h

set_option maxHeartbeats 600000 in
theorem zs3_signed_box_character_sw (neg : Bool) (hSiegel : QuadraticSiegelProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (W H : ℝ), 0<W → 0<H → W*H=X →
      ∀ T : Finset ZS3, SignedBoxSpec neg W H T →
      ∀ d : ZS3, d ≠ 0 → (qnorm d : ℝ) ≤ (1 + Real.log X)^A → ∀ χ : QChar d, χ ≠ 1 →
      ‖∑ z ∈ T, (qLambda z:ℂ)*qCharEval χ z‖ ≤ C * X / (1+Real.log X)^B := by
  obtain ⟨C,hC,hS⟩ := zs3_signed_box_ap neg hSiegel A (B+A)
  refine ⟨C*2^(B+A), by positivity,?_⟩
  filter_upwards [hS, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hX hL
  intro W H hW hH he T hT d hd hN χ hχ
  have hx : 0 < X := he ▸ mul_pos hW hH
  letI : Fintype (QMod d) := fintypeQMod hd
  let L := 1 + Real.log X
  have hL0 : 0 < L := by dsimp [L]; linarith
  let M := X/(2 * Real.log etaR * (qTotient d : ℝ))
  let F (x : QMod d) : ℝ := ∑ y ∈ T.filter (fun y => qModMk d y = x), qLambda y
  have hfib : ∑ y ∈ T, (qLambda y : ℂ) * qCharEval χ y =
      ∑ x : QMod d, ∑ y ∈ T.filter (fun y => qModMk d y = x), (qLambda y : ℂ) * qCharEval χ y := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hs : ∑ y ∈ T, (qLambda y : ℂ) * qCharEval χ y =
      ∑ x : QMod d, ((F x - M : ℝ) : ℂ) * χ x := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, sum_qChar_apply_eq_zero_of_ne_one hχ, mul_zero, sub_zero, hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold F
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [qCharEval, (Finset.mem_filter.mp hy).2]
  let K := C*2^(B+A)
  have hk : 0 < K := by dsimp [K]; positivity
  have hb (x : QMod d) : ‖((F x - M : ℝ) : ℂ) * χ x‖ ≤ K * X / L ^ (B + A) := by
    by_cases hu : IsUnit x
    · obtain ⟨b,rfl⟩ := qModMk_surjective d x
      have heq : T.filter (fun y => qModMk d y = qModMk d b) =
          T.filter (fun y => d ∣ y - b) := by
        ext y
        simp only [Finset.mem_filter, qModMk_eq_iff]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_qChar_apply hd, if_pos hu, mul_one]
      unfold F
      rw [heq]
      exact (hX W H hW hH he T hT d b hd hN (isUnit_qModMk_iff.mp hu)).trans
        (one_log_budget hC hx hL _)
    · rw [MulChar.map_nonunit χ hu, mul_zero, norm_zero]
      positivity
  rw [hs]
  calc
    _ ≤ ∑ x : QMod d, ‖((F x - M : ℝ) : ℂ) * χ x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : QMod d, K * X / L ^ (B + A) := Finset.sum_le_sum fun x _ => hb x
    _ = (qnorm d : ℝ) * (K * X / L ^ (B + A)) := by
      rw [Finset.sum_const, Finset.card_univ, card_qMod hd, nsmul_eq_mul]
    _ ≤ L ^ A * (K * X / L ^ (B + A)) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = K * X / L ^ B := by rw [pow_add]; field_simp

theorem zs3_signed_box_pnt (neg : Bool) (hSiegel : QuadraticSiegelProp) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (W H : ℝ), 0<W → 0<H → W*H=X →
      ∀ T : Finset ZS3, SignedBoxSpec neg W H T →
      |(∑ z ∈ T, qLambda z) - X/(2*Real.log etaR)| ≤ C * X / (1+Real.log X)^B := by
  obtain ⟨C,hC,hS⟩ := zs3_signed_box_ap neg hSiegel 0 B
  refine ⟨C*2^B, by positivity,?_⟩
  filter_upwards [hS, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hX hL
  intro W H hW hH he T hT
  have hx : 0 < X := he ▸ mul_pos hW hH
  have ht : qTotient 1 = 1 := by
    have hl := qTotient_pos (d := 1) one_ne_zero
    have hu := qTotient_le_qnorm (d := 1) one_ne_zero
    rw [qnorm_one] at hu
    omega
  have hh := hX W H hW hH he T hT 1 1 one_ne_zero (by simp [qnorm_one]) ⟨0, 1, by simp⟩
  refine le_trans ?_ (one_log_budget hC hx hL B)
  simpa [ht] using hh

end
end ZS3Mitsui
