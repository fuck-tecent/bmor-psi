import Conjectures.Tfc.Tf074.Base
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

def times (p q : ℝ) := (q-p)/(2-p)

lemma times_large (h : Window a p q) (n : ℕ) : 1 ≤ times (p n) (q n) := by
  have hp := (h.pb n).2
  unfold times
  rw [le_div_iff₀ (by linarith)]
  linarith [h.qb n]

lemma times_top (h : Window a p q) : Tendsto (fun n => times (p n) (q n)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n => q n + (-2)) ?_
    (tendsto_atTop_add_const_right atTop (-2) h.ql)
  intro n
  have hp := h.pb n
  unfold times
  rw [le_div_iff₀ (by linarith)]
  apply le_trans (b := (q n + -2)*1)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.qb n])
  · linarith

lemma res_limit {l t : ℕ → ℝ} {b : ℝ} (hl : Tendsto l atTop atTop)
    (ht : ∀ n, 0 < t n) (h : Tendsto (fun n => res (l n) (t n)) atTop (𝓝 b)) :
    Tendsto t atTop (𝓝 (min b 1)) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · obtain ⟨hb,h1⟩ := lt_min_iff.mp hc
    rcases lt_or_ge c 0 with h0 | h0
    · exact Eventually.of_forall fun n => h0.trans (ht n)
    have hc' : Tendsto (fun n => res (l n) c) atTop (𝓝 c) := by
      simpa only [res,Function.comp_apply,add_zero] using
        ((tendsto_rpow_atTop_of_base_lt_one c (by linarith) h1).comp hl).const_add c
    filter_upwards [hc'.eventually_lt h hb,
        hl.eventually_ge_atTop 0] with n hn hn'
    by_contra! hct
    exact hn.not_ge (add_le_add hct (Real.rpow_le_rpow (ht n).le hct hn'))
  · rcases min_lt_iff.mp hc with hb|h1
    · filter_upwards [h.eventually_lt_const hb] with n hn
      exact lt_of_le_of_lt (le_add_of_nonneg_right (Real.rpow_nonneg (ht n).le _)) hn
    have ht' := (tendsto_rpow_atTop_of_base_gt_one c h1).comp hl
    filter_upwards [ht'.eventually_gt_atTop (b+1),h.eventually_lt_const (show b<b+1 by linarith),
        hl.eventually_ge_atTop 0] with n hn hv hn'
    by_contra! hct
    have hr := Real.rpow_le_rpow (zero_le_one.trans h1.le) hct hn'
    exact (hn.trans_le (hr.trans (le_add_of_nonneg_left (ht n).le))).not_ge hv.le

lemma Profiles.law (h : Profiles a p q v) (n : ℕ) (x : X) :
    conv (a n) (absPow (p n) (v n)) x =
      res (times (p n) (q n)) (v n x ^ (2-p n)) := by
  have hp := (h.pb n).2
  have he := HardCap.continuous_ground_law (h.gr n) (by change p n < 2; linarith)
    (h.cont n) (h.pos n) x
  unfold res times
  rw [← Real.rpow_mul (h.pos n x).le, mul_div_cancel₀ _ (show 2-p n ≠ 0 by linarith)]
  exact he

lemma Profiles.scalar (h : Profiles a p q v) {x : X} {b : ℝ}
    (hb : Tendsto (fun n => conv (a n) (absPow (p n) (v n)) x) atTop (𝓝 b)) :
    Tendsto (fun n => v n x ^ (2-p n)) atTop (𝓝 (min b 1)) :=
  res_limit (times_top h.toWindow) (fun n => Real.rpow_pos_of_pos (h.pos n x) _)
    (hb.congr' (Eventually.of_forall fun n => h.law n x))

lemma Profiles.recover (h : Profiles a p q v) {x : X} {b : ℝ}
    (hb : Tendsto (fun n => conv (a n) (absPow (p n) (v n)) x) atTop (𝓝 b)) :
    Tendsto (fun n => v n x) atTop (𝓝 (min (b^2) 1)) := by
  have hd : Tendsto (fun n => (2-p n)⁻¹) atTop (𝓝 2) := by
    convert (tendsto_const_nhds (x := (2:ℝ)) |>.sub h.pl).inv₀ (by norm_num) using 2
    norm_num
  have ht := (h.scalar hb).rpow hd (Or.inr (by norm_num))
  have hb0 : 0 ≤ b := by
    refine ge_of_tendsto hb (Eventually.of_forall fun n => ?_)
    rw [h.law n x, res]
    have := h.pos n x
    positivity
  have he : (min b 1)^((2:ℝ)) = min (b^2) 1 := by
    rw [Real.rpow_two]
    rcases le_total b 1 with hl|hl
    · rw [min_eq_left hl, min_eq_left (by nlinarith)]
    · rw [min_eq_right hl, min_eq_right (by nlinarith), one_pow]
  rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hp : 2-p n ≠ 0 := by linarith [(h.pb n).2]
  rw [← Real.rpow_mul (h.pos n x).le, mul_inv_cancel₀ hp, Real.rpow_one]

lemma coef_fact {r s : ℝ} (hr : r < 2) {w : X → ℝ} {x : X} (hx : 0 < w x) :
    coef r s w x = r/(2-r) * (w x)^(2*r-2) * (slopeFactor (times r s) (w x ^ (2-r)))⁻¹ := by
  have hd := (sub_pos.mpr hr).ne'
  unfold coef slopeFactor
  rw [abs_of_pos hx, ← Real.rpow_mul hx.le]
  have he : (2-r)*(times r s - 1) = s-2 := by
    rw [mul_sub,times,mul_div_cancel₀ _ hd]
    ring
  have he' : 2-r + (s-r)*w x^(s-2) = (2-r)*(1+times r s*w x^(s-2)) := by
    rw [mul_add, mul_one, ← mul_assoc, times, mul_div_cancel₀ _ hd]
  rw [he,he',div_eq_mul_inv,div_eq_mul_inv, mul_inv]
  ring

lemma Profiles.coef_lim (h : Profiles a p q v) {x : X} {b : ℝ}
    (hb : Tendsto (fun n => conv (a n) (absPow (p n) (v n)) x) atTop (𝓝 b))
    (hb0 : 0 < b) (hb1 : b ≠ 1) :
    Tendsto (fun n => coef (p n) (q n) (v n) x) atTop (𝓝 (if b < 1 then 3*b^2 else 0)) := by
  let t (n : ℕ) := v n x ^ (2-p n)
  let l (n : ℕ) := times (p n) (q n)
  have hx : Tendsto t atTop (𝓝 (min b 1)) := h.scalar hb
  have hl : Tendsto l atTop atTop := times_top h.toWindow
  have hs : Tendsto (fun n => (slopeFactor (l n) (t n))⁻¹) atTop
      (𝓝 (if b < 1 then 1 else 0)) := by
    rcases hb1.lt_or_gt with h1|h1
    · rw [ite_eq_left h1]
      rw [min_eq_left h1.le] at hx
      exact slope_subcritical hl hx hb0 h1
    · rw [ite_eq_right h1.not_gt]
      rw [min_eq_right h1.le] at hx
      have he : Tendsto (fun n => res (l n) (t n)) atTop (𝓝 b) :=
        hb.congr' (Eventually.of_forall fun n => h.law n x)
      have hpow : Tendsto (fun n => (t n) ^ (l n)) atTop (𝓝 (b-1)) := by
        simpa only [res, add_sub_cancel_left] using he.sub hx
      exact slope_supercritical hl hx hpow (sub_pos.mpr h1)
  have hp : Tendsto (fun n => p n / (2-p n)) atTop (𝓝 3) := by
    convert h.pl.div ((tendsto_const_nhds (x := (2:ℝ))).sub h.pl) (by norm_num) using 2
    norm_num
  have hr : Tendsto (fun n => 2*p n-2) atTop (𝓝 1) := by
    convert (h.pl.const_mul 2).sub_const 2 using 2
    norm_num
  have hw := (h.recover hb).rpow hr (Or.inr zero_lt_one)
  rw [Real.rpow_one] at hw
  have he : 3 * min (b^2) 1 * (if b < 1 then 1 else 0) = (if b < 1 then 3*b^2 else 0) := by
    split_ifs with hh
    · rw [min_eq_left (by nlinarith),mul_one]
    · exact mul_zero _
  rw [← he]
  refine ((hp.mul hw).mul hs).congr' (Eventually.of_forall fun n => ?_)
  exact (coef_fact (by linarith [(h.pb n).2]) (h.pos n x)).symm

end Near75
