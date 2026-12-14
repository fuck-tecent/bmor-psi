import Mathlib
import Conjectures.Tfc.RadiusShellKernelBounds
import Conjectures.Tfc.RadiusRationalBoxCheckerSound
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

noncomputable section
open CertBox MeasureTheory
namespace TfcLowInt
open TfcLowTail
private theorem pol (p : ℕ → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |qValR p t| ≤ (∑ i ∈ Finset.range 5, |p i|)/128000 := by
  unfold qValR
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<128000)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le))

private theorem size (x y : ℝ) (x0 : 7/5 ≤ x) (y0 : 7/5 ≤ y)
    (hx : x ≤ 23/6) (hy : y ≤ 23/6) (xy : 5 ≤ (x*y)^2) :
    0 ≤ aR x y ∧ aR x y ≤ 1/6 ∧ 0 ≤ BR x y ∧ BR x y ≤ 215 ∧ 17/100 ≤ mR x y := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hlow : 2 ≤ x*y := by nlinarith [mul_pos hxp hyp]
  have hd : 6 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x-y)]
  have hq : 0 < x^2+x*y+y^2 := by positivity
  have ha : aR x y ≤ 1/6 := by unfold aR; rw [div_le_div_iff₀ hq (by norm_num : (0:ℝ)<6)]; linarith
  refine ⟨by unfold aR; positivity, ha, by unfold BR aR; positivity, ?_, ?_⟩
  · unfold BR
    calc
      _ ≤ ((23/6:ℝ)^4+(23/6)^3*(23/6)+(23/6)^2*(23/6)^2+(23/6)*(23/6)^3+(23/6)^4)*(1/6) := by
        have : 0 ≤ aR x y := by unfold aR; positivity
        gcongr
      _ ≤ _ := by norm_num
  · unfold mR aR
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hq]
    by_cases hp : 4 ≤ x*y
    · have hd' : 15/16 ≤ 1-1/(x*y)^2 := by
        have hv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4^2) (pow_le_pow_left₀ (by norm_num) hp 2)
        linarith only [hv]
      have ex := mul_nonneg hxp.le (sub_nonneg.mpr hx)
      have ey := mul_nonneg hyp.le (sub_nonneg.mpr hy)
      by_cases h8 : 8 ≤ x*y
      · have hh : 63/64 ≤ 1-1/(x*y)^2 := by
          have hv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8^2) (pow_le_pow_left₀ (by norm_num) h8 2)
          linarith only [hv]
        have hu : x^2+x*y+y^2 ≤ 23/4*(x+y) := by nlinarith only [sq_nonneg (x-y),ex,ey]
        linarith only [hu,hxp,hyp,mul_le_mul_of_nonneg_left hh (add_nonneg hxp.le hyp.le)]
      · have hu : x*y ≤ 3/2*(x+y) := by
          by_contra! hn
          have hq' := pow_lt_pow_left₀ hn (by positivity) (by decide : 2 ≠ 0)
          have hx8 := mul_le_mul_of_nonneg_left (not_le.mp h8).le (mul_nonneg hxp.le hyp.le)
          nlinarith only [sq_nonneg (x-y),hq',hx8,hp]
        have hden : x^2+x*y+y^2 ≤ 16/3*(x+y) := by linarith only [ex,ey,hu]
        linarith only [hden,hxp,hyp,mul_le_mul_of_nonneg_left hd' (add_nonneg hxp.le hyp.le)]
    · have hd' : 4/5 ≤ 1-1/(x*y)^2 := by
        have hv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) xy
        linarith
      have hx' : x ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_left y0 hxp.le]
      have hy' : y ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_left x0 hyp.le]
      have hu : x^2+x*y+y^2 ≤ 9/2*(x+y) := by
        nlinarith [sq_nonneg (x-y),mul_nonneg hxp.le (sub_nonneg.mpr hx'),mul_nonneg hyp.le (sub_nonneg.mpr hy')]
      linarith only [hu,hxp,hyp,mul_le_mul_of_nonneg_left hd' (add_nonneg hxp.le hyp.le)]

private theorem prod {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem plus {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem sub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add hx hy)

private theorem square {x a : ℝ} (hx : |x| ≤ a) : x^2 ≤ a^2 := by
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hx 2)

private theorem finish (z : M) (R β t x y κ : ℝ) (hz : good z)
    (hR : 0 < R) (hR' : R ≤ 43/50) (hβ : 5 ≤ β) (hβ' : β ≤ 35)
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (x0 : 7/5 ≤ x) (y0 : 7/5 ≤ y) (hx : x ≤ 23/6) (hy : y ≤ 23/6) (xy : 5 ≤ (x*y)^2)
    (hk : |κ| ≤ 30) :
    |t^2*trace z R β (197/1000) (303/1000) (0) t x y κ| ≤ 10000000 := by
  obtain ⟨hu,hv,hw,he,hf,hg,hD⟩ := hz
  obtain ⟨ha,ha',hB,hB',hm⟩ := size x y x0 y0 hx hy xy
  have hd : (1:ℝ)/2000 ≤ mR x y/R-197/1000 := by
    have : (1975:ℝ)/10000 ≤ mR x y/R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  have hha : |aR x y| ≤ 1/6 := by rwa [abs_of_nonneg ha]
  have hj : |BR x y-β*aR x y| ≤ 225 := by
    refine (sub (show |BR x y| ≤ 215 by rwa [abs_of_nonneg hB])
      (prod (show |β| ≤ 35 by rw [abs_of_pos (by linarith : 0 < β)]; exact hβ') hha)).trans ?_
    norm_num
  have hp : |qValR p₁r t| ≤ 7 := (pol p₁r t ht).trans (by
    norm_num [Finset.sum_range_succ,p₁r])
  have hq : |qValR p₂r t| ≤ 112 := (pol p₂r t ht).trans (by
    norm_num [Finset.sum_range_succ,p₂r])
  let j := BR x y-β*aR x y
  let g₀ := (z.1.1:ℝ)*aR x y+(z.2.1:ℝ)*j-κ
  let g₁ := qValR p₁r t+(z.1.2.1:ℝ)*aR x y+(z.2.2.1:ℝ)*j
  let g₂ := qValR p₂r t+(z.1.2.2:ℝ)*aR x y+(z.2.2.2:ℝ)*j
  have h0 : |g₀| ≤ 61 := (sub (plus (prod hu hha) (prod he hj)) hk).trans (by linarith)
  have h1 : |g₁| ≤ 39 := (plus (plus hp (prod hv hha)) (prod hf hj)).trans (by norm_num)
  have h2 : |g₂| ≤ 150 := (plus (plus hq (prod hw hha)) (prod hg hj)).trans (by norm_num)
  let r := g₀-(303/1000)*(z.1.2.1:ℝ)*g₁-(0)*(z.1.2.2:ℝ)*g₂
  have hr : |r| ≤ 200 :=
    (sub (sub h0 (prod (prod (show |(303:ℝ)/1000| ≤ 303/1000 by norm_num) hv) h1))
      (prod (prod (show |(0:ℝ)| ≤ 0 by norm_num) hw) h2)).trans (by linarith)
  let D := Δ z (303/1000) (0)
  have dp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have dpos : 0 < mR x y/R-197/1000 := lt_of_lt_of_le (by norm_num) hd
  have hrr : r^2/D ≤ 200^2/20 := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) hD
    exact square hr
  let u := (303/1000)*g₁^2+(0)*g₂^2+r^2/D
  have up : 0 ≤ u := by unfold u; positivity
  have ut : u ≤ (10000000)*(1/2000) := by
    unfold u
    linarith only [square h1,square h2,hrr]
  change |t^2*(u/(mR x y/R-197/1000))| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ t^2*(u/(mR x y/R-197/1000)))]
  refine (mul_le_of_le_one_left (div_nonneg up dpos.le) (pow_le_one₀ ht.1.le ht.2.le)).trans ?_
  exact (div_le_iff₀ dpos).mpr (ut.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
private theorem kernel (β b t κ : ℝ) (ht0 : 0 < t) (hu : t < 9/10)
    (hβ : 5 ≤ β) (hβ' : β ≤ 35) (hb : 1 ≤ b)
    (hk : (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ)
    (hk' : κ ≤ Real.sqrt β*G t 1) : |κ| ≤ 30 := by
  have hβ0 : 0 < β := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : 0 ≤ Real.log ((b+t)/(b-t)) :=
    Real.log_nonneg ((le_div_iff₀ (by linarith : 0 < b-t)).mpr (by linarith))
  have hk0 : 0 ≤ κ := le_trans (by unfold G; positivity) hk
  rw [abs_of_nonneg hk0]
  refine hk'.trans ?_
  have hp : 0 < 1-t := by linarith
  have hlog' : Real.log ((1+t)/(1-t)) ≤ 20*t := by
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+t)/(1-t))).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hu.le)]
  have hs : Real.sqrt β ≤ 6 := by nlinarith [Real.sq_sqrt hβ0.le,Real.sqrt_nonneg β]
  have hden : 6*t ≤ 2*Real.pi*t*1 := by nlinarith [Real.pi_gt_three]
  unfold G
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi*t*1)]
  refine (mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg β)).trans ?_
  linarith only [hden,ht0,mul_le_mul_of_nonneg_right hs ht0.le]

private theorem meas (z : M) (R β : ℝ) (x y κ : ℝ → ℝ)
    (hx : Measurable x) (hy : Measurable y) (hk : Measurable κ) :
    Measurable (fun t : ℝ => t^2*trace z R β (197/1000) (303/1000) (0) t (x t) (y t) (κ t)) := by
  have hp (p : ℕ → ℝ) : Measurable (qValR p) := by unfold qValR; fun_prop
  have hp1 := hp p₁r
  have hp2 := hp p₂r
  have ha : Measurable (fun t => aR (x t) (y t)) := by unfold aR; fun_prop
  have hB : Measurable (fun t => BR (x t) (y t)) := by unfold BR; fun_prop
  have hm : Measurable (fun t => mR (x t) (y t)) := by unfold mR; fun_prop
  have hj := hB.sub (ha.const_mul β)
  have h0 := ((ha.const_mul (z.1.1:ℝ)).add (hj.const_mul (z.2.1:ℝ))).sub hk
  have h1 := (hp1.add (ha.const_mul (z.1.2.1:ℝ))).add (hj.const_mul (z.2.2.1:ℝ))
  have h2 := (hp2.add (ha.const_mul (z.1.2.2:ℝ))).add (hj.const_mul (z.2.2.2:ℝ))
  have hr := (h0.sub (h1.const_mul ((303/1000)*(z.1.2.1:ℝ)))).sub
    (h2.const_mul ((0)*(z.1.2.2:ℝ)))
  have hn := (((h1.pow_const (2:ℕ)).const_mul (303/1000)).add
    ((h2.pow_const (2:ℕ)).const_mul (0))).add
      ((hr.pow_const (2:ℕ)).div_const (Δ z (303/1000) (0)))
  have hd := (hm.div_const R).sub_const (197/1000)
  exact (measurable_id.pow_const (2:ℕ)).mul (hn.div hd)

theorem integrable (z : M) (R β μ b l : ℝ) (x y κ : ℝ → ℝ) (hz : good z)
    (hl : l = (5:ℝ)^(1/4:ℝ)) (hR : 0 < R) (hR' : R ≤ 43/50)
    (hm : μ^4 ≤ 35) (hβ : 5 ≤ β) (hβ' : β ≤ 35)
    (hb : 1 ≤ b) (mx : Measurable x) (my : Measurable y) (mk : Measurable κ)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
       l ≤ x t ∧ β^(1/4:ℝ) ≤ y t ∧ x t ≤ (391/200:ℝ)^2 ∧ y t ≤ (391/200:ℝ)^2 ∧
       t^3*(x t)^5+(1-t^3)*l^5 ≤ 35*μ ∧
       t^3*(y t)^5+(1-t^3)*(β^(1/4:ℝ))^5 ≤ 35*μ ∧
       (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ t ∧
       κ t ≤ Real.sqrt β*G t 1) :
    IntegrableOn (fun t : ℝ => t^2*trace z R β (197/1000) (303/1000) (0) t (x t) (y t) (κ t))
      (Set.Ioo (0:ℝ) 1) := by
  have hlog : IntegrableOn (fun t : ℝ => Real.log (2/(1-t))^2) (Set.Ioo (0:ℝ) 1) := by
    have q := (logMajorant Real.pi).integrable_sq
    unfold IntegrableOn
    simpa only [mul_div_cancel_left₀ _ Real.pi_ne_zero] using q
  have hcon : Integrable (fun _ : ℝ => (10000000:ℝ))
      ((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)) :=
    integrableOn_const (by simp)
  refine (hcon.add (hlog.integrable.const_mul 5)).mono' (meas z R β x y κ mx my mk).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  change _ ≤ (10000000:ℝ) + 5*Real.log (2/(1-t))^2
  obtain ⟨hlx,hry,xcap,ycap,hx,hy,hk,hk'⟩ := h t ht
  by_cases ha : 9/10 ≤ t
  · exact (tail z R β μ b t (x t) (y t) (κ t) l hz hl hR hR' hm hβ hβ' hb ha ht.2 hlx hry
      hx hy hk hk').trans (add_le_add_left (by norm_num) _)
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hl4 : l^4 = 5 := by rw [hl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5)];norm_num
  have hlb : 7/5 ≤ l := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hl0 hn.le 4
    linarith only [hh,hl4]
  have hly : l ≤ y t := (show l ≤ β^(1/4:ℝ) by
    rw [hl]; exact Real.rpow_le_rpow (by norm_num) hβ (by norm_num)).trans hry
  have hxy := mul_le_mul hlx hly hl0 (hl0.trans hlx)
  have hxy2 : 5 ≤ (x t*y t)^2 := by
    have he := pow_le_pow_left₀ (mul_nonneg hl0 hl0) hxy 2
    rw [← hl4]; convert he using 1; ring
  exact (finish z R β t (x t) (y t) (κ t) hz hR hR' hβ hβ' ht (hlb.trans hlx)
    (hlb.trans hly) (xcap.trans (by norm_num)) (ycap.trans (by norm_num)) hxy2
    (kernel β b t (κ t) ht.1 (lt_of_not_ge ha) hβ hβ' hb hk hk')).trans
    (le_add_of_nonneg_right (by positivity))

end TfcLowInt
end
