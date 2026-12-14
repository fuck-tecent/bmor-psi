import Mathlib
import Conjectures.Tfc.RadiusRationalBoxCheckerSound
import Conjectures.Tfc.RadiusShellKernelBounds

noncomputable section
open CertBox
namespace TfcLowTail

def good (z : M) : Prop :=
  |(z.1.1 : ℝ)| ≤ 49 ∧ |(z.1.2.1 : ℝ)| ≤ 10 ∧ |(z.1.2.2 : ℝ)| ≤ 0 ∧
  |(z.2.1 : ℝ)| ≤ 1/10 ∧ |(z.2.2.1 : ℝ)| ≤ 13/100 ∧ |(z.2.2.2 : ℝ)| ≤ 0 ∧
  20 ≤ Δ z (303/1000) (0)

private theorem pol (p : ℕ → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |qValR p t| ≤ (∑ i ∈ Finset.range 5, |p i|)/128000 := by
  unfold qValR
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<128000)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le))

private theorem size (x y : ℝ) (x0 : 7/5 ≤ x) (y0 : 7/5 ≤ y)
    (hx : x ≤ 8/3) (hy : y ≤ 8/3) (xy : 5 ≤ (x*y)^2) :
    0 ≤ aR x y ∧ aR x y ≤ 1/6 ∧ 0 ≤ BR x y ∧ BR x y ≤ 15 ∧ 1/5 ≤ mR x y := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hxyp : 0 < x*y := by positivity
  have hlow : 2 ≤ x*y := by nlinarith [sq_nonneg (x*y),mul_nonneg (show 0 ≤ x*y by positivity) (show 0 ≤ 2 by norm_num)]
  have hd : 6 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x-y)]
  have hu : x^2+x*y+y^2 ≤ 4*(x+y) := by
    nlinarith [sq_nonneg (x-y), mul_nonneg hxp.le (sub_nonneg.mpr hx), mul_nonneg hyp.le (sub_nonneg.mpr hy)]
  have hq : 0 < x^2+x*y+y^2 := by positivity
  refine ⟨by unfold aR; positivity, by unfold aR; rw [div_le_div_iff₀ hq (by norm_num : (0:ℝ)<6)]; linarith,
    by unfold BR aR; positivity, ?_, ?_⟩
  · unfold BR aR
    rw [← mul_div_assoc,mul_one, div_le_iff₀ hq]
    have e1 : x^4 ≤ 9*x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 9-x^2 by nlinarith)]
    have e2 : x^3*y ≤ 9*(x*y) := by nlinarith [mul_nonneg hxyp.le (show 0 ≤ 9-x^2 by nlinarith)]
    have e3 : x^2*y^2 ≤ 9*x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 9-y^2 by nlinarith)]
    have e4 : x^2*y^2 ≤ 9*y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 9-x^2 by nlinarith)]
    have e5 : x*y^3 ≤ 9*(x*y) := by nlinarith [mul_nonneg hxyp.le (show 0 ≤ 9-y^2 by nlinarith)]
    have e6 : y^4 ≤ 9*y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 9-y^2 by nlinarith)]
    linarith only [e1,e2,e3,e4,e5,e6,sq_nonneg (x-y)]
  · have hlo : 4/5 ≤ 1-1/(x*y)^2 := by
      have hv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) xy
      linarith
    unfold mR aR
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hq]
    linarith only [hu,mul_le_mul_of_nonneg_left hlo (add_nonneg hxp.le hyp.le)]
private theorem prod {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem plus {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem sub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add hx hy)

private theorem square {x a : ℝ} (hx : |x| ≤ a) : x^2 ≤ a^2 := by
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hx 2)

private theorem finish (z : M) (R β t x y κ L : ℝ) (hz : good z)
    (hR : 0 < R) (hR' : R ≤ 43/50) (hβ : 5 ≤ β) (hβ' : β ≤ 35)
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (x0 : 7/5 ≤ x) (y0 : 7/5 ≤ y) (hx : x ≤ 8/3) (hy : y ≤ 8/3) (xy : 5 ≤ (x*y)^2)
    (hk : |κ| ≤ 6/5*L) :
    |t^2*trace z R β (197/1000) (303/1000) (0) t x y κ| ≤ 50000+5*L^2 := by
  obtain ⟨hu,hv,hw,he,hf,hg,hD⟩ := hz
  obtain ⟨ha,ha',hB,hB',hm⟩ := size x y x0 y0 hx hy xy
  have hd : (3:ℝ)/100 ≤ mR x y/R-197/1000 := by
    have : (227:ℝ)/1000 ≤ mR x y/R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  have hha : |aR x y| ≤ 1/6 := by rwa [abs_of_nonneg ha]
  have hj : |BR x y-β*aR x y| ≤ 24 := by
    refine (sub (show |BR x y| ≤ 15 by rwa [abs_of_nonneg hB])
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
  have h0 : |g₀| ≤ 11+6/5*L := (sub (plus (prod hu hha) (prod he hj)) hk).trans (by linarith)
  have h1 : |g₁| ≤ 12 := (plus (plus hp (prod hv hha)) (prod hf hj)).trans (by norm_num)
  have h2 : |g₂| ≤ 120 := (plus (plus hq (prod hw hha)) (prod hg hj)).trans (by norm_num)
  let r := g₀-(303/1000)*(z.1.2.1:ℝ)*g₁-(0)*(z.1.2.2:ℝ)*g₂
  have hr : |r| ≤ 50+6/5*L :=
    (sub (sub h0 (prod (prod (show |(303:ℝ)/1000| ≤ 303/1000 by norm_num) hv) h1))
      (prod (prod (show |(0:ℝ)| ≤ 0 by norm_num) hw) h2)).trans (by linarith)
  let D := Δ z (303/1000) (0)
  have dp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have dpos : 0 < mR x y/R-197/1000 := lt_of_lt_of_le (by norm_num) hd
  have hrr : r^2/D ≤ (5000+2*(6/5*L)^2)/20 := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) hD
    nlinarith only [square hr,sq_nonneg (50-6/5*L)]
  let u := (303/1000)*g₁^2+(0)*g₂^2+r^2/D
  have up : 0 ≤ u := by unfold u; positivity
  have ut : u ≤ (50000+5*L^2)*(3/100) := by
    unfold u
    linarith only [square h1,square h2,hrr,sq_nonneg L]
  change |t^2*(u/(mR x y/R-197/1000))| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ t^2*(u/(mR x y/R-197/1000)))]
  refine (mul_le_of_le_one_left (div_nonneg up dpos.le) (pow_le_one₀ ht.1.le ht.2.le)).trans ?_
  exact (div_le_iff₀ dpos).mpr (ut.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
def G (t b : ℝ) := Real.log ((b+t)/(b-t))/(2*Real.pi*t*b)

private theorem cap (t x l μ : ℝ) (ha : 9/10 ≤ t) (ht : t < 1)
    (hl : 0 ≤ l) (hm : μ^4 ≤ 35) (hx : t^3*x^5+(1-t^3)*l^5 ≤ 35*μ) : x ≤ 8/3 := by
  have ht0 : 0 ≤ t := by linarith
  have hc := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht0 ht.le (n := 3))) (pow_nonneg hl 5)
  have hm' : μ ≤ 5/2 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) h.le 4
    linarith only [hh,hm]
  by_contra! h
  have h0 := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) ha 3)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) h.le 5) (by norm_num) (pow_nonneg ht0 3)
  linarith only [hx,h0,hc,hm']

theorem tail (z : M) (R β μ b t x y κ l : ℝ) (hz : good z)
    (hl : l = (5:ℝ)^(1/4:ℝ)) (hR : 0 < R) (hR' : R ≤ 43/50)
    (hm : μ^4 ≤ 35) (hβ : 5 ≤ β) (hβ' : β ≤ 35)
    (hb : 1 ≤ b) (ha : 9/10 ≤ t) (ht : t < 1)
    (hlx : l ≤ x) (hry : β^(1/4:ℝ) ≤ y)
    (hx : t^3*x^5+(1-t^3)*l^5 ≤ 35*μ)
    (hy : t^3*y^5+(1-t^3)*(β^(1/4:ℝ))^5 ≤ 35*μ)
    (hk : (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ)
    (hk' : κ ≤ Real.sqrt β*G t 1) :
    |t^2*trace z R β (197/1000) (303/1000) (0) t x y κ| ≤
      50000+5*(Real.log (2/(1-t)))^2 := by
  have ht0 : 0 < t := by linarith
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hl4 : l^4 = 5 := by rw [hl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5)];norm_num
  have hlb : 7/5 ≤ l := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hl0 hn.le 4
    linarith only [hh,hl4]
  have hly : l ≤ y := (show l ≤ β^(1/4:ℝ) by
    rw [hl]; exact Real.rpow_le_rpow (by norm_num) hβ (by norm_num)).trans hry
  have hxy := mul_le_mul hlx hly hl0 (hl0.trans hlx)
  have hxy2 : 5 ≤ (x*y)^2 := by
    have he := pow_le_pow_left₀ (mul_nonneg hl0 hl0) hxy 2
    rw [← hl4]; convert he using 1; ring
  refine finish z R β t x y κ (Real.log (2/(1-t))) hz hR hR' hβ hβ' ⟨ht0,ht⟩ (hlb.trans hlx)
    (hlb.trans hly) (cap t x l μ ha ht hl0 hm hx)
    (cap t y _ μ ha ht (by positivity) hm hy) hxy2 ?_
  have hlog : 0 ≤ Real.log ((b+t)/(b-t)) :=
    Real.log_nonneg ((le_div_iff₀ (by linarith : 0 < b-t)).mpr (by linarith))
  have hb0 : 0 < b := by linarith
  have hk0 : 0 ≤ κ := le_trans (by unfold G; positivity) hk
  rw [abs_of_nonneg hk0]
  refine hk'.trans ?_
  have hp := sub_pos.mpr ht
  have hlog' : 0 ≤ Real.log (2/(1-t)) :=
    Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  have hu : Real.log ((1+t)/(1-t)) ≤ Real.log (2/(1-t)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hp.le)
  have hs : Real.sqrt β ≤ 6 := by nlinarith [Real.sq_sqrt hβ0.le,Real.sqrt_nonneg β]
  have hden : 5 ≤ 2*Real.pi*t*1 := by nlinarith [Real.pi_gt_three]
  unfold G
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi*t*1)]
  exact (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg β)).trans
    (by
      have hstep := mul_le_mul_of_nonneg_right hs hlog'
      have hstep' := mul_le_mul_of_nonneg_left hden hlog'
      linarith only [hstep,hstep'])

end TfcLowTail
end
