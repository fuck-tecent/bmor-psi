import Conjectures.Tfc.Tf035.Heights

namespace Tf035Proof

section
open Set Real
noncomputable section
namespace Height036

def lineValue (N : ℕ) (α C D a b : ℝ) :=
  a^(beta N α) * (C - D*(b/a)^(-(2*(N:ℝ)⁻¹)))

end Height036
end
end

section
open Set Real
noncomputable section
namespace Height036
namespace Line
variable {C D k r x y a b c d L p q : ℝ}

def val (C D k x : ℝ) := C - D*x^(-k)
def root (C D k r x : ℝ) := (val C D k x)^r
def slope (C D k r x : ℝ) :=
  (r*D*k) * (val C D k x)^(r-1) * x^(-k-1)

theorem val_ge (hk : 0 ≤ k) (hD : 0 ≤ D) (hC : L ≤ C - D) (hx : 1 ≤ x) :
    L ≤ val C D k x :=
  hC.trans (sub_le_sub_left (mul_le_of_le_one_right hD
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hk))) C)

theorem val_deriv (hx : 1 ≤ x) (C D k : ℝ) :
    HasDerivAt (val C D k) (D*k*x^(-k-1)) x := by
  have hx' := zero_lt_one.trans_le hx
  have he := (hasDerivAt_id' x).rpow_const (p:=-k) (Or.inl hx'.ne')
  convert (he.const_mul D).const_sub C using 1
  · rfl
  ring

theorem root_deriv (hx : 1 ≤ x) (hv : 0 < val C D k x) (r : ℝ) :
    HasDerivAt (root C D k r) (slope C D k r x) x := by
  convert (val_deriv hx C D k).rpow_const (p:=r) (Or.inl hv.ne') using 1
  · rfl
  unfold slope
  ring

theorem slope_deriv (hx : 1 ≤ x) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hr : 1 ≤ r) (hv : 0 < val C D k x) (hsl : (r-1)*k*D ≤ val C D k x) :
    ∃ d : ℝ, HasDerivAt (slope C D k r) d x ∧ d ≤ 0 := by
  have hx' := zero_lt_one.trans_le hx
  have he := (val_deriv hx C D k).rpow_const (p:=r-1) (Or.inl hv.ne')
  have hf := (hasDerivAt_id' x).rpow_const (p:=-k-1) (Or.inl hx'.ne')
  refine ⟨_,(he.const_mul (r*D*k)).mul hf,?_⟩
  have hr' := zero_lt_one.trans_le hr
  have h : (r-1)*k*D*x^(-k) - (k+1)*val C D k x ≤ 0 := by
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hk)
    have hb := mul_le_of_le_one_right (show 0 ≤ (r-1)*k*D by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hk) hD) hp
    nlinarith only [hsl,hb,mul_nonneg hk hv.le]
  refine le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ r*D*k*(val C D k x)^(r-1-1)*x^(-k-1-1) by positivity) h)
  have hh : (val C D k x)^(r-1) = (val C D k x)^(r-1-1) * val C D k x := by
    rw [← Real.rpow_add_one hv.ne',sub_add_cancel]
  rw [hh,Real.rpow_sub_one hx'.ne' (-k-1),Real.rpow_sub_one hx'.ne' (-k)]
  field_simp
  ring

theorem root_concave (hk : 0 ≤ k) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (hL : 0 < L) (hC : L ≤ C - D) (hsl : (r-1)*k*D ≤ L) :
    ConcaveOn ℝ (Ici 1) (root C D k r) := by
  have hder : ∀ x ∈ Ici (1:ℝ), HasDerivAt (root C D k r) (slope C D k r x) x :=
    fun _ hx => root_deriv hx (hL.trans_le (val_ge hk hD hC hx)) _
  have hsl' : ∀ x ∈ Ici (1:ℝ), ∃ d : ℝ, HasDerivAt (slope C D k r) d x ∧ d ≤ 0 :=
    fun _ hx => slope_deriv hx hk hD hr (hL.trans_le (val_ge hk hD hC hx))
      (hsl.trans (val_ge hk hD hC hx))
  have hanti : AntitoneOn (slope C D k r) (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro x hx
      obtain ⟨_,hd,_⟩ := hsl' x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,hd,_⟩ := hsl' x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,hd,h⟩ := hsl' x (interior_subset hx)
      exact hd.deriv.trans_le h
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
  · intro x hx
    exact (hder x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hder x (interior_subset hx)).deriv,(hder y (interior_subset hy)).deriv]
    exact hanti (interior_subset hx) (interior_subset hy) hxy

end Line
end Height036
end
end

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

theorem geom_gap (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 < x) (hy : 0 < y) :
    x^a*y^b + a*b*(Real.sqrt x - Real.sqrt y)^2 ≤ a*x + b*y := by
  have hp := Real.geom_mean_le_arith_mean2_weighted ha hb (Real.sqrt_nonneg x)
    (Real.sqrt_nonneg y) hab
  have ht := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow] at ht
  have h1 : (Real.sqrt x ^ a)^2 = x^a := by
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg x),mul_comm,
      Real.rpow_natCast_mul (Real.sqrt_nonneg x),Real.sq_sqrt hx.le]
  have h2 : (Real.sqrt y ^ b)^2 = y^b := by
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg y),mul_comm,
      Real.rpow_natCast_mul (Real.sqrt_nonneg y),Real.sq_sqrt hy.le]
  rw [h1,h2] at ht
  calc
    _ ≤ (a*Real.sqrt x + b*Real.sqrt y)^2 + a*b*(Real.sqrt x - Real.sqrt y)^2 := by
      exact add_le_add_left ht _
    _ = (a+b)*(a*(Real.sqrt x)^2+b*(Real.sqrt y)^2) := by ring
    _ = _ := by rw [hab,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,one_mul]

theorem square_gap (hx : 0 < x) (hy : 0 < y) (ht : x+y ≤ 2) :
    (x-y)^2 ≤ 4 * (Real.sqrt x-Real.sqrt y)^2 := by
  have hlt : (Real.sqrt x + Real.sqrt y)^2 ≤ 4 := by
    nlinarith only [ht,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,sq_nonneg (Real.sqrt x-Real.sqrt y)]
  calc
    _ = (Real.sqrt x + Real.sqrt y)^2 * (Real.sqrt x - Real.sqrt y)^2 := by
      rw [← mul_pow,← sq_sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlt (sq_nonneg _)

theorem neg_power_gap (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (a*x+b*y)^(-k) + (a*b/4)*(x^(-k)-y^(-k))^2 ≤ a*x^(-k) + b*y^(-k) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have hz : 0 < a*x+b*y := by
    nlinarith only [hab,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hl
  have hp : (a*x+b*y)^(-k) ≤ (x^(-k))^a * (y^(-k))^b := by
    rw [← Real.rpow_mul hx'.le,← Real.rpow_mul hy'.le, Real.rpow_def_of_pos hz,
      Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy', ← Real.exp_add]
    apply Real.exp_monotone
    linarith only [mul_le_mul_of_nonneg_right hl hk]
  have hs := square_gap (Real.rpow_pos_of_pos hx' (-k)) (Real.rpow_pos_of_pos hy' (-k))
    (by linarith only [Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hk),
      Real.rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr hk)])
  refine le_trans (add_le_add hp ?_) (geom_gap ha hb hab
    (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _))
  nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)]

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

variable {p q S u v w : ℝ}

theorem pow_support (hp : 0 < p) (hq : 0 < q) (h : p+q=1) (hx : 0 < x) (hy : 0 < y) :
    p*(y-x) + p*q*(Real.sqrt x-Real.sqrt y)^2 ≤ y^q * (y^p - x^p) := by
  obtain he := geom_gap hp.le hq.le h hx hy
  have hy' : y^q * y^p = y := by rw [mul_comm,← Real.rpow_add hy,h,Real.rpow_one]
  rw [mul_sub (y^q),hy']
  nlinarith only [he,congrArg (· * y) h]

theorem mid_gap (hp : 0 < p) (hq : 0 < q) (h : p+q=1)
    (hx : 0 < x) (hy : 0 < y) (hS : x+y ≤ S) :
    p*q*(x-y)^2/8 ≤ S * S^q * (((x+y)/2)^p - (x^p+y^p)/2) := by
  let z := (x+y)/2
  have hz : 0 < z := by unfold z;positivity
  have hS' := (add_pos hx hy).trans_le hS
  have h1 := pow_support hp hq h hx hz
  have h2 := pow_support hp hq h hy hz
  have h3 : p*q*(Real.sqrt x-Real.sqrt y)^2/4 ≤ z^q * (z^p - (x^p+y^p)/2) := by
    have he : 2*p*z = p*x + p*y := by dsimp [z];ring
    nlinarith only [h1,h2,he,mul_nonneg (mul_pos hp hq).le
      (sq_nonneg (Real.sqrt x + Real.sqrt y - 2*Real.sqrt z))]
  have hh : 0 ≤ z^p-(x^p+y^p)/2 :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) h3) (Real.rpow_pos_of_pos hz _)
  have h4 : (x-y)^2 ≤ 2*S * (Real.sqrt x-Real.sqrt y)^2 := by
    have hlt : (Real.sqrt x + Real.sqrt y)^2 ≤ 2*S := by
      nlinarith only [hS,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,sq_nonneg (Real.sqrt x-Real.sqrt y)]
    calc
      _ = (Real.sqrt x + Real.sqrt y)^2 * (Real.sqrt x - Real.sqrt y)^2 := by
        rw [← mul_pow,← sq_sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlt (sq_nonneg _)
  have h5 := h3.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hz.le (by dsimp [z];linarith : z ≤ S) hq.le) hh)
  change _ ≤ S*S^q * (z^p-(x^p+y^p)/2)
  nlinarith only [mul_le_mul_of_nonneg_left h4 (mul_pos hp hq).le,
    mul_le_mul_of_nonneg_left h5 hS'.le]

theorem mid_plus (hp : 0 < p) (hq : 0 < q) (h : p+q=1)
    (hx : 0 < x) (hy : 0 < y) (hS : x+y ≤ S) (hz : (x+y)/2 ≤ z) (hz' : z ≤ S) :
    p*q*(x-y)^2/8 + p*S*(z-(x+y)/2) ≤ S * S^q * (z^p - (x^p+y^p)/2) := by
  have hs := (add_pos hx hy).trans_le hS
  have hu := half_pos (add_pos hx hy)
  have hv := hu.trans_le hz
  have ha := pow_support hp hq h hu hv
  have hb := Real.rpow_le_rpow hv.le hz' hq.le
  have hc := sub_nonneg.mpr (Real.rpow_le_rpow hu.le hz hp.le)
  have hd := ha.trans (mul_le_mul_of_nonneg_right hb hc)
  nlinarith only [mid_gap hp hq h hx hy hS, mul_le_mul_of_nonneg_left hd hs.le,
    mul_nonneg (mul_pos hs (mul_pos hp hq)).le (sq_nonneg (Real.sqrt ((x+y)/2)-Real.sqrt z))]

theorem adjust_gap_order (_ha : 0 < a) (hc : c ≤ a) (hc' : 0 < c) (hu : 1/3 ≤ u) (v : ℝ) :
    (a-c)^2 ≤ 18*((a*u-c*v)^2 + a*c*(u-v)^2) := by
  have h1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)
  have h2 := pow_le_pow_left₀ (by nlinarith only [hc]) h1 2
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hc'.le) (sq_nonneg (u-v))
  nlinarith only [h2,h3,sq_nonneg ((a*u-c*v)+c*(u-v))]

theorem adjust_gap (ha : 0 < a) (hc : 0 < c) (hu : 1/3 ≤ u) (hv : 1/3 ≤ v) :
    (a-c)^2 ≤ 18*((a*u-c*v)^2 + a*c*(u-v)^2) := by
  rcases le_total c a with h|h
  · exact adjust_gap_order ha h hc hu v
  rw [sub_sq_comm a c,sub_sq_comm (a*u) (c*v),mul_comm a c,sub_sq_comm u v]
  exact adjust_gap_order hc h ha hv u

theorem power_strong (hp : 0 < p) (hq : 0 < q) (h : p+q=1)
    (ha : 0 < a) (hc : 0 < c) (hu : 1/3 ≤ u) (hv : 1/3 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hw : w ≤ 1)
    (hk : a/(a+c)*u+c/(a+c)*v+(a/(a+c)*(c/(a+c))/8)*(u-v)^2 ≤ w) :
    ((a*u)^p+(c*v)^p)/2 + p*q/4096 * ((a-c)^2 / (a+c)^(1+q)) ≤ ((a+c)/2*w)^p := by
  have hs := add_pos ha hc
  have h1 : a*u + c*v ≤ a+c := add_le_add (mul_le_of_le_one_right ha.le hu')
    (mul_le_of_le_one_right hc.le hv')
  have h2 : a*c*(u-v)^2/16 ≤ (a+c)*((a+c)/2*w - (a*u + c*v)/2) := by
    field_simp at hk
    linarith only [hk]
  have h3 : (a*u+c*v)/2 ≤ (a+c)/2*w :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (le_trans (by positivity) h2) hs)
  have h4 := mid_plus hp hq h (mul_pos ha (by linarith : 0 < u)) (mul_pos hc (by linarith : 0 < v))
    h1 h3 (by nlinarith only [mul_le_of_le_one_right hs.le hw,hs] : (a+c)/2*w ≤ a+c)
  rw [add_comm (1:ℝ) q,Real.rpow_add_one hs.ne',← mul_div_assoc,add_comm,← le_sub_iff_add_le,
    div_le_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_left (adjust_gap ha hc hu hv) (mul_pos hp hq).le
  have h6 := mul_le_mul_of_nonneg_left h2 hp.le
  have h7 := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith) (show 0 ≤ p*a*c*(u-v)^2 by positivity)
  nlinarith only [h4,h5,h6,h7,mul_nonneg (mul_pos hp hq).le (sq_nonneg (a*u-c*v)),
    mul_nonneg (mul_pos (mul_pos hp hq) (mul_pos ha hc)).le (sq_nonneg (u-v))]

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036
namespace Line
variable {C D k r x y a b c d L p q : ℝ}

theorem val_eq (ha : 0 < a) (hv : 0 < val C D k x) (hp : 0 < p) :
    a^p * val C D k x = (a * root C D k p⁻¹ x)^p := by
  unfold root
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hv.le,
    inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem val_mid (hk : 0 ≤ k) (hD : 0 ≤ D) (hp : 0 < p) (hp' : p ≤ 1)
    (hL : 0 < L) (hC : L ≤ C - D) (hsl : (p⁻¹-1)*k*D ≤ L)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (a^p * val C D k (b/a) + c^p * val C D k (d/c))/2 ≤
      ((a+c)/2)^p * val C D k (((b+d)/2)/((a+c)/2)) := by
  have hs := add_pos ha hc
  have hu := (one_le_div ha).mpr hb
  have hv := (one_le_div hc).mpr hd
  have hw := (one_le_div (half_pos hs)).mpr (show (a+c)/2 ≤ (b+d)/2 by linarith)
  have hu' := hL.trans_le (val_ge hk hD hC hu)
  have hv' := hL.trans_le (val_ge hk hD hC hv)
  have hw' := hL.trans_le (val_ge hk hD hC hw)
  have he : a/(a+c)*(b/a) + c/(a+c)*(d/c) = (b+d)/2 / ((a+c)/2) := by field_simp
  have hsum : a/(a+c) + c/(a+c)=1 := by field_simp
  have hconc := root_concave hk hD ((one_le_inv₀ hp).mpr hp') hL hC hsl
  have ht := hconc.2 (mem_Ici.mpr hu) (mem_Ici.mpr hv)
    (div_pos ha hs).le (div_pos hc hs).le hsum
  simp only [smul_eq_mul,he] at ht
  have hpos := mul_pos ha (Real.rpow_pos_of_pos hu' p⁻¹)
  have hpos' := mul_pos hc (Real.rpow_pos_of_pos hv' p⁻¹)
  change 0 < a * root C D k p⁻¹ (b/a) at hpos
  change 0 < c * root C D k p⁻¹ (d/c) at hpos'
  have hl := (Real.concaveOn_rpow hp.le hp').2
    (mem_Ici.mpr hpos.le) (mem_Ici.mpr hpos'.le) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hl
  rw [val_eq ha hu' hp,val_eq hc hv' hp,val_eq (half_pos hs) hw' hp]
  refine le_trans (le_of_eq (by ring)) (hl.trans (Real.rpow_le_rpow (by positivity) ?_ hp.le))
  convert mul_le_mul_of_nonneg_left ht (half_pos hs).le using 1
  field_simp

theorem base_gap (hp : 0 < p) (hq : 0 < q) (h : p+q=1) (ha : 0 < a) (hc : 0 < c) :
    p*q/8 * ((a-c)^2/(a+c)^(1+q)) ≤ ((a+c)/2)^p - (a^p+c^p)/2 := by
  have hs := add_pos ha hc
  rw [add_comm (1:ℝ) q, Real.rpow_add_one hs.ne',← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [Ray.mid_gap hp hq h ha hc le_rfl]

end Line
end Height036
end
end

section
open Set Real
noncomputable section
namespace Height036

theorem line_mid {N : ℕ} {α R C D a b c d : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ)) (hR : 0 < R)
    (hC : R ≤ C - D) (hD : 0 ≤ D) (hD' : D ≤ ((N:ℝ)-α)*R/4)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (lineValue N α C D a b + lineValue N α C D c d)/2 +
      (R * beta N α * (α/(N:ℝ)) / 16) * gap N α a c ≤
      lineValue N α C D ((a+c)/2) ((b+d)/2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq := div_pos hα hn
  have hq' := (div_lt_one hn).mpr hαN
  have hp : 0 < beta N α := sub_pos.mpr hq'
  have hp' : beta N α ≤ 1 := sub_le_self _ hq.le
  have hpq : beta N α + α/(N:ℝ) = 1 := sub_add_cancel _ _
  have hk : 0 ≤ 2*(N:ℝ)⁻¹ := by positivity
  have hsl : ((beta N α)⁻¹-1)*(2*(N:ℝ)⁻¹)*D ≤ R/2 := by
    have he : (beta N α)⁻¹ - 1 = α/((N:ℝ)-α) := by
      have h := sub_pos.mpr hαN
      have ht : beta N α = ((N:ℝ)-α)/(N:ℝ) := by rw [sub_div,div_self hn.ne',beta]
      rw [ht]
      field_simp
      ring
    rw [he]
    have h := sub_pos.mpr hαN
    calc
      _ ≤ α/((N:ℝ)-α)*(2*(N:ℝ)⁻¹)*(((N:ℝ)-α)*R/4) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = (α/(N:ℝ)) * (R/2) := by field_simp; norm_num
      _ ≤ R/2 := mul_le_of_le_one_left (half_pos hR).le hq'.le
  have h1 := Line.val_mid hk hD hp hp' (half_pos hR)
    (show R/2 ≤ (C-R/2)-D by linarith only [hC]) hsl ha hc hb hd
  have h2 := mul_le_mul_of_nonneg_left (Line.base_gap hp hq hpq ha hc) (half_pos hR).le
  unfold Line.val at h1
  unfold lineValue gap
  linarith only [h1,h2]

end Height036
end
end

end Tf035Proof
