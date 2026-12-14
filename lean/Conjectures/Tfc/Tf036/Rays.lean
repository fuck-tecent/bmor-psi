import Conjectures.Tfc.Tf036.Heights

namespace Tf036Proof

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

theorem sinh_scale (hk : 0 ≤ k) (hk' : k ≤ 1) (hx : 0 ≤ x) :
    sinh (x*k) ≤ k*sinh x := by
  have h : ConvexOn ℝ (Ici 0) Real.sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici _) Real.continuous_sinh.continuousOn
      (fun x _ => (Real.hasDerivAt_sinh x).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [Real.deriv_sinh]
      exact fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt
    · rw [Function.iterate_succ_apply',Function.iterate_one,Real.deriv_sinh,Real.deriv_cosh]
      exact fun _ ht => Real.sinh_nonneg_iff.mpr (interior_subset ht)
  have he := h.2 (mem_Ici.mpr hx) (mem_Ici.mpr le_rfl) hk
    (sub_nonneg.mpr hk') (by ring : k + (1-k) = 1)
  simpa only [smul_eq_mul,mul_zero,add_zero,Real.sinh_zero,mul_comm k x] using he

theorem pow_sinh (hk : 0 ≤ k) (hk' : k ≤ 1) (hx : 1 ≤ x) :
    x^k - x^(-k) ≤ k * (x - x⁻¹) := by
  have hp := zero_lt_one.trans_le hx
  have he := sinh_scale hk hk' (Real.log_nonneg hx)
  rw [Real.sinh_eq,Real.sinh_eq,Real.exp_neg (Real.log x),Real.exp_log hp] at he
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,mul_neg]
  linarith only [he]

theorem bend_base (hk : 0 ≤ k) (hk' : k ≤ 1) (hx : 0 < x) (hx' : x < 1) :
    ((1-x)^(-k))^2 - ((1+x)^(-k))^2 ≤
      4*k*x*((1+x)^(-k))*((1-x)^(-k))/((1+x)*(1-x)) := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have hh := pow_sinh hk hk' ((one_le_div hb).mpr (by linarith : 1-x ≤ 1+x))
  rw [Real.div_rpow ha.le hb.le,Real.div_rpow ha.le hb.le,
    Real.rpow_neg ha.le,Real.rpow_neg hb.le,inv_div_inv,inv_div] at hh
  rw [Real.rpow_neg ha.le,Real.rpow_neg hb.le]
  have hu := Real.rpow_pos_of_pos ha k
  have hv := Real.rpow_pos_of_pos hb k
  field_simp at hh ⊢
  linarith only [hh]

theorem bend (hα : 0 < α) (hα' : α ≤ 1) (hx : 0 < x) (hx' : x < 1)
    (hA : A = (1+x)^(α-1)) (hB : B = (1-x)^(α-1)) (hu : z = ((1+x)*A+(1-x)*B)/2) :
    x*((1-α/2)*(A-B)^2 + (α-1)*z*(A/(1+x)+B/(1-x))) - z*(A-B) ≤ 0 := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have h := bend_base (sub_nonneg.mpr hα') (by linarith) hx hx'
  rw [show -(1-α)=α-1 by ring,← hA,← hB] at h
  refine le_of_eq_of_le ?_ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) zero_le_two)
  rw [hu]
  field_simp
  ring

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

def avg (α x : ℝ) := ((1+x)^α + (1-x)^α)/2

def diff (α x : ℝ) := (1+x)^(α-1) - (1-x)^(α-1)

def slope (α x : ℝ) := (avg α x)^(2/α - 1) * diff α x / x

def sqMean (α z : ℝ) := avg α (Real.sqrt z) ^ (2/α)

theorem avg_pos (α : ℝ) (hx : 0 ≤ x) (hx' : x < 1) : 0 < avg α x := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  unfold avg
  positivity

theorem avg_deriv (α : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (avg α) (α/2 * diff α x) x := by
  have ha : 0 < 1+x := by linarith [hx.1]
  have hb : 0 < 1-x := by linarith [hx.2]
  have h := hasDerivAt_id' x
  have h₁ := (h.const_add 1).rpow_const (p:=α) (Or.inl ha.ne')
  have h₂ := (h.const_sub 1).rpow_const (p:=α) (Or.inl hb.ne')
  convert (h₁.add h₂).div_const 2 using 1
  · rfl
  unfold diff
  ring

theorem diff_deriv (α : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (diff α) ((α-1)*((1+x)^(α-1)/(1+x)+(1-x)^(α-1)/(1-x))) x := by
  have ha : 0 < 1+x := by linarith [hx.1]
  have hb : 0 < 1-x := by linarith [hx.2]
  have h := hasDerivAt_id' x
  have h₁ := (h.const_add 1).rpow_const (p:=α-1) (Or.inl ha.ne')
  have h₂ := (h.const_sub 1).rpow_const (p:=α-1) (Or.inl hb.ne')
  convert h₁.sub h₂ using 1
  · rfl
  rw [Real.rpow_sub_one ha.ne' (α-1),Real.rpow_sub_one hb.ne' (α-1)]
  ring

theorem slope_deriv (hα : 0 < α) (hα' : α ≤ 1) (hx : x ∈ Ioo 0 1) :
    ∃ d : ℝ, HasDerivAt (slope α) d x ∧ d ≤ 0 := by
  have ha : 0 < 1+x := by linarith [hx.1]
  have hb : 0 < 1-x := by linarith [hx.2]
  have hv := avg_pos α hx.1.le hx.2
  have h₁ := (avg_deriv α hx).rpow_const (p:=2/α-1) (Or.inl hv.ne')
  refine ⟨_, (h₁.mul (diff_deriv α hx)).div (hasDerivAt_id' x) hx.1.ne', ?_⟩
  have he : avg α x = ((1+x)*((1+x)^(α-1))+(1-x)*((1-x)^(α-1)))/2 := by
    rw [avg,Real.rpow_sub_one ha.ne',Real.rpow_sub_one hb.ne']
    field_simp
  have hh := bend hα hα' hx.1 hx.2 rfl rfl he
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  refine le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_pos_of_pos hv (2/α-1-1)).le hh)
  have hh' : (avg α x)^(2/α-1) = (avg α x)^(2/α-1-1) * avg α x := by
    rw [← Real.rpow_add_one hv.ne',sub_add_cancel]
  simp only [Pi.mul_apply]
  rw [hh']
  unfold diff
  field_simp

theorem slope_anti (hα : 0 < α) (hα' : α ≤ 1) :
    AntitoneOn (slope α) (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro x hx
    obtain ⟨_,hd,_⟩ := slope_deriv hα hα' hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd,_⟩ := slope_deriv hα hα' (interior_subset hx)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_,hd,hh⟩ := slope_deriv hα hα' (interior_subset hx)
    exact hd.deriv.trans_le hh


theorem sqrt_unit (hx : x ∈ Ioo 0 1) : Real.sqrt x ∈ Ioo 0 1 :=
  ⟨Real.sqrt_pos_of_pos hx.1,(Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hx.2)⟩

theorem sqMean_deriv (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (sqMean α) (slope α (Real.sqrt x)/2) x := by
  have hs := sqrt_unit hx
  have hv := avg_pos α hs.1.le hs.2
  have he := ((avg_deriv α hs).rpow_const (p:=2/α) (Or.inl hv.ne')).comp x
    ((hasDerivAt_id' x).sqrt hx.1.ne')
  convert he using 1
  · rfl
  unfold slope
  field_simp

theorem sqMean_cont (hα : 0 < α) : Continuous (sqMean α) := by
  unfold sqMean avg
  fun_prop (disch:=positivity)

theorem sqMean_anti (hα : 0 < α) (hα' : α ≤ 1) :
    AntitoneOn (sqMean α) (Ico 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) (sqMean_cont hα).continuousOn
  · rw [interior_Ico]
    exact fun _ hx => (sqMean_deriv hα hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx
    have hs := sqrt_unit hx
    have ha : 0 < 1-Real.sqrt x := by linarith [hs.2]
    have hp := avg_pos α hs.1.le hs.2
    rw [(sqMean_deriv hα hx).deriv,slope,diff]
    have h := Real.rpow_le_rpow_of_nonpos ha (by linarith [hs.1] :
      1-Real.sqrt x ≤ 1+Real.sqrt x) (sub_nonpos.mpr hα')
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (sub_nonpos.mpr h)) hs.1.le) zero_le_two

theorem sqMean_concave (hα : 0 < α) (hα' : α ≤ 1) :
    ConcaveOn ℝ (Ico 0 1) (sqMean α) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ico _ _) (sqMean_cont hα).continuousOn
  · rw [interior_Ico]
    exact fun _ hx => (sqMean_deriv hα hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    rw [(sqMean_deriv hα hx).deriv,(sqMean_deriv hα hy).deriv]
    exact div_le_div_of_nonneg_right (slope_anti hα hα' (sqrt_unit hx) (sqrt_unit hy)
      (Real.sqrt_le_sqrt hxy)) zero_le_two

theorem sqMean_pos (α : ℝ) (hx : x ∈ Ico 0 1) : 0 < sqMean α x :=
  Real.rpow_pos_of_pos (avg_pos α (Real.sqrt_nonneg _)
    ((Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hx.2))) _

theorem sqMean_zero (α : ℝ) : sqMean α 0 = 1 := by
  unfold sqMean avg
  norm_num

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

variable {g h s t : ℝ} {N : ℕ}

def base (g h x : ℝ) := 1 - (g-h^2)*x

def frac (g h x : ℝ) := h^2*x / base g h x

def chord (α g h x : ℝ) := base g h x * sqMean α (frac g h x)

def curve (N : ℕ) (α g h x : ℝ) := chord α g h x ^ (α / (2*beta N α))

structure Arch (g : ℝ) (F : ℝ → ℝ) : Prop where
  zero : F 0 = 1
  pos : ∀ {x : ℝ}, 0 ≤ x → g*x < 1 → 0 < F x
  anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → g*y < 1 → F y ≤ F x
  bend : ∀ {x y a b : ℝ}, 0 ≤ x → g*x < 1 → 0 ≤ y → g*y < 1 →
    0 ≤ a → 0 ≤ b → a+b=1 → a*F x + b*F y ≤ F (a*x+b*y)

theorem beta_pos (hN : 2 ≤ N) (hα' : α ≤ 1) : 0 < beta N α := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < N)).mpr (by linarith))

theorem beta_lt (hN : 2 ≤ N) (hα : 0 < α) : beta N α < 1 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact sub_lt_self _ (div_pos hα (by linarith))

theorem base_pos (h : ℝ) (hx : 0 ≤ x) (hx' : g*x < 1) : 0 < base g h x := by
  unfold base
  nlinarith only [hx',mul_nonneg (sq_nonneg h) hx]

theorem frac_mem (h : ℝ) (hx : 0 ≤ x) (hx' : g*x < 1) : frac g h x ∈ Ico 0 1 := by
  have hb := base_pos h hx hx'
  refine ⟨div_nonneg (by positivity) hb.le,(div_lt_one hb).mpr ?_⟩
  unfold base
  linarith only [hx']

theorem chord_arch (hα : 0 < α) (hα' : α ≤ 1) (hh : h^2 ≤ g) :
    Arch g (chord α g h) := by
  have hg := (sq_nonneg h).trans hh
  refine ⟨?_,fun {x} hx hx' => mul_pos (base_pos h hx hx')
    (sqMean_pos α (frac_mem h hx hx')),?_,?_⟩
  · simp [chord,base,frac,sqMean_zero]
  · intro x y hx hxy hy'
    have hx' := (mul_le_mul_of_nonneg_left hxy hg).trans_lt hy'
    have hy := hx.trans hxy
    have hb : base g h y ≤ base g h x :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hh)) _
    have hf : frac g h x ≤ frac g h y :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (sq_nonneg h)) (base_pos h hx hx').le).trans
        (div_le_div_of_nonneg_left (by positivity) (base_pos h hy hy') hb)
    exact mul_le_mul hb ((sqMean_anti hα hα') (frac_mem h hx hx') (frac_mem h hy hy') hf)
      (sqMean_pos α (frac_mem h hy hy')).le (base_pos h hx hx').le
  · intro x y a b hx hx' hy hy' ha hb hab
    let z := a*x+b*y
    have hz : 0 ≤ z := by unfold z;positivity
    have hz' : g*z < 1 := by
      unfold z
      rcases ha.eq_or_lt with he|he
      · rw [← he,zero_mul,zero_add,show b=1 by linarith,one_mul];exact hy'
      · nlinarith only [hab,mul_lt_mul_of_pos_left hx' he,mul_le_mul_of_nonneg_left hy'.le hb]
    have hu := base_pos h hx hx'
    have hv := base_pos h hy hy'
    have hw := base_pos h hz hz'
    have he : a*base g h x/base g h z + b*base g h y/base g h z = 1 := by
      rw [← add_div,div_eq_iff hw.ne']
      unfold base z
      linarith only [hab]
    have hf := (sqMean_concave hα hα').2 (frac_mem h hx hx') (frac_mem h hy hy')
      (show 0 ≤ a*base g h x/base g h z by positivity)
      (show 0 ≤ b*base g h y/base g h z by positivity) he
    simp only [smul_eq_mul] at hf
    have hid : a*base g h x/base g h z*frac g h x + b*base g h y/base g h z*frac g h y =
        frac g h z := by
      unfold frac
      field_simp
      dsimp [z]
    rw [hid] at hf
    change a*(base g h x * _) + b*(base g h y * _) ≤ base g h z * _
    convert mul_le_mul_of_nonneg_left hf hw.le using 1
    field_simp

theorem curve_arch (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1) (hh : h^2 ≤ g) :
    Arch g (curve N α g h) := by
  have h0 := chord_arch hα hα' hh
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hb := beta_pos hN hα'
  have hk : 0 ≤ α/(2*beta N α) := by positivity
  have hk' : α/(2*beta N α) ≤ 1 := by
    rw [div_le_one (by positivity),beta]
    have hq : α/(N:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) two_pos];linarith
    linarith
  refine ⟨by rw [curve,h0.zero,Real.one_rpow],?_,?_,?_⟩
  · exact fun hx hx' => Real.rpow_pos_of_pos (h0.pos hx hx') _
  · intro x y hx hxy hy'
    exact Real.rpow_le_rpow (h0.pos (hx.trans hxy) hy').le (h0.anti hx hxy hy') hk
  · intro x y a b hx hx' hy hy' ha hby hab
    have hu := h0.pos hx hx'
    have hv := h0.pos hy hy'
    have ht := (Real.concaveOn_rpow hk hk').2 (mem_Ici.mpr hu.le) (mem_Ici.mpr hv.le) ha hby hab
    simp only [smul_eq_mul] at ht
    exact ht.trans (Real.rpow_le_rpow (by positivity) (h0.bend hx hx' hy hy' ha hby hab) hk)

end Height036.Ray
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

variable {g : ℝ} {F : ℝ → ℝ}

theorem Arch.sec (h : Arch g F) (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hzy : z ≤ y) (hy : g*y < 1) :
    (F x - F z)*(y-x) ≤ (F x - F y)*(z-x) := by
  rcases (hxz.trans hzy).eq_or_lt with he|he
  · have he' : z = x := by linarith
    rw [he',he]
  have hp := sub_pos.mpr he
  have hn := (mul_le_mul_of_nonneg_left he.le hg).trans_lt hy
  have hh := h.bend hx hn (hx.trans he.le) hy
    (div_nonneg (sub_nonneg.mpr hzy) hp.le) (div_nonneg (sub_nonneg.mpr hxz) hp.le)
    (by rw [← add_div,div_eq_iff hp.ne'];ring : (y-z)/(y-x) + (z-x)/(y-x) = 1)
  rw [show (y-z)/(y-x)*x + (z-x)/(y-x)*y=z by field_simp;ring] at hh
  field_simp at hh
  linarith only [hh]

theorem Arch.bounds (h : Arch g F) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 1/3 ≤ F x ∧ F x ≤ 1 := by
  have hgy : g*(3/2) < 1 := by linarith
  have hv := h.pos (by norm_num) hgy
  have hs := h.sec hg (by norm_num : (0:ℝ) ≤ 0) hx (by linarith) hgy
  have hj := h.anti le_rfl hx (by nlinarith : g*x < 1)
  rw [h.zero] at hs hj
  constructor
  · nlinarith only [hs,hx',mul_nonneg hv.le hx]
  · exact hj

theorem Arch.lip (h : Arch g F) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : F x - F y ≤ 2*(y-x) := by
  have hgy : g*(3/2) < 1 := by linarith
  have hv := h.pos (by norm_num) hgy
  have hs := h.sec hg hx hxy (by linarith) hgy
  have ht := h.anti hx hxy (by nlinarith : g*y < 1)
  have hu := (h.bounds hg hg' hx (hxy.trans hy)).2
  nlinarith only [hs,mul_le_mul_of_nonneg_left (hxy.trans hy) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right (sub_le_self (F x) hv.le |>.trans hu) (sub_nonneg.mpr hxy)]

theorem Arch.drop (h : Arch g F) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hgap : z + (a*b/4)*(x-y)^2 ≤ a*x+b*y) :
    a*F x + b*F y + (a*b/8)*(F x-F y)^2 ≤ F z := by
  rcases (hxz.trans hzy).eq_or_lt with he|he
  · have he' : z = x := by linarith
    rw [he',he,sub_self]
    nlinarith only [congrArg (fun t => t*F y) hab]
  have hgy : g*y < 1 := by nlinarith
  have hs := h.sec hg hx hxz hzy hgy
  have ht := sub_nonneg.mpr (h.anti hx he.le hgy)
  have hp := h.lip hg hg' hx he.le hy
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  have hl := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (mul_nonneg (mul_nonneg ha hb) ht) (sub_nonneg.mpr he.le))
  have hr := mul_le_mul_of_nonneg_right hgap ht
  have h1 : (a+b) * (F x*(y-x)) = F x*(y-x) := by rw [hab,one_mul]
  have h2 : (a+b) * (x*(F x-F y)) = x*(F x-F y) := by rw [hab,one_mul]
  nlinarith only [hs,hl,hr,h1,h2]

theorem Arch.lift_order (h : Arch g F) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    a*F (x^(-k)) + b*F (y^(-k)) + (a*b/8)*(F (x^(-k))-F (y^(-k)))^2 ≤
      F ((a*x+b*y)^(-k)) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := hx'.trans_le hxy
  have hu : x ≤ a*x+b*y := by nlinarith only [congrArg (· * x) hab,mul_le_mul_of_nonneg_left hxy hb]
  have hv : a*x+b*y ≤ y := by nlinarith only [congrArg (· * y) hab,mul_le_mul_of_nonneg_left hxy ha]
  have hl := h.drop hg hg' (Real.rpow_pos_of_pos hy' (-k)).le
    (Real.rpow_le_rpow_of_nonpos (hx'.trans_le hu) hv (neg_nonpos.mpr hk))
    (Real.rpow_le_rpow_of_nonpos hx' hu (neg_nonpos.mpr hk))
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hk)) hb ha (by linarith)
    (by rw [mul_comm b a,sub_sq_comm,add_comm (b * _)]
        exact neg_power_gap hk ha hb hab hx (hx.trans hxy))
  rw [add_comm (b*_),mul_comm b a,sub_sq_comm] at hl
  exact hl

theorem Arch.lift (h : Arch g F) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    a*F (x^(-k)) + b*F (y^(-k)) + (a*b/8)*(F (x^(-k))-F (y^(-k)))^2 ≤
      F ((a*x+b*y)^(-k)) := by
  rcases le_total x y with hxy|hxy
  · exact h.lift_order hg hg' hk ha hb hab hx hxy
  · rw [add_comm (a*_),mul_comm a b,sub_sq_comm,add_comm (a*x)]
    exact h.lift_order hg hg' hk hb ha (by linarith) hy hxy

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
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

variable {g p q : ℝ} {F : ℝ → ℝ}

theorem Arch.lift_soft (h : Arch g F) (hg : 0 ≤ g) (hg' : g < 1)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    a*F (x^(-k)) + b*F (y^(-k)) ≤ F ((a*x+b*y)^(-k)) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have hz : 1 ≤ a*x+b*y := by
    nlinarith only [hab,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hk)
  have h2 := Real.rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr hk)
  have h3 := (le_add_of_nonneg_right (show 0 ≤ (a*b/4)*(x^(-k)-y^(-k))^2 by positivity)).trans
    (neg_power_gap hk ha hb hab hx hy)
  have h4 : a*x^(-k)+b*y^(-k) ≤ 1 :=
    (add_le_add (mul_le_of_le_one_right ha h1) (mul_le_of_le_one_right hb h2)).trans_eq hab
  exact (h.bend (by positivity) ((mul_le_of_le_one_right hg h1).trans_lt hg') (by positivity)
    ((mul_le_of_le_one_right hg h2).trans_lt hg') ha hb hab).trans
      (h.anti (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _).le h3
        ((mul_le_of_le_one_right hg h4).trans_lt hg'))

theorem Arch.final_gap (h : Arch g F) (hg : 0 ≤ g) (hg' : g < 1)
    (hk : 0 ≤ k) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    ((a*F ((b/a)^(-k)))^p + (c*F ((d/c)^(-k)))^p)/2 +
       (if g ≤ 1/2 then p*q/4096 * ((a-c)^2/(a+c)^(1+q)) else 0)
       ≤ ((a+c)/2 * F ((((b+d)/2)/((a+c)/2))^(-k)))^p := by
  have hs := add_pos ha hc
  have hu := (one_le_div ha).mpr hb
  have hv := (one_le_div hc).mpr hd
  have hw := (one_le_div (half_pos hs)).mpr (show (a+c)/2 ≤ (b+d)/2 by linarith)
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hk)
  have h2 := Real.rpow_le_one_of_one_le_of_nonpos hv (neg_nonpos.mpr hk)
  have h3 := Real.rpow_le_one_of_one_le_of_nonpos hw (neg_nonpos.mpr hk)
  have h4 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) (-k)).le
  have h5 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) (-k)).le
  have h6 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw) (-k)).le
  have he : a/(a+c)*(b/a) + c/(a+c)*(d/c) = (b+d)/2 / ((a+c)/2) := by field_simp
  have hsum : a/(a+c) + c/(a+c)=1 := by field_simp
  split
  · rename_i hhalf
    apply power_strong hp hq hpq ha hc (h.bounds hg hhalf h4 h1).1 (h.bounds hg hhalf h5 h2).1
      (h.bounds hg hhalf h4 h1).2 (h.bounds hg hhalf h5 h2).2 (h.bounds hg hhalf h6 h3).2
    have ht := h.lift hg hhalf hk (div_pos ha hs).le (div_pos hc hs).le hsum hu hv
    rwa [he] at ht
  · rw [add_zero]
    have ht := h.lift_soft hg hg' hk (div_pos ha hs).le (div_pos hc hs).le hsum hu hv
    rw [he] at ht
    have hpos := mul_pos ha (h.pos h4 ((mul_le_of_le_one_right hg h1).trans_lt hg'))
    have hpos' := mul_pos hc (h.pos h5 ((mul_le_of_le_one_right hg h2).trans_lt hg'))
    have hl := (Real.concaveOn_rpow hp.le (show p ≤ 1 by linarith)).2
      (mem_Ici.mpr hpos.le) (mem_Ici.mpr hpos'.le) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hl
    refine le_trans (le_of_eq (by ring)) (hl.trans (Real.rpow_le_rpow (by positivity) ?_ hp.le))
    convert mul_le_mul_of_nonneg_left ht (half_pos hs).le using 1
    field_simp

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036.Ray
variable {α r x y a b c d A B z k : ℝ}

variable {g h : ℝ} {N : ℕ}

theorem avg_abs (α x : ℝ) : avg α |x| = avg α x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,avg,avg,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem curve_pow (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1)
    (h : ℝ) (hx : 0 ≤ x) (hx' : g*x < 1) :
    curve N α g h x ^ beta N α =
      ((Real.sqrt (base g h x)+h*Real.sqrt x)^α + (Real.sqrt (base g h x)-h*Real.sqrt x)^α)/2 := by
  have hp := beta_pos hN hα'
  have hb := base_pos h hx hx'
  have hu := sqMean_pos α (frac_mem h hx hx')
  have hd := Real.sqrt_pos_of_pos hb
  have ht := (frac_mem h hx hx').2
  let z := h*Real.sqrt x / Real.sqrt (base g h x)
  have hf : frac g h x = z^2 := by
    rw [show z=h*Real.sqrt x / Real.sqrt (base g h x) from rfl,div_pow,mul_pow,
      Real.sq_sqrt hb.le,Real.sq_sqrt hx]
    rfl
  have hz : |z| < 1 := by
    rw [hf] at ht
    nlinarith only [sq_abs z,ht]
  have hv : 0 < avg α z := by
    rw [← avg_abs α z]
    exact avg_pos α (abs_nonneg z) hz
  have hm : 0 < chord α g h x := mul_pos hb hu
  rw [curve,← Real.rpow_mul hm.le,show α/(2*beta N α)*beta N α = α/2 by field_simp,
    chord,Real.mul_rpow hb.le hu.le,sqMean,hf,Real.sqrt_sq_eq_abs,avg_abs,
    ← Real.rpow_mul hv.le,show 2/α*(α/2)=1 by field_simp,Real.rpow_one,
    show base g h x ^ (α/2) = Real.sqrt (base g h x) ^ α by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hb.le];congr 1;ring]
  have he : Real.sqrt (base g h x) * z = h*Real.sqrt x := by unfold z;field_simp
  rw [avg,← mul_div_assoc,mul_add,← Real.mul_rpow hd.le (by linarith [(abs_lt.mp hz).1]),
    ← Real.mul_rpow hd.le (by linarith [(abs_lt.mp hz).2]),mul_add,mul_sub,he,mul_one]

theorem angle_eq (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1)
    (hg : 0 ≤ g) (hg' : g < 1) (hh : h^2 ≤ g) (ha : 0 < a) (hb : a ≤ b) :
    angle N α g h a b = (a*curve N α g h ((b/a)^(-(2*(N:ℝ)⁻¹))))^(beta N α) := by
  have hx := (Real.rpow_pos_of_pos (div_pos (ha.trans_le hb) ha) (-(2*(N:ℝ)⁻¹))).le
  have hz := (mul_le_of_le_one_right hg (Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div ha).mpr hb) (neg_nonpos.mpr (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity)))).trans_lt hg'
  rw [Real.mul_rpow ha.le ((curve_arch hN hα hα' hh).pos hx hz).le,
    curve_pow hN hα hα' h hx hz,← mul_div_assoc]
  rfl

end Height036.Ray
end
end

section
open Set Real
noncomputable section
namespace Height036
open Ray

theorem angle_mid {N : ℕ} {α g h a b c d : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hα' : α ≤ 1)
    (hg : 0 ≤ g) (hg' : g < 1) (hh : h^2 ≤ g)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (angle N α g h a b + angle N α g h c d)/2 +
      (if g ≤ 1/2 then angleCoeff N α * gap N α a c else 0) ≤
      angle N α g h ((a+c)/2) ((b+d)/2) := by
  rw [angle_eq hN hα hα' hg hg' hh ha hb,angle_eq hN hα hα' hg hg' hh hc hd,
    angle_eq hN hα hα' hg hg' hh (half_pos (add_pos ha hc)) (by linarith)]
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact (curve_arch hN hα hα' hh).final_gap hg hg'
    (by positivity : 0 ≤ 2*(N:ℝ)⁻¹) (beta_pos hN hα')
    (div_pos hα (by linarith : (0:ℝ) < N)) (by unfold beta;ring) ha hc hb hd


end Height036
end
end

end Tf036Proof
