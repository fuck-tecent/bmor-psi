import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.Transfer

noncomputable section
open Real Finset
namespace Conjectures.Erdos.P1045.ProfileTheory
open Conjectures.Erdos.P1045.Transfer

def scale (n N0 : ℕ) : ℝ := (n : ℝ) / N0

def grid (N0 : ℕ) : ℝ := π / N0

theorem scale_ge_one {n N0 : ℕ} (hN : 4 ≤ N0) (hn : N0 ≤ n) : 1 ≤ scale n N0 := by
  have hp : (0 : ℝ) < N0 := by exact_mod_cast (show 0 < N0 by omega)
  exact (one_le_div hp).mpr (by exact_mod_cast hn)

def tau (x : ℝ) : ℝ := max (1 - |x|) 0

def eta (q x : ℝ) : ℝ := max (1 - q * |x|) 0 ^ 3 / q

def K (q : ℝ) (s : ℤ) (y : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, tau v * tau (y - s - v / q)

def station (q phase : ℝ) (s : ℕ) (u : ℝ) : ℤ := ⌊phase + q * (s + u)⌋

def gap (q phase : ℝ) (s t : ℕ) (u v : ℝ) : ℤ := station q phase t v - station q phase s u

def event (q phase : ℝ) (i j : ℕ) (b l : ℤ) (u v w : ℝ) : ℝ :=
  if gap q phase 0 i u v = b ∧ gap q phase i (i+j) v w = l then 1 else 0

def orderedKernel (q : ℝ) (i j : ℕ) (b l : ℤ) : ℝ :=
  q * ∫ phase in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    ∫ w in (0 : ℝ)..1, event q phase i j b l u v w

def kernel (q : ℝ) (i j : ℕ) (b l : ℤ) : ℝ :=
  (orderedKernel q i j b l + orderedKernel q j i l b) / 2

theorem kernel_reversal (q : ℝ) (i j : ℕ) (b l : ℤ) : kernel q i j b l = kernel q j i l b := by
  unfold kernel
  rw [add_comm]

theorem gap_sum (q phase : ℝ) (i j : ℕ) (u v w : ℝ) :
    gap q phase 0 i u v + gap q phase i (i+j) v w = gap q phase 0 (i+j) u w := by
  unfold gap
  ring

theorem gap_nonneg {q phase u v : ℝ} (hq : 1 ≤ q) {s t : ℕ} (hst : s < t)
    (hu : u ≤ 1) (hv : 0 ≤ v) : 0 ≤ gap q phase s t u v := by
  have hs : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
  apply sub_nonneg.mpr
  exact Int.floor_mono (add_le_add_right (mul_le_mul_of_nonneg_left
    (by linarith : (s : ℝ) + u ≤ t + v) (by linarith : 0 ≤ q)) _)

theorem gap_support {q phase u v : ℝ} (hq : 1 ≤ q) (s t : ℕ)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    |(gap q phase s t u v : ℝ) / q - ((t : ℝ) - s)| < 1 + 1 / q := by
  have hp : 0 < q := by linarith
  have lo := Int.floor_le (phase + q * (s + u))
  have hi := Int.lt_floor_add_one (phase + q * (s + u))
  have lo' := Int.floor_le (phase + q * (t + v))
  have hi' := Int.lt_floor_add_one (phase + q * (t + v))
  unfold gap station
  rw [Int.cast_sub, abs_lt]
  constructor <;> field_simp <;> nlinarith [hu.1,hu.2,hv.1,hv.2]

theorem K_support {q y : ℝ} {s : ℤ} (hq : 1 ≤ q) (h : K q s y ≠ 0) :
    |y - s| < 1 + 1 / q := by
  have hp : 0 < q := by linarith
  by_contra! he
  apply h
  unfold K
  have hz : ∀ v ∈ Set.uIcc (-1 : ℝ) 1, tau v * tau (y - s - v / q) = 0 := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have ha : |v / q| ≤ 1 / q := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (abs_le.mpr hv) hp.le
    have ht : 1 ≤ |y - s - v / q| := by linarith [abs_sub_abs_le_abs_sub (y - s) (v / q)]
    unfold tau
    rw [max_eq_right (by linarith : 1 - |y - s - v / q| ≤ 0), mul_zero]
  rw [intervalIntegral.integral_congr hz]
  simp

theorem eta_bounds {q : ℝ} (hq : 1 ≤ q) (x : ℝ) : 0 ≤ eta q x ∧ eta q x ≤ tau x := by
  have hp : 0 < q := by linarith
  have ht : 0 ≤ tau x := le_max_right _ _
  have hs : max (1 - q * |x|) 0 ≤ tau x := by
    exact max_le_max (by nlinarith [abs_nonneg x]) le_rfl
  have hu : tau x ≤ 1 := max_le (by linarith [abs_nonneg x]) zero_le_one
  have hv : 0 ≤ max (1 - q * |x|) 0 := le_max_right _ _
  unfold eta
  refine ⟨div_nonneg (pow_nonneg hv _) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ max (1 - q * |x|) 0 := pow_le_of_le_one hv (hs.trans hu) (by decide)
    _ ≤ _ := hs.trans (le_mul_of_one_le_right ht hq)

theorem fractional_moment {q rho : ℝ} (hr : 0 ≤ rho) (hq : 1 + rho ≤ q) :
    rho * (1 - rho) / (2 * q ^ 2) ≤ 1 / 16 := by
  have hp : 0 < q := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - 3 * rho), sq_le_sq₀ (by linarith : 0 ≤ 1 + rho) hp.le |>.mpr hq]

def flowScale (u D : ℝ) : ℝ := if 0 < D then min 1 (u / D) else 0

def residual (u D : ℝ) : ℝ := max (u - D) 0

theorem flow_balance {u D : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D) :
    0 ≤ flowScale u D ∧ flowScale u D ≤ 1 ∧ flowScale u D * D + residual u D = u := by
  unfold flowScale residual
  split
  next hp =>
    refine ⟨le_min zero_le_one (div_nonneg hu hd), min_le_left _ _, ?_⟩
    rcases le_total u D with h | h
    · rw [min_eq_right ((div_le_one hp).mpr h), div_mul_cancel₀ _ hp.ne',
        max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_left ((one_le_div hp).mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  next hp =>
    have he : D = 0 := by linarith
    simp [he, max_eq_left hu]

theorem flow_normalized {k : ℕ} (hk : 2 ≤ k) (A : ℕ → ℕ → ℝ) {u : ℝ} (hu : 0 < u)
    (ha : ∀ b l, 0 ≤ A b l) :
    let D := ∑ b ∈ Ico 1 k, A b (k-b)
    (∑ b ∈ Ico 1 k, (flowScale u D * A b (k-b) + residual u D / (k-1 : ℝ)) / u) = 1 := by
  intro D
  have hd : 0 ≤ D := sum_nonneg fun _ _ => ha _ _
  have hp : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ico,
    Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ (by linarith : (k : ℝ) - 1 ≠ 0),
    div_eq_iff hu.ne', one_mul]
  exact (flow_balance hu.le hd).2.2

theorem residual_vanish {m : ℕ} (w R : ℕ → ℝ) (cutoff : ℝ)
    (hpos : ∀ k, 0 ≤ w k) (hz : ∀ k : ℕ, cutoff ≤ k → R k = 0)
    (hrec : ∀ k ∈ Icc 2 m, w k ≤ R k + ∑ t ∈ Ioc k m, 2 * w t / ((t : ℝ) - 1))
    {k : ℕ} (hk : k ∈ Icc 2 m) (hc : cutoff ≤ k) : w k = 0 := by
  by_contra hne
  let S := (Icc 2 m).filter fun j : ℕ => cutoff ≤ j ∧ w j ≠ 0
  have hS : S.Nonempty := ⟨k, mem_filter.mpr ⟨hk,hc,hne⟩⟩
  let last := S.max' hS
  have hlast : last ∈ S := max'_mem _ _
  obtain ⟨hm,ht,hne'⟩ := mem_filter.mp hlast
  have hzero : ∀ t ∈ Ioc last m, 2 * w t / ((t : ℝ) - 1) = 0 := by
    intro t hmem
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hmem
    have he : w t = 0 := by
      by_contra h
      have hts : t ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1.trans hl.le,hu⟩,
        ht.trans (by exact_mod_cast hl.le),h⟩
      exact hl.not_ge (le_max' S t hts)
    simp [he]
  have hbound := hrec last hm
  rw [hz last ht, sum_eq_zero hzero, add_zero] at hbound
  exact hne' (le_antisymm hbound (hpos _))

def hinge (y : ℝ) : ℝ :=
  if y ≤ 1 then 1 - y + y ^ 3 / 6 else if y ≤ 2 then (2 - y) ^ 3 / 6 else 0

def tail (alpha gamma g y : ℝ) : ℝ := 2 * alpha * (gamma * hinge y + 1.001 * g * max (2-y) 0)

def W (f : ℤ → ℝ) (i : ℤ) : ℝ := max (f i) ((f (i-1) + 4 * f i + f (i+1)) / 6)

theorem difference_bound {q : ℝ} (hq : 1 ≤ q) (x : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    tau x * f i + eta q x / 6 * (f (i-1) - 2 * f i + f (i+1)) ≤ tau x * W f i := by
  obtain ⟨hn,hb⟩ := eta_bounds hq x
  have ht : 0 ≤ tau x := hn.trans hb
  unfold W
  rcases le_total (f (i-1) - 2 * f i + f (i+1)) 0 with he | he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
    linarith [mul_nonpos_of_nonneg_of_nonpos hn he]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    linarith [mul_le_mul_of_nonneg_right hb he]

theorem conditional_line {m z y i : ℝ} (h : |z + (y-i) / 2 * m| ≤ m / 16) (a b : ℝ) :
    a * m + b * z ≤ m * (a + |b| / 16 + (i-y) / 2 * b) := by
  have he := mul_le_mul_of_nonneg_left h (abs_nonneg b)
  rw [← abs_mul] at he
  linarith [(le_abs_self _).trans he]

def quadratic (p0 p1 p2 u : ℝ) : ℝ := (1-u)^2*p0 + 2*u*(1-u)*p1 + u^2*p2

def cubic (c0 c1 c2 c3 u : ℝ) : ℝ :=
  (1-u)^3*c0 + 3*u*(1-u)^2*c1 + 3*u^2*(1-u)*c2 + u^3*c3

theorem cubic_cell {u B s0 s1 p0 p1 p2 t0 t1 t2 t3 : ℝ} (hu : u ∈ Set.Icc 0 1)
    (h0 : 2 * s0 * p0 + t0 ≤ B) (h1 : 2/3 * (2*s0*p1 + s1*p0) + t1 ≤ B)
    (h2 : 2/3 * (s0*p2 + 2*s1*p1) + t2 ≤ B) (h3 : 2 * s1 * p2 + t3 ≤ B) :
    2 * ((1-u)*s0 + u*s1) * quadratic p0 p1 p2 u + cubic t0 t1 t2 t3 u ≤ B := by
  have ha := hu.1
  have hb := sub_nonneg.mpr hu.2
  unfold quadratic cubic
  linarith [mul_le_mul_of_nonneg_left h0 (pow_nonneg hb 3),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*u*(1-u)^2 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*u^2*(1-u) by positivity),
    mul_le_mul_of_nonneg_left h3 (pow_nonneg ha 3)]

theorem hinge_first {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    hinge u = cubic 1 (4/6) (2/6) (1/6) u := by
  rw [hinge, ite_eq_left hu.2, cubic]
  ring

theorem hinge_second {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    hinge (1+u) = cubic (1/6) 0 0 0 u := by
  unfold hinge cubic
  rcases hu.1.eq_or_lt with he | hl
  · subst u
    norm_num
  · rw [ite_eq_right (by linarith : ¬ 1 + u ≤ 1), ite_eq_left (by linarith [hu.2] : 1 + u ≤ 2)]
    ring

theorem Phi_positive {w : ℝ} (hw : w ∈ Set.Ioo 0 1) : 0 < Phi w :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos hw.1 hw.2.ne)

theorem Phi_decreases {x w : ℝ} (hx : 0 < x) (hxw : x ≤ w) (hw : w ≤ 1) :
    Phi w ≤ Phi x := by
  have hp := hx.trans_le hxw
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at hh
  have he : x / w ≤ 1 + (x - w) := by
    rw [div_le_iff₀ hp]
    nlinarith
  unfold Phi
  linarith

theorem secant_convex {u : ℝ} (hu : 0 < u) :
    ConvexOn ℝ (Set.Ici u) (fun t => t^2 / (2*u^2) - Phi t) := by
  let f := fun t : ℝ => t^2 / (2*u^2) - Phi t
  have hd : ∀ t ∈ Set.Ici u, HasDerivAt f (t/u^2 - (1 - t⁻¹)) t := by
    intro t ht
    have hp := hu.trans_le ht
    have he := (((hasDerivAt_id' t).pow 2).div_const (2*u^2)).sub
      (((hasDerivAt_id' t).sub_const 1).sub (Real.hasDerivAt_log hp.ne'))
    convert he using 1
    · rfl
    · norm_num
      ring
  have hf : DifferentiableOn ℝ f (Set.Ici u) := fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (deriv f) (interior (Set.Ici u)) := by
    intro x hx y hy hxy
    have hx' : u ≤ x := interior_subset hx
    have hy' : u ≤ y := interior_subset hy
    have hpx := hu.trans_le hx'
    have hpy := hu.trans_le hy'
    rw [(hd x hx').deriv, (hd y hy').deriv]
    have hmul : u^2 ≤ x*y := by rw [sq]; exact mul_le_mul hx' hy' hu.le hpx.le
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmul)]
  exact hm.convexOn_of_deriv (convex_Ici _) hf.continuousOn (hf.mono interior_subset)

theorem secant_gap {u w r : ℝ} (hu : 0 < u) (hle : u ≤ w) (hr : r ∈ Set.Icc 0 1) :
    (1-r)*Phi u + r*Phi w ≤ Phi ((1-r)*u+r*w) + (w-u)^2 / (8*u^2) := by
  have hh := (secant_convex hu).2 (show u ∈ Set.Ici u from Set.mem_Ici.mpr le_rfl)
    (show w ∈ Set.Ici u from hle) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul] at hh
  have hex : (1-r)*(u^2/(2*u^2)) + r*(w^2/(2*u^2)) - ((1-r)*u+r*w)^2/(2*u^2) ≤
      (w-u)^2/(8*u^2) := by
    field_simp
    linarith [sq_nonneg ((1-2*r)*(w-u))]
  linarith

theorem between {u w r B : ℝ} (N : ℝ → ℝ) (hu : 0 < u) (huw : u < w) (hw : w < 1)
    (hr : r ∈ Set.Icc 0 1) (hb : 0 ≤ B) (hc : ConvexOn ℝ (Set.Icc u w) N)
    (hleft : N u ≤ B * Phi u) (hright : N w ≤ B * Phi w) :
    N ((1-r)*u+r*w) / Phi ((1-r)*u+r*w) ≤ B * (1 + (w-u)^2/(8*u^2*Phi w)) := by
  let x := (1-r)*u+r*w
  have hx : u ≤ x := by dsimp [x]; nlinarith [hr.1]
  have hxw : x ≤ w := by dsimp [x]; nlinarith [hr.2]
  have hp := Phi_positive (show w ∈ Set.Ioo 0 1 from ⟨hu.trans huw,hw⟩)
  have hmono := Phi_decreases (hu.trans_le hx) hxw hw.le
  have ht := hp.trans_le hmono
  have hchord := hc.2 (Set.left_mem_Icc.mpr huw.le) (Set.right_mem_Icc.mpr huw.le)
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul] at hchord
  have hbnd : N x ≤ B*(Phi x + (w-u)^2/(8*u^2)) := by
    dsimp only [x]
    linarith [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left hright hr.1,
      mul_le_mul_of_nonneg_left (secant_gap hu huw.le hr) hb]
  rw [div_le_iff₀ ht, ← div_div]
  refine hbnd.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [add_mul, one_mul]
  apply add_le_add_right
  exact (div_mul_cancel₀ _ hp.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))

theorem integral_zero {f : ℝ → ℝ} (hz : ∀ v ∈ Set.Icc (0 : ℝ) 1, f v = 0) :
    (∫ v in (0 : ℝ)..1, f v) = 0 := by
  rw [← Set.uIcc_of_le zero_le_one] at hz
  rw [intervalIntegral.integral_congr hz]
  simp

theorem ordered_support {q : ℝ} (hq : 1 ≤ q) {i j : ℕ} {b l : ℤ}
    (hk : orderedKernel q i j b l ≠ 0) :
    |(b : ℝ) / q - i| < 1 + 1 / q ∧ |(l : ℝ) / q - j| < 1 + 1 / q := by
  by_contra he
  apply hk
  unfold orderedKernel
  apply mul_eq_zero_of_right
  apply integral_zero
  intro phase _
  apply integral_zero
  intro u hu
  apply integral_zero
  intro v hv
  apply integral_zero
  intro w hw
  unfold event
  apply ite_eq_right
  rintro ⟨rfl, rfl⟩
  apply he
  constructor
  · simpa using gap_support (phase := phase) hq 0 i hu hv
  · simpa using gap_support (phase := phase) hq i (i+j) hv hw

theorem kernel_support {q : ℝ} (hq : 1 ≤ q) {i j : ℕ} {b l : ℤ}
    (hk : 0 < kernel q i j b l) :
    |(b : ℝ) / q - i| < 1 + 1 / q ∧ |(l : ℝ) / q - j| < 1 + 1 / q := by
  by_cases he : orderedKernel q i j b l = 0
  · have hne : orderedKernel q j i l b ≠ 0 := by
      intro hz
      simp [kernel,he,hz] at hk
    exact (ordered_support hq hne).symm
  · exact ordered_support hq he

theorem affine_shift {A B r U V F : ℝ}
    (h : F + (2+π/2)*((1-r)*A+r*B)^2/2 ≤
      (1-r)*(U+(2+π/2)*A^2/2) + r*(V+(2+π/2)*B^2/2)) :
    F ≤ (1-r)*U + r*V + 0.45*(B-A)^2 := by
  have hp : 0 < 2 + π/2 := by linarith [pi_pos]
  have hs := mul_nonneg hp.le (sq_nonneg ((1-2*r)*(B-A)))
  have hpi := mul_nonneg (show 0 ≤ 3.2 - π by linarith [Real.pi_lt_d2]) (sq_nonneg (B-A))
  linarith

theorem free_shift {r U V U0 V0 F : ℝ} (hr : r ∈ Set.Icc 0 1)
    (h : F ≤ (1-r)*U0+r*V0) : F ≤ (1-r)*U+r*V+max 0 (max (U0-U) (V0-V)) := by
  have hu := (le_max_left (U0-U) (V0-V)).trans (le_max_right 0 _)
  have hv := (le_max_right (U0-U) (V0-V)).trans (le_max_right 0 _)
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr.2), mul_le_mul_of_nonneg_left hv hr.1]

theorem tangent {c v p f : ℝ} (obj : ℝ → ℝ) (hc : c ∈ Set.Icc 0 (π/2))
    (h : ∀ t ∈ Set.Icc c (π/2), obj t ≤ f + p * (t-v)) :
    sSup (obj '' Set.Icc c (π/2)) ≤ f + max (-p*v) (p*(π/2-v)) := by
  apply csSup_le ((Set.nonempty_Icc.mpr hc.2).image obj)
  refine Set.forall_mem_image.mpr fun t ht => (h t ht).trans ?_
  rcases le_total p 0 with hp | hp
  · have hn := mul_nonpos_of_nonpos_of_nonneg hp (hc.1.trans ht.1)
    linarith [le_max_left (-p*v) (p*(π/2-v))]
  · linarith [mul_le_mul_of_nonneg_left ht.2 hp, le_max_right (-p*v) (p*(π/2-v))]

def capacity (A : ℕ → ℕ → ℝ) (k : ℕ) := ∑ b ∈ Ico 1 k, A b (k-b)

def splitAtMass (A : ℕ → ℕ → ℝ) (u : ℝ) (b l : ℕ) : ℝ :=
  (flowScale u (capacity A (b+l)) * A b l + residual u (capacity A (b+l)) / ((b+l : ℕ)-1 : ℝ)) / u

def law (m : ℕ) (A : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (b l : ℕ) : ℝ :=
  if 1 ≤ b ∧ 1 ≤ l ∧ b+l ≤ m then splitAtMass A (u (b+l)) b l else 0

theorem law_nonnegative {m : ℕ} {A : ℕ → ℕ → ℝ} (ha : ∀ b l, 0 ≤ A b l)
    {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) (b l : ℕ) : 0 ≤ law m A u b l := by
  unfold law
  split
  next h =>
    have hcap : 0 ≤ capacity A (b+l) := sum_nonneg fun _ _ => ha _ _
    have hden : (1 : ℝ) ≤ ↑(b+l : ℕ) := by exact_mod_cast (show 1 ≤ b+l by omega)
    exact div_nonneg (add_nonneg (mul_nonneg (flow_balance (hu (b+l)).le hcap).1 (ha b l))
      (div_nonneg (le_max_right _ _) (sub_nonneg.mpr hden))) (hu (b+l)).le
  exact le_rfl

theorem law_symmetric {n m : ℕ} (hn : n = 2*m+1) {A : ℕ → ℕ → ℝ} (ha : ∀ b l, 0 ≤ A b l)
    (hs : ∀ b l, A b l = A l b) {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) :
    SymmetricSplittingLaw n m (law m A u) := by
  refine ⟨hn,law_nonnegative ha hu,?_,?_,?_⟩
  · intro b l
    simp only [law,splitAtMass,add_comm l b,hs l b]
    split_ifs <;> first | rfl | omega
  · intro b l h
    by_contra he
    simp [law,he] at h
  intro k hk
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
  refine Eq.trans ?_ (flow_normalized hlo A (hu k) ha)
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb1,hbk⟩ := mem_Ico.mp hb
  have he : 1 ≤ b ∧ 1 ≤ k-b ∧ b+(k-b) ≤ m := by omega
  rw [law,ite_eq_left he,splitAtMass,Nat.add_sub_of_le hbk.le]
  rfl

def incoming (n m : ℕ) (A : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (b l : ℕ) :=
  2 * sin (angle n b) * u (b+l) * law m A u b l

def totalMass (n m : ℕ) (A : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (k : ℕ) :=
  1 + ∑ l ∈ Icc 1 m, incoming n m A u k l * cos (angle n l)

theorem totalMass_positive {n m : ℕ} (hn : n = 2*m+1) {A : ℕ → ℕ → ℝ}
    (ha : ∀ b l, 0 ≤ A b l) {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) {k : ℕ} (hk : k ∈ Icc 1 m) :
    0 < totalMass n m A u k := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg ?_)
  intro l hl
  have hs := (good_angle hn hk).spos
  have hc := (good_angle hn hl).cpos
  have hp := law_nonnegative (m := m) ha hu k l
  have ht := hu (k+l)
  unfold incoming
  positivity

theorem totalMass_above {n m : ℕ} {A : ℕ → ℕ → ℝ} {u v : ℕ → ℝ} {k : ℕ}
    (he : ∀ t, k < t → u t = v t) : totalMass n m A u k = totalMass n m A v k := by
  unfold totalMass
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' := (mem_Icc.mp hl).1
  simp only [incoming,law,he (k+l) (by omega)]

theorem descending_masses {n m : ℕ} (hn : n = 2*m+1) {A : ℕ → ℕ → ℝ}
    (ha : ∀ b l, 0 ≤ A b l) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ ∀ k ∈ Icc 1 m,
      u k = totalMass n m A u k / sin (angle n k) := by
  suffices h : ∀ j, ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ ∀ k ∈ Icc 1 m, m-k < j →
      u k = totalMass n m A u k / sin (angle n k) by
    obtain ⟨u,hu,he⟩ := h (m+1)
    exact ⟨u,hu,fun k hk => he k hk (by omega)⟩
  intro j
  induction j with
  | zero => exact ⟨fun _ => 1, fun _ => zero_lt_one,fun _ _ h => by omega⟩
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    by_cases hj : m ≤ j
    · refine ⟨u,hu,fun k hk _ => he k hk ?_⟩
      obtain ⟨hk1,hkm⟩ := mem_Icc.mp hk
      omega
    let b := m-j
    have hb : b ∈ Icc 1 m := mem_Icc.mpr (by dsimp [b];omega)
    let v := fun t => if t = b then totalMass n m A u b / sin (angle n b) else u t
    refine ⟨v,fun t => ?_,?_⟩
    · dsimp [v]
      split
      · exact div_pos (totalMass_positive hn ha hu hb) (good_angle hn hb).spos
      · exact hu _
    intro k hk hkj
    have hle : b ≤ k := by dsimp [b];omega
    have ht : totalMass n m A v k = totalMass n m A u k :=
      totalMass_above fun t ht => ite_eq_right (by omega : t ≠ b)
    rw [ht]
    rcases hle.eq_or_lt with h|h
    · simp [v,← h]
    · rw [show v k = u k from ite_eq_right h.ne']
      have hkm := (mem_Icc.mp hk).2
      exact he k hk (by dsimp [b] at h;omega)

theorem construct_law {n m : ℕ} (hn : n = 2*m+1) {A : ℕ → ℕ → ℝ} (ha : ∀ b l, 0 ≤ A b l)
    (hs : ∀ b l, A b l = A l b) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧
      (∀ k ∈ Icc 1 m, u k = totalMass n m A u k / sin (angle n k)) ∧
      SymmetricSplittingLaw n m (law m A u) ∧ RowMasses n m (law m A u) (incoming n m A u) := by
  obtain ⟨u,hu,he⟩ := descending_masses hn ha
  have hp := law_symmetric hn ha hs hu
  refine ⟨u,hu,he,hp,totalMass n m A u,fun _ hk => totalMass_positive hn ha hu hk,
    fun _ _ => rfl,?_⟩
  intro b l
  unfold incoming
  by_cases hz : law m A u b l = 0
  · simp [hz]
  obtain ⟨hb,hl,ht⟩ := hp.2.2.2.1 _ _ hz
  rw [he (b+l) (mem_Icc.mpr ⟨by omega,ht⟩)]

def numerator (n b : ℕ) (H : ℕ → ℕ → ℝ) (x : ℝ) :=
  ∑ l ∈ Icc 1 ((n-1)/2), H b l * F_cd (angle n l) (angle n b) x

theorem numerator_convex {n m b : ℕ} {p H : ℕ → ℕ → ℝ} (hp : SymmetricSplittingLaw n m p)
    (hH : RowMasses n m p H) (hb : b ∈ Ico 1 m) : ConvexOn ℝ (Set.Ici 0) (numerator n b H) := by
  have hn := hp.1
  have hbm := mem_Ico.mp hb
  have hd := good_angle hn (show b ∈ Icc 1 m from mem_Icc.mpr ⟨hbm.1,hbm.2.le⟩)
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a c ha hc hac
  simp only [numerator,smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  by_cases hz : H b l = 0
  · simp [hz]
  obtain ⟨_,hl1,ht⟩ := row_support hp hH hz
  have hs := good_angle hn (show l ∈ Icc 1 m from mem_Icc.mpr ⟨hl1,by omega⟩)
  have hpos : 0 ≤ H b l := by
    obtain ⟨r,hr,_,he⟩ := hH
    have hk : b+l ∈ Icc 1 m := mem_Icc.mpr ⟨by omega,ht⟩
    rw [he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.spos.le)
      (div_nonneg (hr _ hk).le (good_angle hn hk).spos.le)) (hp.2.1 _ _)
  have hf := (F_convex hs (.inr hd)).2 hx hy ha hc hac
  simp only [smul_eq_mul] at hf
  linarith [mul_le_mul_of_nonneg_left hf hpos]

def bridge (u w B : ℝ) : ℝ := B * (1 + (w-u)^2 / (8*u^2*Phi w))

theorem tag_interval {N : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ici 0) N)
    {u w B C x : ℝ} (hu : 0 < u) (huw : u < w) (hw : w < 1)
    (hb : 0 ≤ B) (hleft : N u ≤ B * Phi u) (hright : N w ≤ C * Phi w)
    (ht : bridge u w (max B C) ≤ 1) (hx : x ∈ Set.Icc u w) : N x ≤ Phi x := by
  let r := (x-u)/(w-u)
  have hr : r ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr huw.le),
    (div_le_one (sub_pos.mpr huw)).mpr (sub_le_sub hx.2 le_rfl)⟩
  have he : (1-r)*u+r*w = x := by
    dsimp [r]
    have := sub_pos.mpr huw
    field_simp
    ring
  have hseg : ConvexOn ℝ (Set.Icc u w) N :=
    hc.subset (fun _ h => hu.le.trans h.1) (convex_Icc _ _)
  have hh := between N hu huw hw hr (hb.trans (le_max_left B C)) hseg
    (hleft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Phi_nonneg hu)))
    (hright.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Phi_nonneg (hu.trans huw))))
  rw [he] at hh
  exact (div_le_one (Phi_positive ⟨hu.trans_le hx.1,hx.2.trans_lt hw⟩)).mp (hh.trans ht)

structure ScalarGrid (last : ℕ) (tag bound : ℕ → ℝ) : Prop where
  first : tag 0 = 7 / 10000
  finalTag : tag last = 995 / 1000
  ceilings : ∀ i ≤ last, bound i ∈ Set.Icc 0 1
  steps : ∀ i < last, tag i < tag (i+1) ∧ bridge (tag i) (tag (i+1)) (max (bound i) (bound (i+1))) ≤ 1

theorem bracket {tag : ℕ → ℝ} {last : ℕ} {x : ℝ} (hlo : tag 0 < x) (hhi : x ≤ tag last) :
    ∃ i < last, x ∈ Set.Icc (tag i) (tag (i+1)) := by
  induction last with
  | zero => exact False.elim (hlo.not_ge hhi)
  | succ k ih =>
    rcases le_total x (tag k) with h|h
    · obtain ⟨i,hi,hx⟩ := ih h
      exact ⟨i,by omega,hx⟩
    · exact ⟨k,by omega,h,hhi⟩

theorem grid_bound {last : ℕ} {tag bound : ℕ → ℝ} (hg : ScalarGrid last tag bound)
    (f : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) f)
    (he : ∀ i ≤ last, f (tag i) ≤ bound i * Phi (tag i))
    (hleft : ∀ x ∈ Set.Ioc (0 : ℝ) (7/10000), f x ≤ Phi x)
    (hright : ∀ x ∈ Set.Ico (995/1000 : ℝ) 1, f x ≤ Phi x) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    f x ≤ Phi x := by
  by_cases hl : x ≤ tag 0
  · exact hleft x ⟨hx.1,hl.trans_eq hg.first⟩
  by_cases hr : tag last ≤ x
  · exact hright x ⟨hg.finalTag.symm.trans_le hr,hx.2⟩
  obtain ⟨i,hi,hxi⟩ := bracket (lt_of_not_ge hl) (le_of_not_ge hr)
  have hmono : Monotone (fun j => tag (min j last)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < last
    · rw [min_eq_left hj.le,min_eq_left (show j+1 ≤ last from hj)]
      exact (hg.steps _ hj).1.le
    · simp [min_eq_right (show last ≤ j by omega),min_eq_right (show last ≤ j+1 by omega)]
  have hlo := hmono (Nat.zero_le i)
  have hhi := hmono (show i+1 ≤ last from hi)
  simp only [min_eq_left (Nat.zero_le last),min_eq_left hi.le,hg.first] at hlo
  simp only [min_eq_left (show i+1 ≤ last from hi),min_self,hg.finalTag] at hhi
  exact tag_interval hc (by linarith) (hg.steps i hi).1 (by linarith) (hg.ceilings i hi.le).1
    (he i hi.le) (he (i+1) hi) (hg.steps i hi).2 hxi

theorem row_criterion_of_grid {n m last : ℕ} {p H : ℕ → ℕ → ℝ} {tag bound : ℕ → ℝ}
    (hp : SymmetricSplittingLaw n m p) (hH : RowMasses n m p H) (hg : ScalarGrid last tag bound)
    (hM : ∀ b ∈ Ico 1 m, ∑ l ∈ Icc 1 m, H b l * M_c (angle n l) ≤ 1)
    (he : ∀ b ∈ Ico 1 m, ∀ i ≤ last, numerator n b H (tag i) ≤ bound i * Phi (tag i))
    (hleft : ∀ b ∈ Ico 1 m, ∀ x ∈ Set.Ioc (0 : ℝ) (7/10000), numerator n b H x ≤ Phi x)
    (hright : ∀ b ∈ Ico 1 m, ∀ x ∈ Set.Ico (995/1000 : ℝ) 1, numerator n b H x ≤ Phi x) :
    RowCriterion n H 1 := by
  have hn := hp.1
  have hm : (n-1)/2 = m := by omega
  refine ⟨zero_lt_one,le_rfl,?_⟩
  intro b hb
  rw [hm] at hb
  refine ⟨by rw [hm]; exact hM b hb,?_⟩
  intro x hx
  rw [one_mul]
  exact grid_bound hg _ (numerator_convex hp hH hb) (he b hb) (hleft b hb) (hright b hb) hx

open MeasureTheory

theorem ramp_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ v in (0 : ℝ)..1, (1-v)*max (v-a) 0) = max (1-a) 0 ^ 3 / 6 := by
  rcases le_total 1 a with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hz : ∀ v ∈ Set.Icc (0 : ℝ) 1, (1-v)*max (v-a) 0 = 0 := by
      intro v hv
      rw [max_eq_right (sub_nonpos.mpr (hv.2.trans h)),mul_zero]
    rw [integral_zero hz]
    norm_num
  have hf : Continuous (fun v : ℝ => (1-v)*max (v-a) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
    (hf.intervalIntegrable a 1),max_eq_left (sub_nonneg.mpr h)]
  have hz : (∫ v in (0 : ℝ)..a, (1-v)*max (v-a) 0) = 0 := by
    have he : ∀ v ∈ Set.uIcc (0 : ℝ) a, (1-v)*max (v-a) 0 = 0 := by
      rw [Set.uIcc_of_le ha]
      intro v hv
      rw [max_eq_right (sub_nonpos.mpr hv.2),mul_zero]
    rw [intervalIntegral.integral_congr he]
    simp
  let F := fun v : ℝ => (1-a)*(v-a)^2/2-(v-a)^3/3
  have hd : ∀ v ∈ Set.uIcc a 1, HasDerivAt F ((1-v)*max (v-a) 0) v := by
    rw [Set.uIcc_of_le h]
    intro v hv
    rw [max_eq_left (sub_nonneg.mpr hv.1)]
    have hh := (hasDerivAt_id' v).sub_const a
    convert (((hh.pow 2).const_mul (1-a)).div_const 2).sub ((hh.pow 3).div_const 3) using 1
    ring
  rw [hz,zero_add,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable a 1)]
  dsimp [F]
  ring

theorem paired_ramp (z : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    max (z+v) 0 + max (z-v) 0 = 2*max z 0 + max (v-|z|) 0 := by
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

def ramp (q z t : ℝ) := tau t * max (z-t/q) 0

theorem ramp_continuous (q z : ℝ) : Continuous (ramp q z) := by
  unfold ramp tau
  fun_prop

theorem smoothed_ramp {q : ℝ} (hq : 0 < q) (z : ℝ) :
    (∫ t in (-1 : ℝ)..1, ramp q z t) = max z 0 + eta q z / 6 := by
  have hf := ramp_continuous q z
  have hg : Continuous (fun t => ramp q z (-t)) := by fun_prop
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (ramp q z)
  rw [neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
      (hf.intervalIntegrable 0 1),← he,
    ← intervalIntegral.integral_add (hg.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)]
  have hpair : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ramp q z (-t) + ramp q z t =
      (2*max z 0)*(1-t) + ((1-t)*max (t-q*|z|) 0)/q := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hdiv : max (t/q-|z|) 0 = max (t-q*|z|) 0 / q := by
      rw [show t/q-|z| = (t-q*|z|)/q by field_simp, ← max_div_div_right hq.le,zero_div]
    simp only [ramp,tau,abs_neg,abs_of_nonneg ht.1,max_eq_left (sub_nonneg.mpr ht.2),neg_div,
      sub_neg_eq_add,← mul_add,paired_ramp z (div_nonneg ht.1 hq.le),hdiv]
    ring
  have hi : (∫ t in (0 : ℝ)..1, 1-t) = 1/2 := by
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t-t^2/2) (1-v) v := by
      intro v _
      convert (hasDerivAt_id' v).sub (((hasDerivAt_id' v).pow 2).div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  rw [intervalIntegral.integral_congr hpair,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,hi,intervalIntegral.integral_div,
    ramp_integral (mul_nonneg hq.le (abs_nonneg z)),eta]
  ring

theorem hat_difference (z : ℝ) : tau z = max (z+1) 0 - 2*max z 0 + max (z-1) 0 := by
  rw [tau,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem smooth {q : ℝ} (hq : 1 ≤ q) (s : ℤ) (y : ℝ) :
    K q s y = tau (y-s) + (eta q (y-(s-1 : ℤ)) - 2*eta q (y-s) + eta q (y-(s+1 : ℤ)))/6 := by
  let z := y-(s : ℝ)
  have hp : 0 < q := by linarith
  have hpt : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, tau t * tau (y-s-t/q) =
      ramp q (z+1) t - 2*ramp q z t + ramp q (z-1) t := by
    intro t _
    rw [hat_difference (y-s-t/q)]
    simp only [ramp,z,show y-s-t/q+1 = y-s+1-t/q by ring,
      show y-s-t/q-1 = y-s-1-t/q by ring]
    ring
  have h1 := (ramp_continuous q (z+1)).intervalIntegrable (μ := volume) (-1) 1
  have h2 : IntervalIntegrable (fun v => 2*ramp q z v) volume (-1) 1 :=
    (continuous_const.mul (ramp_continuous q z)).intervalIntegrable _ _
  have h3 := (ramp_continuous q (z-1)).intervalIntegrable (μ := volume) (-1) 1
  have h12 : IntervalIntegrable (fun v => ramp q (z+1) v - 2*ramp q z v) volume (-1) 1 := h1.sub h2
  rw [K,intervalIntegral.integral_congr hpt,intervalIntegral.integral_add h12 h3,
    intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
    smoothed_ramp hp,smoothed_ramp hp,smoothed_ramp hp,hat_difference]
  push_cast
  dsimp [z]
  rw [show y-((s : ℝ)-1) = y-s+1 by ring,show y-((s : ℝ)+1) = y-s-1 by ring]
  ring

theorem K_nonneg (q : ℝ) (s : ℤ) (y : ℝ) : 0 ≤ K q s y := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro v _
  exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

theorem outside_hat {x q : ℝ} (hq : 1 ≤ q) (hx : 1 ≤ |x|) :
    tau x = 0 ∧ eta q x = 0 := by
  have ht : tau x = 0 := max_eq_right (sub_nonpos.mpr hx)
  exact ⟨ht,le_antisymm ((eta_bounds hq x).2.trans_eq ht) (eta_bounds hq x).1⟩

theorem K_four {q : ℝ} (hq : 1 ≤ q) (y : ℝ) {s : ℤ} (h : K q s y ≠ 0) :
    s ∈ Icc (⌊y⌋ - 1) (⌊y⌋ + 2) := by
  have hv := abs_lt.mp (K_support hq h)
  have ht : 1/q ≤ 1 := (div_le_one (by linarith : 0 < q)).mpr hq
  have ha : (⌊y⌋ : ℝ) - 2 < s := by linarith [hv.2,Int.floor_le y]
  have hb : (s : ℝ) < ⌊y⌋ + 3 := by linarith [hv.1,Int.lt_floor_add_one y]
  have ha' : ⌊y⌋ - 2 < s := by exact_mod_cast ha
  have hb' : s < ⌊y⌋ + 3 := by exact_mod_cast hb
  exact mem_Icc.mpr (by omega)

theorem K_partition {q : ℝ} (hq : 1 ≤ q) (y : ℝ) (f : ℤ → ℝ)
    (s : ℤ) (hs : s = ⌊y⌋) :
    (∑ i ∈ Icc (s-1) (s+2), K q i y * f i) =
      (1-(y-s))*f s + (y-s)*f (s+1) +
      eta q (y-s)/6 * (f (s-1)-2*f s+f (s+1)) +
      eta q (y-(s+1 : ℤ))/6 * (f s-2*f (s+1)+f (s+2)) := by
  have hlo : (s : ℝ) ≤ y := by rw [hs]; exact Int.floor_le _
  have hhi : y < (s : ℝ)+1 := by rw [hs]; exact Int.lt_floor_add_one _
  have he : Icc (s-1) (s+2) = {s-1,s,s+1,s+2} := by ext i; simp;omega
  have eval : ∀ g : ℤ → ℝ, ∑ i ∈ Icc (s-1) (s+2), g i = g (s-1) + (g s + (g (s+1)+g (s+2))) := by
    intro g
    rw [he,sum_insert (by simp;omega),sum_insert (by simp),sum_insert (by simp),sum_singleton]
  have hl2 := outside_hat hq (show 1 ≤ |y-((s : ℝ)-1-1)| from le_trans (by linarith) (le_abs_self _))
  have hl1 := outside_hat hq (show 1 ≤ |y-((s : ℝ)-1)| from le_trans (by linarith) (le_abs_self _))
  have hr2 := outside_hat hq (show 1 ≤ |y-((s : ℝ)+2)| from le_trans (by linarith) (neg_le_abs _))
  have hr3 := outside_hat hq (show 1 ≤ |y-((s : ℝ)+2+1)| from le_trans (by linarith) (neg_le_abs _))
  have ht0 : tau (y-s) = 1-(y-s) := by
    rw [tau,abs_of_nonneg (sub_nonneg.mpr hlo),max_eq_left (by linarith)]
  have ht1 : tau (y-((s : ℝ)+1)) = y-s := by
    rw [tau,abs_of_nonpos (sub_nonpos.mpr hhi.le),max_eq_left (by linarith)]
    ring
  rw [eval]
  simp only [smooth hq]
  push_cast
  rw [show (s : ℝ)+2-1 = s+1 by ring]
  simp only [sub_add_cancel,add_sub_cancel_right,hl2.2,hl1.1,hl1.2,hr2.1,hr2.2,hr3.2,ht0,ht1,
    show (s : ℝ)+1+1 = s+2 by ring]
  ring

theorem hats {q : ℝ} (hq : 1 ≤ q) (y : ℝ) :
    (∑ s ∈ Icc (⌊y⌋-1) (⌊y⌋+2), K q s y) = 1 ∧
    (∑ s ∈ Icc (⌊y⌋-1) (⌊y⌋+2), K q s y * s) = y := by
  constructor
  · have hh := K_partition hq y (fun _ => 1) _ rfl
    simp only [mul_one] at hh
    linarith
  · rw [K_partition hq y (fun i => i) _ rfl]
    push_cast
    ring

theorem hats_roof {q : ℝ} (hq : 1 ≤ q) (y : ℝ) (f : ℤ → ℝ) :
    (∑ i ∈ Icc (⌊y⌋-1) (⌊y⌋+2), K q i y * f i) ≤
      (1-(y-⌊y⌋))*W f ⌊y⌋ + (y-⌊y⌋)*W f (⌊y⌋+1) := by
  have hlo := Int.floor_le y
  have hhi := Int.lt_floor_add_one y
  have h1 := difference_bound hq (y-⌊y⌋) f ⌊y⌋
  have h2 := difference_bound hq (y-(⌊y⌋+1 : ℤ)) f (⌊y⌋+1)
  have ht0 : tau (y-⌊y⌋) = 1-(y-⌊y⌋) := by
    rw [tau,abs_of_nonneg (sub_nonneg.mpr hlo),max_eq_left (by linarith)]
  have ht1 : tau (y-↑(⌊y⌋+1 : ℤ)) = y-⌊y⌋ := by
    rw [tau,Int.cast_add,Int.cast_one,abs_of_nonpos (sub_nonpos.mpr hhi.le),max_eq_left (by linarith)]
    ring
  rw [ht0] at h1
  rw [ht1,add_sub_cancel_right,show ⌊y⌋+1+1 = ⌊y⌋+2 by omega] at h2
  rw [K_partition hq y f _ rfl]
  linarith

def cubePos (z : ℝ) := max z 0 ^ 3

theorem cube_diff (z : ℝ) : cubePos (z+1) - 2*cubePos z + cubePos (z-1) =
    6*max z 0 + cubePos (1-|z|) := by
  unfold cubePos
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz,max_eq_left hz,max_eq_left (by linarith : 0 ≤ z+1)]
    rcases le_total z 1 with hl | hl
    · rw [max_eq_right (by linarith : z-1 ≤ 0),max_eq_left (by linarith : 0 ≤ 1-z)]; ring
    · rw [max_eq_left (by linarith : 0 ≤ z-1),max_eq_right (by linarith : 1-z ≤ 0)]; ring
  · rw [abs_of_nonpos hz,max_eq_right hz,max_eq_right (by linarith : z-1 ≤ 0),sub_neg_eq_add,add_comm 1 z]
    ring

theorem hinge_exp {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    6*q^3*hinge (t/q) = cubePos (2*q-t) - 2*cubePos (q-t) + cubePos (-t) := by
  unfold hinge cubePos
  simp only [max_eq_right (neg_nonpos.mpr ht),div_le_iff₀ hq,one_mul]
  split_ifs with ha hb
  · rw [max_eq_left (by linarith : 0 ≤ 2*q-t),max_eq_left (by linarith : 0 ≤ q-t)]
    field_simp; ring
  · rw [max_eq_left (by linarith : 0 ≤ 2*q-t),max_eq_right (by linarith : q-t ≤ 0)]
    field_simp; ring
  · rw [max_eq_right (by linarith : 2*q-t ≤ 0),max_eq_right (by linarith : q-t ≤ 0)]
    ring

theorem eta_scale {q : ℝ} (hp : 0 < q) (t r : ℝ) :
    q * (6*max (r-t/q) 0 + eta q (t/q-r)) = 6*max (r*q-t) 0 + cubePos (1-|r*q-t|) := by
  rw [eta,mul_add,mul_div_cancel₀ _ hp.ne',mul_left_comm, mul_max_of_nonneg _ _ hp.le,
    mul_zero,show q*(r-t/q) = r*q-t by field_simp]
  unfold cubePos
  have hh := abs_mul q (t/q-r)
  rw [abs_of_pos hp,show q*(t/q-r) = -(r*q-t) by field_simp; ring,abs_neg] at hh
  rw [hh]

set_option maxHeartbeats 1200000 in
theorem hinge_diff {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ t) :
    K q 1 (t/q) = q^2*(hinge ((t-1)/q)-2*hinge (t/q)+hinge ((t+1)/q)) := by
  have hp : 0 < q := by linarith
  have hh (r : ℝ) : q * (6*max (r-t/q) 0 + eta q (t/q-r)) =
      cubePos (r*q-(t-1))-2*cubePos (r*q-t)+cubePos (r*q-(t+1)) := by
    rw [eta_scale hp,← cube_diff,sub_sub_eq_add_sub,show r*q-(t+1) = r*q-t-1 by ring]
    ring_nf
  have htau : tau (t/q-1) = max (2-t/q) 0 - 2*max (1-t/q) 0 + max (0-t/q) 0 := by
    rw [show tau (t/q-1) = tau (1-t/q) by simp [tau,abs_sub_comm],hat_difference,
      show 1-t/q+1 = 2-t/q by ring,show 1-t/q-1 = 0-t/q by ring]
  have ha := hh 0
  have hb := hh 1
  have hc := hh 2
  rw [smooth hq]
  norm_num at ha hb hc ⊢
  rw [show 1-t = -(t-1) by ring,show -1 + -t = -(t+1) by ring] at ha
  rw [htau,zero_sub]
  apply mul_left_cancel₀ hp.ne'
  linarith only [ha,hb,hc,hinge_exp hp (show 0 ≤ t-1 by linarith),
    hinge_exp hp (show 0 ≤ t by linarith),hinge_exp hp (show 0 ≤ t+1 by linarith)]

theorem integer_hinge {q : ℝ} (hq : 1 ≤ q) (b : ℕ) :
    q ^ (-2 : ℤ) * ∑ t ∈ Ioc b ⌈2*q+2⌉₊, (↑(t-b : ℕ) : ℝ) * K q 1 (t/q) = hinge (b/q) := by
  have hp : 0 < q := by linarith
  have hz (t : ℕ) (ht : 2*q+2 ≤ (t : ℝ)) : hinge (t/q) = 0 := by
    have hh : 2 < (t : ℝ)/q := (lt_div_iff₀ hp).mpr (by linarith)
    rw [hinge,ite_eq_right (by linarith : ¬ (t : ℝ)/q ≤ 1), ite_eq_right hh.not_ge]
  have he (m : ℕ) (hm : b ≤ m) :
      (∑ t ∈ Ioc b m, (↑(t-b : ℕ) : ℝ) * K q 1 (t/q)) =
      q^2*(hinge (b/q) + (m-b : ℝ)*hinge ((m+1 : ℝ)/q) - (m-b+1 : ℝ)*hinge (m/q)) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ioc_succ_top hm,ih,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,
        hinge_diff hq (by simp),add_sub_cancel_right]
      ring
  have hc := Nat.le_ceil (2*q+2)
  rcases le_total b ⌈2*q+2⌉₊ with hb | hb
  · have hd := hz (⌈2*q+2⌉₊+1) (by push_cast; linarith)
    push_cast at hd
    rw [he _ hb,hz _ hc,hd,zpow_neg,zpow_ofNat]
    field_simp
    ring
  · rw [hz _ (hc.trans (by exact_mod_cast hb)),Ioc_eq_empty_of_le hb,sum_empty,mul_zero]

theorem weighted_recurrence {m b : ℕ} {w R : ℕ → ℝ} (hb : b ∈ Ico 1 m)
    (hr : ∀ k ∈ Icc 2 m, w k ≤ R k + ∑ t ∈ Ioc k m, 2*w t / ((t : ℝ)-1)) :
    (b : ℝ) * ∑ t ∈ Ioc b m, (t-b : ℝ)*w t / ((t : ℝ)-1) ≤
      ∑ t ∈ Ioc b m, (t-b : ℝ)*R t := by
  have hbp := (mem_Ico.mp hb).1
  have he (t : ℕ) (ht : b < t) :
      (∑ k ∈ Ico (b+1) t, (k-b : ℝ)) = (t-b-1 : ℝ)*(t-b : ℝ)/2 := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih => rw [sum_Ico_succ_top ht,ih]; push_cast; ring
  have hs : (∑ k ∈ Ioc b m, (k-b : ℝ) * ∑ t ∈ Ioc k m, 2*w t / ((t : ℝ)-1)) =
      ∑ t ∈ Ioc b m, ((t-b : ℝ)*w t - b*((t-b : ℝ)*w t / ((t : ℝ)-1))) := by
    simp_rw [mul_sum]
    rw [sum_sigma']
    calc
      _ = ∑ t ∈ Ioc b m, ∑ k ∈ Ico (b+1) t, (k-b : ℝ)*(2*w t / ((t : ℝ)-1)) := by
        rw [sum_sigma']
        apply sum_bij' (fun a _ => ⟨a.2,a.1⟩) (fun a _ => ⟨a.2,a.1⟩)
        all_goals simp [mem_sigma]
        all_goals intros; omega
      _ = _ := by
        refine sum_congr rfl fun t ht => ?_
        have hl := (mem_Ioc.mp ht).1
        have hp : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
        rw [← sum_mul,he t hl]
        have hd : 0 < (t : ℝ)-1 := by linarith
        field_simp; ring
  have hh := sum_le_sum (s := Ioc b m) fun k hk =>
    mul_le_mul_of_nonneg_left (hr k (mem_Icc.mpr ⟨by have := mem_Ioc.mp hk; omega,(mem_Ioc.mp hk).2⟩))
      (sub_nonneg.mpr (show (b : ℝ) ≤ k by exact_mod_cast (mem_Ioc.mp hk).1.le))
  simp only [mul_add,sum_add_distrib] at hh
  rw [hs,sum_sub_distrib] at hh
  rw [mul_sum]
  linarith

open MeasureTheory

def strip (q t : ℝ) := max (min t 1 - max (t-q) 0) 0

theorem strip_cont (q : ℝ) : Continuous (strip q) := by unfold strip; fun_prop

theorem strip_range {q t : ℝ} (h : strip q t ≠ 0) : 0 < t ∧ t < q+1 := by
  have hh := lt_of_le_of_ne (le_max_right (min t 1 - max (t-q) 0) 0) (Ne.symm h)
  have hl := (lt_max_iff.mp hh).resolve_right (lt_irrefl _)
  constructor <;> linarith [min_le_left t 1,min_le_right t 1,le_max_left (t-q) 0,le_max_right (t-q) 0]

theorem strip_flip (q t : ℝ) : strip q (q+1-t) = strip q t := by
  unfold strip
  congr 1
  simp only [max_def,min_def]; split_ifs <;> linarith

def ticket (q p : ℝ) (s : ℕ) (r : ℤ) (u : ℝ) := if station q p s u = r then (1 : ℝ) else 0

theorem ticket_formula {q : ℝ} (hp : 0 < q) (p : ℝ) (s : ℕ) (r : ℤ) :
    IntervalIntegrable (ticket q p s r) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, ticket q p s r u) = strip q (p+q*(s+1)-r)/q := by
  let z := p + q*(s+1)-r
  have he : ticket q p s r = (Set.Ico ((q-z)/q) ((q+1-z)/q)).indicator (fun _ => (1:ℝ)) := by
    ext u
    simp only [ticket,station,Int.floor_eq_iff,Set.indicator,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
    dsimp [z]; split_ifs <;> first | rfl | grind
  rw [he,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨(integrableOn_const (by simp)).indicator measurableSet_Ico,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,Set.Ico_inter_Ico,setIntegral_const,volume_real_Ico,smul_eq_mul,mul_one]
  change max (min 1 ((q+1-z)/q) - max 0 ((q-z)/q)) 0 = strip q z/q
  rw [eq_div_iff hp.ne',mul_comm,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_sub,
    mul_min_of_nonneg _ _ hp.le,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_one,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  unfold strip
  congr 1
  simp only [max_def,min_def]; split_ifs <;> linarith

def triple (q a c t : ℝ) := strip q t * strip q (t-a) * strip q (t-c) / q^2

theorem triple_cont (q a c : ℝ) : Continuous (triple q a c) := by
  unfold triple strip; fun_prop

theorem strip_int {q : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun t => strip q t * f t) := by
  apply ((strip_cont q).mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := q+1))
  intro t ht
  have hh := strip_range (show strip q t ≠ 0 from left_ne_zero_of_mul (Function.mem_support.mp ht))
  exact ⟨hh.1.le,hh.2.le⟩

set_option maxHeartbeats 1500000 in
theorem ordered_triple {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b l : ℤ) :
    orderedKernel q i j b l = ∫ t, triple q (b-q*i) (b+l-q*(i+j)) t := by
  have hp : 0 < q := by linarith
  let steps := ⌈q+2⌉₊
  let f := triple q (b-q*i) (b+l-q*(i+j))
  have hf := triple_cont q (b-q*i) (b+l-q*(i+j))
  have hh (p : ℝ) (hp' : p ∈ Set.uIcc (0:ℝ) 1) :
      q * (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, event q p i j b l u v w) =
        ∑ r ∈ range steps, f (p+(q-r)) := by
    rw [Set.uIcc_of_le zero_le_one] at hp'
    let mass := fun (s : ℕ) (r : ℤ) => strip q (p+q*(s+1)-r)/q
    let weight := fun r : ℤ => mass i (r+b) * mass (i+j) (r+b+l)
    have hv (u : ℝ) : (∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, event q p i j b l u v w) =
        weight (station q p 0 u) := by
      have he (v w : ℝ) : event q p i j b l u v w =
          ticket q p i (station q p 0 u+b) v * ticket q p (i+j) (station q p 0 u+b+l) w := by
        unfold event gap ticket
        split_ifs <;> first | norm_num1; done | omega
      simp_rw [he,intervalIntegral.integral_const_mul,(ticket_formula hp p _ _).2,
        intervalIntegral.integral_mul_const,(ticket_formula hp p _ _).2]
      rfl
    have hu (u : ℝ) (hu' : u ∈ Set.uIcc (0:ℝ) 1) : weight (station q p 0 u) =
        ∑ r ∈ range steps, ticket q p 0 r u * weight r := by
      rw [Set.uIcc_of_le zero_le_one] at hu'
      have h0 : 0 ≤ station q p 0 u := Int.floor_nonneg.mpr (by nlinarith [hp'.1,hu'.1])
      have hn := Int.toNat_of_nonneg h0
      have hl : station q p 0 u < (steps : ℤ) := Int.floor_lt.mpr (by
        push_cast; dsimp [steps]; nlinarith [hp'.2,hu'.2,Nat.le_ceil (q+2)])
      rw [sum_eq_single_of_mem (station q p 0 u).toNat (mem_range.mpr (by omega))]
      · simp [ticket,hn]
      · intro r _ hr
        simp [ticket,show station q p 0 u ≠ (r : ℤ) by omega]
    simp_rw [hv]
    rw [intervalIntegral.integral_congr hu,intervalIntegral.integral_finsetSum
      (s := range steps) (fun r _ => (ticket_formula hp p 0 r).1.mul_const (weight r)),mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.integral_mul_const,(ticket_formula hp p 0 r).2]
    dsimp [weight,mass,f,triple]; push_cast; field_simp; ring_nf
  rw [orderedKernel,← intervalIntegral.integral_const_mul,intervalIntegral.integral_congr hh,
    intervalIntegral.integral_finsetSum (s := range steps) (f := fun r p => f (p+(q-r)))
      (fun r _ => (hf.comp (continuous_id'.add continuous_const)).intervalIntegrable _ _)]
  let seq := fun r : ℕ => q+1-r
  have hstep (r : ℕ) : (∫ p in (0:ℝ)..1, f (p+(q-r))) = -(∫ t in seq r..seq (r+1), f t) := by
    rw [intervalIntegral.integral_comp_add_right,← intervalIntegral.integral_symm]
    dsimp [seq]; push_cast; ring_nf
  simp_rw [hstep]
  rw [sum_neg_distrib,intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),
    ← intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by dsimp [seq]; simp)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz : strip q t = 0 := by
    by_contra hn
    have hr := strip_range hn
    apply ht
    simp only [seq,steps,Nat.cast_zero,sub_zero,Set.mem_Ioc]
    constructor <;> linarith [Nat.le_ceil (q+2),hr.1,hr.2]
  simp [triple,hz]

theorem kernel_triple {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b l : ℤ) :
    kernel q i j b l = ∫ t, triple q (b-q*i) (b+l-q*(i+j)) t := by
  rw [kernel,ordered_triple hq,ordered_triple hq]
  have he : (∫ t, triple q (l-q*j) (l+b-q*(j+i)) t) = ∫ t, triple q (b-q*i) (b+l-q*(i+j)) t := by
    rw [← integral_sub_left_eq_self (triple q (l-q*j) (l+b-q*(j+i))) volume (q+1+(b+l-q*(i+j)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [triple]
    rw [show q+1+(b+l-q*(i+j))-t-(l+b-q*(j+i)) = q+1-t by ring,
      show q+1+(b+l-q*(i+j))-t-(l-q*j) = q+1-(t-(b-q*i)) by ring,
      show q+1+(b+l-q*(i+j))-t = q+1-(t-(b+l-q*(i+j))) by ring,
      strip_flip,strip_flip,strip_flip]
    ring
  rw [he]; ring

def cut (q t : ℝ) := max t 0 - max (t-q) 0

theorem strip_diff {q : ℝ} (hq : 1 ≤ q) (t : ℝ) : strip q t = cut q t - cut q (t-1) := by
  simp only [strip,cut,min_def,max_def]; split_ifs <;> linarith

def fluct (t : ℝ) := Int.fract t * (1-Int.fract t)

def primitive (t : ℝ) := if 0 ≤ t then (t^2+t+fluct t)/2 else 0

theorem primitive_diff (t : ℝ) : primitive t - primitive (t-1) = max t 0 := by
  unfold primitive fluct
  rw [Int.fract_sub_one]
  split_ifs with ha hb hc
  · rw [max_eq_left ha]; ring
  · rw [Int.fract_eq_self.mpr ⟨ha,by linarith⟩,max_eq_left ha]; ring
  · linarith
  · rw [max_eq_right (by linarith : t ≤ 0),sub_zero]

def momentPot (q t : ℝ) := (t+1-(q+1)/2)*cut q t - (primitive t - primitive (t-q))

theorem fluct_bound {q : ℝ} (hq : 1 ≤ q) (t : ℝ) (h : q ≤ t) : |momentPot q t| ≤ q^2/16 := by
  have ht : 0 ≤ t := by linarith
  have hh : 0 ≤ t-q := by linarith
  rw [momentPot,cut,max_eq_left ht,max_eq_left hh,primitive,primitive,ite_eq_left ht,ite_eq_left hh]
  have hr := Int.fract_nonneg q
  have hs := Int.fract_lt_one q
  have hk : 1 + Int.fract q ≤ q := by
    have he : (1:ℝ) ≤ ⌊q⌋ := by exact_mod_cast (Int.le_floor.mpr (by simpa using hq) : 1 ≤ ⌊q⌋)
    unfold Int.fract; linarith
  have hp : 0 < q := by linarith
  have hd := (div_le_iff₀ (show 0 < 2*q^2 by positivity)).mp (fractional_moment hr hk)
  obtain ⟨z,hz⟩ := Int.fract_add (t-q) q
  rw [sub_add_cancel] at hz
  have ha := Int.fract_nonneg t
  have hb := Int.fract_lt_one t
  have hc := Int.fract_nonneg (t-q)
  have he := Int.fract_lt_one (t-q)
  have hl : (-2:ℝ) < z := by linarith
  have hu : (z:ℝ) < 1 := by linarith
  have hl' : -2 < z := by exact_mod_cast hl
  have hu' : z < 1 := by exact_mod_cast hu
  unfold fluct
  rcases (show z = 0 ∨ z = -1 by omega) with rfl | rfl
  · norm_num at hz
    rw [show Int.fract t = Int.fract (t-q) + Int.fract q by linarith]
    apply abs_le.mpr; constructor <;> nlinarith
  · norm_num at hz
    rw [show Int.fract t = Int.fract (t-q) + Int.fract q - 1 by linarith]
    apply abs_le.mpr; constructor <;> nlinarith

theorem int_telescope (lo hi : ℤ) (hle : lo ≤ hi) (x : ℝ) (f : ℝ → ℝ) :
    (∑ r ∈ Icc lo hi, (f (x-r) - f (x-r-1))) = f (x-lo) - f (x-hi-1) := by
  let n := (hi+1-lo).toNat
  have he : (n:ℤ) = hi+1-lo := Int.toNat_of_nonneg (by omega)
  have hh := sum_range_sub (fun k => -f (x-((lo+k:ℤ):ℝ))) n
  rw [← show -f (x-((lo+n:ℤ):ℝ)) - -f (x-((lo+(0:ℕ):ℤ):ℝ)) = f (x-lo)-f (x-hi-1) by
    rw [he]; push_cast; ring_nf, ← hh]
  apply sum_bij' (fun r _ => (r-lo).toNat) (fun k _ => lo+k)
  all_goals simp only [mem_Icc,mem_range]; intros
  all_goals try omega
  rename_i r hr
  rw [show lo+((r-lo).toNat:ℤ) = r by omega,show lo+((Nat.succ (r-lo).toNat):ℤ) = r+1 by omega]
  push_cast; ring_nf

theorem strip_totals {q : ℝ} (hq : 1 ≤ q) {lo hi : ℤ} {x : ℝ}
    (hl : q ≤ x-lo) (hu : x-hi-1 ≤ 0) :
    (∑ r ∈ Icc lo hi, strip q (x-r)) = q ∧
    |∑ r ∈ Icc lo hi, strip q (x-r)*(x-r-(q+1)/2)| ≤ q^2/16 := by
  have hle : lo ≤ hi := by exact_mod_cast (show (lo:ℝ) ≤ hi by linarith)
  have he (z : ℝ) (hz : z ≤ 0) : primitive z = 0 := by
    rcases hz.eq_or_lt with rfl | ht
    · simp [primitive,fluct]
    · simp [primitive,ht.not_ge]
  have hz : cut q (x-hi-1) = 0 := by rw [cut,max_eq_right hu,max_eq_right (by linarith : x-hi-1-q ≤ 0),sub_zero]
  constructor
  · simp_rw [strip_diff hq]
    rw [int_telescope lo hi hle x (cut q),hz,cut,max_eq_left (by linarith : 0 ≤ x-lo),max_eq_left (sub_nonneg.mpr hl)]
    ring
  · have hd (t : ℝ) : strip q t * (t-(q+1)/2) = momentPot q t - momentPot q (t-1) := by
      have hh := primitive_diff (t-q)
      rw [show t-q-1=t-1-q by ring] at hh
      rw [strip_diff hq,momentPot,momentPot]
      have hh' : primitive t - primitive (t-1) - (primitive (t-q) - primitive (t-1-q)) = cut q t := by
        rw [primitive_diff,hh,cut]
      linarith
    simp_rw [hd]
    rw [int_telescope lo hi hle x (momentPot q),show momentPot q (x-hi-1) = 0 by
      rw [momentPot,hz,he _ hu,he _ (by linarith)]; ring,sub_zero]
    exact fluct_bound hq _ hl

def pairRamp (a z t : ℝ) := max (t-a) 0 * max (z-t) 0

theorem pair_eval (a z : ℝ) : Integrable (pairRamp a z) ∧
    (∫ t, pairRamp a z t) = cubePos (z-a)/6 := by
  have hh (t : ℝ) (ht : t ∉ Set.Ioc a z) : pairRamp a z t = 0 := by
    simp only [Set.mem_Ioc,not_and_or,not_lt,not_le] at ht
    unfold pairRamp
    rcases ht with ht | ht
    · rw [max_eq_right (by linarith : t-a ≤ 0),zero_mul]
    · rw [max_eq_right (by linarith : z-t ≤ 0),mul_zero]
  have hc : Continuous (pairRamp a z) := by unfold pairRamp; fun_prop
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a) (b := z)) (fun t ht => Set.Ioc_subset_Icc_self (by
      by_contra hn; exact ht (hh t hn)))),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh,cubePos]
  rcases le_total z a with ha | ha
  · simp [Set.Ioc_eq_empty_of_le ha,max_eq_right (sub_nonpos.mpr ha)]
  rw [← intervalIntegral.integral_of_le ha,max_eq_left (sub_nonneg.mpr ha)]
  let f := fun t : ℝ => (z-a)*(t-a)^2/2 - (t-a)^3/3
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a z) : HasDerivAt f (pairRamp a z t) t := by
    rw [Set.uIcc_of_le ha] at ht
    rw [pairRamp,max_eq_left (sub_nonneg.mpr ht.1),max_eq_left (sub_nonneg.mpr ht.2)]
    have he := (hasDerivAt_id' t).sub_const a
    convert (((he.pow 2).const_mul (z-a)).div_const 2).sub ((he.pow 3).div_const 3) using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  dsimp [f]; ring

theorem ramp_strip {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    (∫ t, strip q t * max (z-t) 0) =
      (cubePos z-cubePos (z-q)-(cubePos (z-1)-cubePos (z-(q+1))))/6 := by
  have he (t : ℝ) : strip q t * max (z-t) 0 = pairRamp 0 z t - pairRamp q z t -
      (pairRamp 1 z t - pairRamp (q+1) z t) := by
    simp only [strip_diff hq,cut,pairRamp,sub_zero,show t-1-q = t-(q+1) by ring]; ring
  simp_rw [he]
  rw [integral_sub (f := fun t => pairRamp 0 z t - pairRamp q z t)
    (g := fun t => pairRamp 1 z t - pairRamp (q+1) z t)
    ((pair_eval 0 z).1.sub (pair_eval q z).1) ((pair_eval 1 z).1.sub (pair_eval (q+1) z).1),
    integral_sub (pair_eval _ _).1 (pair_eval _ _).1,integral_sub (pair_eval _ _).1 (pair_eval _ _).1]
  simp_rw [(pair_eval _ _).2,sub_zero]; ring

set_option maxHeartbeats 1500000 in
theorem strip_pair {q : ℝ} (hq : 1 ≤ q) (s : ℕ) (b : ℤ) :
    (∫ t, strip q t * strip q (t-(b-q*s))) = q * K q s (b/q) := by
  have hp : 0 < q := by linarith
  let z := (b:ℝ)-q*s
  let f := fun x t => strip q t * max (x-t) 0
  have hi (x : ℝ) : Integrable (f x) := strip_int (by fun_prop)
  have he (t : ℝ) : strip q t * strip q (t-(b-q*s)) =
      f (z+q+1) t - f (z+1) t - (f (z+q) t - f z t) := by
    change strip q t * strip q (t-z) = _
    rw [← strip_flip q (t-z),strip_diff hq (q+1-(t-z))]
    dsimp [cut,f]; ring_nf
  simp_rw [he]
  rw [integral_sub (f := fun t => f (z+q+1) t - f (z+1) t) (g := fun t => f (z+q) t - f z t)
    ((hi (z+q+1)).sub (hi (z+1))) ((hi (z+q)).sub (hi z)),integral_sub (hi _) (hi _),integral_sub (hi _) (hi _)]
  dsimp only [f]
  have hd (r : ℝ) : cubePos (z+r*q+1)-2*cubePos (z+r*q)+cubePos (z+r*q-1) =
      q*(6*max (z/q+r) 0 + eta q (z/q+r)) := by
    rw [cube_diff,eta,mul_add,mul_div_cancel₀ _ hp.ne',mul_left_comm,mul_max_of_nonneg _ _ hp.le,
      mul_zero,show q*(z/q+r) = z+r*q by field_simp]
    have hh := abs_mul q (z/q+r)
    rw [abs_of_pos hp,show q*(z/q+r) = z+r*q by field_simp] at hh
    rw [← hh,cubePos]
  rw [smooth hq]
  push_cast
  rw [show (b:ℝ)/q-s = z/q by dsimp [z]; field_simp,
    show (b:ℝ)/q-(s-1) = z/q+1 by dsimp [z]; field_simp; ring,
    show (b:ℝ)/q-(s+1) = z/q-1 by dsimp [z]; field_simp; ring,hat_difference]
  simp_rw [ramp_strip hq]
  have hp' := hd 1
  have hz := hd 0
  have hn := hd (-1)
  ring_nf at hp' hn hz ⊢
  linarith only [hp',hn,hz]

def window (q d : ℝ) := Icc ⌊d-q-2⌋ ⌈d+q+2⌉

def mixture (q a d : ℝ) (r : ℤ) := ∫ t, triple q a (a-d+r) t

theorem mixture_sum {q : ℝ} (_hq : 1 ≤ q) (a d : ℝ) (f : ℤ → ℝ) :
    (∑' r : ℤ, mixture q a d r * f r) = ∫ t, strip q t * strip q (t-a) / q^2 *
      ∑ r ∈ window q d, strip q (t-a+d-r)*f r := by
  have he (r : ℤ) (t : ℝ) : triple q a (a-d+r) t * f r =
      strip q t * (strip q (t-a) / q^2 * (strip q (t-a+d-r)*f r)) := by
    unfold triple; ring_nf
  rw [tsum_eq_sum (s := window q d)]
  · unfold mixture
    simp_rw [← integral_mul_const,he]
    rw [← integral_finsetSum (window q d) (f := fun r t => strip q t * (strip q (t-a) / q^2 * (strip q (t-a+d-r)*f r)))
      (fun r _ => strip_int (by unfold strip; fun_prop))]
    simp_rw [← mul_sum,← mul_assoc,← mul_div_assoc]
  · intro r hr
    unfold mixture
    rw [← integral_mul_const]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [he,Pi.zero_apply]
    by_cases ha : strip q (t-a) = 0
    · simp [ha]
    have hz : strip q (t-a+d-r) = 0 := by
      by_contra hn
      obtain ⟨hl,hu⟩ := strip_range hn
      obtain ⟨hl',hu'⟩ := strip_range ha
      apply hr
      exact mem_Icc.mpr ⟨by exact_mod_cast (show (⌊d-q-2⌋:ℝ) ≤ r by linarith [Int.floor_le (d-q-2)]),
        by exact_mod_cast (show (r:ℝ) ≤ ⌈d+q+2⌉ by linarith [Int.le_ceil (d+q+2)])⟩
    simp [hz]

theorem window_totals {q : ℝ} (hq : 1 ≤ q) {t : ℝ} (ht : strip q t ≠ 0) (d : ℝ) :
    (∑ r ∈ window q d, strip q (t+d-r)) = q ∧
    |∑ r ∈ window q d, strip q (t+d-r)*(t+d-r-(q+1)/2)| ≤ q^2/16 := by
  obtain ⟨ha,hb⟩ := strip_range ht
  exact strip_totals hq (by linarith [Int.floor_le (d-q-2)]) (by linarith [Int.le_ceil (d+q+2)])

theorem mixture_mass {q : ℝ} (hq : 1 ≤ q) (i : ℕ) (b : ℤ) (d : ℝ) :
    (∑' r, mixture q (b-q*i) d r) = K q i (b/q) := by
  have hp : 0 < q := by linarith
  have hh := mixture_sum hq (b-q*i) d (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh,← mul_div_cancel_left₀ (K q i (b/q)) hp.ne',← strip_pair hq,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases hz : strip q (t-(b-q*i)) = 0
  · simp [hz]
  dsimp only
  rw [(window_totals hq hz d).1]; field_simp

theorem kernel_mixture {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b : ℤ) :
    kernel q i j b = mixture q (b-q*i) (q*j) := by
  ext l
  rw [kernel_triple hq,mixture,show (b:ℝ)-q*i-q*j+l = b+l-q*(i+j) by ring]

theorem kernel_nonneg {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b l : ℤ) : 0 ≤ kernel q i j b l := by
  rw [kernel_triple hq]
  exact integral_nonneg fun t => by unfold triple strip; positivity

theorem first_marginal {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b : ℤ) :
    (∑' l, kernel q i j b l) = K q i (b/q) := by
  rw [kernel_mixture hq,mixture_mass hq]

theorem second_marginal {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (l : ℤ) :
    (∑' b, kernel q i j b l) = K q j (l/q) := by
  simp_rw [kernel_reversal q i j _ l,first_marginal hq]

theorem parent_marginal {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (k : ℤ) :
    (∑' b, kernel q i j b (k-b)) = K q ↑(i+j) (k/q) := by
  let a := (k:ℝ)-q*↑(i+j)
  rw [← mixture_mass hq (i+j) k (a+q*i)]
  apply tsum_congr
  intro b
  rw [kernel_triple hq,mixture]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp [triple,a]; push_cast; ring_nf

theorem pair_center (q a : ℝ) :
    (∫ t, strip q t * strip q (t-a) * (t-(q+1+a)/2)) = 0 := by
  let f := fun t => strip q t * strip q (t-a) * (t-(q+1+a)/2)
  have he (t : ℝ) : f (q+1+a-t) = -f t := by
    dsimp [f]
    rw [show q+1+a-t-a = q+1-t by ring,show q+1+a-t = q+1-(t-a) by ring,strip_flip,strip_flip]
    ring
  have hh := integral_sub_left_eq_self f volume (q+1+a)
  simp_rw [he,integral_neg] at hh
  change (∫ t, f t) = 0
  linarith

set_option maxHeartbeats 1200000 in
theorem conditional_moment {q : ℝ} (hq : 1 ≤ q) (i j : ℕ) (b : ℤ) :
    |(∑' l : ℤ, kernel q i j b l * (l/q-j)) + (b/q-i)/2*K q i (b/q)| ≤ K q i (b/q)/16 := by
  let a := (b:ℝ)-q*i
  let d := q*j
  let mass := fun t => strip q t * strip q (t-a)
  let dev := fun t => ∑ r ∈ window q d, strip q (t-a+d-r)*(t-a+d-r-(q+1)/2)
  have hp : 0 < q := by linarith
  have hm : (∫ t, mass t) = q*K q i (b/q) := strip_pair hq i b
  have hi : Integrable mass := strip_int (by unfold strip; fun_prop)
  have hd : Integrable (fun t => mass t * dev t) := by
    simp only [mass,mul_assoc]; apply strip_int; unfold dev strip; fun_prop
  have hc : Integrable (fun t => mass t * (t-(q+1+a)/2)) := by
    simp only [mass,mul_assoc]; apply strip_int; unfold strip; fun_prop
  have hz : |∫ t, mass t * dev t| ≤ (q*K q i (b/q))*(q^2/16) := by
    rw [← hm,← integral_mul_const]
    refine abs_integral_le_integral_abs.trans (integral_mono hd.abs (hi.mul_const _) fun t => ?_)
    simp only [abs_mul,abs_of_nonneg (show 0 ≤ mass t by unfold mass strip; positivity)]
    by_cases ht : strip q (t-a) = 0
    · simp [mass,ht]
    exact mul_le_mul_of_nonneg_left (window_totals hq ht d).2 (by unfold mass strip; positivity)
  have he (t : ℝ) : strip q t * strip q (t-(b-q*i)) / q^2 *
      (∑ r ∈ window q (q*j), strip q (t-(b-q*i)+q*j-r)*(r/q-j)) =
      (mass t*(t-(q+1+a)/2)*q - mass t*(q*a/2) - mass t*dev t)/q^3 := by
    change mass t / q^2 * (∑ r ∈ window q d, strip q (t-a+d-r)*(r/q-j)) = _
    by_cases ht : strip q (t-a) = 0
    · simp [mass,ht]
    have hh := (window_totals hq ht d).1
    have hh' : q*(∑ r ∈ window q d, strip q (t-a+d-r)*(r/q-j)) + dev t = q*(t-a-(q+1)/2) := by
      unfold dev
      rw [mul_sum,← sum_add_distrib]
      conv => rhs; lhs; rw [← hh]
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      dsimp [d]; field_simp; ring
    rw [show dev t = q*(t-a-(q+1)/2)-q*(∑ r ∈ window q d, strip q (t-a+d-r)*(r/q-j)) by linarith]
    generalize (∑ r ∈ window q d, strip q (t-a+d-r)*(r/q-j)) = v
    field_simp; ring
  rw [kernel_mixture hq,mixture_sum hq]
  simp_rw [he]
  rw [integral_div,integral_sub (f := fun t => mass t*(t-(q+1+a)/2)*q - mass t*(q*a/2))
    ((hc.mul_const q).sub (hi.mul_const (q*a/2))) hd,integral_sub (hc.mul_const q) (hi.mul_const (q*a/2)),
    integral_mul_const,integral_mul_const,hm,show (∫ t, mass t*(t-(q+1+a)/2)) = 0 from pair_center q a]
  rw [show (b:ℝ)/q-i = a/q by dsimp [a]; field_simp]
  generalize (∫ t, mass t * dev t) = z at *
  rw [show (0*q-q*K q i (b/q)*(q*a/2)-z)/q^3+a/q/2*K q i (b/q) = -z/q^3 by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < q^3),div_le_iff₀ (by positivity : 0 < q^3)]
  linarith

def low (g : ℝ) (j : ℕ) := (↑(j-2 : ℕ) : ℝ)*g

def high (g : ℝ) (j : ℕ) := (j+2 : ℝ)*g

def diagonal (M : ℕ) (P : ℕ → ℕ → ℝ) (s : ℕ) :=
  ∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, if i+j = s then P i j else 0

def sourceCap (M : ℕ) (g : ℝ) (P : ℕ → ℕ → ℝ) := 1/sin g + 2*∑ j ∈ Icc 1 M, P 1 j

def averaged (M : ℕ) (P A L : ℕ → ℕ → ℝ) (y : ℝ) (s : ℤ) :=
  ∑ j ∈ Icc 1 M, P s.toNat j * (A s.toNat j + |L s.toNat j|/16 + (s-y)/2*L s.toNat j)

def profileBern (M : ℕ) (g : ℝ) (P A L : ℕ → ℕ → ℝ) (k deg : ℕ) :=
  let roof := fun y => W (averaged M P A L y)
  let p0 := roof k k
  let p1 := (roof (k+1) k + roof k (k+1))/2
  let p2 := roof (k+1) (k+1)
  let s0 := sin (k*g)
  let s1 := s0 + g*cos (k*g)
  match deg with
  | 0 => 2*s0*p0
  | 1 => 2/3*(2*s0*p1+s1*p0)
  | 2 => 2/3*(s0*p2+2*s1*p1)
  | _ => 2*s1*p2

def tailBern (α γ g : ℝ) (k deg : ℕ) :=
  let h := if k = 0 then (match deg with | 0 => (1:ℝ) | 1 => 4/6 | 2 => 2/6 | _ => 1/6)
    else if k = 1 ∧ deg = 0 then 1/6 else 0
  2*α*(γ*h + 1.001*g*max (2-k-deg/3 : ℝ) 0)

def TagBound (M : ℕ) (g α γ : ℝ) (P : ℕ → ℕ → ℝ) (price : ℝ → ℝ → ℝ) (den B : ℝ) : Prop :=
  ∃ A L : ℕ → ℕ → ℝ,
    (∀ i j, P i j ≠ 0 → ∀ c ∈ Set.Icc (low g j) (high g j),
      0 ≤ A i j + L i j * (c/g-j) ∧ ∀ d, min (low g i) (π/2-high g j) ≤ d → c+d ≤ π/2 →
        price c d / den ≤ A i j + L i j * (c/g-j)) ∧
    ∀ k < M, ∀ deg < 4, ¬(k = 0 ∧ deg = 0) →
      profileBern M g P A L k deg + tailBern α γ g k deg ≤ B

structure ProfileInput where
  N0 : ℕ
  M : ℕ
  g : ℝ
  α : ℝ
  γ : ℝ
  P : ℕ → ℕ → ℝ
  h_order : 160 ≤ N0
  h_half : M = N0/2
  h_grid : g = grid N0
  h_alpha : 0 < α
  h_gamma : 0 < γ
  h_nonneg : ∀ i j, 0 ≤ P i j
  h_symm : ∀ i j, P i j = P j i
  h_support : ∀ i j, P i j ≠ 0 → 1 ≤ i ∧ 1 ≤ j ∧ i+j ≤ M+1 ∧ high g j < 13/10
  h_mass : ∀ s ∈ Icc 2 (M+1), 1/sin (s*g) + 2*(∑ j ∈ Icc 1 M, P s j * cos (low g j)) ≤ diagonal M P s
  h_cap : g^2 * sourceCap M g P ≤ γ
  h_short_M : ∀ c, 0 < c → c < 2*g → M_c c ≤ α*c
  h_short_sin : ∀ z, 0 ≤ z → z ≤ 2*g → z/1.001 ≤ sin z
  h_tail_const : π/2 < α*log (1+cos (2*g)/(2*g*α))
  h_right_const : 1-19/100*cos (13/10)^2 < (995/1000 : ℝ)^2
  h_t0 : 2*α*(γ + 1.001*g*2) ≤ 1
  T : ℕ
  h_T : 0 < T
  tag : ℕ → ℝ
  h_first : tag 0 = 7/10000
  h_last : tag (T-1) = 995/1000
  B_left : ℝ
  B_right : ℝ
  B : ℕ → ℝ
  h_left : B_left ≤ 1
  h_right : B_right ≤ 1
  h_B : ∀ r < T, B r ≤ 1
  h_bridges : ∀ r, r+1 < T → tag r < tag (r+1) ∧ bridge (tag r) (tag (r+1)) (max (B r) (B (r+1))) ≤ 1
  left_tag : TagBound M g α γ P (fun c _ => sin c*(π/2-c)) (Phi (7/10000)) B_left
  ordinary_tag : ∀ r < T, TagBound M g α γ P (fun c d => F_cd c d (tag r)) (Phi (tag r)) (B r)
  right_tag : TagBound M g α γ P (fun c _ => M_c c) 1 B_right

theorem ProfileInput.gpos (I : ProfileInput) : 0 < I.g := by
  have ho := I.h_order
  have hn : 0 < I.N0 := by omega
  rw [I.h_grid,grid]; positivity

theorem ProfileInput.gsmall (I : ProfileInput) : 2*I.g < π/2 := by
  have hn : (160:ℝ) ≤ I.N0 := by exact_mod_cast I.h_order
  rw [I.h_grid,grid,mul_div_assoc',div_lt_iff₀ (by linarith : 0 < (I.N0:ℝ))]
  nlinarith [pi_pos]

theorem endpoint_minimum {a b : ℝ} {f g d : ℝ → ℝ} (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    (hz : g a = 0) (hg : ConcaveOn ℝ (Set.Icc a b) g)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Set.Icc a b, (0 ≤ g t → 0 ≤ d t) ∧ (g t ≤ 0 → d t ≤ 0))
    {v : ℝ} (hv : v ∈ Set.Icc a b) : 0 ≤ f v := by
  have hm {t u : ℝ} (ht : t ∈ Set.Icc a u) (hu : u ≤ b) (hp : 0 ≤ g u) : 0 ≤ g t := by
    rcases ht.1.eq_or_lt with he | hl
    · rw [← he,hz]
    have hx := hl.trans_le ht.2
    have hr : 0 ≤ (t-a)/(u-a) := div_nonneg (by linarith) (by linarith)
    have hw := hg.2 (Set.left_mem_Icc.mpr (hx.le.trans hu)) (show u ∈ Set.Icc a b from ⟨hx.le,hu⟩)
      (show 0 ≤ 1-(t-a)/(u-a) from sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith [ht.2])))
      hr (sub_add_cancel _ _)
    simp only [smul_eq_mul,hz,mul_zero,zero_add] at hw
    have : 0 < u-a := by linarith
    rw [show (1-(t-a)/(u-a))*a+(t-a)/(u-a)*u=t by field_simp; ring] at hw
    exact (mul_nonneg hr hp).trans hw
  rcases le_or_gt 0 (g v) with hp | hn
  · exact ha.trans (increasing_of_derivative (fun t ht => hd t ⟨ht.1,ht.2.trans hv.2⟩)
      (fun t ht => (hs t ⟨ht.1,ht.2.trans hv.2⟩).1 (hm ht hv.2 hp))
      (Set.left_mem_Icc.mpr hv.1) (Set.right_mem_Icc.mpr hv.1) hv.1)
  · have hh := increasing_of_derivative (a := v) (b := b)
      (fun t ht => (hd t ⟨hv.1.trans ht.1,ht.2⟩).neg) (fun t ht => neg_nonneg.mpr
        ((hs t ⟨hv.1.trans ht.1,ht.2⟩).2 (le_of_not_ge fun h => hn.not_ge (hm ⟨hv.1,ht.1⟩ ht.2 h))))
      (Set.left_mem_Icc.mpr hv.2) (Set.right_mem_Icc.mpr hv.2) hv.2
    exact hb.trans (neg_le_neg_iff.mp hh)

set_option maxHeartbeats 1400000 in
theorem short_F (I : ProfileInput) {c d x : ℝ} (hc : Good c) (hd : Good d) (hs : c < 2*I.g)
    (hx : 0 < x) : F_cd c d x ≤ I.α*c*Phi x := by
  let p := I.α*c
  have hp : 0 < p := mul_pos I.h_alpha hc.1
  let arg := fun t => 1+(cos c-cos t)/p
  have hn (t : ℝ) (ht : t ∈ Set.Icc c (π/2)) : 0 < arg t := by
    have he := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [ht.2,pi_pos]) ht.1
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr he) hp.le)
  let f := fun t => p*log (arg t)-sin c*(t-c)
  let G := fun t => p*sin t+sin c*cos t-(p+cos c)*sin c
  have hg : ConcaveOn ℝ (Set.Icc c (π/2)) G := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv r s hr ht he
    have hw := strictConcaveOn_sin_Icc.concaveOn.2
      ⟨hc.1.le.trans hu.1,by linarith [hu.2,pi_pos]⟩ ⟨hc.1.le.trans hv.1,by linarith [hv.2,pi_pos]⟩ hr ht he
    have hz := strictConcaveOn_cos_Icc.concaveOn.2
      ⟨by linarith [hc.1,hu.1,pi_pos],hu.2⟩ ⟨by linarith [hc.1,hv.1,pi_pos],hv.2⟩ hr ht he
    simp only [G,smul_eq_mul] at hw hz ⊢
    linarith [mul_le_mul_of_nonneg_left hw hp.le,mul_le_mul_of_nonneg_left hz hc.spos.le,
      congrArg (fun z => z*((p+cos c)*sin c)) he]
  have he : 0 ≤ f (π/2) := by
    have ht := I.gsmall
    have hh := Good.cpos (show Good (2*I.g) from ⟨by linarith [hc.1],ht⟩)
    have hl := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [pi_pos]) hs.le
    have hw : cos (2*I.g)/(2*I.g*I.α) ≤ cos c / p :=
      (div_le_div_iff₀ (by have := I.gpos; have := I.h_alpha; positivity) hp).mpr
        (mul_le_mul hl (by dsimp [p]; nlinarith [I.h_alpha]) hp.le hc.cpos.le)
    have hm := I.h_tail_const.le.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by have := I.gpos; have := I.h_alpha; positivity) (add_le_add_right hw 1)) I.h_alpha.le)
    dsimp [f,arg]; rw [cos_pi_div_two,sub_zero]
    have hb := mul_le_mul_of_nonneg_right hm hc.1.le
    have ha : p = I.α*c := rfl
    linarith [congrArg (fun z => z*log (1+cos c/p)) ha,mul_le_mul_of_nonneg_right (sin_le hc.1.le) (sub_nonneg.mpr hc.2.le),sq_nonneg c]
  have hmin {v : ℝ} (hv : v ∈ Set.Icc c (π/2)) : 0 ≤ f v := by
    apply endpoint_minimum (g := G) (d := fun t => G t/(p*arg t)) (by simp [f,arg]) he (by dsimp [G]; ring) hg _ _ hv
    · intro t ht
      have hh := hn t ht
      have hder := (((hasDerivAt_cos t).const_sub (cos c)).div_const p).const_add 1
      convert ((hder.log hh.ne').const_mul p).sub (((hasDerivAt_id' t).sub_const c).const_mul (sin c)) using 1
      have hx : 0 < p+cos c-cos t := by
        linarith [cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [ht.2,pi_pos]) ht.1]
      change G t/(p*arg t) = p*((- -sin t/p)/arg t)-sin c*1
      have heq : p*arg t = p+cos c-cos t := by dsimp [arg]; field_simp; ring
      rw [div_eq_iff (mul_pos hp hh).ne',mul_comm p (arg t)]
      dsimp [G]
      field_simp; linarith [congrArg (fun z => sin c*z) heq]
    · intro t ht
      exact ⟨fun h => div_nonneg h (mul_pos hp (hn t ht)).le,fun h => div_nonpos_of_nonpos_of_nonneg h (mul_pos hp (hn t ht)).le⟩
  apply F_le hc
  intro v hv
  have hl := log_le_sub_one_of_pos (mul_pos hx (hn v hv))
  rw [log_mul hx.ne' (hn v hv).ne'] at hl
  have hm := hmin hv
  have ha : p*arg v = p+cos c-cos v := by dsimp [arg]; field_simp; ring
  have hq := mul_nonneg (div_pos hc.spos hd.spos).le (Q_nonneg hd (sub_nonneg.mpr hv.2))
  change corrected c d x v ≤ p*Phi x
  dsimp only [f] at hm
  unfold corrected D_c Phi
  linarith [mul_le_mul_of_nonneg_left hl hp.le,congrArg (fun z => x*z) ha]

theorem kernel_axes {q : ℝ} (hq : 1 ≤ q) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {b l : ℤ}
    (hk : kernel q i j b l ≠ 0) : 0 ≤ b ∧ 0 ≤ l := by
  have hp : 0 < q := by linarith
  have he {r : ℤ} {s : ℕ} (hs : 1 ≤ s) (hr : |(r:ℝ)/q-s| < 1+1/q) : 0 ≤ r := by
    have hn : (1:ℝ) ≤ s := by exact_mod_cast hs
    have h := (abs_lt.mp hr).1
    field_simp at h
    have hl : (-1:ℝ) < r := by nlinarith
    have : -1 < r := by exact_mod_cast hl
    omega
  have hs := kernel_support hq ((kernel_nonneg hq _ _ _ _).lt_of_ne hk.symm)
  exact ⟨he hi hs.1,he hj hs.2⟩

theorem kernel_diag {q : ℝ} (hq : 1 ≤ q) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (k : ℕ) :
    (∑ b ∈ Icc 0 k, kernel q i j b ↑(k-b)) = K q ↑(i+j) (k/q) := by
  have hh := parent_marginal hq i j k
  rw [tsum_eq_sum (s := Icc 0 (k:ℤ)) (fun b hb => by
    by_contra hn; have := kernel_axes hq hi hj hn; simp only [mem_Icc] at hb; omega),Int.cast_natCast] at hh
  rw [← hh]
  apply sum_bij' (fun (b : ℕ) _ => (b:ℤ)) (fun b _ => b.toNat)
  all_goals simp only [mem_Icc]; intros
  all_goals try omega
  congr 1; omega

theorem kernel_row {q : ℝ} (hq : 1 ≤ q) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (b m : ℕ) (a d : ℝ) (ha : ∀ l : ℕ, kernel q i j b l ≠ 0 → 0 ≤ a+d*(l/q-j)) :
    (∑ l ∈ Icc 0 m, kernel q i j b l * (a+d*(l/q-j))) ≤
      K q i (b/q) * (a+|d|/16+(i-b/q)/2*d) := by
  let s := window q (q*j) ∪ (Icc 0 (m:ℤ))
  have hz (l : ℤ) (hl : l ∉ s) : kernel q i j b l = 0 := by
    by_contra hn
    have hh := abs_lt.mp (kernel_support hq ((kernel_nonneg hq _ _ _ _).lt_of_ne (Ne.symm hn))).2
    have hp : 0 < q := by linarith
    obtain ⟨h1,h2⟩ := hh
    field_simp at h1 h2
    apply hl; apply mem_union_left; apply mem_Icc.mpr
    exact ⟨by exact_mod_cast (show (⌊q*j-q-2⌋:ℝ) ≤ l by linarith [Int.floor_le (q*j-q-2)]),
      by exact_mod_cast (show (l:ℝ) ≤ ⌈q*j+q+2⌉ by linarith [Int.le_ceil (q*j+q+2)])⟩
  have hc := conditional_moment hq i j b
  have hm := first_marginal hq i j b
  rw [tsum_eq_sum hz,Int.cast_natCast] at hm
  rw [tsum_eq_sum (s := s) (fun l hl => by rw [hz l hl,zero_mul]),Int.cast_natCast] at hc
  refine le_trans ?_ (conditional_line hc a d)
  rw [← hm,mul_sum,mul_sum,← sum_add_distrib]
  have he : (∑ l ∈ Icc 0 m, kernel q i j b l * (a+d*(l/q-j))) =
      ∑ l ∈ Icc 0 (m:ℤ), (a*kernel q i j b l+d*(kernel q i j b l*(l/q-j))) := by
    apply sum_bij' (fun (l : ℕ) _ => (l:ℤ)) (fun l _ => l.toNat)
    all_goals simp only [mem_Icc]; intros
    all_goals try omega
    push_cast; ring
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg (subset_union_right)
  intro l _ _
  by_cases hl : kernel q i j b l = 0
  · simp [hl]
  have hu := ha l.toNat (by rwa [Int.toNat_of_nonneg (kernel_axes hq hi hj hl).2])
  rw [show (l.toNat:ℝ) = l by exact_mod_cast Int.toNat_of_nonneg (kernel_axes hq hi hj hl).2] at hu
  linarith [mul_nonneg (kernel_nonneg hq i j b l) hu]

def matrix (I : ProfileInput) (q : ℝ) (b l : ℕ) :=
  ∑ i ∈ Icc 1 I.M, ∑ j ∈ Icc 1 I.M, I.P i j * kernel q i j b l

theorem matrix_nn (I : ProfileInput) {q : ℝ} (hq : 1 ≤ q) (b l : ℕ) : 0 ≤ matrix I q b l :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (I.h_nonneg _ _) (kernel_nonneg hq _ _ _ _)

theorem matrix_sym (I : ProfileInput) (q : ℝ) (b l : ℕ) : matrix I q b l = matrix I q l b := by
  unfold matrix
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [I.h_symm i j,kernel_reversal]

theorem matrix_diag (I : ProfileInput) {q : ℝ} (hq : 1 ≤ q) {k : ℕ} (hk : 2 ≤ k) :
    capacity (matrix I q) k + 2*matrix I q k 0 =
      ∑ s ∈ Icc 1 (I.M+1), K q s (k/q) * diagonal I.M I.P s := by
  have he : capacity (matrix I q) k + 2*matrix I q k 0 = ∑ b ∈ Icc 0 k, matrix I q b (k-b) := by
    rw [show Icc 0 k = insert 0 (insert k (Ico 1 k)) by ext; simp; omega,
      sum_insert (by simp; omega),sum_insert (by simp),Nat.sub_zero,Nat.sub_self,matrix_sym I q 0]
    unfold capacity; ring
  rw [he]; unfold matrix diagonal
  simp_rw [mul_sum]
  rw [sum_comm,sum_comm (s := Icc 1 (I.M+1))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_comm (s := Icc 1 (I.M+1))]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum,kernel_diag hq (mem_Icc.mp hi).1 (mem_Icc.mp hj).1]
  by_cases hn : I.P i j = 0
  · simp [hn]
  rw [sum_eq_single_of_mem (i+j) (mem_Icc.mpr ⟨by have := mem_Icc.mp hi; omega,(I.h_support i j hn).2.2.1⟩)
    (fun s _ hs => by simp [Ne.symm hs]),ite_eq_left rfl,mul_comm]

structure Frame (I : ProfileInput) (n m : ℕ) where
  q : ℝ
  u : ℕ → ℝ
  hn : n = 2*m+1
  hq : 1 ≤ q
  scaling : q = scale n I.N0
  ang : ∀ k : ℕ, angle n k = k/q*I.g
  hu : ∀ k, 0 < u k
  eqn : ∀ k ∈ Icc 1 m, u k = totalMass n m (matrix I q) u k / sin (angle n k)

namespace Frame
variable {I : ProfileInput} {n m : ℕ} (D : Frame I n m)

theorem qp : 0 < D.q := by linarith [D.hq]

include D in
theorem pos {k : ℕ} (hk : k ∈ Icc 1 m) : Good (angle n k) := good_angle D.hn hk

theorem cover {k : ℕ} (hk : k ∈ Icc 1 m) : (k:ℝ)/D.q + 1/D.q ≤ I.M+1 := by
  have ho := I.h_order
  have hh := I.h_half
  have hn : (0:ℝ) < I.N0 := by exact_mod_cast (show 0 < I.N0 by omega)
  have he : (I.N0:ℝ) * D.q = n := by rw [D.scaling,scale,mul_div_cancel₀ _ hn.ne']
  have ht : (I.N0:ℝ) ≤ 2*I.M+1 := by exact_mod_cast (show I.N0 ≤ 2*I.M+1 by omega)
  have hu : 2*(k:ℝ)+1 ≤ n := by have := D.hn; have := mem_Icc.mp hk; exact_mod_cast (show 2*k+1 ≤ n by omega)
  rw [← add_div,div_le_iff₀ D.qp]
  linarith [mul_le_mul_of_nonneg_right ht D.qp.le,D.hq]

theorem lag {l j : ℕ} (h : |(↑(l:ℤ):ℝ)/D.q-j| < 1+1/D.q) :
    angle n l ∈ Set.Icc (low I.g j) (high I.g j) := by
  have hh : 1/D.q ≤ 1 := (div_le_one D.qp).mpr D.hq
  rw [Int.cast_natCast,abs_lt] at h
  rw [D.ang]
  constructor
  · apply mul_le_mul_of_nonneg_right _ I.gpos.le
    rcases le_total 2 j with he | he
    · rw [Nat.cast_sub he]; push_cast; linarith [h.1]
    · rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) D.qp.le
  · exact mul_le_mul_of_nonneg_right (by linarith [h.2]) I.gpos.le

theorem node_bound (k : ℕ) (f : ℕ → ℝ) (A L : ℕ → ℕ → ℝ)
    (ha : ∀ i j, I.P i j ≠ 0 → ∀ l : ℕ, kernel D.q i j k l ≠ 0 →
      0 ≤ A i j+L i j*(l/D.q-j) ∧ (l ≤ m → f l ≤ A i j+L i j*(l/D.q-j))) :
    (∑ l ∈ Icc 0 m, matrix I D.q k l * f l) ≤
    ∑ i ∈ Icc 1 I.M, K D.q i (k/D.q)*averaged I.M I.P A L (k/D.q) i := by
  simp only [matrix,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm,averaged,mul_sum,Int.toNat_natCast,Int.cast_natCast]
  refine sum_le_sum fun j hj => ?_
  by_cases hp : I.P i j = 0
  · simp [hp]
  have hr := kernel_row D.hq (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 k m (A i j) (L i j)
    (fun l hl => (ha i j hp l hl).1)
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (I.h_nonneg i j))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  by_cases hh : kernel D.q i j k l = 0
  · simp [hh]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((ha i j hp l hh).2 (mem_Icc.mp hl).2)
    (kernel_nonneg D.hq _ _ _ _)) (I.h_nonneg _ _)

def arrivals (I : ProfileInput) (s : ℕ) := ∑ j ∈ Icc 1 I.M, I.P s j * cos (low I.g j)

theorem cos_bound (k : ℕ) : (∑ l ∈ Icc 0 m, matrix I D.q k l*cos (angle n l)) ≤
    ∑ i ∈ Icc 1 (I.M+1), K D.q i (k/D.q)*arrivals I i := by
  have he := D.node_bound k (fun l => cos (angle n l)) (fun _ j => cos (low I.g j)) (fun _ _ => 0)
  simp only [zero_mul,mul_zero,add_zero,abs_zero,zero_div,averaged,Int.toNat_natCast] at he
  apply le_trans (he ?_)
  · apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl _) (Nat.le_succ _))
    intro i hi hn
    have hz (j : ℕ) : I.P i j = 0 := by
      by_contra h
      obtain ⟨_,hj,hh,_⟩ := I.h_support i j h
      simp only [mem_Icc] at hn hi; omega
    simp [hz]
  intro i j hp l hl
  have ha := D.lag (kernel_support D.hq ((kernel_nonneg D.hq _ _ _ _).lt_of_ne hl.symm)).2
  have hh := (I.h_support i j hp).2.2.2
  have hn : 0 ≤ low I.g j := mul_nonneg (Nat.cast_nonneg _) I.gpos.le
  have hb := ha.2.trans hh.le
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_gt_three,ha.1]⟩,
    fun _ => cos_le_cos_of_nonneg_of_le_pi hn (by linarith [pi_gt_three]) ha.1⟩

theorem sg_pos {s : ℕ} (hs : s ∈ Icc 1 (I.M+1)) : 0 < sin (s*I.g) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have ho := I.h_order
  have hh := I.h_half
  have hn : (0:ℝ) < I.N0 := by exact_mod_cast (show 0 < I.N0 by omega)
  have he : (s:ℝ) < I.N0 := by exact_mod_cast (show s < I.N0 by omega)
  have hp : (0:ℝ) < s := by exact_mod_cast hl
  refine sin_pos_of_pos_of_lt_pi (mul_pos hp I.gpos) ?_
  rw [I.h_grid,grid,mul_div_assoc',div_lt_iff₀ hn,mul_comm π]
  exact mul_lt_mul_of_pos_right he pi_pos

theorem csc_hat {y : ℝ} (hq : 1 ≤ D.q) (hy : 2 ≤ y) (hm : y+1/D.q ≤ I.M+1) (hg : Good (y*I.g)) :
    1/sin (y*I.g) ≤ ∑ s ∈ Icc 1 (I.M+1), K D.q s y * (1/sin (s*I.g)) := by
  have hl : (2:ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy)
  have hw (f : ℤ → ℝ) : (∑ s ∈ Icc 1 (I.M+1), K D.q s y * f s) =
      ∑ s ∈ Icc (⌊y⌋-1) (⌊y⌋+2), K D.q s y * f s := by
    let U := Icc 1 ((I.M:ℤ)+1)
    let V := Icc (⌊y⌋-1) (⌊y⌋+2)
    have he : (∑ i ∈ U, K D.q i y*f i) = ∑ i ∈ V, K D.q i y*f i := by
      rw [sum_subset (s₁ := U) (s₂ := U ∪ V) subset_union_left (f := fun i => K D.q i y*f i),
        sum_subset (s₁ := V) (s₂ := U ∪ V) subset_union_right (f := fun i => K D.q i y*f i)]
      · intro i _ hi; exact mul_eq_zero_of_left (by by_contra hn; exact hi (K_four hq y hn)) _
      · intro i _ hi
        apply mul_eq_zero_of_left
        by_contra hn
        have hs := (abs_lt.mp (K_support hq hn)).1
        have hv := mem_Icc.mp (K_four hq y hn)
        have hb : (i:ℝ) < I.M+2 := by linarith
        have ht : i < (I.M:ℤ)+2 := by exact_mod_cast hb
        apply hi; apply mem_Icc.mpr; omega
    rw [← he]
    apply sum_bij' (fun (s : ℕ) _ => (s:ℤ)) (fun s _ => s.toNat)
    all_goals simp only [U,mem_Icc]; intros
    all_goals try omega
    simp
  obtain ⟨h1,h2⟩ := hats hq y
  have hn := hw (fun _ => 1)
  simp only [mul_one,h1] at hn
  have he := hw (fun s => (s:ℝ))
  simp only [Int.cast_natCast,h2] at he
  let p := sin (y*I.g)
  let a := cos (y*I.g)*I.g/p^2
  have hp : 0 < p := hg.spos
  have ht : (∑ s ∈ Icc 1 (I.M+1), K D.q s y * ((1/p+a*y)-a*s)) = 1/p := by
    simp_rw [mul_sub,mul_left_comm (K D.q _ y) a, sum_sub_distrib,← sum_mul,← mul_sum,hn,he]; ring
  refine ht.ge.trans (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (K_nonneg _ _ _))
  have hpos := sg_pos hs
  have hb : (s:ℝ)*I.g ≤ π := by
    have hs' : (s:ℝ) ≤ I.N0 := by exact_mod_cast (show s ≤ I.N0 by have := I.h_half; have := I.h_order; have := mem_Icc.mp hs; omega)
    rw [I.h_grid,grid,mul_div_assoc',div_le_iff₀ (by have := I.h_order; exact_mod_cast (show 0 < I.N0 by omega) : (0:ℝ)<I.N0)]
    nlinarith [pi_pos]
  have hh := concave_tangent (a := 0) (b := π) (fun t _ => hasDerivAt_sin t)
    (fun _ ht _ hu htu => cos_le_cos_of_nonneg_of_le_pi ht.1 hu.2 htu)
    ⟨hg.1.le,by linarith [hg.2,pi_pos]⟩ ⟨mul_nonneg (Nat.cast_nonneg s) I.gpos.le,hb⟩
  rw [le_div_iff₀ hpos]
  dsimp [a]; field_simp
  change sin (s*I.g) ≤ p + _ at hh
  ring_nf at hh hpos ⊢
  linarith [mul_le_mul_of_nonneg_right hh hpos.le,sq_nonneg (p-sin (s*I.g))]

def w (k : ℕ) := residual (D.u k) (capacity (matrix I D.q) k)
def R (k : ℕ) := sourceCap I.M I.g I.P*K D.q 1 (k/D.q) + if (k:ℝ) < 2*D.q then 1/sin (angle n k) else 0
def H := incoming n m (matrix I D.q) D.u

theorem wn (k : ℕ) : 0 ≤ D.w k := le_max_right _ _

theorem sum_shift (k m : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ Icc 1 m, if k+l ≤ m then f (k+l) else 0) = ∑ t ∈ Ioc k m, f t := by
  rw [← sum_filter]
  apply sum_bij' (fun l _ => k+l) (fun t _ => t-k)
  all_goals simp only [mem_filter,mem_Icc,mem_Ioc]; intros
  all_goals try omega
  simp

theorem flow_bound {k : ℕ} (hk : k ∈ Icc 1 m) (f e r : ℕ → ℝ)
    (he : ∀ l ∈ Icc 1 m, 0 ≤ e l)
    (hf : ∀ l ∈ Icc 1 m, k+l ≤ m → f l ≤ e l ∧
      (D.w (k+l) ≠ 0 → f l ≤ r (k+l))) :
    (∑ l ∈ Icc 1 m, D.H k l*f l) ≤ 2*sin (angle n k)*
    ((∑ l ∈ Icc 1 m, matrix I D.q k l*e l) + ∑ t ∈ Ioc k m, D.w t/((t:ℝ)-1)*r t) := by
  rw [← sum_shift k m (fun t => D.w t/((t:ℝ)-1)*r t),← sum_add_distrib,mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hn := matrix_nn I D.hq k l
  have hs := (D.pos hk).spos
  have hp := he l hl
  have hk' := (mem_Icc.mp hk).1
  have hl' := (mem_Icc.mp hl).1
  by_cases hm : k+l ≤ m
  · have hd : 0 ≤ (↑(k+l:ℕ):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k+l by omega))
    obtain ⟨ha,hb⟩ := hf l hl hm
    have hu := D.hu (k+l)
    have hc : 0 ≤ capacity (matrix I D.q) (k+l) := sum_nonneg fun _ _ => matrix_nn I D.hq _ _
    obtain ⟨h0,h1,_⟩ := flow_balance hu.le hc
    rw [H,incoming,law,ite_eq_left ⟨hk',hl',hm⟩,splitAtMass,mul_assoc _ (D.u _),
      mul_div_cancel₀ _ hu.ne',mul_assoc,add_mul,ite_eq_left hm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add ((mul_le_mul_of_nonneg_left ha (mul_nonneg h0 hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn h1) hp)) ?_
    change D.w (k+l)/_ * _ ≤ _
    by_cases hw : D.w (k+l) = 0
    · simp [hw]
    exact mul_le_mul_of_nonneg_left (hb hw) (div_nonneg (D.wn _) hd)
  · simp only [H,incoming,law,hm,and_false,ite_false,mul_zero,zero_mul,add_zero]
    positivity

theorem cap_pos : 0 ≤ sourceCap I.M I.g I.P := by
  have hs := sg_pos (I := I) (show 1 ∈ Icc 1 (I.M+1) by simp)
  simp only [Nat.cast_one,one_mul] at hs
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => I.h_nonneg _ _))

theorem domination {k : ℕ} (hk : k ∈ Icc 2 m) :
    D.w k ≤ D.R k + ∑ t ∈ Ioc k m, 2*D.w t/((t:ℝ)-1) := by
  have hk2 := (mem_Icc.mp hk).1
  have hk1 := mem_Icc.mpr (show 1 ≤ k ∧ k ≤ m from ⟨by omega,(mem_Icc.mp hk).2⟩)
  have hp := D.pos hk1
  have hs := hp.spos
  let y := (k:ℝ)/D.q
  let C := fun l => cos (angle n l)
  let T := ∑ t ∈ Ioc k m, 2*D.w t/((t:ℝ)-1)
  have ht : 0 ≤ T := sum_nonneg fun t h => div_nonneg (mul_nonneg (by norm_num) (D.wn _))
    (sub_nonneg.mpr (by have := mem_Ioc.mp h; exact_mod_cast (show 1 ≤ t by omega)))
  refine max_le ?_ (add_nonneg (add_nonneg (mul_nonneg cap_pos (K_nonneg _ _ _)) (by split <;> positivity)) ht)
  have hf := D.flow_bound hk1 C C (fun _ => 1) (fun _ hl => (D.pos hl).cpos.le)
    (fun _ _ _ => ⟨le_rfl,fun _ => cos_le_one _⟩)
  have he : T = 2*(∑ t ∈ Ioc k m, D.w t/((t:ℝ)-1)*1) := by
    dsimp [T]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hu : D.u k ≤ 1/sin (angle n k) + 2*(∑ l ∈ Icc 1 m, matrix I D.q k l*C l) + T := by
    rw [D.eqn _ hk1,div_le_iff₀ hs,add_mul,add_mul,div_mul_cancel₀ _ hs.ne',he]
    change 1+(∑ l ∈ Icc 1 m, D.H k l*C l) ≤ _
    linarith
  have hc := D.cos_bound k
  rw [show Icc 0 m = insert 0 (Icc 1 m) by ext; simp; omega,sum_insert (by simp),
    show angle n 0 = 0 by simp [angle],cos_zero,mul_one] at hc
  let S := Icc 1 (I.M+1)
  let F := fun s : ℕ => K D.q s y
  have hl : (∑ s ∈ S, F s*(1/sin (s*I.g))) + 2*(∑ s ∈ S, F s*arrivals I s) ≤
      (∑ s ∈ S, F s*diagonal I.M I.P s) + sourceCap I.M I.g I.P*F 1 := by
    rw [show sourceCap I.M I.g I.P*F 1 = ∑ s ∈ S, F s*(if s = 1 then sourceCap I.M I.g I.P else 0) by
      rw [sum_eq_single_of_mem 1 (by simp [S]) (fun s _ h => by simp [h]),ite_eq_left rfl,mul_comm],
      mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun s h => ?_
    rw [mul_left_comm 2,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (K_nonneg _ _ _)
    split_ifs with h1
    · subst s
      have hd : 0 ≤ diagonal I.M I.P 1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact I.h_nonneg _ _; exact le_rfl
      rw [Nat.cast_one,one_mul,sourceCap]
      exact le_add_of_nonneg_of_le hd (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_of_le_one_right (I.h_nonneg 1 j) (cos_le_one _)) (by norm_num)) _)
    · rw [add_zero]; exact I.h_mass s (by have := mem_Icc.mp h; apply mem_Icc.mpr; omega)
  have hsin : 1/sin (angle n k) ≤ (∑ s ∈ S, F s*(1/sin (s*I.g))) +
      (if (k:ℝ) < 2*D.q then 1/sin (angle n k) else 0) := by
    split_ifs with h
    · exact le_add_of_nonneg_left (sum_nonneg fun s h => mul_nonneg (K_nonneg _ _ _) (one_div_nonneg.mpr (sg_pos h).le))
    · rw [add_zero,D.ang]; rw [D.ang] at hp
      exact D.csc_hat D.hq ((le_div_iff₀ D.qp).mpr (not_lt.mp h)) (D.cover hk1) hp
  have hd := matrix_diag I D.hq hk2
  change matrix I D.q k 0 + (∑ l ∈ Icc 1 m, matrix I D.q k l*C l) ≤ ∑ s ∈ S, F s*arrivals I s at hc
  change _ = ∑ s ∈ S, F s*diagonal I.M I.P s at hd
  change D.u k - _ ≤ sourceCap I.M I.g I.P*F 1 + _ + T
  linarith only [hu,hc,hd,hl,hsin]

theorem cutoff {t : ℕ} (ht : t ∈ Icc 2 m) (hw : D.w t ≠ 0) : (t:ℝ) < 2*D.q+1 := by
  by_contra! hn
  apply hw
  refine residual_vanish D.w D.R (2*D.q+1) D.wn ?_ (fun _ h => D.domination h) ht hn
  intro k hk
  have hz : K D.q 1 (k/D.q) = 0 := by
    by_contra hh
    have he := (abs_lt.mp (K_support D.hq hh)).2
    rw [Int.cast_one] at he
    have := D.qp
    field_simp at he; linarith
  simp [R,hz,show ¬ (k:ℝ) < 2*D.q by linarith]

theorem source_hinge (b : ℕ) :
    (∑ t ∈ Ioc b m, (t-b:ℝ)*K D.q 1 (t/D.q)) ≤ D.q^2 * hinge (b/D.q) := by
  have hp := D.qp
  have he := integer_hinge D.hq b
  rw [zpow_neg,zpow_ofNat,inv_mul_eq_div,div_eq_iff (by positivity : D.q^2 ≠ 0)] at he
  rw [mul_comm,← he]
  let N := ⌈2*D.q+2⌉₊
  have hz (t : ℕ) (h : N < t) : K D.q 1 (t/D.q) = 0 := by
    by_contra hh
    have he' := (abs_lt.mp (K_support D.hq hh)).2
    rw [Int.cast_one] at he'
    field_simp at he'
    have hn : (N:ℝ) < t := by exact_mod_cast h
    dsimp [N] at hn; linarith [Nat.le_ceil (2*D.q+2)]
  rw [← sum_subset (s₁ := Ioc b (min m N)) (s₂ := Ioc b m) (by intro t ht; simp at *; omega)
    (fun t ht hn => mul_eq_zero_of_right _ (hz t (by simp at ht hn; omega)))]
  refine le_trans (sum_congr (s₁ := Ioc b (min m N)) rfl (g := fun t => (↑(t-b:ℕ):ℝ)*K D.q 1 (t/D.q))
    (fun t ht => by rw [Nat.cast_sub (mem_Ioc.mp ht).1.le])).le ?_
  apply sum_le_sum_of_subset_of_nonneg (by intro t ht; simp at ht ⊢; exact ⟨ht.1,ht.2.2⟩)
  exact fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (K_nonneg _ _ _)

theorem source_short {b : ℕ} (_hb : b ∈ Ico 1 m) :
    (I.g/D.q)^2 * (∑ t ∈ Ioc b m, (t-b:ℝ)*(if (t:ℝ)<2*D.q then 1/sin (angle n t) else 0)) ≤
    1.001*I.g*max (2-b/D.q) 0 := by
  have hp := D.qp
  have hg := I.gpos
  let s := (Ioc b m).filter fun t : ℕ => (t:ℝ)<2*D.q
  have hn : (s.card:ℝ) ≤ D.q*max (2-b/D.q) 0 := by
    rcases s.eq_empty_or_nonempty with he | he
    · rw [he,card_empty,Nat.cast_zero]; positivity
    let r := s.max' he
    obtain ⟨hr,hl⟩ := mem_filter.mp (s.max'_mem he)
    have hs : s ⊆ Ioc b r := fun t ht => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp ht).1).1,le_max' _ _ ht⟩
    have hc := card_le_card hs
    rw [Nat.card_Ioc] at hc
    have ha : (s.card:ℝ) ≤ ↑(r-b:ℕ) := by exact_mod_cast hc
    rw [Nat.cast_sub (mem_Ioc.mp hr).1.le] at ha
    refine ha.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le))
    change (r:ℝ)<_ at hl
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']; linarith
  simp only [mul_ite,mul_zero,← sum_filter,mul_sum]
  calc
    _ ≤ ∑ _t ∈ s, 1.001*(I.g/D.q) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      have hk := D.pos (show t ∈ Icc 1 m by simp at h1 ⊢; omega)
      have he : angle n t = t*(I.g/D.q) := by rw [D.ang]; ring
      have hl := I.h_short_sin _ hk.1.le (by rw [D.ang]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr h2.le) hg.le)
      rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ hk.spos]
      rw [he] at hl ⊢
      norm_num at hl ⊢
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ I.g/D.q by positivity),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg (I.g/D.q))]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1.001*(I.g/D.q))).trans ?_
      exact le_of_eq (by field_simp)

theorem weighted_price {b : ℕ} (hb : b ∈ Ico 1 m) {a α v : ℝ} (hs : v ≤ b*a)
    (ha : 0 < a) (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    2*v*(∑ t ∈ Ioc b m, f t/((t:ℝ)-1)*(α*((t-b:ℝ)*a))) ≤
    2*α*(a^2*(b*(∑ t ∈ Ioc b m, (t-b:ℝ)*f t/((t:ℝ)-1)))) := by
  simp only [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht' := (mem_Ioc.mp ht).1
  have hv : 0 < (t:ℝ)-1 := sub_pos.mpr (by have := mem_Ico.mp hb; exact_mod_cast (show 1 < t by omega))
  have hw := hf t
  have hl : 0 ≤ (t-b:ℝ) := sub_nonneg.mpr (by exact_mod_cast ht'.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) (by positivity :
    0 ≤ f t/((t:ℝ)-1)*(α*((t-b:ℝ)*a)))).trans (le_of_eq (by ring))

theorem weighted_sources {b : ℕ} (_hb : b ∈ Ico 1 m) {q g c γ z v : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hg : g^2*c ≤ γ) (f h : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hh : (∑ t ∈ Ioc b m, (t-b:ℝ)*f t) ≤ q^2*z)
    (hv : (g/q)^2*(∑ t ∈ Ioc b m, (t-b:ℝ)*h t) ≤ v) :
    (g/q)^2*(∑ t ∈ Ioc b m, (t-b:ℝ)*(c*f t+h t)) ≤ γ*z+v := by
  have hz : 0 ≤ z := nonneg_of_mul_nonneg_right
    ((sum_nonneg fun t ht => mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_Ioc.mp ht).1.le)) (hf t)).trans hh)
    (by positivity : 0 < q^2)
  simp only [mul_add,mul_left_comm (_ - (b:ℝ)) c,sum_add_distrib,← mul_sum]
  refine add_le_add ?_ hv
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hc) (sq_nonneg _)).trans ?_
  rw [show (g/q)^2*(c*(q^2*z)) = g^2*c*z by field_simp]
  exact mul_le_mul_of_nonneg_right hg hz

theorem cubic_tail {b : ℕ} (hb : b ∈ Ico 1 m) :
    2*sin (angle n b)*(∑ t ∈ Ioc b m, D.w t/((t:ℝ)-1)*(I.α*((t-b:ℝ)*(I.g/D.q)))) ≤
    tail I.α I.γ I.g (b/D.q) := by
  let a := I.g/D.q
  have ha : 0 < a := div_pos I.gpos D.qp
  have hα := I.h_alpha
  have hm : a^2*(∑ t ∈ Ioc b m, (t-b:ℝ)*D.R t) ≤ I.γ*hinge (b/D.q) + 1.001*I.g*max (2-b/D.q) 0 :=
    weighted_sources hb D.qp cap_pos I.h_cap (fun t => K D.q 1 (t/D.q))
      (fun t => if (t:ℝ)<2*D.q then 1/sin (angle n t) else 0) (fun _ => K_nonneg _ _ _)
      (D.source_hinge b) (D.source_short hb)
  have hc := weighted_recurrence (w := D.w) (R := D.R) hb (fun _ hk => D.domination hk)
  have hs : sin (angle n b) ≤ b*a := (sin_le (D.pos (show b ∈ Icc 1 m by simp at hb ⊢; omega)).1.le).trans
    (le_of_eq (by rw [D.ang]; dsimp [a]; ring))
  unfold tail
  exact le_trans (weighted_price hb hs ha hα D.w D.wn) (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc (sq_nonneg a)).trans hm)
    (by positivity : 0 ≤ 2*I.α))

def mask (m b : ℕ) (f : ℕ → ℝ) (l : ℕ) := if 1 ≤ l ∧ b+l ≤ m then f l else 0

def bill (b : ℕ) (f : ℕ → ℝ) := 2*sin (angle n b)*∑ l ∈ Icc 0 m, matrix I D.q b l * mask m b f l

theorem price_split {b : ℕ} (hb : b ∈ Ico 1 m) (f : ℕ → ℝ)
    (hf : ∀ l ∈ Icc 1 m, b+l ≤ m → 0 ≤ f l ∧ (angle n l < 2*I.g → f l ≤ I.α*angle n l)) :
    (∑ l ∈ Icc 1 m, D.H b l*f l) ≤ D.bill b f + tail I.α I.γ I.g (b/D.q) := by
  have hb' := (mem_Ico.mp hb).1
  let r := fun t : ℕ => I.α*((t-b:ℝ)*(I.g/D.q))
  have hh := D.flow_bound (k := b) (by simp at hb ⊢; omega) f (mask m b f) r
  have he : (∑ l ∈ Icc 1 m, D.H b l*f l) ≤ 2*sin (angle n b)*
      ((∑ l ∈ Icc 1 m, matrix I D.q b l*mask m b f l) + ∑ t ∈ Ioc b m, D.w t/((t:ℝ)-1)*r t) := by
    apply hh
    · intro l hl
      unfold mask; split
      next h => exact (hf l hl h.2).1
      exact le_rfl
    intro l hl hm
    have hl' := (mem_Icc.mp hl).1
    refine ⟨by rw [mask,ite_eq_left ⟨hl',hm⟩],fun hw => ?_⟩
    have hc := D.cutoff (mem_Icc.mpr ⟨by omega,hm⟩) hw
    push_cast at hc
    have hs : angle n l < 2*I.g := by
      rw [D.ang]
      exact mul_lt_mul_of_pos_right ((div_lt_iff₀ D.qp).mpr (by linarith [show (1:ℝ) ≤ b by exact_mod_cast hb'])) I.gpos
    refine (hf l hl hm).2 hs |>.trans (le_of_eq ?_)
    dsimp [r]; rw [D.ang]; push_cast; ring
  rw [mul_add] at he
  refine he.trans (add_le_add (le_of_eq ?_) (D.cubic_tail hb))
  rw [bill,show Icc 0 m = insert 0 (Icc 1 m) by ext; simp; omega,sum_insert (by simp)]
  simp [mask]

theorem roof_chord (M : ℕ) (P A L : ℕ → ℕ → ℝ) (k : ℕ) (s : ℤ) (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    W (averaged M P A L (k+u)) s ≤ (1-u)*W (averaged M P A L k) s + u*W (averaged M P A L (k+1)) s := by
  let f := averaged M P A L
  have he (r : ℤ) : f (k+u) r = (1-u)*f k r + u*f (k+1) r := by
    dsimp [f,averaged]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change W (f _) _ ≤ (1-u)*W (f _) _ + u*W (f _) _
  unfold W
  rw [he,he,he]
  have hh := sub_nonneg.mpr hu.2
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hh) (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1)
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hh)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.1))
  ring

theorem roof_bound (A L : ℕ → ℕ → ℝ) {y : ℝ} {k : ℕ} (hk : ⌊y⌋ = (k:ℤ))
    (hu : y-k ∈ Set.Icc (0:ℝ) 1) :
    let f := averaged I.M I.P A L
    (∑ i ∈ Icc 1 I.M, K D.q i y * f y i) ≤ quadratic (W (f k) k)
      ((W (f (k+1)) k+W (f k) (k+1))/2) (W (f (k+1)) (k+1)) (y-k) := by
  intro f
  have hh := hats_roof D.hq y (f y)
  have he : (∑ i ∈ Icc 1 I.M, K D.q i y*f y i) = ∑ i ∈ Icc (⌊y⌋-1) (⌊y⌋+2), K D.q i y*f y i := by
    let S := Icc 1 (I.M:ℤ)
    let T := Icc (⌊y⌋-1) (⌊y⌋+2)
    have hw : (∑ i ∈ Icc 1 I.M, K D.q i y*f y i) = ∑ i ∈ S, K D.q i y*f y i := by
      apply sum_bij' (fun (s : ℕ) _ => (s:ℤ)) (fun s _ => s.toNat)
      all_goals simp only [S,mem_Icc]; intros
      all_goals first | omega | trivial
    rw [hw,sum_subset (s₁ := S) (s₂ := S ∪ T) subset_union_left (f := fun i => K D.q i y*f y i),
      sum_subset (s₁ := T) (s₂ := S ∪ T) subset_union_right (f := fun i => K D.q i y*f y i)]
    · intro i _ ht; exact mul_eq_zero_of_left (by by_contra hn; exact ht (K_four D.hq y hn)) _
    · intro i _ hs
      have hz (j : ℕ) : I.P i.toNat j = 0 := by
        by_contra hn
        obtain ⟨hi,hj,hl,_⟩ := I.h_support _ _ hn
        simp only [S,mem_Icc] at hs; omega
      simp [f,averaged,hz]
  rw [he]; refine hh.trans ?_
  rw [hk,Int.cast_natCast]
  have hc (r : ℤ) := roof_chord I.M I.P A L k r _ hu
  simp only [add_sub_cancel] at hc
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc k) (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (hc (k+1)) hu.1)).trans ?_
  dsimp only [quadratic,f]; exact le_of_eq (by ring)

def exc (y : ℝ) := max (1-y) 0 ^ 3
def top (I : ProfileInput) := 2*I.α*(I.γ+1.001*I.g*2)
def allowance (I : ProfileInput) (y B : ℝ) := (1-exc y)*B + exc y*top I - tail I.α I.γ I.g y

theorem exc_bounds {y : ℝ} (hy : 0 ≤ y) : 0 ≤ exc y ∧ exc y ≤ 1 :=
  ⟨by unfold exc; positivity,pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)⟩

theorem exc_tail (I : ProfileInput) {y : ℝ} (hy : 0 ≤ y) : exc y*top I ≤ tail I.α I.γ I.g y := by
  have hh : exc y ≤ hinge y := by
    unfold exc hinge
    split_ifs with h h₂
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [pow_le_of_le_one (sub_nonneg.mpr h) (by linarith : 1-y ≤ 1) (show 3 ≠ 0 by decide),pow_nonneg hy 3]
    · rw [max_eq_right (by linarith : 1-y ≤ 0)]; norm_num; exact div_nonneg (pow_nonneg (sub_nonneg.mpr h₂) _) (by norm_num)
    · rw [max_eq_right (by linarith : 1-y ≤ 0)]; norm_num
  have ht : exc y*2 ≤ max (2-y) 0 := by
    unfold exc
    rcases le_total y 1 with hl | hl
    · rw [max_eq_left (sub_nonneg.mpr hl)]
      linarith [le_max_left (2-y) 0,pow_le_of_le_one (sub_nonneg.mpr hl) (by linarith : 1-y ≤ 1) (show 3 ≠ 0 by decide)]
    · rw [max_eq_right (by linarith : 1-y ≤ 0)]; simp
  rw [top,tail,mul_left_comm,mul_add,mul_comm (exc y) I.γ,mul_left_comm (exc y)]
  have := I.gpos
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh I.h_gamma.le)
    (mul_le_mul_of_nonneg_left ht (by positivity))) (mul_nonneg (by norm_num) I.h_alpha.le)

theorem tail_cell (α γ g : ℝ) (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    let t := tailBern α γ g k
    tail α γ g (k+u) = cubic (t 0) (t 1) (t 2) (t 3) u := by
  intro t
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · simp only [tail,Nat.cast_zero,zero_add,hinge_first hu,max_eq_left (by linarith [hu.2] : 0 ≤ 2-u)]
    norm_num [t,tailBern,cubic]; ring
  · simp only [tail,Nat.cast_one,hinge_second hu,max_eq_left (by linarith [hu.2] : 0 ≤ 2-(1+u))]
    norm_num [t,tailBern,cubic]; ring
  have hl : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hz (d : ℕ) : t d = 0 := by
    simp [t,tailBern,show k ≠ 0 by omega,show k ≠ 1 by omega,max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) d] : (2-k-d/3:ℝ) ≤ 0)]
  have hh : hinge (k+u) = 0 := by
    unfold hinge; split_ifs <;> first | rfl | linarith [hu.1] | rw [show 2-(k+u:ℝ) = 0 by linarith [hu.1]]; norm_num
  simp [tail,hz,cubic,hh,max_eq_right (by linarith [hu.1] : 2-(k+u:ℝ) ≤ 0)]

set_option maxHeartbeats 800000 in
theorem bern_bound (I : ProfileInput) (A L : ℕ → ℕ → ℝ) {k : ℕ} {u B : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hb : ∀ d < 4, ¬(k = 0 ∧ d = 0) → profileBern I.M I.g I.P A L k d + tailBern I.α I.γ I.g k d ≤ B) :
    let f := averaged I.M I.P A L
    let s := sin (k*I.g)
    2*((1-u)*s+u*(s+I.g*cos (k*I.g))) * quadratic (W (f k) k)
      ((W (f (k+1)) k+W (f k) (k+1))/2) (W (f (k+1)) (k+1)) u ≤ allowance I (k+u) B := by
  intro f s
  let t := tailBern I.α I.γ I.g k
  let v := if k = 0 then B else t 0
  have h0 : profileBern I.M I.g I.P A L k 0 + v ≤ B := by
    dsimp [v]; split
    next h => simp [h,profileBern]
    next h => exact hb 0 (by decide) (by simp [h])
  have hc := cubic_cell (s0 := s) (s1 := s+I.g*cos (k*I.g)) (p0 := W (f k) k)
    (p1 := (W (f (k+1)) k+W (f k) (k+1))/2) (p2 := W (f (k+1)) (k+1))
    (t0 := v) (t1 := t 1) (t2 := t 2) (t3 := t 3) (B := B) hu h0
      (hb 1 (by decide) (by simp)) (hb 2 (by decide) (by simp)) (hb 3 (by decide) (by simp))
  have he : cubic v (t 1) (t 2) (t 3) u = tail I.α I.γ I.g (k+u) + exc (k+u)*(B-top I) := by
    rw [tail_cell _ _ _ k hu]
    change _ = cubic (t 0) (t 1) (t 2) (t 3) u + _
    by_cases h : k = 0
    · have hz : t 0 = top I := by norm_num [t,h,top,tailBern]
      rw [hz,show v = B by simp [v,h],exc,Nat.cast_eq_zero.mpr h,zero_add,max_eq_left (sub_nonneg.mpr hu.2)]
      unfold cubic; ring
    have hl : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [show v = t 0 by simp [v,h],exc,max_eq_right (by linarith [hu.1] : 1-(k+u:ℝ) ≤ 0)]; ring
  rw [he] at hc
  unfold allowance; linarith only [hc]

include D in
theorem legal {b l : ℕ} (hb : b ∈ Ico 1 m) (hl : 1 ≤ l) (hm : b+l ≤ m) :
    Good (angle n l) ∧ Good (angle n b) ∧ angle n l+angle n b ≤ π/2 := by
  have hb' := (mem_Ico.mp hb).1
  refine ⟨D.pos (by simp; omega),D.pos (by simp; omega),?_⟩
  have hh := (D.pos (show b+l ∈ Icc 1 m by simp; omega)).2.le
  rw [show angle n l+angle n b = angle n (b+l) by unfold angle; push_cast; ring]
  exact hh

theorem bill_nn {b : ℕ} (hb : b ∈ Ico 1 m) {f : ℕ → ℝ} (hf : ∀ l, 1 ≤ l → b+l ≤ m → 0 ≤ f l) :
    0 ≤ D.bill b f := by
  have hs := (D.pos (show b ∈ Icc 1 m by simp at hb ⊢; omega)).spos
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun l _ => mul_nonneg (matrix_nn I D.hq _ _) ?_
  unfold mask; split
  next h => exact hf _ h.1 h.2
  exact le_rfl

theorem sine_line {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hg : Good ((k+u)*I.g)) :
    sin ((k+u)*I.g) ≤ (1-u)*sin (k*I.g)+u*(sin (k*I.g)+I.g*cos (k*I.g)) := by
  have ht : k*I.g ≤ (k+u)*I.g := by nlinarith [I.gpos]
  have hh := concave_tangent (a := 0) (b := π) (fun t _ => hasDerivAt_sin t)
    (fun _ ha _ hb h => cos_le_cos_of_nonneg_of_le_pi ha.1 hb.2 h)
    ⟨mul_nonneg (Nat.cast_nonneg k) I.gpos.le,by linarith [hg.2,pi_pos]⟩
    ⟨hg.1.le,by linarith [hg.2,pi_pos]⟩
  linarith

theorem outer_bill {b : ℕ} (hy : (I.M:ℝ) ≤ b/D.q) (f : ℕ → ℝ) : D.bill b f = 0 := by
  have hn := I.h_order
  have hh := I.h_half
  have hp : (0:ℝ) < I.N0 := by exact_mod_cast (show 0 < I.N0 by omega)
  have hl : (80:ℝ) ≤ I.M := by exact_mod_cast (show 80 ≤ I.M by omega)
  have hu : (I.N0:ℝ) ≤ 2*I.M+1 := by exact_mod_cast (show I.N0 ≤ 2*I.M+1 by omega)
  have hz : 13/10 < angle n b := by
    rw [D.ang]; refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hy I.gpos.le)
    rw [I.h_grid,grid,mul_div_assoc',lt_div_iff₀ hp]
    nlinarith [pi_gt_three]
  unfold bill
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hp' : I.P i j = 0
  · rw [hp',zero_mul]
  apply mul_eq_zero_of_right
  by_contra hk
  have ha := (D.lag (kernel_support D.hq ((kernel_nonneg D.hq _ _ _ _).lt_of_ne (Ne.symm hk))).1).2
  exact hz.not_ge (ha.trans (I.h_support j i (by rwa [I.h_symm j i])).2.2.2.le)

theorem outer_allowance (I : ProfileInput) {A L : ℕ → ℕ → ℝ} {y B : ℝ} (hy : (I.M:ℝ) ≤ y)
    (hc : ∀ k < I.M, ∀ d < 4, ¬(k = 0 ∧ d = 0) →
      profileBern I.M I.g I.P A L k d + tailBern I.α I.γ I.g k d ≤ B) : 0 ≤ allowance I y B := by
  have hn := I.h_order
  have hh := I.h_half
  have hu : (80:ℝ) ≤ I.M := by exact_mod_cast (show 80 ≤ I.M by omega)
  have hz (j : ℕ) : I.P 0 j = 0 := by by_contra h; have := (I.h_support 0 j h).1; omega
  have hw : 0 ≤ W (averaged I.M I.P A L 0) 0 := le_trans (by simp [averaged,hz]) (le_max_left _ _)
  have he := hc 0 (by omega) 1 (by decide) (by simp)
  have hg := I.gpos
  have hα := I.h_alpha
  have hγ := I.h_gamma
  rw [allowance,exc,max_eq_right (by linarith : 1-y ≤ 0),tail,hinge,
    ite_eq_right (by linarith : ¬ y ≤ 1),ite_eq_right (by linarith : ¬ y ≤ 2),max_eq_right (by linarith : 2-y ≤ 0)]
  simp only [zero_pow (by decide : 3 ≠ 0),sub_zero,one_mul,zero_mul,mul_zero,add_zero]
  apply le_trans _ he
  norm_num [profileBern,tailBern]; positivity

set_option maxHeartbeats 900000 in
theorem tag_estimate {b : ℕ} (hb : b ∈ Ico 1 m) {f : ℕ → ℝ} {price : ℝ → ℝ → ℝ} {den B : ℝ}
    (ht : TagBound I.M I.g I.α I.γ I.P price den B)
    (hf : ∀ l, 1 ≤ l → b+l ≤ m → 0 ≤ f l ∧ (angle n l < 13/10 → f l ≤ price (angle n l) (angle n b)/den)) :
    D.bill b f ≤ allowance I (b/D.q) B := by
  obtain ⟨A,L,ha,hc⟩ := ht
  have hb' := (mem_Ico.mp hb).1
  have hm : b ∈ Icc 1 m := by simp at hb ⊢; omega
  have hg := D.pos hm
  have hn := D.node_bound b (mask m b f) A L
  have hn' : (∑ l ∈ Icc 0 m, matrix I D.q b l * mask m b f l) ≤
      ∑ i ∈ Icc 1 I.M, K D.q i (b/D.q)*averaged I.M I.P A L (b/D.q) i := by
    apply hn
    intro i j hp l hl
    obtain ⟨h1,h2⟩ := kernel_support D.hq ((kernel_nonneg D.hq _ _ _ _).lt_of_ne hl.symm)
    have hj := D.lag h2
    have he := ha i j hp _ hj
    rw [show angle n l/I.g = l/D.q by rw [D.ang,mul_div_cancel_right₀ _ I.gpos.ne']] at he
    refine ⟨he.1,fun _ => ?_⟩
    unfold mask; split
    next h =>
      exact ((hf _ h.1 h.2).2 (hj.2.trans_lt (I.h_support i j hp).2.2.2)).trans
        (he.2 _ ((min_le_left _ _).trans (D.lag h1).1) (D.legal hb h.1 h.2).2.2)
    exact he.1
  let y := (b:ℝ)/D.q
  let k := ⌊y⌋₊
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) D.qp.le
  rcases lt_or_ge y (I.M:ℝ) with hcell | hcell
  case inr => rw [D.outer_bill hcell]; exact outer_allowance I hcell hc
  have hk : k < I.M := Nat.floor_lt hy |>.mpr hcell
  have hk' : ⌊y⌋ = (k:ℤ) := (Int.natCast_floor_eq_floor hy).symm
  have hu : y-k ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hy),by dsimp [k]; linarith [Nat.lt_floor_add_one y]⟩
  have hh := hn'.trans (D.roof_bound A L hk' hu)
  have hz : 0 ≤ ∑ l ∈ Icc 0 m, matrix I D.q b l * mask m b f l := by
    refine sum_nonneg fun l _ => mul_nonneg (matrix_nn I D.hq _ _) ?_
    unfold mask; split
    next h => exact (hf l h.1 h.2).1
    exact le_rfl
  have he : angle n b = (k+(y-k))*I.g := by rw [add_sub_cancel,D.ang]
  have hs := sine_line (k := k) hu.1 (he ▸ hg : Good ((k+(y-k))*I.g))
  rw [← he] at hs
  have hd := bern_bound I A L hu (hc k hk)
  dsimp only at hd
  rw [add_sub_cancel] at hd
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) hh hz
    (mul_nonneg (by norm_num) (hg.spos.le.trans hs))).trans hd

theorem allowance_le {I : ProfileInput} {y B : ℝ} (hy : 0 ≤ y) (hb : B ≤ 1) :
    allowance I y B + tail I.α I.γ I.g y ≤ 1 := by
  obtain ⟨ha,hc⟩ := exc_bounds hy
  unfold allowance
  have ht : top I ≤ 1 := I.h_t0
  linarith [mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hc)]

theorem allowance_bridge (I : ProfileInput) {y u v B C x : ℝ} (hy : 0 ≤ y) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) (hx : x ∈ Set.Icc u v) (hb : bridge u v (max B C) ≤ 1) {N : ℝ → ℝ}
    (hN : ConvexOn ℝ (Set.Icc u v) N) (hn : 0 ≤ N u)
    (hl : N u/Phi u ≤ allowance I y B) (hr : N v/Phi v ≤ allowance I y C) :
    N x / Phi x + tail I.α I.γ I.g y ≤ 1 := by
  have hp := Phi_positive (show u ∈ Set.Ioo 0 1 from ⟨hu,huv.trans hv⟩)
  have hq := Phi_positive (show v ∈ Set.Ioo 0 1 from ⟨hu.trans huv,hv⟩)
  have hd := sub_nonneg.mpr (exc_bounds hy).2
  have hm : Monotone (allowance I y) := fun _ _ h => sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h hd) le_rfl) le_rfl
  have ha := hl.trans (hm (le_max_left B C))
  have hc := hr.trans (hm (le_max_right B C))
  let r := (x-u)/(v-u)
  have hw : r ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr huv.le),
    (div_le_one (sub_pos.mpr huv)).mpr (sub_le_sub hx.2 le_rfl)⟩
  have he := between N hu huv hv hw ((div_nonneg hn hp.le).trans ha) hN
    ((div_le_iff₀ hp).mp ha) ((div_le_iff₀ hq).mp hc)
  have := sub_pos.mpr huv
  rw [show (1-r)*u+r*v = x by dsimp [r]; field_simp; ring] at he
  have ht : top I ≤ 1 := I.h_t0
  have hz := mul_le_mul_of_nonneg_right (exc_tail I hy) (show 0 ≤ (v-u)^2/(8*u^2*Phi v) by positivity)
  unfold bridge at hb
  unfold allowance at he
  linarith only [he,hz,mul_le_mul_of_nonneg_left ht (exc_bounds hy).1,mul_le_mul_of_nonneg_left hb hd]

def rate (n b : ℕ) (x : ℝ) (l : ℕ) := F_cd (angle n l) (angle n b) x

include D in
theorem rate_nn {b : ℕ} (hb : b ∈ Ico 1 m) {x : ℝ} (hx : 0 < x) (l : ℕ) (hl : 1 ≤ l)
    (hm : b+l ≤ m) : 0 ≤ rate n b x l := by
  obtain ⟨hc,hd,he⟩ := D.legal hb hl hm
  exact (price_bounds hc (.inr hd) he hx.le).1

theorem bill_div (b : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    D.bill b (fun l => f l/p) = D.bill b f/p := by
  have hh (l : ℕ) : mask m b (fun l => f l/p) l = mask m b f l / p := by
    unfold mask; split <;> simp
  simp only [bill,hh,← mul_div_assoc,← sum_div]

theorem bill_convex {b : ℕ} (hb : b ∈ Ico 1 m) {u v : ℝ} (hu : 0 < u) :
    ConvexOn ℝ (Set.Icc u v) (fun x => D.bill b (rate n b x)) := by
  have hs := (D.pos (show b ∈ Icc 1 m by simp at hb ⊢; omega)).spos
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy r s hr ht he
  simp only [smul_eq_mul,bill]
  rw [mul_left_comm r,mul_left_comm s,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [mul_left_comm r,mul_left_comm s,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (matrix_nn I D.hq _ _)
  unfold mask; split
  next h =>
    obtain ⟨hc,hd,_⟩ := D.legal hb h.1 h.2
    exact (F_convex hc (.inr hd)).2 (show x ∈ Set.Ici 0 from hu.le.trans hx.1)
      (show y ∈ Set.Ici 0 from hu.le.trans hy.1) hr ht he
  simp

theorem tag_range (I : ProfileInput) {r : ℕ} (hr : r < I.T) : I.tag r ∈ Set.Ioo 0 1 := by
  have hm (a b : ℕ) (ha : a ≤ b) (hb : b < I.T) : I.tag a ≤ I.tag b := by
    induction b, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih => exact (ih (by omega)).trans (I.h_bridges b hb).1.le
  have hl := hm 0 r (Nat.zero_le _) hr
  have hu := hm r (I.T-1) (by omega) (by omega)
  rw [I.h_first] at hl; rw [I.h_last] at hu
  constructor <;> linarith

theorem ordinary_estimate {b : ℕ} (hb : b ∈ Ico 1 m) {r : ℕ} (hr : r < I.T) :
    D.bill b (rate n b (I.tag r))/Phi (I.tag r) ≤ allowance I (b/D.q) (I.B r) := by
  rw [← bill_div]
  refine D.tag_estimate hb (I.ordinary_tag r hr) fun l hl hm => ⟨?_,fun _ => le_rfl⟩
  exact div_nonneg (D.rate_nn hb (tag_range I hr).1 l hl hm) (Phi_positive (tag_range I hr)).le

theorem M_row {b : ℕ} (hb : b ∈ Ico 1 m) :
    (∑ l ∈ Icc 1 m, D.H b l*M_c (angle n l)) ≤ 1 := by
  have hy := div_nonneg (Nat.cast_nonneg (α := ℝ) b) D.qp.le
  refine (D.price_split hb (fun l => M_c (angle n l)) ?_).trans ?_
  · intro l hl _
    exact ⟨(D.pos hl).mpos.le,I.h_short_M _ (D.pos hl).1⟩
  refine (add_le_add_left (D.tag_estimate hb I.right_tag ?_) _).trans (allowance_le hy I.h_right)
  intro l hl hm
  exact ⟨(D.legal hb hl hm).1.mpos.le,fun _ => by simp⟩

theorem F_bill {b : ℕ} (hb : b ∈ Ico 1 m) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    D.bill b (rate n b x)/Phi x + tail I.α I.γ I.g (b/D.q) ≤ 1 := by
  have hy := div_nonneg (Nat.cast_nonneg (α := ℝ) b) D.qp.le
  have hp := Phi_positive hx
  have hn (l : ℕ) (hl : 1 ≤ l) (hm : b+l ≤ m) := div_nonneg (D.rate_nn hb hx.1 l hl hm) hp.le
  by_cases hl : x ≤ 7/10000
  · rw [← bill_div]
    refine (add_le_add_left (D.tag_estimate hb I.left_tag ?_) _).trans (allowance_le hy I.h_left)
    intro l hl' hm
    refine ⟨hn l hl' hm,fun _ => ?_⟩
    obtain ⟨hc,hd,hcd⟩ := D.legal hb hl' hm
    obtain ⟨_,h1,h2⟩ := price_bounds hc (.inr hd) hcd hx.1.le
    have hw := Phi_decreases hx.1 hl (by norm_num)
    have hv := Phi_positive (show (7/10000:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
    rw [div_le_div_iff₀ hp hv]
    exact mul_le_mul (h1.trans h2) hw hv.le (mul_nonneg hc.spos.le (sub_nonneg.mpr hc.2.le))
  by_cases hr : 995/1000 ≤ x
  · rw [← bill_div]
    refine (add_le_add_left (D.tag_estimate hb I.right_tag ?_) _).trans (allowance_le hy I.h_right)
    intro l hl' hm
    refine ⟨hn l hl' hm,fun ha => ?_⟩
    obtain ⟨hc,hd,hcd⟩ := D.legal hb hl' hm
    have he := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [pi_gt_three]) ha.le
    have hz := Good.cpos (show Good (13/10) from ⟨by norm_num,by linarith [pi_gt_three]⟩)
    rw [div_one,div_le_iff₀ hp]
    exact near_one hc (.inr hd) hcd hx.1 hx.2.le (by nlinarith [I.h_right_const])
  obtain ⟨r,hr',hx'⟩ := bracket (tag := I.tag) (last := I.T-1) (show I.tag 0 < x by rwa [I.h_first,← not_le])
    (show x ≤ I.tag (I.T-1) by rw [I.h_last]; linarith)
  have hs : r+1 < I.T := by omega
  have hu := (tag_range I (show r < I.T by omega)).1
  obtain ⟨h1,h2⟩ := I.h_bridges r hs
  exact allowance_bridge I hy hu h1 (tag_range I hs).2 hx' h2 (D.bill_convex hb hu)
    (D.bill_nn hb (D.rate_nn hb hu)) (D.ordinary_estimate hb (by omega)) (D.ordinary_estimate hb hs)

theorem F_row {b : ℕ} (hb : b ∈ Ico 1 m) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∑ l ∈ Icc 1 m, D.H b l * F_cd (angle n l) (angle n b) x) ≤ 1 * Phi x := by
  have hp := Phi_positive hx
  have hh := D.price_split hb (fun l => rate n b x l/Phi x) (by
    intro l hl hm
    obtain ⟨hc,hd,_⟩ := D.legal hb (mem_Icc.mp hl).1 hm
    exact ⟨div_nonneg (D.rate_nn hb hx.1 l (mem_Icc.mp hl).1 hm) hp.le,
      fun hs => (div_le_iff₀ hp).mpr (short_F I hc hd hs hx.1)⟩)
  rw [D.bill_div] at hh
  simp only [← mul_div_assoc,← sum_div] at hh
  exact (div_le_iff₀ hp).mp (hh.trans (D.F_bill hb hx))

end Frame

theorem profile_implies_row_criterion (I : ProfileInput) (n : ℕ) (ho : Odd n) (hn : I.N0 ≤ n) :
    ∃ p H : ℕ → ℕ → ℝ,
      SymmetricSplittingLaw n ((n-1)/2) p ∧
      RowMasses n ((n-1)/2) p H ∧ RowCriterion n H 1 := by
  let m := (n-1)/2
  have he : n = 2*m+1 := by obtain ⟨r,hr⟩ := ho; dsimp [m]; omega
  have hN := I.h_order
  have hq := scale_ge_one (show 4 ≤ I.N0 by omega) hn
  obtain ⟨u,hu,hr,hp,hh⟩ := construct_law he (matrix_nn I hq) (matrix_sym I _)
  have ha (k : ℕ) : angle n k = k / scale n I.N0 * I.g := by
    have ht : (0:ℝ) < I.N0 := by exact_mod_cast (show 0 < I.N0 by omega)
    have hv : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [angle,scale,I.h_grid,grid]; field_simp
  let D : Frame I n m := ⟨_,u,he,hq,rfl,ha,hu,hr⟩
  exact ⟨_,D.H,hp,hh,zero_lt_one,le_rfl,fun _ hb => ⟨D.M_row hb,fun _ hx => D.F_row hb hx⟩⟩

end Conjectures.Erdos.P1045.ProfileTheory
