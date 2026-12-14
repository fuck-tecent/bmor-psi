import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.WaveApprox
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong

/-! Approximation by a finite grid in reciprocal cofactor space. -/

open Finset
noncomputable section
namespace Slope.Data

variable {p : Data}

private lemma weak_bounds
    {w200000 w9000 w69000 w39999 w40001 w20075 w20080 w10923 w19923 w20000 w10080 : ℝ}
    (hp : p.OKBase w200000 w9000 w69000 w39999 w40001 w20075 w20080 w10923
      w19923 w20000 w10080) :
    w9000 ≤ (p.a : ℝ) ∧ w9000 ≤ (p.b : ℝ) ∧
    (∀ u ∈ p.U, w19923 ≤ (p.q u : ℝ)) ∧ (∀ y ∈ p.Y, w20000 ≤ (y : ℝ)) ∧
    ∀ s ∈ p.S, w10080 ≤ (s : ℝ) :=
  ⟨hp.a_lo.le, hp.b_lo.le, fun u hu => (hp.q_lo u hu).le,
    fun y hy => (hp.y_lo y hy).le, fun s hs => (hp.s_lo s hs).le⟩

private lemma cancel_factor {X a b : ℝ} (hx : 1 ≤ X) (h : X*a ≤ X*b) : a ≤ b :=
  le_of_mul_le_mul_left h (zero_lt_one.trans_le hx)

theorem bin_mem (hp : p.OK) {u : ℕ} (hu : u ∈ p.U) : p.bin u ∈ p.js := by
  have hx : 0 < p.X := by linarith only [hp.big]
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (hp.u_range u hu).1
  have hl : p.X^19923 ≤ (p.q u : ℝ) := (weak_bounds hp).2.2.1 u hu
  rw [q, Nat.cast_mul] at hl
  have hu₂ : p.X^10923 ≤ 2 * (u : ℝ) := by
    apply cancel_factor (X := p.X^9000) (one_le_pow₀ (by linarith only [hp.big]))
    calc
      _ = p.X^19923 := by rw [← pow_add]
      _ ≤ (p.a : ℝ) * u := hl
      _ ≤ 2 * p.X^9000 * u := mul_le_mul_of_nonneg_right hp.a_hi hu'.le
      _ = _ := by ring
  refine mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono ?_⟩
  rw [div_le_iff₀ hu']
  exact (mul_le_mul_of_nonneg_left hu₂ (pow_nonneg hx.le 210)).trans_eq (by ring)

private lemma osc_lip (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x-y| := by
  have hp : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul, one_mul]
    unfold e
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  have hn : ‖e y‖ = 1 := by simp [e, Complex.norm_exp]
  have hx : e (x-y) = Complex.exp (Complex.I * ((2 * Real.pi * (x-y) : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [hp, norm_mul, hn, mul_one, hx]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

private lemma osc_weighted {w : ℂ} {h : ℝ} (hw : ‖w‖ * |h| ≤ 1) (x y : ℝ) :
    ‖w * (e (h*x) - e (h*y))‖ ≤ 8 * |x-y| := by
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (osc_lip _ _) (norm_nonneg _)).trans
  rw [← mul_sub, abs_mul]
  calc
    _ = (‖w‖ * |h|) * (8*|x-y|) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hw

private lemma grid_error {a b y s t u M A d P Q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hd : a*u*d = b*y*M-A) (hM : 0 ≤ M) (hM' : M ≤ a*u) :
    |-d/(b*y*s*t) - A*⌊P*Q/u⌋₊/(b*y*a*s*t*P*Q)| ≤
      |A|/(b*y*a*s*t*P*Q) + 1/(s*t) := by
  let j : ℝ := ⌊P*Q/u⌋₊
  have hj : j ≤ P*Q/u := Nat.floor_le (by positivity)
  have hj' : P*Q/u < j+1 := Nat.lt_floor_add_one _
  have hd' : d = (b*y*M-A)/(a*u) := (eq_div_iff (by positivity)).mpr ((mul_comm d _).trans hd)
  have he : -d/(b*y*s*t) - A*j/(b*y*a*s*t*P*Q) =
      A/(b*y*a*s*t*P*Q) * (P*Q/u-j) - M/(a*u*(s*t)) := by
    rw [hd']
    field_simp
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < b*y*a*s*t*P*Q),
      abs_of_nonneg (sub_nonneg.mpr hj)]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hj'])
  · rw [abs_of_nonneg (by positivity : 0 ≤ M/(a*u*(s*t))),
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right hM' (by positivity)

private lemma slope_product (hp : p.OK) {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S) :
    p.X^20160 ≤ (s:ℝ)*t := by
  have hx : 0 < p.X := by linarith only [hp.big]
  have h := (weak_bounds hp).2.2.2.2
  rw [show 20160 = 10080 + 10080 from rfl, pow_add]
  exact mul_le_mul (h s hs) (h t ht) (by positivity) (by positivity)

private lemma wave_range (hp : p.OK) {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S)
    {h : ℤ} (hh : h ∈ freq ⌊p.X^180⌋₊) :
    ‖wave p.D (s*t) h‖ * |(h:ℝ)| ≤ 1 := by
  have hx : 1 ≤ p.X := by linarith only [hp.big]
  have hD : 0 < p.D := by
    have hc : (1:ℝ) ≤ p.D := (one_le_pow₀ hx).trans hp.D_lo
    exact_mod_cast hc
  have ha := abs_le.mpr (mem_Icc.mp (mem_erase.mp hh).2)
  have hb : |(h:ℝ)| ≤ p.X^180 := by
    apply le_trans _ (Nat.floor_le (by positivity))
    exact_mod_cast ha
  have h2 : 2 ≤ p.X^19980 :=
    le_trans (by linarith only [hp.big] : (2 : ℝ) ≤ p.X) (le_self_pow₀ hx (by decide))
  have ht' : 2 * |(h:ℝ)| ≤ (s:ℝ)*t := by
    apply le_trans _ (slope_product hp hs ht)
    rw [show 20160 = 19980 + 180 from rfl, pow_add]
    exact mul_le_mul h2 hb (abs_nonneg _) (by positivity)
  exact wave_h hD (Nat.mul_pos (hp.prime s hs).pos (hp.prime t ht).pos) h (by exact_mod_cast ht')

private lemma grid_price (hp : p.OK) {y s t : ℕ} (hy : y ∈ p.Y) (hs : s ∈ p.S)
    (ht : t ∈ p.S) :
    8 * (|(p.A:ℝ)| / ((p.b:ℝ)*y*p.a*s*t*p.X^210*p.X^10923) + 1/((s:ℝ)*t)) ≤
      1/p.X^290 := by
  have hx : 1 ≤ p.X := by linarith only [hp.big]
  have ha := hp.a_pos
  have hb := hp.b_pos
  have hy' := hp.y_pos y hy
  have hs' := (hp.prime s hs).pos
  have ht' := (hp.prime t ht).pos
  obtain ⟨h1,h2,_,h3,h4⟩ := weak_bounds hp
  have hden : p.X^69293 ≤ (p.b:ℝ)*y*p.a*s*t*p.X^210*p.X^10923 := by
    rw [show 69293 = 9000+20000+9000+10080+10080+210+10923 from rfl]
    simp only [pow_add]
    gcongr
    · exact h3 y hy
    · exact h4 s hs
    · exact h4 t ht
  have hA : |(p.A:ℝ)| / ((p.b:ℝ)*y*p.a*s*t*p.X^210*p.X^10923) ≤ 4/p.X^293 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right hp.A_hi (pow_nonneg (by positivity) 293))
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left hden (by norm_num)
  have hst : 1/((s:ℝ)*t) ≤ 1/p.X^293 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ hx (by decide : 293 ≤ 20160)).trans (slope_product hp hs ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add hA hst) (by norm_num : (0:ℝ) ≤ 8)).trans
  have h40 : 40 ≤ p.X^3 := le_trans (by linarith only [hp.big] : (40 : ℝ) ≤ p.X)
    (le_self_pow₀ hx (by decide))
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [show 293 = 3 + 290 from rfl, pow_add, show (8:ℝ) * (4+1) = 40 by norm_num]
  exact mul_le_mul_of_nonneg_right h40 (by positivity)

theorem smooth_approx (hp : p.OK) {u y s t : ℕ} (hu : u ∈ p.U) (hy : y ∈ p.ys u)
    (hs : s ∈ p.S) (ht : t ∈ p.S) (h : ℤ) (hh : h ∈ freq ⌊p.X^180⌋₊) :
    ‖wave p.D (s*t) h * (e (-(h:ℝ)*(p.d u y:ℝ)/((p.b:ℝ)*y*s*t)) -
      p.smooth (p.bin u) y s t h)‖ ≤ 1 / p.X^290 := by
  have hx : 1 ≤ p.X := by linarith only [hp.big]
  have hy' := (mem_filter.mp hy).1
  have hd : (p.a:ℝ)*u*(p.d u y:ℝ) = (p.b:ℝ)*y*p.m0 u y - p.A := by
    have hdu := d_mul hp hu hy
    rw [q, val] at hdu
    exact_mod_cast hdu
  have hm : (p.m0 u y : ℝ) ≤ (p.a:ℝ)*u := by
    have hm' := (m0_lt hp hu y).le
    rw [q] at hm'
    exact_mod_cast hm'
  have he := grid_error (Nat.cast_pos.mpr hp.a_pos) (Nat.cast_pos.mpr hp.b_pos)
    (Nat.cast_pos.mpr (hp.y_pos _ hy')) (Nat.cast_pos.mpr (hp.prime _ hs).pos)
    (Nat.cast_pos.mpr (hp.prime _ ht).pos) (Nat.cast_pos.mpr (hp.u_range _ hu).1)
    (one_le_pow₀ (n := 210) hx) (one_le_pow₀ (n := 10923) hx) hd (Nat.cast_nonneg _) hm
  rw [smooth, bin, neg_mul, ← mul_neg, mul_div_assoc,
    mul_assoc (h:ℝ) (p.A:ℝ), mul_div_assoc (h:ℝ)]
  exact (osc_weighted (wave_range hp hs ht hh) _ _).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans (grid_price hp hy' hs ht))

end Slope.Data
end
