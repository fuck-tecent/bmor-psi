import Conjectures.Goldbach.Anon01Shift.Fourier
import Conjectures.Goldbach.Weil1948KloostermanSumSquareRootBound

noncomputable section
open Complex
namespace DeltaShift

def invLift (r : ℕ) (v : ℤ) : ℤ := (((v : ZMod r)⁻¹).val : ℤ)

lemma invLift_eq {r : ℕ} [Fact r.Prime] (v : ℤ) :
    (invLift r v : ZMod r) = (v : ZMod r)⁻¹ := by
  simp [invLift]

lemma dual_det {r m : ℕ} (hr : r.Prime) {d : ℤ} (hd : ¬ (r:ℤ) ∣ d)
    (hm : 1 ≤ m) (hm' : m < r) :
    ∃ b : ℤ, invLift r (-d) * invLift r m * (-(d*m)) - b * r = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let a := invLift r (-d) * invLift r m
  have xd : (d:ZMod r) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d r).mp hd
  have xm : ((m:ℤ):ZMod r) ≠ 0 := by
    intro h
    have hdiv : r ∣ m := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp h)
    exact (not_le_of_gt hm') (Nat.le_of_dvd hm hdiv)
  have hdv : (r:ℤ) ∣ a * (-(d*m)) - 1 := by
    unfold a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_mul, invLift_eq, invLift_eq, Int.cast_neg, Int.cast_neg, Int.cast_mul]
    rw [← neg_mul, mul_mul_mul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr xd),
      inv_mul_cancel₀ xm, one_mul, sub_self]
  obtain ⟨b,hb⟩ := hdv
  refine ⟨b,?_⟩
  unfold a at hb
  linarith

theorem transform {r : ℕ} (hr : 0 < r) {u a b : ℤ} (hdet : a * (-u) - b * r = 1)
    {R : ℝ} (hR : 0 < R) :
    DeltaProof.D (point r u (1/R) (by positivity)) =
      ((R / (r:ℝ) : ℝ) : ℂ)^12 *
        DeltaProof.D (point r a (R / (r:ℝ)^2) (by positivity)) := by
  let z := point r u (1/R) (by positivity)
  let w := point r a (R / (r:ℝ)^2) (by positivity)
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hR0 : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd : (a:ℂ) * (-(u:ℂ)) - b * (r:ℂ) = 1 := by exact_mod_cast hdet
  have den : ((r:ℤ):ℂ) * (z:ℂ) + ((-u:ℤ):ℂ) = (r:ℂ) / R * I := by
    change ((r:ℤ):ℂ) * ((u:ℂ)/r + ((1/R:ℝ):ℂ)*I) + ((-u:ℤ):ℂ) = _
    push_cast
    field_simp
    ring
  have hw : (w : ℂ) = (a*(z:ℂ)+b)/(((r:ℤ):ℂ)*(z:ℂ)+((-u:ℤ):ℂ)) := by
    rw [den, eq_div_iff (mul_ne_zero (div_ne_zero hr0 hR0) I_ne_zero)]
    change ((a:ℂ)/r + ((R/(r:ℝ)^2 : ℝ):ℂ)*I) * _ =
      (a:ℂ)*((u:ℂ)/r+((1/R:ℝ):ℂ)*I)+b
    push_cast
    field_simp
    linear_combination (R:ℂ) * hd + (R:ℂ) * Complex.I_sq
  have htr := DeltaProof.transD a b r (-u) hdet z w hw
  rw [den] at htr
  change DeltaProof.D z = _ * DeltaProof.D w
  rw [htr, ← mul_assoc, ← mul_pow, Complex.ofReal_div, Complex.ofReal_natCast,
    ← mul_assoc, div_mul_div_cancel₀ hr0, div_self hR0, one_mul,
    show 12 = 4*3 by decide, pow_mul, I_pow_four, one_pow, one_mul]

end DeltaShift
end

noncomputable section
open Finset Complex
namespace DeltaShift

lemma kloosterman {r : ℕ} {H : ℤ} (hr : r.Prime) (hn : ¬ (r:ℤ) ∣ H) (b : ℤ) :
    ‖∑ m ∈ Icc 1 (r-1), phase r (-H*m + b*invLift r m)‖ ≤ 2 * Real.sqrt r := by
  have h := Conjectures.Goldbach.Weil1948KloostermanSumSquareRootBound r hr (-H) b
    (fun he => hn (dvd_neg.mp he.1))
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun m _ => ?_))) h
  rw [phase, mul_comm]
  simp only [invLift, Int.cast_natCast, Int.cast_add, Int.cast_mul]

def dualProduct (N r : ℕ) (b : ℕ → ℂ) (H a d : ℤ) (m : ℕ) : ℂ :=
  phase r (-H*m) * polynomial N b r (a*invLift r m) * polynomial N b r (d*invLift r m)

theorem dual_sum_le {r : ℕ} {H : ℤ} (hr : r.Prime) (hn : ¬ (r:ℤ) ∣ H)
    (N : ℕ) (b : ℕ → ℂ) (a d : ℤ) :
    ‖∑ m ∈ Icc 1 (r-1), dualProduct N r b H a d m‖ ≤
      2 * Real.sqrt r * (∑ n ∈ Icc 1 N, ‖b n‖)^2 := by
  let e (u v m : ℕ) := phase r (-H*m + (a*u+d*v)*invLift r m)
  have hex (m : ℕ) : dualProduct N r b H a d m =
      ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, b u * b v * e u v m := by
    rw [dualProduct, polynomial, polynomial, mul_sum _ _ (phase r (-H*m)), sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold e
    rw [show -H*(m:ℤ) + (a*u+d*v)*invLift r m =
      -H*(m:ℤ) + a*invLift r m*u + d*invLift r m*v by ring, phase_add, phase_add]
    ring
  simp_rw [hex]
  rw [sum_comm, sq, sum_mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [sum_comm, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [← mul_sum, norm_mul, norm_mul, mul_comm (2 * Real.sqrt r)]
  exact mul_le_mul_of_nonneg_left (kloosterman hr hn (a*u+d*v)) (by positivity)

lemma average_bound {r : ℕ} (hr : 0 < r) (f g : ℕ → ℂ) {A B E : ℝ}
    (h0 : ‖f 0‖ ≤ A) (hb : ‖∑ m ∈ Icc 1 (r-1), g m‖ ≤ B)
    (he : 0 ≤ E) (hdiff : ∀ m : ℕ, 1 ≤ m → m < r → ‖f m - g m‖ ≤ E) :
    ‖average r f‖ ≤ A/r + B/r + E := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hs : Ico 1 r = Icc 1 (r-1) := by ext m; rw [mem_Ico,mem_Icc]; omega
  have hfg : ∑ m ∈ range r, f m = (f 0 + ∑ m ∈ Icc 1 (r-1), g m) +
      ∑ m ∈ Icc 1 (r-1), (f m - g m) := by
    rw [← sum_range_add_sum_Ico f (show 1 ≤ r from hr), hs, sum_range_one,
      sum_sub_distrib]
    abel
  have herr : ‖∑ m ∈ Icc 1 (r-1), (f m - g m)‖ ≤ (r:ℝ) * E := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans ?_)
    · intro m hm
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      exact hdiff m h1 (by omega)
    · rw [nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he
  rw [average, norm_div, Complex.norm_natCast, hfg, div_le_iff₀ hr0, add_mul, add_mul,
    div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hr0.ne', mul_comm E]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h0 hb)) herr)

end DeltaShift
end

noncomputable section
open Finset Complex Filter
namespace DeltaShift

lemma damped_mass {C y : ℝ} (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → ‖DeltaProof.t n‖ ≤ C * (n:ℝ)^6) (hy : 0 < y) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖damped y n‖ ≤ C * (N:ℝ)^7 := by
  refine (sum_le_card_nsmul _ _ (C * (N:ℝ)^6) ?_).trans ?_
  · intro n hn
    exact (damped_le h hy n (mem_Icc.mp hn).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (mem_Icc.mp hn).2) _) hC.le)
  · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

def scale (R : ℝ) (r : ℕ) : ℂ := ((R/(r:ℝ) : ℝ) : ℂ)^12

lemma polynomial_dual {r m : ℕ} {R : ℝ} {N M : ℕ}
    (hR : 0 < R) (hr : r.Prime) {d : ℤ} (hd : ¬ (r:ℤ) ∣ d)
    (hm : 1 ≤ m) (hm' : m < r)
    (htr : ∀ u : ℤ, ‖DeltaProof.D (point r u (1/R) (by positivity)) -
      polynomial N (damped (1/R)) r u‖ ≤ 1)
    (htr' : ∀ u : ℤ, ∀ hy : 0 < R/(r:ℝ)^2,
      ‖DeltaProof.D (point r u (R/(r:ℝ)^2) hy) -
        polynomial M (damped (R/(r:ℝ)^2)) r u‖ ≤ 1) :
    ‖polynomial N (damped (1/R)) r (d*m) -
      scale R r * polynomial M (damped (R/(r:ℝ)^2)) r (invLift r (-d)*invLift r m)‖ ≤
        1 + ‖scale R r‖ := by
  have hpos := hr.pos
  have hy : 0 < R/(r:ℝ)^2 := by positivity
  obtain ⟨b, hb⟩ := dual_det hr hd hm hm'
  have h1 := htr (d*m)
  rw [norm_sub_rev] at h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 ?_)
  rw [transform hpos hb hR]
  change ‖scale R r * _ - scale R r * _‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (htr' _ hy)

lemma product_error {x y u v e : ℂ} {A B : ℝ} (he : ‖e‖ = 1)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hxu : ‖x-u‖ ≤ B) (hyv : ‖y-v‖ ≤ B) :
    ‖e*x*y-e*u*v‖ ≤ (2*A+B)*B := by
  have hu := (norm_le_norm_sub_add u x).trans (add_le_add
    (show ‖u-x‖ ≤ B by rwa [norm_sub_rev]) hx)
  rw [show e*x*y-e*u*v=e*((x-u)*y+u*(y-v)) by ring, norm_mul, he, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hxu hy (norm_nonneg _) ((norm_nonneg _).trans hxu))
    (mul_le_mul hu hyv (norm_nonneg _) ((norm_nonneg _).trans hu))).trans ?_
  exact le_of_eq (by ring)

theorem modular_average {r : ℕ} {H : ℤ} {N M p q : ℕ} {R A S U : ℝ}
    (hr : r.Prime) (hn : ¬ (r:ℤ) ∣ H) (hp : 0 < p) (hq : 0 < q)
    (hp' : p < r) (hq' : q < r) (hR : 0 < R)
    (htr : ∀ u : ℤ, ‖DeltaProof.D (point r u (1/R) (by positivity)) -
      polynomial N (damped (1/R)) r u‖ ≤ 1)
    (htr' : ∀ u : ℤ, ∀ hy : 0 < R/(r:ℝ)^2,
      ‖DeltaProof.D (point r u (R/(r:ℝ)^2) hy) -
        polynomial M (damped (R/(r:ℝ)^2)) r u‖ ≤ 1)
    (hpoly : ∀ u : ℤ, ‖polynomial N (damped (1/R)) r u‖ ≤ A)
    (hs : ‖scale R r‖ ≤ S)
    (hmass : ∑ n ∈ Icc 1 M, ‖damped (R/(r:ℝ)^2) n‖ ≤ U) :
    ‖average r (sample (damped (1/R)) N p q H r)‖ ≤
      A^2/r + S^2*(2*Real.sqrt r*U^2)/r + (2*A+(1+S))*(1+S) := by
  let b := damped (R/(r:ℝ)^2)
  let a := invLift r (- (q:ℤ))
  let d := invLift r (- -(p:ℤ))
  let g := fun m => scale R r ^ 2 * dualProduct M r b H a d m
  have ha := (norm_nonneg _).trans (hpoly 0)
  have hs0 := (norm_nonneg _).trans hs
  refine average_bound hr.pos _ g ?_ ?_ (by positivity) ?_
  · rw [sample, norm_mul, norm_mul, phase_norm, one_mul, sq]
    exact mul_le_mul (hpoly _) (hpoly _) (norm_nonneg _) ha
  · unfold g
    rw [← mul_sum, norm_mul, norm_pow]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs 2) ?_ (norm_nonneg _) (sq_nonneg _)
    refine (dual_sum_le hr hn M b a d).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass 2) (by positivity)
  · intro m hm hm'
    have hdq : ¬ (r:ℤ) ∣ (q:ℤ) :=
      mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt hq hq')
    have hdp : ¬ (r:ℤ) ∣ -(p:ℤ) :=
      mt dvd_neg.mp (mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt hp hp'))
    have hq1 := (polynomial_dual hR hr hdq hm hm' htr htr').trans (add_le_add le_rfl hs)
    have hp1 := (polynomial_dual hR hr hdp hm hm' htr htr').trans (add_le_add le_rfl hs)
    have he := product_error (phase_norm r (-H*m)) (hpoly _) (hpoly _) hq1 hp1
    unfold sample g dualProduct b a d
    convert he using 2
    ring

end DeltaShift
end

noncomputable section
open Finset Complex Filter
namespace DeltaShift

set_option maxRecDepth 8192 in
lemma dual_parameters {x r : ℝ} (hx : 1 ≤ x) (hl : x^254 ≤ r) (hu : r ≤ x^257) :
    1 / x^14 ≤ x^500 / r^2 ∧ (x^500 / r)^12 ≤ x^2952 := by
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    refine (pow_le_pow_left₀ hr.le hu 2).trans ?_
    rw [← pow_mul]
  · have hs : x^500/r ≤ x^246 := by
      rw [div_le_iff₀ hr]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
      rw [← pow_add]
    refine (pow_le_pow_left₀ (by positivity) hs 12).trans ?_
    rw [← pow_mul]

set_option maxRecDepth 8192 in
lemma budget_zero {x r C : ℝ} (hx : 1 ≤ x) (hl : x^254 ≤ r) :
    (C * x^3000)^2/r ≤ C^2 * x^5996 := by
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  rw [div_le_iff₀ hr, mul_pow, ← pow_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ hx (by decide)

set_option maxRecDepth 8192 in
lemma budget_dual {x r D : ℝ} (hx : 1 ≤ x) (hl : x^254 ≤ r) :
    (x^2952)^2 * (2*Real.sqrt r*(D*x^105)^2)/r ≤ 2*D^2 * x^5996 := by
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  have hs : x^127 ≤ Real.sqrt r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hr.le, ← pow_mul]
    exact hl
  have hm : x^(2952*2+105*2) ≤ x^5996 * Real.sqrt r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [← pow_add]
    exact pow_le_pow_right₀ hx (by decide)
  rw [div_le_iff₀ hr]
  calc
    _ = 2 * D^2 * x^(2952*2+105*2) * Real.sqrt r := by
      rw [pow_add, pow_mul, pow_mul x 105, mul_pow]
      ring
    _ ≤ 2 * D^2 * (x^5996 * Real.sqrt r) * Real.sqrt r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_assoc _ (Real.sqrt r), ← sq, Real.sq_sqrt hr.le]

set_option maxRecDepth 8192 in
lemma budget_error {x C : ℝ} (hx : 1 ≤ x) (hC : 0 < C) :
    (2*(C*x^3000)+(1+x^2952))*(1+x^2952) ≤ (2*C+2)*2 * x^5996 := by
  have hx0 : 0 < x := by linarith
  have he : 1+x^2952 ≤ 2*x^2952 := by
    rw [two_mul]; exact add_le_add (one_le_pow₀ hx) le_rfl
  have he' : 2*(C*x^3000)+(1+x^2952) ≤ (2*C+2)*x^3000 := by
    rw [add_mul, ← mul_assoc]
    exact add_le_add le_rfl (he.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)))
  refine (mul_le_mul he' he (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem sample_average : ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℕ in atTop, ∀ p q : ℕ,
    0 < p → p ≤ T → 0 < q → q ≤ T → ∀ H : ℤ, ∀ r : ℕ,
    r.Prime → T^254 < r → r ≤ T^257 → ¬ (r:ℤ) ∣ H →
    ‖average r (sample (damped (1/(T:ℝ)^500)) (T^501) p q H r)‖ ≤ B * (T:ℝ)^5996 := by
  obtain ⟨C,hC,hpoly⟩ := polynomial_uniform
  obtain ⟨D,hD,hraw⟩ := raw_growth
  refine ⟨C^2+2*D^2+(2*C+2)*2, by positivity, ?_⟩
  filter_upwards [hpoly, truncate 500, truncate 14, eventually_ge_atTop 1] with
    T hpoly htr htr' ht p q hp hp' hq hq' H r hr hl hu hn
  have hx : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have hx0 : 0 < (T:ℝ) := by linarith
  have hl' : (T:ℝ)^254 ≤ (r:ℝ) := by exact_mod_cast hl.le
  have hu' : (r:ℝ) ≤ (T:ℝ)^257 := by exact_mod_cast hu
  obtain ⟨hy,hs⟩ := dual_parameters hx hl' hu'
  have hY : 0 < (T:ℝ)^500/(r:ℝ)^2 := lt_of_lt_of_le (by positivity) hy
  have hr' : T < r := lt_of_le_of_lt (Nat.le_self_pow (by decide : 254 ≠ 0) T) hl
  have hscale : ‖scale ((T:ℝ)^500) r‖ ≤ (T:ℝ)^2952 := by
    rw [scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact hs
  have hmass := damped_mass hD hraw hY (T^15)
  rw [Nat.cast_pow, ← pow_mul] at hmass
  have hyp := modular_average (N := T^501) hr hn hp hq (lt_of_le_of_lt hp' hr')
    (lt_of_le_of_lt hq' hr') (by positivity : 0 < (T:ℝ)^500)
    (fun u => htr r u _ (by positivity) le_rfl)
    (fun u hy' => htr' r u _ hy' hy) (hpoly r) hscale hmass
  refine hyp.trans ?_
  rw [add_mul (C^2+2*D^2),add_mul (C^2)]
  exact add_le_add (add_le_add (budget_zero hx hl') (budget_dual hx hl')) (budget_error hx hC)

set_option maxRecDepth 8192 in
lemma coeff_size {p q T : ℕ} {H : ℤ} (hp : p ≤ T) (hq : q ≤ T) (hh : H.natAbs ≤ 2*T^502) :
    (q+p)*T^501 + H.natAbs ≤ 4*T^502 := by
  have h : q+p ≤ 2*T := by omega
  have h' := Nat.mul_le_mul_right (T^501) h
  rw [Nat.mul_assoc, ← pow_succ'] at h'
  refine (Nat.add_le_add h' hh).trans ?_
  rw [← Nat.add_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem smooth_convolution : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∀ p q : ℕ,
    0 < p → p ≤ T → 0 < q → q ≤ T → ∀ H : ℤ, H ≠ 0 → H.natAbs ≤ 2*T^502 →
    ‖coeff (damped (1/(T:ℝ)^500)) (T^501) p q H 0‖ ≤ K * (T:ℝ)^5996 := by
  obtain ⟨B,hB,havg⟩ := sample_average
  obtain ⟨C,hC,hpoly⟩ := polynomial_uniform
  refine ⟨B+3*C^2,by positivity,?_⟩
  filter_upwards [havg,hpoly,eventually_ge_atTop 4000] with
    T hb hc ht p q hp hp' hq hq' H hn hh
  have hx : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hsize := coeff_size hp' hq' hh
  have hh' : H.natAbs ≤ 4*T^502 := hh.trans (Nat.mul_le_mul_right _ (by decide))
  refine (extract (c := coeff (damped (1/(T:ℝ)^500)) (T^501) p q H)
    (A := (C*(T:ℝ)^3000)^2) (B := B*(T:ℝ)^5996) ht hn hh' (sq_nonneg _) ?_ ?_).trans ?_
  · intro r m hr
    rw [coeff_eval _ hsize]
    exact sample_norm (fun r u _ => hc r u) p q H hr m
  · intro r hr hl hu hd
    have he := funext (coeff_eval (damped (1/(T:ℝ)^500)) hsize r)
    rw [he]
    exact hb p q hp hp' hq hq' H r hr hl hu hd
  · rw [add_mul]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul, ← mul_assoc, mul_assoc (3*C^2),
      ← pow_add]

end DeltaShift
end
