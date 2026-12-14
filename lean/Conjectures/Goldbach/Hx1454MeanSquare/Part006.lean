import Conjectures.Goldbach.Hx1454MeanSquare.Part005

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.DampedArc -/
section
namespace HXMS19

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

end HXMS19

namespace HXMS19.Damped

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction AddCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def phase (X b : ℝ) : ℂ :=
  ((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I

theorem phase_re (X b : ℝ) : (phase X b).re = X⁻¹ := by
  simp [phase, Complex.mul_re, Complex.mul_im]

theorem phase_bound {X : ℝ} (hx : 0 < X) (b : ℝ) :
    ‖phase X b‖ ≤ X⁻¹ + 8 * |b| := by
  have h : ‖phase X b‖ ≤ X⁻¹ + 2 * Real.pi * |b| := by
    apply (norm_sub_le _ _).trans_eq
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos Real.pi_pos]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_d2]) (abs_nonneg _)))

private theorem bad_bound {X : ℝ} (hX : 1 ≤ X) {q : ℕ} [NeZero q] (hqx : (q : ℝ) ≤ X) :
    badMass q X ≤ (20 / Real.log 2) * Real.sqrt X := by
  let P := X ^ (1/4 : ℝ)
  have hx : 0 < X := by linarith
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hP : 1 ≤ P := Real.one_le_rpow hX (by norm_num)
  have hlogq := Real.log_le_log hq hqx
  have H := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/4)
  have hlogX : Real.log X ≤ 4 * P := by simpa only [P, div_div_eq_mul_div, div_one, mul_comm] using H
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlex : Real.log X + 1 ≤ 5 * P := by linarith
  have he : P^2 = Real.sqrt X := by
    unfold P
    rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
    norm_num
  apply (badMass_bound q hX).trans
  apply (mul_le_mul (div_le_div_of_nonneg_right (hlogq.trans hlogX) hl₂.le) hlex
    (by linarith [Real.log_nonneg hX]) (by positivity)).trans_eq
  rw [← he]
  ring

private theorem factor {X : ℝ} (hx : 0 < X) {z : ℂ} (hz : 0 < ‖z‖) (q : ℕ) :
    Real.sqrt q * (‖z‖ ^ (-(1/2) : ℝ) * (X * ‖z‖)) =
      Real.sqrt ((q : ℝ) * (X * ‖z‖)) * Real.sqrt X := by
  rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg q),
    Real.sqrt_mul hx.le]
  have hs := Real.sqrt_pos.mpr hz
  field_simp
  rw [Real.sq_sqrt hz.le, Real.sq_sqrt hx.le]
  ring

theorem exponential_arc (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (q a : ℕ) (b : ℝ), 1 ≤ X → 0 < q →
      a.Coprime q → (q : ℝ) ≤ X → ‖phase X b‖ ≤ 1 →
      ‖positiveFrequencySeries (mangoldtWeight X)
          ((b + arcCenter (q,a) : ℝ) : AddCircle (1 : ℝ)) - majorProfile X q b‖ ≤
        C * Real.sqrt ((q : ℝ) * (X * ‖phase X b‖)) * Real.sqrt X *
          X ^ (1/144 : ℝ) := by
  obtain ⟨C,hC,hprimitive⟩ := primitive_smoothedTwist_bound
  let A := 20 / Real.log 2
  have hA : 0 < A := by unfold A; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨2*A + C*300, by positivity, ?_⟩
  intro X q a b hX hq ha hqx hnorm
  have : NeZero q := ⟨hq.ne'⟩
  let z := phase X b
  let T := X * ‖z‖
  let U := ‖z‖ ^ (-(1/2) : ℝ) * T
  let L := Real.log ((q:ℝ)*(2+T)) + 2
  let V := X ^ (1/144 : ℝ)
  let W := Real.sqrt ((q : ℝ) * T) * Real.sqrt X
  have hx : 0 < X := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by positivity
  have hV : 1 ≤ V := Real.one_le_rpow hX (by norm_num)
  have hz : z.re = X⁻¹ := phase_re X b
  have hzpos : 0 < z.re := hz ▸ inv_pos.mpr hx
  have hzp := hzpos.trans_le (Complex.re_le_norm z)
  have ht : ‖z‖ / z.re = T := by rw [hz,div_inv_eq_mul,mul_comm]
  have hT : 1 ≤ T := ht ▸ (one_le_div hzpos).mpr (Complex.re_le_norm z)
  have htx : T ≤ X := mul_le_of_le_one_right hx.le hnorm
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (by linarith)
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith : 1≤2+T))
    unfold L; linarith
  have hlog : L ≤ 300 * V := by
    have hh : (q:ℝ)*(2+T) ≤ 3 * X^2 := by
      apply (mul_le_mul hqx (by linarith : 2+T ≤ 3*X) (by linarith) hx.le).trans_eq
      ring
    have hg := Real.log_le_log (by positivity : 0 < (q:ℝ)*(2+T)) hh
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity), Real.log_pow] at hg
    push_cast at hg
    have hp := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)
    change Real.log X ≤ V / (1/144) at hp
    unfold L
    linarith only [hg, hp, hV, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hw (n : ℕ) : ‖arcDampedWeight z n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hprim (d : ℕ) [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) :
      ‖sequenceTwist χ (arcDampedWeight z) - (if χ=1 then z⁻¹ else 0)‖ ≤ C*U*L := by
    have heq : sequenceTwist χ (arcDampedWeight z) = smoothedTwist χ z := by
      simp only [sequenceTwist,smoothedTwist,arcDampedWeight,mul_assoc]
    rw [heq]
    have hdl : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hdq : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
    have h := hprimitive d χ hp (hGRH d χ hp) z hzpos hnorm
    dsimp only at h
    rw [ht] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (mul_pos hdl (by linarith : 0<2+T))
      (mul_le_mul_of_nonneg_right hdq (by linarith))) (le_refl 2)) (mul_nonneg hC.le hU)
  have hs := additive_from_primitive q (rationalAdditivePhase q a)
    (norm_rationalAdditivePhase q a) hX _ hw z⁻¹ (C*U*L) (by positivity) hprim
  rw [rationalAdditive_principal q a ha] at hs
  rw [local_mangoldt_sum,majorProfile,div_eq_mul_inv _ (((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I)]
  apply hs.trans
  have hφ : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hφ1 : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hmass := bad_bound hX hqx
  have hb0 : 0 ≤ badMass q X := tsum_nonneg fun n => by
    split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hW : 0 ≤ W := by unfold W; positivity
  have hf : Real.sqrt q * U = W := factor hx hzp q
  have ht' : Real.sqrt q * Real.sqrt X ≤ W := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hqp.le hT)
  have hsmall : (1 + Real.sqrt q.totient) * badMass q X ≤ 2 * A * (W * V) := by
    calc
      _ ≤ 2 * Real.sqrt q * (A * Real.sqrt X) :=
        mul_le_mul (by linarith) hmass hb0 (by positivity)
      _ = 2 * A * (Real.sqrt q * Real.sqrt X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht'.trans (le_mul_of_one_le_right hW hV)) (by positivity)
  have hbig : Real.sqrt q.totient * (C * U * L) ≤ C * 300 * (W * V) := by
    calc
      _ = C * (Real.sqrt q.totient * U) * L := by ring
      _ ≤ C * W * (300 * V) := mul_le_mul
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hφ hU).trans_eq hf) hC.le)
        hlog hL (by positivity)
      _ = _ := by ring
  change _ ≤ (2*A + C*300) * Real.sqrt ((q:ℝ)*T) * Real.sqrt X * V
  calc
    _ ≤ 2 * A * (W * V) + C * 300 * (W * V) := by linarith only [hsmall,hbig]
    _ = _ := by unfold W; ring

end HXMS19.Damped
end

/- Goldbach19.DampedKernel -/
section
namespace HXMS19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def rate (X : ℝ) := Real.exp (-(X⁻¹))
noncomputable def geom (X : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (rate X : ℂ) * fourier 1 t)⁻¹

variable {X : ℝ}

theorem rate_pos (X : ℝ) : 0 < rate X := Real.exp_pos _

theorem rate_lt (hx : 0 < X) : rate X < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx))

theorem rate_pow (X : ℝ) (n : ℕ) : rate X ^ n = Real.exp (-(n:ℝ)/X) := by
  rw [rate, ← Real.exp_nat_mul]
  congr 1
  ring

theorem rate_gap (hX : 1 ≤ X) : 1 ≤ 2 * X * (1 - rate X) := by
  have hx : 0 < X := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp X⁻¹) (rate_pos X).le
  have ht : rate X * Real.exp X⁻¹ = 1 := by rw [rate, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [ht] at he
  have h := mul_le_mul_of_nonneg_right he hx.le
  have hi : X⁻¹ * X = 1 := inv_mul_cancel₀ hx.ne'
  have hr := rate_lt hx
  nlinarith only [h, congrArg (fun u => rate X * u) hi, mul_le_mul_of_nonneg_right hX
    (sub_nonneg.mpr hr.le)]

theorem geom_summable (hx : 0 < X) :
    Summable fun n : ℕ => ‖(rate X : ℂ) ^ n‖ := by
  simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rate_pos X)] using
    (summable_geometric_of_lt_one (rate_pos X).le (rate_lt hx))

private theorem geom_denom (_hx : 0 < X) (t : AddCircle (1 : ℝ)) :
    1 - rate X ≤ ‖1 - (rate X : ℂ) * fourier 1 t‖ := by
  simpa [abs_of_pos (rate_pos X)] using norm_sub_norm_le (1 : ℂ) ((rate X : ℂ) * fourier 1 t)

theorem geom_eq (hx : 0 < X) (t : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (fun n => (rate X : ℂ) ^ n) t = geom X t := by
  have h : ‖(rate X : ℂ) * fourier 1 t‖ < 1 := by
    simpa [abs_of_pos (rate_pos X)] using rate_lt hx
  rw [geom, ← tsum_geometric_of_norm_lt_one h, positiveFrequencySeries]
  apply tsum_congr
  intro n
  rw [mul_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem geom_size (hX : 1 ≤ X) (t : AddCircle (1 : ℝ)) :
    ‖geom X t‖ ≤ 2 * X := by
  have hx : 0 < X := by linarith
  rw [geom, norm_inv, ← one_div]
  apply (one_div_le_one_div_of_le (sub_pos.mpr (rate_lt hx)) (geom_denom hx t)).trans
  exact (div_le_iff₀ (sub_pos.mpr (rate_lt hx))).mpr (rate_gap hX)

theorem geom_decay (hX : 1 ≤ X) {s : ℝ} (hs : |s| ≤ 1/2) :
    ‖geom X (s : AddCircle (1 : ℝ))‖ ≤ 4 * X / (1 + X * |s|) := by
  let t := (s : AddCircle (1 : ℝ))
  let u := fourier 1 t
  let D := ‖1 - (rate X : ℂ) * u‖
  have hx : 0 < X := by linarith
  have hg : 1 - rate X ≤ D := geom_denom hx t
  have hr := rate_lt hx
  have hd : 0 < D := (sub_pos.mpr hr).trans_le hg
  have he : ‖u - (rate X : ℂ) * u‖ = 1 - rate X := by
    rw [show u - (rate X : ℂ) * u = ((1 - rate X : ℝ) : ℂ) * u by push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr)]
    simp [u]
  have htri := norm_sub_le_norm_sub_add_norm_sub u ((rate X : ℂ) * u) 1
  rw [he, norm_sub_rev ((rate X : ℂ) * u) (1 : ℂ)] at htri
  have hch : 4 * |s| ≤ ‖u - 1‖ := HXMS19.ExtendedModel.chord hs
  have hdist : |s| ≤ D := by
    change ‖u - 1‖ ≤ 1 - rate X + D at htri
    linarith
  rw [geom, norm_inv]
  change D⁻¹ ≤ _
  rw [← one_div, div_le_div_iff₀ hd (by positivity)]
  nlinarith only [rate_gap hX, mul_le_mul_of_nonneg_left hdist hx.le,
    mul_le_mul_of_nonneg_left hg hx.le, mul_pos hx hd]

theorem pole_error {z : ℂ} (hz : 0 < ‖z‖) (hm : ‖z‖ ≤ 1/2) :
    ‖(Complex.exp z - 1)⁻¹ - z⁻¹‖ ≤ 2 := by
  let w := Complex.exp z - 1
  have ht : ‖w - z‖ ≤ ‖z‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have he := norm_sub_norm_le z w
  rw [norm_sub_rev z w] at he
  have hw : ‖z‖ ≤ 2 * ‖w‖ := by nlinarith
  have hwp : 0 < ‖w‖ := by linarith
  have ei : w⁻¹ - z⁻¹ = (z-w)/(w*z) := by
    have hw0 := norm_pos_iff.mp hwp
    have hz0 := norm_pos_iff.mp hz
    field_simp
  change ‖w⁻¹ - z⁻¹‖ ≤ 2
  rw [ei, norm_div, norm_mul, norm_sub_rev z w, div_le_iff₀ (mul_pos hwp hz)]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hw hz.le]

theorem geom_phase (hx : 0 < X) (u : ℝ) :
    geom X (u : AddCircle (1 : ℝ)) - 1 = (Complex.exp (phase X u) - 1)⁻¹ := by
  let z := phase X u
  have hz : 0 < z.re := by unfold z; rw [phase_re]; positivity
  have hne : Complex.exp z ≠ 1 := by
    have h : 1 < ‖Complex.exp z‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr hz
    exact fun he => by rw [he,norm_one] at h; exact lt_irrefl _ h
  have he : (rate X : ℂ) * fourier 1 (u : AddCircle (1 : ℝ)) = (Complex.exp z)⁻¹ := by
    rw [rate, Complex.ofReal_exp, fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_neg]
    unfold z phase
    push_cast
    congr 1
    ring
  rw [geom, he]
  change (1 - (Complex.exp z)⁻¹)⁻¹ - 1 = (Complex.exp z - 1)⁻¹
  have h0 := Complex.exp_ne_zero z
  have h1 := sub_ne_zero.mpr hne
  rw [show (1 : ℂ) - (Complex.exp z)⁻¹ =
      (Complex.exp z - 1)/(Complex.exp z) by field_simp, inv_div]
  field_simp
  ring

end HXMS19.Damped
end

/- Goldbach19.DampedShift -/
section
namespace HXMS19.Damped

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def amplitude (q : ℕ) : ℂ :=
  ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)

noncomputable def error (X : ℝ) (i : ℕ × ℕ) (b : ℝ) (s : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (mangoldtWeight X) (s + ((b + arcCenter i : ℝ) : AddCircle (1 : ℝ))) -
    amplitude i.1 * (geom X (s + (b : AddCircle (1 : ℝ))) - 1)

variable {X b s : ℝ} {i : ℕ × ℕ}

theorem amplitude_le {q : ℕ} (hq : 0 < q) : ‖amplitude q‖ ≤ 1 := by
  rw [amplitude, norm_div, Complex.norm_natCast]
  have hφ : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_le_one (by linarith)).mpr ((norm_moebius_le _).trans hφ)

private theorem crude (hX : 1 ≤ X) (t : AddCircle (1 : ℝ)) :
    ‖positiveFrequencySeries (mangoldtWeight X) t‖ ≤ 300 * X * X ^ (1/144 : ℝ) := by
  let r := rate X
  let V := X ^ (1/144 : ℝ)
  have hx : 0 < X := by linarith
  have hr : 0 < r := rate_pos X
  have hr' : r < 1 := rate_lt hx
  have hV : 1 ≤ V := Real.one_le_rpow hX (by norm_num)
  have hlog : Real.log X ≤ 144 * V := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)
    change Real.log X ≤ V / (1/144) at h
    linarith
  have hseq : HasSum (fun n : ℕ => Real.log X * r ^ n + (n : ℝ) * r ^ n / X)
      (Real.log X * (1-r)⁻¹ + r / (1-r)^2 / X) :=
    ((hasSum_geometric_of_lt_one hr.le hr').mul_left _).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one
        (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hr])).div_const X)
  have hh (n : ℕ) : ‖mangoldtWeight X n‖ ≤ Real.log X * r ^ n + (n : ℝ) * r ^ n / X := by
    have hΛ : vonMangoldt n ≤ Real.log X + (n : ℝ)/X := by
      by_cases hn : n = 0
      · rw [hn,ArithmeticFunction.map_zero]
        exact add_nonneg (Real.log_nonneg hX) (by positivity)
      have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hl := Real.log_le_sub_one_of_pos (div_pos hnp hx)
      rw [Real.log_div hnp.ne' hx.ne'] at hl
      linarith only [hl, vonMangoldt_le_log (n := n)]
    rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, ← rate_pow,
      abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (pow_nonneg hr.le _))]
    apply (mul_le_mul_of_nonneg_right hΛ (pow_nonneg hr.le _)).trans_eq
    unfold r
    ring
  have hs : Summable fun n => ‖mangoldtWeight X n * fourier (n : ℤ) t‖ := by
    simpa using mangoldtWeight_summable hX
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  apply ((mangoldtWeight_summable hX).tsum_le_tsum hh hseq.summable).trans
  rw [hseq.tsum_eq]
  have hinv : (1-r)⁻¹ ≤ 2 * X :=
    by rw [← one_div]; exact (div_le_iff₀ (sub_pos.mpr hr')).mpr (rate_gap hX)
  have h2 : r / (1-r)^2 / X ≤ 4 * X := by
    rw [div_eq_mul_inv r, ← inv_pow]
    apply (div_le_iff₀ hx).mpr
    apply (mul_le_of_le_one_left (sq_nonneg _) hr'.le).trans
    apply (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq
    ring
  have h1 := mul_le_mul hlog hinv (by positivity) (by positivity)
  change _ ≤ 300 * X * V
  linarith only [h1, h2, hx, mul_le_mul_of_nonneg_left hV hx.le]

private theorem small_scale (hX : 4096 ≤ X) (hi : 0 < i.1)
    (hq : (i.1 : ℝ) ≤ X ^ (1/3 : ℝ)) (hb : (i.1 : ℝ)*|b| ≤ X ^ (-2/3 : ℝ))
    (hs : |s| ≤ 1/64) :
    ‖phase X (s+b)‖ ≤ 1/2 ∧
    Real.sqrt ((i.1 : ℝ) * (X * ‖phase X (s+b)‖)) * Real.sqrt X ≤
      4 * X ^ (2/3 : ℝ) * Real.sqrt (1 + X * |s|) := by
  have hx : 0 < X := by linarith
  have hi' : 1 ≤ (i.1 : ℝ) := by exact_mod_cast hi
  have hb' : |b| ≤ 1/64 := by
    apply (le_mul_of_one_le_left (abs_nonneg b) hi').trans
    apply hb.trans
    have h : (4096 : ℝ) ^ (-2/3 : ℝ) ≤ 1 / 64 := by
      rw [show (4096 : ℝ) = 16 ^ 3 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)]
      norm_num
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hX (by norm_num)).trans h
  have hn := phase_bound hx (s+b)
  constructor
  · have hinv : X⁻¹ ≤ 1 / 4096 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hX
    linarith only [hn, hinv, hs, hb', abs_add_le s b]
  have hxq : X * X ^ (-2/3 : ℝ) = X ^ (1/3 : ℝ) := by
    calc
      _ = X ^ (1 : ℝ) * X ^ (-2/3 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have ht : (i.1 : ℝ) * (X * ‖phase X (s+b)‖) ≤
      16 * X ^ (1/3 : ℝ) * (1 + X * |s|) := by
    have h1 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (i.1 : ℝ) * X by positivity)
    have h2 := mul_le_mul_of_nonneg_left (abs_add_le s b)
      (show 0 ≤ (i.1 : ℝ) * X by positivity)
    have h3 := (mul_le_mul_of_nonneg_left hb hx.le).trans_eq hxq
    have h4 := mul_le_mul_of_nonneg_right hq (show 0 ≤ X * |s| by positivity)
    have h5 : (i.1 : ℝ) * X * X⁻¹ = i.1 := by field_simp
    nlinarith only [h1,h2,h3,h4,h5,hq,
      (by positivity : 0 ≤ X ^ (1/3 : ℝ) * (X * |s|))]
  apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg X)).trans_eq
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 16 * X ^ (1/3 : ℝ)),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  have hf : Real.sqrt (X ^ (1/3 : ℝ)) * Real.sqrt X = X ^ (2/3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    norm_num
  rw [← hf, show Real.sqrt 16 = 4 by norm_num]
  ring

theorem shifted (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (i : ℕ × ℕ) (b s : ℝ), 4096 ≤ X → 0 < i.1 →
      i.2.Coprime i.1 → (i.1 : ℝ) ≤ X ^ (1/3 : ℝ) → (i.1 : ℝ) * |b| ≤ X ^ (-2/3 : ℝ) →
      ‖error X i b (s : AddCircle (1 : ℝ))‖ ≤
        C * X ^ (2/3 : ℝ) * X ^ (1/144 : ℝ) * Real.sqrt (1 + X * |s|) := by
  obtain ⟨C,hC,h⟩ := exponential_arc hg
  refine ⟨4*C + 2500, by positivity, ?_⟩
  intro X i b s hX hi ha hq hb
  let V := X ^ (1/144 : ℝ)
  let U := X ^ (2/3 : ℝ)
  let W := Real.sqrt (1 + X * |s|)
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hV : 1 ≤ V := Real.one_le_rpow hx' (by norm_num)
  have hU : 1 ≤ U := Real.one_le_rpow hx' (by norm_num)
  have hW : 1 ≤ W := Real.one_le_sqrt.mpr (by simp [mul_nonneg hx.le (abs_nonneg s)])
  have hp : 1 ≤ U * V * W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU hV) hW
  change _ ≤ (4*C + 2500) * U * V * W
  rw [error, ← AddCircle.coe_add, ← AddCircle.coe_add, ← add_assoc]
  by_cases hs : |s| ≤ 1/64
  · obtain ⟨hn,hs'⟩ := small_scale hX hi hq hb hs
    have hq' : (i.1 : ℝ) ≤ X := hq.trans ((Real.rpow_le_rpow_of_exponent_le hx'
      (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one X))
    have hz : 0 < ‖phase X (s+b)‖ := by
      apply lt_of_lt_of_le _ (Complex.re_le_norm _)
      rw [phase_re]
      positivity
    have h1 := h X i.1 i.2 (s+b) hx' hi ha hq' (by linarith)
    have h2 : ‖majorProfile X i.1 (s+b) -
        amplitude i.1 * (geom X ((s+b : ℝ) : AddCircle (1 : ℝ)) - 1)‖ ≤ 2 := by
      rw [norm_sub_rev, geom_phase hx]
      change ‖amplitude i.1 * _ - amplitude i.1 / phase X (s+b)‖ ≤ _
      rw [div_eq_mul_inv, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (amplitude_le hi)).trans (pole_error hz hn)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (majorProfile X i.1 (s+b)) _).trans
    apply (add_le_add h1 h2).trans
    change _ ≤ 4 * U * W at hs'
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hC.le)
      (show 0 ≤ V by linarith)
    dsimp only [V] at h3 hp ⊢
    linarith only [h3,hp]
  have hnorm : ‖geom X ((s+b : ℝ) : AddCircle (1 : ℝ)) - 1‖ ≤ 2 * X + 1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    exact add_le_add (geom_size hx' _) le_rfl
  have hs' : Real.sqrt X ≤ 8 * W := by
    have ht : X ≤ 64 * (1 + X * |s|) := by
      linarith only [mul_le_mul_of_nonneg_left (not_le.mp hs).le hx.le]
    apply (Real.sqrt_le_sqrt ht).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64), show Real.sqrt 64 = 8 by norm_num]
  have hX' : X ≤ U * Real.sqrt X := by
    unfold U
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    exact (Real.rpow_one X).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num))
  have ht : X * V ≤ U * (8 * W) * V :=
    mul_le_mul_of_nonneg_right (hX'.trans (mul_le_mul_of_nonneg_left hs' (by linarith))) (by linarith)
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (crude hx' _) ((mul_le_of_le_one_left (norm_nonneg _) (amplitude_le hi)).trans hnorm)).trans
  have hpos := mul_nonneg hC.le (show 0 ≤ U * V * W by linarith)
  have hXV := mul_le_mul_of_nonneg_left hV hx.le
  dsimp only [V] at ht hp hpos hXV ⊢
  linarith only [ht,hpos,hXV,hx',hp]

end HXMS19.Damped
end

/- Goldbach19.DampedEnergy -/
section
namespace HXMS19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X A : ℝ}

private theorem log_integral (hx : 0 < X) :
    (∫ s : ℝ in -(1/2)..(1/2), (X * |s| + 1)⁻¹) =
      2 * (X⁻¹ * Real.log (X * (1/2) + 1)) := by
  let f (s : ℝ) := (X * |s| + 1)⁻¹
  have hf : Continuous f := by
    have hcont : Continuous (fun s : ℝ => X * |s| + 1) :=
      (continuous_const.mul continuous_id.abs).add continuous_const
    exact hcont.inv₀ (fun s => by dsimp; positivity)
  have he : (∫ s in -(1/2)..0, f s) = ∫ s in (0:ℝ)..(1/2), f s := by
    simpa only [neg_zero,f,abs_neg] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) f).symm
  have hp : (∫ s in (0:ℝ)..(1/2), f s) = ∫ s : ℝ in 0..(1/2), (X * s + 1)⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact fun x h => by simp only [f,abs_of_nonneg h.1]
  change (∫ s in -(1/2)..(1/2), f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ))
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), he, ← two_mul, hp]
  have hz : (0:ℝ) ∉ Set.uIcc (X * 0 + 1) (X * (1/2) + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    simp
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hx.ne' 1, integral_inv hz]
  simp

theorem weighted_integral (hX : 4096 ≤ X) {F : AddCircle (1:ℝ) → ℂ}
    (h : ∀ s : ℝ, ‖F (s : AddCircle (1:ℝ))‖ ≤ A * Real.sqrt (1 + X * |s|)) :
    (∫ t, ‖F t * geom X t‖ ^ 2 ∂haarAddCircle) ≤ 4608 * A^2 * X * X ^ (1/144 : ℝ) := by
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  let g (s : ℝ) := 16 * A^2 * X^2 * (X * |s| + 1)⁻¹
  have hg : Continuous g := by
    apply continuous_const.mul
    have hcont : Continuous (fun s : ℝ => X * |s| + 1) :=
      (continuous_const.mul continuous_id.abs).add continuous_const
    exact hcont.inv₀ (fun s => by dsimp; positivity)
  have hm (s : ℝ) (hs : |s| ≤ 1/2) :
      ‖F (s : AddCircle (1:ℝ)) * geom X (s : AddCircle (1:ℝ))‖^2 ≤ g s := by
    rw [norm_mul]
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (h s) (geom_decay hx' hs) (norm_nonneg _) ((norm_nonneg _).trans (h s))) 2).trans_eq
    unfold g
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), add_comm (X*|s|)]
    have hp : 0 < 1 + X * |s| := by positivity
    field_simp
    ring
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 (-(1/2)),
    show (-(1/2):ℝ) + 1 = 1/2 by norm_num]
  apply le_trans (b := ∫ s in -(1/2)..(1/2), g s)
  · rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hm s (abs_le.mpr ⟨hs.1.le,hs.2⟩)
  unfold g
  rw [intervalIntegral.integral_const_mul, log_integral hx]
  have hlog : Real.log (X * (1/2) + 1) ≤ 144 * X ^ (1/144 : ℝ) := by
    apply (Real.log_le_log (by positivity) (show X * (1/2) + 1 ≤ X by linarith)).trans
    linarith only [Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)]
  calc
    _ = 32 * A^2 * X * Real.log (X * (1/2) + 1) := by field_simp; ring
    _ ≤ 32 * A^2 * X * (144 * X ^ (1/144 : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

end HXMS19.Damped
end

/- Goldbach19.DampedPrefix -/
section
namespace HXMS19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def damp (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (rate X : ℂ) ^ n * a n

variable {a : ℕ → ℂ} {X : ℝ}

theorem prefix_coeff (hx : 0 < X) (ha : Summable (fun n => ‖damp X a n‖)) (m : ℕ) :
    fourierCoeff (fun t => positiveFrequencySeries (damp X a) t * geom X t) (m : ℤ) =
      (rate X : ℂ) ^ m * ∑ j ∈ range (m+1), a j := by
  let g (n : ℕ) := (rate X : ℂ) ^ n
  let c (n : ℕ) := ∑ j ∈ range (n+1), damp X a j * g (n-j)
  have hg : Summable (fun n => ‖g n‖) := geom_summable hx
  have hc : Summable (fun n => ‖c n‖) := summable_norm_sum_mul_range_of_summable_norm ha hg
  have he : (fun t => positiveFrequencySeries (damp X a) t * geom X t) =
      positiveFrequencySeries c := by
    funext t
    rw [← geom_eq hx]
    let v (n : ℕ) := damp X a n * fourier (n:ℤ) t
    let w (n : ℕ) := g n * fourier (n:ℤ) t
    have hv : Summable (fun n => ‖v n‖) := by simpa [v] using ha
    have hw : Summable (fun n => ‖w n‖) := by simpa [w] using hg
    change (∑' n, v n) * (∑' n, w n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hv hw]
    apply tsum_congr
    intro n
    dsimp only [c,positiveFrequencySeries]
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have H : (j:ℤ) + (↑(n-j):ℤ) = n := by have := mem_range.mp hj; omega
    rw [← H, fourier_add]
    dsimp only [v,w]
    ring
  rw [he, series_coefficient_nat hc, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : (rate X : ℂ) ^ m = (rate X : ℂ) ^ j * (rate X : ℂ) ^ (m-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hh]
  unfold damp g
  ring

theorem prefix_energy (hx : 0 < X) (ha : Summable (fun n => ‖damp X a n‖))
    (N : ℕ) (hN : (N : ℝ) ≤ 4*X) :
    (∑ m ∈ range N, ‖∑ j ∈ range (m+1), a j‖^2) ≤
      Real.exp 4 ^ 2 * ∫ t, ‖positiveFrequencySeries (damp X a) t * geom X t‖^2 ∂haarAddCircle := by
  let F := fun t => positiveFrequencySeries (damp X a) t * geom X t
  have hg : Continuous (geom X) := by
    rw [← funext (geom_eq hx)]
    exact series_continuous (geom_summable hx)
  have hf : MemLp F 2 haarAddCircle :=
    ((series_continuous ha).mul hg).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (nat_fourier_bessel (range N) F hf) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have hm' : (m:ℝ) ≤ 4*X := (show (m:ℝ) ≤ N by exact_mod_cast (mem_range.mp hm).le).trans hN
  have he : 1 ≤ Real.exp 4 * rate X ^ m := by
    rw [rate_pow, ← Real.exp_add, Real.one_le_exp_iff, neg_div]
    linarith only [(div_le_iff₀ hx).mpr hm']
  unfold F
  rw [prefix_coeff hx ha, ← mul_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rate_pos X), ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) he) 2

end HXMS19.Damped
end
