import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ThetaFunc

/-!
# Mellin representation of `thetaK` and exponential vertical bound for `L_k`

Uses the exact theta functional equation `thetaK_inv` to prove:
1. `4 * π^(-(s + 2k)) * Γ(s + 2k) * L_k(s) = ∫_{1}^∞ thetaK k t * (t^(s + 2k - 1) + t^(1 - s + 2k - 1)) dt`
   for all `k ≥ 1` and `0 < s.re`.
2. `‖L_k(σ + i v)‖ ≤ 2048 * (2*k + 8)^4 * exp(π * |v|)` uniformly for `k ≥ 1` and `1/2 ≤ σ ≤ 4`.
-/

open Complex Real Set Filter Topology MeasureTheory

namespace GouQuadPrimes

/-- Helper: for any nonzero lattice point `z ∈ ℤ × ℤ`, `1 ≤ z.1^2 + z.2^2`. -/
lemma lat_sq_ge_one {z : ℤ × ℤ} (hz : z ≠ (0, 0)) : (1 : ℝ) ≤ ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
  have h1 : (1 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 := by
    by_cases h1 : z.1 = 0
    · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
      have : 1 ≤ z.2 ∨ z.2 ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    · have : 1 ≤ z.1 ∨ z.1 ≤ -1 := by omega
      rcases this with h | h <;> nlinarith [sq_nonneg z.2]
  exact_mod_cast h1

lemma lat_sq_nonneg (z : ℤ × ℤ) : (0 : ℝ) ≤ ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
  exact_mod_cast (show (0 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)

/-- Helper: integrability of `t^(σ - 1) * exp(-c * t)` on `(0, ∞)` for `c > 0, σ > 0`. -/
lemma integrableOn_Ioi_rpow_mul_exp {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-c * t)) (Set.Ioi 0) volume := by
  have hcomp : IntegrableOn (fun u : ℝ => ‖((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((σ : ℂ) - 1)‖)
      (Set.Ioi 0) volume :=
    (Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)).norm
  have hmul : IntegrableOn (fun t : ℝ => ‖((Real.exp (-(c * t)) : ℝ) : ℂ) * ((c * t : ℝ) : ℂ) ^ ((σ : ℂ) - 1)‖)
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => ‖((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((σ : ℂ) - 1)‖) 0 hc).mpr
      (by simpa [mul_zero] using hcomp)
  refine (hmul.const_mul (c ^ (1 - σ))).mono' ((by fun_prop : Measurable _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hct : 0 < c * t := mul_pos hc ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  have heq : c ^ (1 - σ) * ‖((Real.exp (-(c * t)) : ℝ) : ℂ) * ((c * t : ℝ) : ℂ) ^ ((σ : ℂ) - 1)‖ =
      t ^ (σ - 1) * Real.exp (-c * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hct]
    have hre : ((σ : ℂ) - 1).re = σ - 1 := by simp
    rw [hre, Real.mul_rpow hc.le ht.le, show -(c * t) = -c * t by ring]
    calc
      c ^ (1 - σ) * (Real.exp (-c * t) * (c ^ (σ - 1) * t ^ (σ - 1)))
        = (c ^ (1 - σ) * c ^ (σ - 1)) * (t ^ (σ - 1) * Real.exp (-c * t)) := by ring
      _ = t ^ (σ - 1) * Real.exp (-c * t) := by
          rw [← Real.rpow_add hc, show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [heq]

/-- Mellin transform of `exp(-c * t)` for `c > 0` and `Re s > 0`. -/
lemma mellin_cexp_neg_mul {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ))) s = (c : ℂ) ^ (-s) * Complex.Gamma s := by
  have h1 := mellin_comp_mul_left (fun u : ℝ => Complex.exp (-(u : ℂ))) s hc
  have h2 : (fun t : ℝ => Complex.exp (-((c * t : ℝ) : ℂ))) =
      fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) := by
    ext t; push_cast; ring_nf
  rw [h2] at h1
  rw [h1, smul_eq_mul]
  refine congrArg ((c : ℂ) ^ (-s) * ·) ?_
  rw [Complex.Gamma_eq_integral hs]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Real-valued Gamma integral for `exp(-c * t)`. -/
lemma integral_Ioi_rpow_rexp_neg_mul {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-c * t) = c ^ (-σ) * Real.Gamma σ := by
  have h := mellin_cexp_neg_mul hc (s := (σ : ℂ)) (by simpa using hσ)
  have hcast : mellin (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ))) (σ : ℂ) =
      Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-c * t)) := by
    unfold mellin
    rw [← Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_rpow_mul_exp hc hσ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [Complex.ofReal_cpow ht.le]
    push_cast; ring_nf
  rw [hcast, Complex.ofRealCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hc.le,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Norm of `lat z` squared equals `z.1^2 + z.2^2`. -/
lemma norm_lat_sq (z : ℤ × ℤ) : ‖lat z‖ ^ 2 = ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [lat, sq]

lemma norm_lat_pow_four_mul (k : ℕ) (z : ℤ × ℤ) :
    ‖(lat z) ^ (4 * k)‖ = ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) := by
  rw [norm_pow, show 4 * k = 2 * (2 * k) by ring, pow_mul, norm_lat_sq]

/-- Lattice norm sum over `ℤ × ℤ \ {(0, 0)}` bounded by `4 * (1 + 1 / (σ - 1))^2`. -/
lemma summable_lat_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun z : ℤ × ℤ =>
      if z = (0, 0) then (0 : ℝ) else ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-σ)) := by
  let e : GaussianInt ≃ ℤ × ℤ :=
    { toFun := fun g => (g.re, g.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.summable_iff e]
  have hQ1 := summable_Q1_rpow_neg hσ
  have hprod : Summable (fun p : Fin 4 × Q1 => ((p.2.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
    have : Summable (fun p : Σ _ : Fin 4, Q1 => ((p.2.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) :=
      (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
        ⟨fun _ => hQ1, (hasSum_fintype _).summable⟩
    exact (Equiv.summable_iff (Equiv.sigmaEquivProd (Fin 4) Q1)).mp this
  have hnz : Summable (fun z : { g : GaussianInt // g ≠ 0 } =>
      ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
    rw [← Equiv.summable_iff q1Equiv]
    refine hprod.congr fun ⟨j, w⟩ => ?_
    have hunit : IsUnit (rotI ^ (j : ℕ)) := isUnit_rotI.pow _
    have hnm : (rotI ^ (j : ℕ) * w.1).norm = w.1.norm := by
      rw [Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp hunit, one_mul]
    simp only [Function.comp_apply, q1Equiv, Equiv.coe_fn_mk, hnm]
  have hg : Summable (fun g : GaussianInt =>
      if g = 0 then (0 : ℝ) else ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
    have hind : (fun g : GaussianInt => if g = 0 then (0 : ℝ) else ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)) =
        Set.indicator { g : GaussianInt | g ≠ 0 } (fun g => ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
      ext g; by_cases h : g = 0 <;> simp [Set.indicator, h]
    rw [hind, ← summable_subtype_iff_indicator]
    exact hnz
  refine hg.congr fun g => ?_
  by_cases hg0 : g = 0
  · subst hg0; simp [e]
  · have hp0 : e g ≠ (0, 0) := by
      intro h; apply hg0; ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    simp only [Function.comp_apply, hg0, hp0, ↓reduceIte]
    change (((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)) = ((g.re ^ 2 + g.im ^ 2 : ℤ) : ℝ) ^ (-σ)
    congr 1
    rw [← Int.cast_natCast (R := ℝ), GaussianInt.abs_natCast_norm, norm_gaussian_eq]

lemma tsum_lat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' z : ℤ × ℤ, if z = (0, 0) then (0 : ℝ) else ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-σ)) ≤
      4 * (1 + 1 / (σ - 1)) ^ 2 := by
  let e : GaussianInt ≃ ℤ × ℤ :=
    { toFun := fun g => (g.re, g.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.tsum_eq e]
  have heq : (∑' g : GaussianInt,
      if e g = (0, 0) then (0 : ℝ) else (((e g).1 ^ 2 + (e g).2 ^ 2 : ℤ) : ℝ) ^ (-σ)) =
      ∑' g : GaussianInt, if g = 0 then (0 : ℝ) else ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ) := by
    refine tsum_congr fun g => ?_
    by_cases hg0 : g = 0
    · subst hg0; simp [e]
    · have hp0 : e g ≠ (0, 0) := by
        intro h; apply hg0; ext
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      simp only [hg0, hp0, ↓reduceIte]
      change ((g.re ^ 2 + g.im ^ 2 : ℤ) : ℝ) ^ (-σ) = ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)
      congr 1
      rw [← Int.cast_natCast (R := ℝ), GaussianInt.abs_natCast_norm, norm_gaussian_eq]
  rw [heq]
  have hsub : (∑' g : GaussianInt, if g = 0 then (0 : ℝ) else ((g.norm.natAbs : ℕ) : ℝ) ^ (-σ)) =
      ∑' z : { g : GaussianInt // g ≠ 0 }, ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := { g : GaussianInt | g ≠ 0 })]
    · refine tsum_congr fun z => ?_
      have hz : z.1 ≠ 0 := z.2
      simp only [hz, ↓reduceIte]
    · intro g hg; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hg ⊢
      intro h0; exact hg (by simp [h0])
  rw [hsub, ← Equiv.tsum_eq q1Equiv]
  have hconst : ∀ p : Fin 4 × Q1,
      (((q1Equiv p).1.norm.natAbs : ℕ) : ℝ) ^ (-σ) = ((p.2.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) := by
    rintro ⟨j, w⟩
    have hunit : IsUnit (rotI ^ (j : ℕ)) := isUnit_rotI.pow _
    have hnm : (rotI ^ (j : ℕ) * w.1).norm = w.1.norm := by
      rw [Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp hunit, one_mul]
    simp only [q1Equiv, Equiv.coe_fn_mk, hnm]
  simp_rw [hconst]
  rw [← Equiv.tsum_eq (Equiv.sigmaEquivProd (Fin 4) Q1)]
  have hQ1 := summable_Q1_rpow_neg hσ
  have hsig : Summable (fun p : Σ _ : Fin 4, Q1 => ((p.2.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) :=
    (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ => hQ1, (hasSum_fintype _).summable⟩
  simp only [Equiv.sigmaEquivProd_apply]
  rw [hsig.tsum_sigma]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  gcongr
  exact tsum_Q1_rpow_neg_le hσ

/-- Upper bound for `‖thetaK k t‖` by the positive real lattice sum. -/
lemma summable_thetaK_norm {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    Summable (fun z : ℤ × ℤ =>
      ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))) := by
  have hdom := (summable_2d_gaussian (half_pos ht) 0).mul_left
    (((4 * (k : ℝ)) / (Real.pi * t)) ^ (2 * k))
  refine Summable.of_nonneg_of_le (fun z => by
      refine mul_nonneg (pow_nonneg ?_ _) (Real.exp_pos _).le
      exact_mod_cast (show (0 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)) (fun z => ?_) hdom
  set r : ℝ := ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)
  have hr : 0 ≤ r := lat_sq_nonneg z
  have hr_eq : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = r := by dsimp [r]; push_cast; ring
  rw [hr_eq, zero_mul, add_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set a : ℝ := Real.pi * t / (4 * (k : ℝ))
  have ha : 0 < a := by positivity
  have h1 : a * r ≤ Real.exp (a * r) := by linarith [Real.add_one_le_exp (a * r)]
  have hpow : (a * r) ^ (2 * k) ≤ Real.exp (a * r) ^ (2 * k) :=
    pow_le_pow_left₀ (mul_nonneg ha.le hr) h1 (2 * k)
  rw [← Real.exp_nat_mul, mul_pow] at hpow
  have hexp_eq : ((2 * k : ℕ) : ℝ) * (a * r) = Real.pi * (t / 2) * r := by
    dsimp [a]; push_cast; field_simp [hk_pos.ne']; ring
  rw [hexp_eq] at hpow
  have hinv_a : a⁻¹ = (4 * (k : ℝ)) / (Real.pi * t) := by dsimp [a]; rw [inv_div]
  have hr_le : r ^ (2 * k) * Real.exp (-Real.pi * (t / 2) * r) ≤
      ((4 * (k : ℝ)) / (Real.pi * t)) ^ (2 * k) := by
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-Real.pi * (t / 2) * r)).le
    have hcan : Real.exp (Real.pi * (t / 2) * r) * Real.exp (-Real.pi * (t / 2) * r) = 1 := by
      rw [← Real.exp_add]; simp [show Real.pi * (t / 2) * r + -Real.pi * (t / 2) * r = 0 by ring]
    rw [hcan, mul_assoc] at hmul
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (pow_nonneg ha.le (2 * k)))
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul, mul_one, ← inv_pow, hinv_a] at hdiv
    exact hdiv
  have hsplit : Real.exp (-Real.pi * t * r) =
      Real.exp (-Real.pi * (t / 2) * r) * Real.exp (-Real.pi * (t / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le

lemma norm_thetaK_le {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    ‖thetaK k t‖ ≤ ∑' z : ℤ × ℤ,
      ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) := by
  have hterm : ∀ z : ℤ × ℤ,
      ‖(lat z) ^ (4 * k) * Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ))‖ =
      ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) := by
    intro z
    rw [norm_mul, norm_lat_pow_four_mul, Complex.norm_exp]
    have hre : (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)).re =
        -Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]
  have hsum_norm : Summable (fun z : ℤ × ℤ =>
      ‖(lat z) ^ (4 * k) * Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ))‖) := by
    simpa only [hterm] using summable_thetaK_norm hk ht
  calc
    ‖thetaK k t‖ ≤ ∑' z : ℤ × ℤ,
        ‖(lat z) ^ (4 * k) * Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ))‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ = _ := tsum_congr hterm

/-- Exponential decay of `thetaK k t` for `t ≥ 1`. -/
lemma norm_thetaK_le_exp_of_one_le {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖thetaK k t‖ ≤ C * Real.exp (-Real.pi * t / 2) := by
  let S₀ := ∑' z : ℤ × ℤ,
    ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
      Real.exp (-Real.pi * (1 / 2) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))
  refine ⟨S₀ + 1, by
    have : 0 ≤ S₀ := tsum_nonneg fun z => mul_nonneg
      (pow_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)) _)
      (Real.exp_pos _).le
    linarith, fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsum_half := summable_thetaK_norm hk (by norm_num : (0 : ℝ) < 1 / 2)
  have hle_term : ∀ z : ℤ × ℤ,
      ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) ≤
      Real.exp (-Real.pi * t / 2) *
        (((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
          Real.exp (-Real.pi * (1 / 2) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))) := by
    intro z
    by_cases hz : z = (0, 0)
    · subst hz
      have h2k : 2 * k ≠ 0 := by omega
      simp [zero_pow h2k]
    · have hr1 : (1 : ℝ) ≤ ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := lat_sq_ge_one hz
      have hexp_le : Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) ≤
          Real.exp (-Real.pi * t / 2) *
            Real.exp (-Real.pi * (1 / 2) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htr : t + ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ≤ 2 * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by nlinarith
        nlinarith [Real.pi_pos]
      calc
        ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
            Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))
          ≤ ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
              (Real.exp (-Real.pi * t / 2) *
                Real.exp (-Real.pi * (1 / 2) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by linarith) _)
        _ = _ := by ring
  calc
    ‖thetaK k t‖ ≤ ∑' z : ℤ × ℤ,
        ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
          Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) := norm_thetaK_le hk htpos
    _ ≤ ∑' z : ℤ × ℤ, Real.exp (-Real.pi * t / 2) *
        (((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
          Real.exp (-Real.pi * (1 / 2) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))) :=
        (summable_thetaK_norm hk htpos).tsum_le_tsum hle_term (hsum_half.mul_left _)
    _ = Real.exp (-Real.pi * t / 2) * S₀ := tsum_mul_left
    _ ≤ (S₀ + 1) * Real.exp (-Real.pi * t / 2) := by
        nlinarith [Real.exp_pos (-Real.pi * t / 2)]

lemma continuousOn_thetaK {k : ℕ} (hk : 0 < k) :
    ContinuousOn (thetaK k) (Set.Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  set ε := t₀ / 2
  have hε : 0 < ε := half_pos ht₀_pos
  have hcont : ContinuousOn (thetaK k) (Set.Ioi ε) := by
    refine continuousOn_tsum (u := fun z : ℤ × ℤ =>
        ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
          Real.exp (-Real.pi * ε * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)))
      (fun z => (by fun_prop : Continuous _).continuousOn)
      (summable_thetaK_norm hk hε) (fun z t ht => ?_)
    rw [norm_mul, norm_lat_pow_four_mul, Complex.norm_exp]
    have hre : (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)).re =
        -Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (pow_nonneg (lat_sq_nonneg z) _)
    have hr : (0 : ℝ) ≤ ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := lat_sq_nonneg z
    have hlt : ε < t := ht
    have h1 : ε * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ≤ t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_right hlt.le hr
    nlinarith [Real.pi_pos]
  exact (hcont.continuousAt (Ioi_mem_nhds (by dsimp [ε]; linarith))).continuousWithinAt

/-- Mellin transform of `thetaK k` equals `4 * π^(-(s + 2k)) * Γ(s + 2k) * L_k(s)` for `Re s > 1`. -/
lemma mellin_thetaK_of_one_lt_re {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (thetaK k) (s + (2 * k : ℂ)) =
      4 * (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * Complex.Gamma (s + (2 * k : ℂ)) * L k s := by
  have hs2k : 0 < (s + (2 * k : ℂ)).re := by
    have : (s + (2 * k : ℂ)).re = s.re + 2 * (k : ℝ) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold mellin
  have hterm_eq : ∀ t : ℝ, (t : ℂ) ^ (s + (2 * k : ℂ) - 1) • thetaK k t =
      ∑' z : ℤ × ℤ, (lat z) ^ (4 * k) *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
          Complex.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))) := by
    intro t
    unfold thetaK
    rw [smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    have hexp : -(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) =
        -(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ) := by push_cast; ring
    rw [hexp]; ring
  simp_rw [hterm_eq]
  have hfin : (∑' z : ℤ × ℤ, ∫⁻ t in Set.Ioi (0 : ℝ),
      ‖(lat z) ^ (4 * k) *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
          Complex.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ)))‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ z : ℤ × ℤ,
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ‖(lat z) ^ (4 * k) *
            ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
              Complex.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ)))‖ₑ) =
        ENNReal.ofReal (if z = (0, 0) then 0 else
          Real.pi ^ (-(s.re + 2 * (k : ℝ))) * Real.Gamma (s.re + 2 * (k : ℝ)) *
            ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-s.re)) := by
      intro z
      by_cases hz : z = (0, 0)
      · subst hz
        have h4k : 4 * k ≠ 0 := by omega
        simp [lat, zero_pow h4k]
      · simp only [hz, ↓reduceIte]
        set r : ℝ := ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)
        have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (lat_sq_ge_one hz)
        have hpir : 0 < Real.pi * r := mul_pos Real.pi_pos hr_pos
        have hσ_pos : 0 < s.re + 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hnorm_fun : ∀ t ∈ Set.Ioi (0 : ℝ),
            ‖(lat z) ^ (4 * k) *
              ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
                Complex.exp (-(Real.pi * r : ℂ) * (t : ℂ)))‖ =
            r ^ (2 * k) * (t ^ ((s.re + 2 * (k : ℝ)) - 1) * Real.exp (-(Real.pi * r) * t)) := by
          intro t ht
          have ht_pos : 0 < t := ht
          rw [norm_mul, norm_mul, norm_lat_pow_four_mul, Complex.norm_exp,
            Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          have h1 : (s + (2 * k : ℂ) - 1).re = (s.re + 2 * (k : ℝ)) - 1 := by simp
          have h2 : (-(Real.pi * r : ℂ) * (t : ℂ)).re = -(Real.pi * r) * t := by
            have : (Real.pi * r : ℂ) = ((Real.pi * r : ℝ) : ℂ) := by push_cast; rfl
            rw [this]; simp [Complex.mul_re]
          rw [h1, h2]
        have hint_r : IntegrableOn (fun t : ℝ => t ^ ((s.re + 2 * (k : ℝ)) - 1) * Real.exp (-(Real.pi * r) * t))
            (Set.Ioi 0) volume := integrableOn_Ioi_rpow_mul_exp hpir hσ_pos
        have hlint_eq : (∫⁻ t in Set.Ioi (0 : ℝ),
            ‖(lat z) ^ (4 * k) *
              ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
                Complex.exp (-(Real.pi * r : ℂ) * (t : ℂ)))‖ₑ) =
            ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ),
              r ^ (2 * k) * (t ^ ((s.re + 2 * (k : ℝ)) - 1) * Real.exp (-(Real.pi * r) * t))) := by
          have h1 : (∫⁻ t in Set.Ioi (0 : ℝ),
              ‖(lat z) ^ (4 * k) *
                ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
                  Complex.exp (-(Real.pi * r : ℂ) * (t : ℂ)))‖ₑ) =
              ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (r ^ (2 * k) * (t ^ ((s.re + 2 * (k : ℝ)) - 1) * Real.exp (-(Real.pi * r) * t))) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            rw [← ofReal_norm, hnorm_fun t ht]
          rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint_r.const_mul (r ^ (2 * k)))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                exact mul_nonneg (pow_nonneg hr_pos.le _)
                  (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
        rw [hlint_eq, integral_const_mul, integral_Ioi_rpow_rexp_neg_mul hpir hσ_pos]
        congr 1
        rw [Real.mul_rpow Real.pi_pos.le hr_pos.le, ← Real.rpow_natCast r (2 * k)]
        calc
          r ^ ((2 * k : ℕ) : ℝ) * (Real.pi ^ (-(s.re + 2 * (k : ℝ))) * r ^ (-(s.re + 2 * (k : ℝ))) *
              Real.Gamma (s.re + 2 * (k : ℝ)))
            = Real.pi ^ (-(s.re + 2 * (k : ℝ))) * Real.Gamma (s.re + 2 * (k : ℝ)) *
                (r ^ ((2 * k : ℕ) : ℝ) * r ^ (-(s.re + 2 * (k : ℝ)))) := by ring
          _ = Real.pi ^ (-(s.re + 2 * (k : ℝ))) * Real.Gamma (s.re + 2 * (k : ℝ)) * r ^ (-s.re) := by
                rw [← Real.rpow_add hr_pos]; congr 2; push_cast; ring
    simp_rw [hterm_lint]
    have hsum_real : Summable (fun z : ℤ × ℤ => if z = (0, 0) then (0 : ℝ) else
        Real.pi ^ (-(s.re + 2 * (k : ℝ))) * Real.Gamma (s.re + 2 * (k : ℝ)) *
          ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-s.re)) := by
      refine ((summable_lat_rpow_neg hs).mul_left
        (Real.pi ^ (-(s.re + 2 * (k : ℝ))) * Real.Gamma (s.re + 2 * (k : ℝ)))).congr fun z => ?_
      split_ifs <;> ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by
        split_ifs
        · exact le_rfl
        · refine mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le)
            (Real.rpow_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)) _))
      hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun z => by
      have hmeas : Measurable (fun t : ℝ => (lat z) ^ (4 * k) *
          ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
            Complex.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ)))) := by
        fun_prop
      exact hmeas.aestronglyMeasurable) hfin]
  have hterm_val : ∀ z : ℤ × ℤ,
      (∫ t in Set.Ioi (0 : ℝ), (lat z) ^ (4 * k) *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) *
          Complex.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ)))) =
      (4 * (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * Complex.Gamma (s + (2 * k : ℂ))) *
        (if z = (0, 0) then 0 else (1 / 4 : ℂ) *
          (lat z / star (lat z)) ^ (2 * k) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) := by
    intro z
    by_cases hz : z = (0, 0)
    · subst hz
      have h4k : 4 * k ≠ 0 := by omega
      simp [lat, zero_pow h4k]
    · simp only [hz, ↓reduceIte]
      set r : ℝ := ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (lat_sq_ge_one hz)
      have hpir : 0 < Real.pi * r := mul_pos Real.pi_pos hr_pos
      rw [integral_const_mul]
      have hm := mellin_cexp_neg_mul hpir hs2k
      unfold mellin at hm
      simp only [smul_eq_mul] at hm
      have hcast_pir : ((Real.pi * r : ℝ) : ℂ) = (Real.pi * r : ℂ) := by push_cast; rfl
      rw [← hcast_pir, hm]
      have hmul_r : (lat z) ^ (4 * k) =
          (lat z / star (lat z)) ^ (2 * k) * ((r : ℂ) ^ (2 * k)) := by
        have hls : lat z * star (lat z) = (r : ℂ) := by
          dsimp [r, lat]
          rw [Complex.mul_conj]
          simp [Complex.normSq_apply, sq]
        have hst_ne : star (lat z) ≠ 0 := by
          intro h0
          have : lat z * star (lat z) = 0 := by rw [h0, mul_zero]
          rw [hls] at this
          exact (Complex.ofReal_ne_zero.mpr hr_pos.ne') this
        rw [← mul_pow, show 4 * k = 2 * (2 * k) by ring, pow_mul]
        congr 1
        rw [← hls]
        field_simp [hst_ne]
      rw [hmul_r, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hr_pos.le]
      have hrcpow : (r : ℂ) ^ (2 * k) * (r : ℂ) ^ (-(s + (2 * k : ℂ))) = (r : ℂ) ^ (-s) := by
        rw [← Complex.cpow_natCast (r : ℂ) (2 * k),
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        congr 1; push_cast; ring
      have hrcast : (r : ℂ) = ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) := by simp [r]
      calc
        (lat z / star (lat z)) ^ (2 * k) * (r : ℂ) ^ (2 * k) *
            ((Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * (r : ℂ) ^ (-(s + (2 * k : ℂ))) *
              Complex.Gamma (s + (2 * k : ℂ)))
          = (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * Complex.Gamma (s + (2 * k : ℂ)) *
              (lat z / star (lat z)) ^ (2 * k) *
              ((r : ℂ) ^ (2 * k) * (r : ℂ) ^ (-(s + (2 * k : ℂ)))) := by ring
        _ = (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * Complex.Gamma (s + (2 * k : ℂ)) *
              (lat z / star (lat z)) ^ (2 * k) * (r : ℂ) ^ (-s) := by rw [hrcpow]
        _ = _ := by rw [hrcast]; ring
  simp_rw [hterm_val, tsum_mul_left]
  rw [(hL.2 k hk s hs).tsum_eq]

/-- Entire split Mellin representation of `L_k(s)` on `Re s > 0`. -/
theorem thetaK_mellin_split {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    4 * (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) * Complex.Gamma (s + (2 * k : ℂ)) * L k s =
      ∫ t in Set.Ioi (1 : ℝ), thetaK k t *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1)) := by
  let F : ℂ → ℂ := fun z =>
    4 * (Real.pi : ℂ) ^ (-(z + (2 * k : ℂ))) * Complex.Gamma (z + (2 * k : ℂ)) * L k z
  let G : ℂ → ℂ := fun z =>
    ∫ t in Set.Ioi (1 : ℝ), thetaK k t *
      ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1))
  obtain ⟨Cθ, hCθ, hθ_bound⟩ := norm_thetaK_le_exp_of_one_le hk
  have hG_int : ∀ z : ℂ, IntegrableOn (fun t : ℝ => thetaK k t *
      ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)))
      (Set.Ioi 1) volume := by
    intro z
    set M : ℝ := max (z.re + 2 * (k : ℝ)) (1 - z.re + 2 * (k : ℝ)) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmax : (1 / 2 : ℝ) + 2 * (k : ℝ) ≤ max (z.re + 2 * (k : ℝ)) (1 - z.re + 2 * (k : ℝ)) := by
        rcases le_total z.re (1 / 2) with h | h
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by linarith) (le_max_left _ _)
      dsimp [M]; linarith
    have hint_dom : IntegrableOn (fun t : ℝ => (2 * Cθ) * (t ^ (M - 1) * Real.exp (-(Real.pi / 2) * t)))
        (Set.Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_mul_exp (half_pos Real.pi_pos) hM_pos).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul (2 * Cθ)
    refine hint_dom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => thetaK k t *
          ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1))) (Set.Ioi 1) := by
        refine ((continuousOn_thetaK hk).mono (Set.Ioi_subset_Ioi zero_le_one)).mul ?_
        refine ContinuousOn.add ?_ ?_ <;>
          exact fun t (ht : 1 < t) => (ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt)
            continuousAt_const (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [norm_mul]
      have hsum_le : ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖ ≤
          2 * t ^ (M - 1) := by
        calc
          _ ≤ ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1)‖ + ‖(t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖ :=
              norm_add_le _ _
          _ = t ^ (z.re + 2 * (k : ℝ) - 1) + t ^ (1 - z.re + 2 * (k : ℝ) - 1) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
              simp
          _ ≤ t ^ (M - 1) + t ^ (M - 1) :=
              (add_le_add
                (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [le_max_left (z.re + 2 * (k : ℝ)) (1 - z.re + 2 * (k : ℝ))]))
                (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [le_max_right (z.re + 2 * (k : ℝ)) (1 - z.re + 2 * (k : ℝ))])))
          _ = 2 * t ^ (M - 1) := by ring
      have hexp_eq : Real.exp (-Real.pi * t / 2) = Real.exp (-(Real.pi / 2) * t) := by congr 1; ring
      calc
        ‖thetaK k t‖ * ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖
          ≤ (Cθ * Real.exp (-Real.pi * t / 2)) * (2 * t ^ (M - 1)) :=
            mul_le_mul (hθ_bound t ht1) hsum_le (norm_nonneg _) (by positivity)
        _ = (2 * Cθ) * (t ^ (M - 1) * Real.exp (-(Real.pi / 2) * t)) := by rw [hexp_eq]; ring
  have hG_int_part : ∀ (z : ℂ) (w : ℂ), IntegrableOn
      (fun t : ℝ => thetaK k t * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) volume := by
    intro _ w
    set M : ℝ := max w.re 0 + 1
    have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right w.re 0]
    have hint_dom := ((integrableOn_Ioi_rpow_mul_exp (half_pos Real.pi_pos) hM_pos).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul Cθ
    refine hint_dom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => thetaK k t * (t : ℂ) ^ (w - 1)) (Set.Ioi 1) :=
        ((continuousOn_thetaK hk).mono (Set.Ioi_subset_Ioi zero_le_one)).mul
          (fun t (ht : 1 < t) => (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt
            continuousAt_const (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (w - 1).re = w.re - 1 := by simp
      rw [hre]
      have hrp : t ^ (w.re - 1) ≤ t ^ (M - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith [le_max_left w.re 0])
      have hexp_eq : Real.exp (-Real.pi * t / 2) = Real.exp (-(Real.pi / 2) * t) := by congr 1; ring
      calc
        ‖thetaK k t‖ * t ^ (w.re - 1)
          ≤ (Cθ * Real.exp (-Real.pi * t / 2)) * t ^ (M - 1) :=
            mul_le_mul (hθ_bound t ht.le) hrp (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = Cθ * (t ^ (M - 1) * Real.exp (-(Real.pi / 2) * t)) := by rw [hexp_eq]; ring
  have hFG_gt1 : ∀ z : ℂ, 1 < z.re → F z = G z := by
    intro z hz
    dsimp only [F, G]
    rw [← mellin_thetaK_of_one_lt_re hL hk hz]
    let h01 : ℝ → ℂ := Set.indicator (Set.Ioo (0 : ℝ) 1) (thetaK k)
    let h1inf : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) (thetaK k)
    have h01_mellin : mellin h01 (z + (2 * k : ℂ)) =
        ∫ u in Set.Ioi (1 : ℝ), thetaK k u * (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) := by
      have hinv_m : mellin h01 (z + (2 * k : ℂ)) = mellin (fun u => h01 u⁻¹) (-(z + (2 * k : ℂ))) := by
        simpa using (mellin_comp_inv h01 (-(z + (2 * k : ℂ)))).symm
      rw [hinv_m]
      unfold mellin
      have heq_ind : ∀ u ∈ Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) • h01 u⁻¹ =
          Set.indicator (Set.Ioi (1 : ℝ))
            (fun u : ℝ => thetaK k u * (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)) u := by
        intro u hu
        have hu0 : 0 < u := hu
        by_cases hu1 : 1 < u
        · have hinv : u⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hu0, inv_lt_one_of_one_lt₀ hu1⟩
          simp only [h01, Set.indicator_of_mem hinv, Set.indicator_of_mem (Set.mem_Ioi.mpr hu1),
            smul_eq_mul]
          rw [← one_div, thetaK_inv hk hu0]
          have hpow : (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * (u : ℂ) ^ (1 + 4 * k) =
              (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) := by
            rw [← Complex.cpow_natCast (u : ℂ) (1 + 4 * k),
              ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]
            congr 1; push_cast; ring
          calc
            (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * ((u : ℂ) ^ (1 + 4 * k) * thetaK k u)
              = ((u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * (u : ℂ) ^ (1 + 4 * k)) * thetaK k u := by ring
            _ = thetaK k u * (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) := by rw [hpow, mul_comm]
        · have hinv : u⁻¹ ∉ Set.Ioo (0 : ℝ) 1 := by
            intro h; exact hu1 (by
              have hle : u ≤ 1 := le_of_not_gt hu1
              have : 1 ≤ u⁻¹ := one_le_inv₀ hu0 |>.mpr hle
              linarith [h.2])
          simp [h01, hinv, hu1]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_ind,
        integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one)]
    have h01_conv : MellinConvergent h01 (z + (2 * k : ℂ)) := by
      have hconv_inv : MellinConvergent (fun u => h01 u⁻¹) (-(z + (2 * k : ℂ))) := by
        unfold MellinConvergent
        have heq_ind : ∀ u ∈ Set.Ioi (0 : ℝ),
            (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) • h01 u⁻¹ =
            Set.indicator (Set.Ioi (1 : ℝ))
              (fun u : ℝ => thetaK k u * (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)) u := by
          intro u hu
          have hu0 : 0 < u := hu
          by_cases hu1 : 1 < u
          · have hinv : u⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hu0, inv_lt_one_of_one_lt₀ hu1⟩
            simp only [h01, Set.indicator_of_mem hinv, Set.indicator_of_mem (Set.mem_Ioi.mpr hu1),
              smul_eq_mul]
            rw [← one_div, thetaK_inv hk hu0]
            have hpow : (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * (u : ℂ) ^ (1 + 4 * k) =
                (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) := by
              rw [← Complex.cpow_natCast (u : ℂ) (1 + 4 * k),
                ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]
              congr 1; push_cast; ring
            calc
              (u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * ((u : ℂ) ^ (1 + 4 * k) * thetaK k u)
                = ((u : ℂ) ^ (-(z + (2 * k : ℂ)) - 1) * (u : ℂ) ^ (1 + 4 * k)) * thetaK k u := by ring
              _ = thetaK k u * (u : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) := by rw [hpow, mul_comm]
          · have hinv : u⁻¹ ∉ Set.Ioo (0 : ℝ) 1 := by
              intro h; exact hu1 (by
                have hle : u ≤ 1 := le_of_not_gt hu1
                have : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hle
                linarith [h.2])
            simp [h01, hinv, hu1]
        refine (integrableOn_congr_fun heq_ind measurableSet_Ioi).mpr ?_
        rw [integrableOn_indicator_iff (s := Set.Ioi (1 : ℝ)) measurableSet_Ioi.nullMeasurableSet,
          Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one)]
        exact hG_int_part z ((1 - z) + (2 * k : ℂ))
      have hdiv : -(z + (2 * k : ℂ)) / ((-1 : ℝ) : ℂ) = z + (2 * k : ℂ) := by push_cast; ring
      have hconv_rpow : MellinConvergent (fun u : ℝ => h01 (u ^ (-1 : ℝ))) (-(z + (2 * k : ℂ))) := by
        simpa only [Real.rpow_neg_one] using hconv_inv
      have hcomp := (MellinConvergent.comp_rpow (a := (-1 : ℝ)) (by norm_num)).mp hconv_rpow
      rwa [hdiv] at hcomp
    have h1inf_conv : MellinConvergent h1inf (z + (2 * k : ℂ)) := by
      unfold MellinConvergent
      have heq_ind : ∀ u ∈ Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (z + (2 * k : ℂ) - 1) • h1inf u =
          Set.indicator (Set.Ioi (1 : ℝ))
            (fun u : ℝ => thetaK k u * (u : ℂ) ^ (z + (2 * k : ℂ) - 1)) u := by
        intro u _
        by_cases hu1 : 1 < u <;> simp [h1inf, hu1, smul_eq_mul, mul_comm]
      refine (integrableOn_congr_fun heq_ind measurableSet_Ioi).mpr ?_
      rw [integrableOn_indicator_iff (s := Set.Ioi (1 : ℝ)) measurableSet_Ioi.nullMeasurableSet,
        Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one)]
      exact hG_int_part z (z + (2 * k : ℂ))
    have h1inf_mellin : mellin h1inf (z + (2 * k : ℂ)) =
        ∫ u in Set.Ioi (1 : ℝ), thetaK k u * (u : ℂ) ^ (z + (2 * k : ℂ) - 1) := by
      unfold mellin
      have heq_ind : ∀ u ∈ Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (z + (2 * k : ℂ) - 1) • h1inf u =
          Set.indicator (Set.Ioi (1 : ℝ))
            (fun u : ℝ => thetaK k u * (u : ℂ) ^ (z + (2 * k : ℂ) - 1)) u := by
        intro u _
        by_cases hu1 : 1 < u <;> simp [h1inf, hu1, smul_eq_mul, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_ind,
        integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one)]
    have hae_add : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        (t : ℂ) ^ (z + (2 * k : ℂ) - 1) • thetaK k t =
        (t : ℂ) ^ (z + (2 * k : ℂ) - 1) • h01 t + (t : ℂ) ^ (z + (2 * k : ℂ) - 1) • h1inf t := by
      have hne1 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ (1 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        have hsing : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact volume_singleton
        filter_upwards [hsing] with t ht _; exact ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne1] with t (ht : 0 < t) ht1
      rcases lt_or_gt_of_ne ht1 with hlt | hgt
      · have h1 : h01 t = thetaK k t :=
          Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨ht, hlt⟩ (thetaK k)
        have h2 : h1inf t = 0 :=
          Set.indicator_of_notMem (s := Set.Ioi (1 : ℝ)) (not_lt.mpr hlt.le) (thetaK k)
        rw [h1, h2, smul_zero, add_zero]
      · have h1 : h01 t = 0 :=
          Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun h => not_lt_of_gt hgt h.2) (thetaK k)
        have h2 : h1inf t = thetaK k t :=
          Set.indicator_of_mem (s := Set.Ioi (1 : ℝ)) hgt (thetaK k)
        rw [h1, h2, smul_zero, zero_add]
    have hm_sum : mellin (thetaK k) (z + (2 * k : ℂ)) =
        mellin h01 (z + (2 * k : ℂ)) + mellin h1inf (z + (2 * k : ℂ)) := by
      unfold mellin
      rw [integral_congr_ae hae_add, integral_add h01_conv h1inf_conv]
    rw [hm_sum, h01_mellin, h1inf_mellin, add_comm,
      ← integral_add (hG_int_part z (z + (2 * k : ℂ))) (hG_int_part z ((1 - z) + (2 * k : ℂ)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  -- Holomorphy of `G` on `ℂ` via differentiation under the integral sign
  have hG_diff : Differentiable ℂ G := by
    intro z₀
    set M : ℝ := max (z₀.re + 2 * (k : ℝ)) (1 - z₀.re + 2 * (k : ℝ)) + 3
    have hM_pos : 0 < M := by
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmax : (1 / 2 : ℝ) + 2 * (k : ℝ) ≤ max (z₀.re + 2 * (k : ℝ)) (1 - z₀.re + 2 * (k : ℝ)) := by
        rcases le_total z₀.re (1 / 2) with h | h
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by linarith) (le_max_left _ _)
      dsimp [M]; linarith
    let bound : ℝ → ℝ := fun t => (2 * Cθ) * (t ^ (M - 1) * Real.exp (-(Real.pi / 2) * t))
    have hbound_int : IntegrableOn bound (Set.Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_mul_exp (half_pos Real.pi_pos) hM_pos).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul (2 * Cθ)
    let Fint : ℂ → ℝ → ℂ := fun z t => thetaK k t *
      ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1))
    let Fint' : ℂ → ℝ → ℂ := fun z t => thetaK k t *
      ((Real.log t : ℂ) * ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) - (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)))
    have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable (Fint z) (volume.restrict (Set.Ioi 1)) := by
      intro z
      have hcont : ContinuousOn (Fint z) (Set.Ioi 1) := by
        refine ((continuousOn_thetaK hk).mono (Set.Ioi_subset_Ioi zero_le_one)).mul ?_
        refine ContinuousOn.add ?_ ?_ <;>
          exact fun t (ht : 1 < t) => (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt
            continuousAt_const (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hmeas_F' : AEStronglyMeasurable (Fint' z₀) (volume.restrict (Set.Ioi 1)) := by
      have hcont : ContinuousOn (Fint' z₀) (Set.Ioi 1) := by
        refine ((continuousOn_thetaK hk).mono (Set.Ioi_subset_Ioi zero_le_one)).mul ?_
        refine ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_)
        · exact (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono (fun t (ht : 1 < t) => (lt_trans zero_lt_one ht).ne')))
        · exact fun t (ht : 1 < t) => (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt
            continuousAt_const (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
        · exact fun t (ht : 1 < t) => (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt
            continuousAt_const (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      (F := Fint) (F' := Fint') (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Filter.Eventually.of_forall hmeas_F) (hG_int z₀) hmeas_F' ?_ hbound_int ?_).2.differentiableAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht z hz => ?_)
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hball : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre_dist : |z.re - z₀.re| ≤ 1 := by
        have := (Complex.abs_re_le_norm (z - z₀)).trans hball.le
        rwa [Complex.sub_re] at this
      have hre_lo : z₀.re - 1 ≤ z.re := by linarith [(abs_le.mp hre_dist).1]
      have hre_hi : z.re ≤ z₀.re + 1 := by linarith [(abs_le.mp hre_dist).2]
      have hlog_le : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
      dsimp only [Fint']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1)]
      have hsub_le : ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1) - (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖ ≤
          2 * t ^ (M - 2) := by
        calc
          _ ≤ ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1)‖ + ‖(t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖ :=
              norm_sub_le _ _
          _ = t ^ (z.re + 2 * (k : ℝ) - 1) + t ^ (1 - z.re + 2 * (k : ℝ) - 1) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]; simp
          _ ≤ t ^ (M - 2) + t ^ (M - 2) :=
              (add_le_add
                (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [le_max_left (z₀.re + 2 * (k : ℝ)) (1 - z₀.re + 2 * (k : ℝ))]))
                (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [le_max_right (z₀.re + 2 * (k : ℝ)) (1 - z₀.re + 2 * (k : ℝ))])))
          _ = 2 * t ^ (M - 2) := by ring
      have hprod_t : t * t ^ (M - 2) = t ^ (M - 1) := by
        calc
          t * t ^ (M - 2) = t ^ (1 : ℝ) * t ^ (M - 2) := by rw [Real.rpow_one]
          _ = t ^ (1 + (M - 2)) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (M - 1) := by congr 1; ring
      have hexp_eq : Real.exp (-Real.pi * t / 2) = Real.exp (-(Real.pi / 2) * t) := by congr 1; ring
      calc
        ‖thetaK k t‖ * (Real.log t * ‖(t : ℂ) ^ (z + (2 * k : ℂ) - 1) - (t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1)‖)
          ≤ (Cθ * Real.exp (-Real.pi * t / 2)) * (t * (2 * t ^ (M - 2))) := by
            refine mul_le_mul (hθ_bound t ht1)
              (mul_le_mul hlog_le hsub_le (norm_nonneg _) ht0.le)
              (mul_nonneg (Real.log_nonneg ht1) (norm_nonneg _)) (by positivity)
        _ = (2 * Cθ) * ((t * t ^ (M - 2)) * Real.exp (-(Real.pi / 2) * t)) := by rw [hexp_eq]; ring
        _ = bound t := by rw [hprod_t]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht z _ => ?_)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
      have hd1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w + (2 * k : ℂ) - 1))
          ((t : ℂ) ^ (z + (2 * k : ℂ) - 1) * (Real.log t : ℂ) * 1) z := by
        rw [← hlog]
        exact HasDerivAt.const_cpow (((hasDerivAt_id z).add_const _).sub_const _) (Or.inl htc)
      have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ ((1 - w) + (2 * k : ℂ) - 1))
          ((t : ℂ) ^ ((1 - z) + (2 * k : ℂ) - 1) * (Real.log t : ℂ) * (-1)) z := by
        rw [← hlog]
        have hd_arg : HasDerivAt (fun w : ℂ => (1 - w) + (2 * k : ℂ) - 1) (-1) z := by
          simpa using (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).add_const (2 * k : ℂ)).sub_const (1 : ℂ)
        exact HasDerivAt.const_cpow hd_arg (Or.inl htc)
      have hadd := (hd1.add hd2).const_mul (thetaK k t)
      convert hadd using 1
      dsimp only [Fint']
      ring
  -- Holomorphy of `F` on `U = { z : ℂ | 0 < z.re }` and identity theorem
  let U : Set ℂ := { z : ℂ | 0 < z.re }
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hd_pi : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + (2 * k : ℂ)))) z :=
      (HasDerivAt.const_cpow ((hasDerivAt_id z).add_const _).neg (Or.inl hpi_ne)).differentiableAt
    have hd_gam : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w + (2 * k : ℂ))) z := by
      refine (Complex.differentiableAt_Gamma _ ?_).comp z ((differentiableAt_id).add (differentiableAt_const _))
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.neg_re] at hre
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hd_L : DifferentiableAt ℂ (L k) z := (hL.1 k hk).differentiableAt
    exact ((((differentiableAt_const (4 : ℂ)).mul hd_pi).mul hd_gam).mul hd_L).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.differentiableOn.analyticOnNhd hU_open
  have hev : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) zero_lt_one] with z hz
    have hlt : ‖z - 2‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm (z - 2)).trans_lt hlt)).1
    simp only [Complex.sub_re, Complex.re_ofNat] at hre
    exact hFG_gt1 z (by linarith)
  have h2U : (2 : ℂ) ∈ U := by show (0 : ℝ) < (2 : ℂ).re; norm_num
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conv.isPreconnected h2U hev hs

/-- Elementary Gamma ratio bound `Γ(4 + 2k) ≤ 11 * (2k + 8)^4 * Γ(σ + 2k)` for `1/2 ≤ σ ≤ 4`. -/
lemma real_gamma_four_add_le {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ4 : σ ≤ 4) {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (4 + 2 * (k : ℝ)) ≤ 11 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.Gamma (σ + 2 * (k : ℝ)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hx_pos : 0 < σ + 2 * (k : ℝ) := by linarith
  have hrec : Real.Gamma (σ + 2 * (k : ℝ) + 4) =
      (σ + 2 * (k : ℝ) + 3) * (σ + 2 * (k : ℝ) + 2) * (σ + 2 * (k : ℝ) + 1) * (σ + 2 * (k : ℝ)) *
        Real.Gamma (σ + 2 * (k : ℝ)) := by
    have h1 := Real.Gamma_add_one (show σ + 2 * (k : ℝ) ≠ 0 by linarith)
    have h2 := Real.Gamma_add_one (show σ + 2 * (k : ℝ) + 1 ≠ 0 by linarith)
    have h3 := Real.Gamma_add_one (show σ + 2 * (k : ℝ) + 2 ≠ 0 by linarith)
    have h4 := Real.Gamma_add_one (show σ + 2 * (k : ℝ) + 3 ≠ 0 by linarith)
    have heq4 : σ + 2 * (k : ℝ) + 4 = (σ + 2 * (k : ℝ) + 3) + 1 := by ring
    have heq3 : σ + 2 * (k : ℝ) + 3 = (σ + 2 * (k : ℝ) + 2) + 1 := by ring
    have heq2 : σ + 2 * (k : ℝ) + 2 = (σ + 2 * (k : ℝ) + 1) + 1 := by ring
    rw [heq4, h4, heq3, h3, heq2, h2, h1]; ring
  have hpoly_le : (σ + 2 * (k : ℝ) + 3) * (σ + 2 * (k : ℝ) + 2) *
      (σ + 2 * (k : ℝ) + 1) * (σ + 2 * (k : ℝ)) ≤ ((2 * k + 8 : ℕ) : ℝ) ^ 4 := by
    have hcast : ((2 * k + 8 : ℕ) : ℝ) = 2 * (k : ℝ) + 8 := by push_cast; ring
    rw [hcast]
    have h1 : σ + 2 * (k : ℝ) + 3 ≤ 2 * (k : ℝ) + 8 := by linarith
    have h2 : σ + 2 * (k : ℝ) + 2 ≤ 2 * (k : ℝ) + 8 := by linarith
    have h3 : σ + 2 * (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 8 := by linarith
    have h4 : σ + 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 8 := by linarith
    have hnn1 : 0 ≤ σ + 2 * (k : ℝ) + 3 := by linarith
    have hnn2 : 0 ≤ σ + 2 * (k : ℝ) + 2 := by linarith
    have hnn3 : 0 ≤ σ + 2 * (k : ℝ) + 1 := by linarith
    have hnn4 : 0 ≤ σ + 2 * (k : ℝ) := by linarith
    have hpow : (2 * (k : ℝ) + 8) ^ 4 =
        (2 * (k : ℝ) + 8) * (2 * (k : ℝ) + 8) * (2 * (k : ℝ) + 8) * (2 * (k : ℝ) + 8) := by ring
    rw [hpow]
    gcongr
  have hgam_ge : (1 / 10 : ℝ) ≤ Real.Gamma (σ + 2 * (k : ℝ) + 4) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hint_all : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1))
        (Set.Ioi 0) volume := by
      have h := integrableOn_Ioi_rpow_mul_exp zero_lt_one (show 0 < σ + 2 * (k : ℝ) + 4 by linarith)
      refine h.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
    have hIcc_sub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ ht => lt_of_lt_of_le zero_lt_one ht.1
    have hle1 : ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-2) ≤
        ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint_all.mono_set hIcc_sub) measurableSet_Icc fun t ht => ?_
      have ht1 : 1 ≤ t := ht.1
      have ht2 : t ≤ 2 := ht.2
      have hrp : 1 ≤ t ^ (σ + 2 * (k : ℝ) + 4 - 1) :=
        Real.one_le_rpow ht1 (by linarith)
      have hexp : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      calc
        Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) :=
            mul_le_mul hexp hrp zero_le_one (Real.exp_pos _).le
    have hle2 : ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) :=
      setIntegral_mono_set hint_all
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
        (Eventually.of_forall hIcc_sub)
    have hconst_int : ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hexp_ge : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
      calc
        (1 : ℝ) = Real.exp 2 * (Real.exp 2)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ 10 * (Real.exp 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
        _ = (Real.exp 2)⁻¹ * 10 := mul_comm _ _
    linarith
  have hgam_upper : Real.Gamma (4 + 2 * (k : ℝ)) ≤ 1 + Real.Gamma (σ + 2 * (k : ℝ) + 4) := by
    rw [Real.Gamma_eq_integral (by linarith), Real.Gamma_eq_integral (by linarith)]
    have hintA : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1))
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_rpow_mul_exp (c := 1) (σ := 4 + 2 * (k : ℝ)) zero_lt_one (by linarith)).congr_fun
        (fun t _ => by ring_nf) measurableSet_Ioi
    have hintB : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1))
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_rpow_mul_exp (c := 1) (σ := σ + 2 * (k : ℝ) + 4) zero_lt_one (by linarith)).congr_fun
        (fun t _ => by ring_nf) measurableSet_Ioi
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1) =
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1)) := by
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hintA.mono_set (fun _ ht => ht.1)) (hintA.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    rw [hsplit_int]
    have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1) ≤ 1 := by
      calc
        _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on (hintA.mono_set (fun _ ht => ht.1))
              (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
            have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
            have hrp : t ^ (4 + 2 * (k : ℝ) - 1) ≤ 1 :=
              Real.rpow_le_one ht.1.le ht.2 (by linarith)
            calc
              Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1) ≤ 1 * 1 :=
                mul_le_mul hexp hrp (Real.rpow_nonneg ht.1.le _) zero_le_one
              _ = 1 := one_mul 1
        _ = 1 := by simp
    have hpart2 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (4 + 2 * (k : ℝ) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) := by
      calc
        _ ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) := by
            refine setIntegral_mono_on (hintA.mono_set (Set.Ioi_subset_Ioi zero_le_one))
              (hintB.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun t (ht : 1 < t) => ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (σ + 2 * (k : ℝ) + 4 - 1) :=
            setIntegral_mono_set hintB
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
              (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
    linarith
  have hgam_nn : 0 ≤ Real.Gamma (σ + 2 * (k : ℝ)) := (Real.Gamma_pos_of_pos hx_pos).le
  calc
    Real.Gamma (4 + 2 * (k : ℝ))
      ≤ 1 + Real.Gamma (σ + 2 * (k : ℝ) + 4) := hgam_upper
    _ ≤ 10 * Real.Gamma (σ + 2 * (k : ℝ) + 4) + Real.Gamma (σ + 2 * (k : ℝ) + 4) := by linarith
    _ = 11 * Real.Gamma (σ + 2 * (k : ℝ) + 4) := by ring
    _ = 11 * ((σ + 2 * (k : ℝ) + 3) * (σ + 2 * (k : ℝ) + 2) *
          (σ + 2 * (k : ℝ) + 1) * (σ + 2 * (k : ℝ)) * Real.Gamma (σ + 2 * (k : ℝ))) := by rw [hrec]
    _ ≤ 11 * (((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.Gamma (σ + 2 * (k : ℝ))) := by gcongr
    _ = 11 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.Gamma (σ + 2 * (k : ℝ)) := by ring

/-- Uniform vertical exponential bound for `L_k(s)` on `1/2 ≤ Re s ≤ 4`. -/
theorem norm_L_le_of_half_le_re {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs4 : s.re ≤ 4) :
    ‖L k s‖ ≤ 2048 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * |s.im|) := by
  have hs0 : 0 < s.re := by linarith
  have hsplit := thetaK_mellin_split hL hk hs0
  have hLHS_norm : ‖4 * (Real.pi : ℂ) ^ (-(s + (2 * k : ℂ))) *
      Complex.Gamma (s + (2 * k : ℂ)) * L k s‖ =
      4 * Real.pi ^ (-(s.re + 2 * (k : ℝ))) * ‖Complex.Gamma (s + (2 * k : ℂ))‖ * ‖L k s‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 3; simp
  have hRHS_bound :
      ‖∫ t in Set.Ioi (1 : ℝ), thetaK k t *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1))‖ ≤
      16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) := by
    -- Bound integrand by `2 * t^(4 + 2k - 1) * ∑_{z ≠ 0} (Nz)^(2k) * exp(-π t Nz)` and integrate over `(0, ∞)`
    let maj : ℝ → ℝ := fun t => 2 * t ^ (4 + 2 * (k : ℝ) - 1) *
      ∑' z : ℤ × ℤ, ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))
    have hmaj_int : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (maj t) ≤
        ENNReal.ofReal (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) := by
      have hterm_eq : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (maj t) =
          ∑' z : ℤ × ℤ, ENNReal.ofReal (2 * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
            (t ^ (4 + 2 * (k : ℝ) - 1) * Real.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) * t))) := by
        intro t ht
        dsimp only [maj]
        rw [← tsum_mul_left]
        rw [ENNReal.ofReal_tsum_of_nonneg]
        · refine tsum_congr fun z => by
            congr 1
            have hexp : Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) =
                Real.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) * t) := by congr 1; ring
            rw [hexp]; ring
        · intro z
          exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ht.le _))
            (mul_nonneg (pow_nonneg (lat_sq_nonneg z) _) (Real.exp_pos _).le)
        · exact (summable_thetaK_norm hk ht).mul_left _
      rw [setLIntegral_congr_fun measurableSet_Ioi hterm_eq]
      rw [lintegral_tsum (fun z => (by fun_prop : Measurable _).aemeasurable)]
      have hterm_val : ∀ z : ℤ × ℤ,
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
            (t ^ (4 + 2 * (k : ℝ) - 1) * Real.exp (-(Real.pi * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)) * t)))) =
          ENNReal.ofReal (if z = (0, 0) then 0 else
            2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) *
              ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-(4 : ℝ))) := by
        intro z
        by_cases hz : z = (0, 0)
        · subst hz
          have h2k : 2 * k ≠ 0 := by omega
          simp [zero_pow h2k]
        · simp only [hz, ↓reduceIte]
          set r : ℝ := ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ)
          have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (lat_sq_ge_one hz)
          have hpir : 0 < Real.pi * r := mul_pos Real.pi_pos hr_pos
          have hσ_pos : 0 < 4 + 2 * (k : ℝ) := by positivity
          have hint_r : IntegrableOn (fun t : ℝ => t ^ (4 + 2 * (k : ℝ) - 1) * Real.exp (-(Real.pi * r) * t))
              (Set.Ioi 0) volume := integrableOn_Ioi_rpow_mul_exp hpir hσ_pos
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_r.const_mul (2 * r ^ (2 * k)))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hr_pos.le _))
                  (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)),
            integral_const_mul, integral_Ioi_rpow_rexp_neg_mul hpir hσ_pos]
          congr 1
          rw [Real.mul_rpow Real.pi_pos.le hr_pos.le, ← Real.rpow_natCast r (2 * k)]
          calc
            2 * r ^ ((2 * k : ℕ) : ℝ) *
                (Real.pi ^ (-(4 + 2 * (k : ℝ))) * r ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)))
              = 2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) *
                  (r ^ ((2 * k : ℕ) : ℝ) * r ^ (-(4 + 2 * (k : ℝ)))) := by ring
            _ = 2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) * r ^ (-(4 : ℝ)) := by
                  rw [← Real.rpow_add hr_pos]; congr 2; push_cast; ring
      simp_rw [hterm_val]
      have hsum4 : Summable (fun z : ℤ × ℤ => if z = (0, 0) then (0 : ℝ) else
          2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) *
            ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-(4 : ℝ))) := by
        refine ((summable_lat_rpow_neg (by norm_num : (1 : ℝ) < 4)).mul_left
          (2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)))).congr fun z => ?_
        split_ifs <;> ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
              (Real.Gamma_pos_of_pos (by positivity)).le)
              (Real.rpow_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)) _))
        hsum4]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac : (∑' z : ℤ × ℤ, if z = (0, 0) then (0 : ℝ) else
          2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) *
            ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-(4 : ℝ))) =
          (2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) *
          ∑' z : ℤ × ℤ, if z = (0, 0) then (0 : ℝ) else ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (-(4 : ℝ)) := by
        rw [← tsum_mul_left]; refine tsum_congr fun z => by split_ifs <;> ring
      rw [hfac]
      have hts := tsum_lat_rpow_neg_le (by norm_num : (1 : ℝ) < 4)
      have h8 : 4 * (1 + 1 / ((4 : ℝ) - 1)) ^ 2 ≤ 8 := by norm_num
      have hc_nn : 0 ≤ 2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
          (Real.Gamma_pos_of_pos (by positivity)).le
      calc
        _ ≤ (2 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) * 8 :=
          mul_le_mul_of_nonneg_left (hts.trans h8) hc_nn
        _ = 16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) := by ring
    have hle_lint : ∫⁻ t in Set.Ioi (1 : ℝ),
        ‖thetaK k t * ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1))‖ₑ ≤
        ENNReal.ofReal (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) := by
      calc
        _ ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (maj t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
            have ht0 : 0 < t := lt_trans zero_lt_one ht
            rw [← ofReal_norm, norm_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_le : ‖(t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1)‖ ≤
                2 * t ^ (4 + 2 * (k : ℝ) - 1) := by
              calc
                _ ≤ ‖(t : ℂ) ^ (s + (2 * k : ℂ) - 1)‖ + ‖(t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1)‖ :=
                    norm_add_le _ _
                _ = t ^ (s.re + 2 * (k : ℝ) - 1) + t ^ (1 - s.re + 2 * (k : ℝ) - 1) := by
                    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]; simp
                _ ≤ t ^ (4 + 2 * (k : ℝ) - 1) + t ^ (4 + 2 * (k : ℝ) - 1) :=
                    (add_le_add
                      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
                      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)))
                _ = 2 * t ^ (4 + 2 * (k : ℝ) - 1) := by ring
            calc
              ‖thetaK k t‖ * ‖(t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1)‖
                ≤ (∑' z : ℤ × ℤ, ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ^ (2 * k) *
                    Real.exp (-Real.pi * t * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ))) *
                    (2 * t ^ (4 + 2 * (k : ℝ) - 1)) :=
                  mul_le_mul (norm_thetaK_le hk ht0) hsum_le (norm_nonneg _)
                    (tsum_nonneg fun z => mul_nonneg (pow_nonneg (lat_sq_nonneg z) _) (Real.exp_pos _).le)
              _ = maj t := by dsimp [maj]; ring
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (maj t) :=
            lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)
        _ ≤ ENNReal.ofReal (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) := hmaj_int
    have hnorm_int : ‖∫ t in Set.Ioi (1 : ℝ), thetaK k t *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1))‖ ≤
        (∫⁻ t in Set.Ioi (1 : ℝ),
          ‖thetaK k t * ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1))‖ₑ).toReal := by
      have h1 := norm_integral_le_lintegral_norm (f := fun t : ℝ => thetaK k t *
        ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1)))
        (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      simpa [ofReal_norm] using h1
    calc
      _ ≤ (∫⁻ t in Set.Ioi (1 : ℝ),
            ‖thetaK k t * ((t : ℂ) ^ (s + (2 * k : ℂ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℂ) - 1))‖ₑ).toReal :=
          hnorm_int
      _ ≤ (ENNReal.ofReal (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
      _ = 16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) :=
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg Real.pi_pos.le _))
            (Real.Gamma_pos_of_pos (by positivity)).le)
  have hgam_lb : (1 / 16 : ℝ) * Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|) ≤
      ‖Complex.Gamma (s + (2 * k : ℂ))‖ := by
    have hre : 1 / 2 ≤ s.re + 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := norm_gamma_ge_of_half_le_re hre s.im
    have hcmplx : ((s.re + 2 * (k : ℝ) : ℝ) : ℂ) + (s.im : ℂ) * Complex.I = s + (2 * k : ℂ) := by
      apply Complex.ext <;> simp
    rwa [hcmplx] at h
  have hpi_le : Real.pi ^ (s.re - 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hgam_rat := real_gamma_four_add_le hs1 hs4 hk
  have htot : 4 * Real.pi ^ (-(s.re + 2 * (k : ℝ))) * ‖Complex.Gamma (s + (2 * k : ℂ))‖ * ‖L k s‖ ≤
      16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) := by
    rw [← hLHS_norm, hsplit]; exact hRHS_bound
  have hpos_den : 0 < (1 / 4 : ℝ) * Real.pi ^ (-(s.re + 2 * (k : ℝ))) *
      Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|) := by
    refine mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))) (Real.exp_pos _)
  have hlb_lhs : ((1 / 4 : ℝ) * Real.pi ^ (-(s.re + 2 * (k : ℝ))) *
      Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|)) * ‖L k s‖ ≤
      16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) := by
    calc
      _ = 4 * Real.pi ^ (-(s.re + 2 * (k : ℝ))) *
          ((1 / 16 : ℝ) * Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|)) * ‖L k s‖ := by ring
      _ ≤ 4 * Real.pi ^ (-(s.re + 2 * (k : ℝ))) * ‖Complex.Gamma (s + (2 * k : ℂ))‖ * ‖L k s‖ := by
          gcongr
      _ ≤ 16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ)) := htot
  have hmul_inv : ‖L k s‖ ≤
      (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) /
      ((1 / 4 : ℝ) * Real.pi ^ (-(s.re + 2 * (k : ℝ))) *
        Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|)) :=
    (le_div_iff₀' hpos_den).mpr hlb_lhs
  have hpi_rat : Real.pi ^ (-(4 + 2 * (k : ℝ))) / Real.pi ^ (-(s.re + 2 * (k : ℝ))) =
      Real.pi ^ (s.re - 4) := by
    rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
  have hexp_inv : (Real.exp (-Real.pi * |s.im|))⁻¹ = Real.exp (Real.pi * |s.im|) := by
    rw [← Real.exp_neg]; congr 1; ring
  have hgam_pos : 0 < Real.Gamma (s.re + 2 * (k : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  calc
    ‖L k s‖ ≤ (16 * Real.pi ^ (-(4 + 2 * (k : ℝ))) * Real.Gamma (4 + 2 * (k : ℝ))) /
        ((1 / 4 : ℝ) * Real.pi ^ (-(s.re + 2 * (k : ℝ))) *
          Real.Gamma (s.re + 2 * (k : ℝ)) * Real.exp (-Real.pi * |s.im|)) := hmul_inv
    _ = 64 * (Real.pi ^ (-(4 + 2 * (k : ℝ))) / Real.pi ^ (-(s.re + 2 * (k : ℝ)))) *
        (Real.Gamma (4 + 2 * (k : ℝ)) / Real.Gamma (s.re + 2 * (k : ℝ))) *
        (Real.exp (-Real.pi * |s.im|))⁻¹ := by ring
    _ = 64 * Real.pi ^ (s.re - 4) *
        (Real.Gamma (4 + 2 * (k : ℝ)) / Real.Gamma (s.re + 2 * (k : ℝ))) *
        Real.exp (Real.pi * |s.im|) := by rw [hpi_rat, hexp_inv]
    _ ≤ 64 * 1 * (11 * ((2 * k + 8 : ℕ) : ℝ) ^ 4) * Real.exp (Real.pi * |s.im|) := by
        have hgr : Real.Gamma (4 + 2 * (k : ℝ)) / Real.Gamma (s.re + 2 * (k : ℝ)) ≤
            11 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 := (div_le_iff₀ hgam_pos).mpr hgam_rat
        gcongr
    _ ≤ 2048 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * |s.im|) := by
        have hnn : 0 ≤ ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * |s.im|) := by positivity
        nlinarith

end GouQuadPrimes
