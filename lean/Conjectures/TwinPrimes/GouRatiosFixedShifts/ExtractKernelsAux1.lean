import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ZetaBounds

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.ExtractKernelsAux1 in Goldbach-Proofs, revision a072e191a. -/

/-!
Euler product bookkeeping for the extraction of the ratios kernels: the local factor of `Aker`
is written as `1 - ek_gam * ek_gam`, with uniform bounds and holomorphy of the resulting product.
-/

namespace GouLegendre

open Complex MeasureTheory Metric

noncomputable section

/-- Building block of the local Euler factors. -/
def ek_gam (p : ℕ) (z s : ℂ) : ℂ :=
  ((p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 - s)) / (1 - (p : ℂ) ^ (-1 - s))

/-- The local Euler factor minus one. -/
def ek_efac (p : ℕ) (z s₁ s₂ : ℂ) : ℂ := if p.Prime then -(ek_gam p z s₁ * ek_gam p z s₂) else 0

/-- Euler product in normalised form. -/
def ek_Eprod (z s₁ s₂ : ℂ) : ℂ := ∏' p : ℕ, (1 + ek_efac p z s₁ s₂)

/-- The prime terms of `Pfun`. -/
def ek_pterm (p : ℕ) (z : ℂ) : ℂ := if Nat.Prime p then
    ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 else 0

/-- The half plane on which all local factors are controlled. -/
def ek_Om : Set ℂ := {s : ℂ | -(1 / 4) < s.re}

theorem ek_isOpen_Om : IsOpen ek_Om := isOpen_lt continuous_const Complex.continuous_re

theorem ek_efac_of_prime {p : ℕ} (hp : p.Prime) (z s₁ s₂ : ℂ) :
    ek_efac p z s₁ s₂ = -(ek_gam p z s₁ * ek_gam p z s₂) := by
  simp [ek_efac, hp]

theorem ek_efac_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (z s₁ s₂ : ℂ) : ek_efac p z s₁ s₂ = 0 := by
  simp [ek_efac, hp]

theorem ek_pterm_of_prime {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ek_pterm p z = ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 := by
  simp [ek_pterm, hp]

theorem ek_pterm_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (z : ℂ) : ek_pterm p z = 0 := by
  simp [ek_pterm, hp]

theorem ek_two_rpow_le : (2 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 3 / 4 := by
  have h4 : ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ 4 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hcon
  have h : (3 / 4 : ℝ) ^ 4 < ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ (not_le.mp hcon) (by norm_num) (by norm_num)
  rw [h4] at h
  norm_num at h

theorem ek_natCast_rpow_le {p : ℕ} (hp : 2 ≤ p) {t : ℝ} (ht : t ≤ -(3 / 4)) :
    (p : ℝ) ^ t ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) ∧ (p : ℝ) ^ (-(3 / 4) : ℝ) ≤ 3 / 4 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨Real.rpow_le_rpow_of_exponent_le hp1 ht, ?_⟩
  exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)).trans ek_two_rpow_le

theorem ek_norm_natCast_cpow_neg_one_sub {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ‖(p : ℂ) ^ (-1 - s)‖ = (p : ℝ) ^ (-1 - s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem ek_norm_cpow_le {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : -(1 / 4) ≤ s.re) :
    ‖(p : ℂ) ^ (-1 - s)‖ ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := by
  rw [ek_norm_natCast_cpow_neg_one_sub hp]
  exact (ek_natCast_rpow_le hp (by linarith)).1

theorem ek_one_sub_cpow_norm_ge {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : -(1 / 4) ≤ s.re) :
    1 / 4 ≤ ‖1 - (p : ℂ) ^ (-1 - s)‖ := by
  have h1 := ek_norm_cpow_le hp hs
  have h2 := (ek_natCast_rpow_le hp (le_refl _)).2
  have h3 : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-1 - s)‖ ≤ ‖1 - (p : ℂ) ^ (-1 - s)‖ := norm_sub_norm_le _ _
  rw [norm_one] at h3
  linarith

theorem ek_one_sub_cpow_ne_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : -(1 / 4) ≤ s.re) :
    1 - (p : ℂ) ^ (-1 - s) ≠ 0 := by
  intro h
  have h1 := ek_one_sub_cpow_norm_ge hp hs
  rw [h, norm_zero] at h1
  linarith

theorem ek_gam_norm_le {p : ℕ} (hp : 2 ≤ p) {z s : ℂ} (hz : 0 ≤ z.re) (hs : -(1 / 4) ≤ s.re) :
    ‖ek_gam p z s‖ ≤ 8 * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
  have hx := ek_norm_cpow_le hp (s := z) (by linarith)
  have hy := ek_norm_cpow_le hp hs
  have hd := ek_one_sub_cpow_norm_ge hp hs
  have hpos : 0 < ‖1 - (p : ℂ) ^ (-1 - s)‖ := by linarith
  have hnum : ‖(p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 - s)‖ ≤ 2 * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
    have h := norm_sub_le ((p : ℂ) ^ (-1 - z)) ((p : ℂ) ^ (-1 - s))
    linarith
  have hnn : 0 ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hmul := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8 * (p : ℝ) ^ (-(3 / 4) : ℝ))
  unfold ek_gam
  rw [norm_div, div_le_iff₀ hpos]
  linarith

theorem ek_efac_norm_le (p : ℕ) {z s₁ s₂ : ℂ} (hz : 0 ≤ z.re) (h1 : -(1 / 4) ≤ s₁.re)
    (h2 : -(1 / 4) ≤ s₂.re) : ‖ek_efac p z s₁ s₂‖ ≤ 64 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hnn : 0 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  by_cases hp : p.Prime
  · have hp2 := hp.two_le
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have g1 := ek_gam_norm_le hp2 hz h1
    have g2 := ek_gam_norm_le hp2 hz h2
    have hq : (p : ℝ) ^ (-(3 / 2) : ℝ) =
        (p : ℝ) ^ (-(3 / 4) : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    have hnn' : 0 ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    rw [ek_efac_of_prime hp, norm_neg, norm_mul, hq]
    calc ‖ek_gam p z s₁‖ * ‖ek_gam p z s₂‖
        ≤ (8 * (p : ℝ) ^ (-(3 / 4) : ℝ)) * (8 * (p : ℝ) ^ (-(3 / 4) : ℝ)) :=
          mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
      _ = 64 * ((p : ℝ) ^ (-(3 / 4) : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ)) := by ring
  · rw [ek_efac_of_not_prime hp, norm_zero]
    positivity

theorem ek_summable_majorant : Summable (fun p : ℕ => 64 * (p : ℝ) ^ (-(3 / 2) : ℝ)) :=
  (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 64

theorem ek_gam_differentiableAt {p : ℕ} (hp : 2 ≤ p) (z : ℂ) {s : ℂ} (hs : -(1 / 4) ≤ s.re) :
    DifferentiableAt ℂ (fun s => ek_gam p z s) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (-1 - s)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp0)
  unfold ek_gam
  exact ((differentiableAt_const _).sub h1).div ((differentiableAt_const _).sub h1)
    (ek_one_sub_cpow_ne_zero hp hs)

theorem ek_gam_self (p : ℕ) (z : ℂ) : ek_gam p z z = 0 := by simp [ek_gam]

theorem ek_efac_self_left (p : ℕ) (z s : ℂ) : ek_efac p z z s = 0 := by
  by_cases hp : p.Prime
  · rw [ek_efac_of_prime hp, ek_gam_self, zero_mul, neg_zero]
  · exact ek_efac_of_not_prime hp _ _ _

theorem ek_efac_self_right (p : ℕ) (z s : ℂ) : ek_efac p z s z = 0 := by
  by_cases hp : p.Prime
  · rw [ek_efac_of_prime hp, ek_gam_self, mul_zero, neg_zero]
  · exact ek_efac_of_not_prime hp _ _ _

theorem ek_efac_differentiableOn_left (p : ℕ) (z s₂ : ℂ) :
    DifferentiableOn ℂ (fun s => ek_efac p z s s₂) ek_Om := by
  by_cases hp : p.Prime
  · intro s hs
    have h := (ek_gam_differentiableAt hp.two_le z (le_of_lt hs)).mul_const (ek_gam p z s₂)
    have e : (fun s => ek_efac p z s s₂) = fun s => -(ek_gam p z s * ek_gam p z s₂) := by
      funext s
      exact ek_efac_of_prime hp _ _ _
    rw [e]
    exact h.neg.differentiableWithinAt
  · have e : (fun s => ek_efac p z s s₂) = fun _ => 0 := by
      funext s
      exact ek_efac_of_not_prime hp _ _ _
    rw [e]
    exact differentiableOn_const _

theorem ek_efac_differentiableOn_right (p : ℕ) (z s₁ : ℂ) :
    DifferentiableOn ℂ (fun s => ek_efac p z s₁ s) ek_Om := by
  by_cases hp : p.Prime
  · intro s hs
    have h := (ek_gam_differentiableAt hp.two_le z (le_of_lt hs)).const_mul (ek_gam p z s₁)
    have e : (fun s => ek_efac p z s₁ s) = fun s => -(ek_gam p z s₁ * ek_gam p z s) := by
      funext s
      exact ek_efac_of_prime hp _ _ _
    rw [e]
    exact h.neg.differentiableWithinAt
  · have e : (fun s => ek_efac p z s₁ s) = fun _ => 0 := by
      funext s
      exact ek_efac_of_not_prime hp _ _ _
    rw [e]
    exact differentiableOn_const _

theorem ek_Eprod_differentiableOn_left {z : ℂ} (hz : 0 ≤ z.re) {s₂ : ℂ} (h2 : -(1 / 4) ≤ s₂.re) :
    DifferentiableOn ℂ (fun s => ek_Eprod z s s₂) ek_Om := by
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun p s => ek_efac p z s s₂) ek_isOpen_Om ek_summable_majorant
    (Filter.Eventually.of_forall (fun p s hs => ek_efac_norm_le p hz (le_of_lt hs) h2))
    (fun p => (ek_efac_differentiableOn_left p z s₂).continuousOn)
  have hloc := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod
  refine hloc.differentiableOn (Filter.Eventually.of_forall (fun S => ?_)) ek_isOpen_Om
  refine DifferentiableOn.fun_finsetProd (fun p _ => ?_)
  exact (differentiableOn_const _).add (ek_efac_differentiableOn_left p z s₂)

theorem ek_Eprod_differentiableOn_right {z : ℂ} (hz : 0 ≤ z.re) {s₁ : ℂ} (h1 : -(1 / 4) ≤ s₁.re) :
    DifferentiableOn ℂ (fun s => ek_Eprod z s₁ s) ek_Om := by
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun p s => ek_efac p z s₁ s) ek_isOpen_Om ek_summable_majorant
    (Filter.Eventually.of_forall (fun p s hs => ek_efac_norm_le p hz h1 (le_of_lt hs)))
    (fun p => (ek_efac_differentiableOn_right p z s₁).continuousOn)
  have hloc := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod
  refine hloc.differentiableOn (Filter.Eventually.of_forall (fun S => ?_)) ek_isOpen_Om
  refine DifferentiableOn.fun_finsetProd (fun p _ => ?_)
  exact (differentiableOn_const _).add (ek_efac_differentiableOn_right p z s₁)

theorem ek_efac_continuousOn (p : ℕ) (z : ℂ) {K : Set (ℂ × ℂ)}
    (hKO : ∀ x ∈ K, -(1 / 4) < x.1.re ∧ -(1 / 4) < x.2.re) :
    ContinuousOn (fun x : ℂ × ℂ => ek_efac p z x.1 x.2) K := by
  by_cases hp : p.Prime
  · have hg : ContinuousOn (fun s => ek_gam p z s) ek_Om := fun s hs =>
      (ek_gam_differentiableAt hp.two_le z (le_of_lt hs)).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun x : ℂ × ℂ => ek_gam p z x.1) K :=
      hg.comp continuous_fst.continuousOn (fun x hx => (hKO x hx).1)
    have h2 : ContinuousOn (fun x : ℂ × ℂ => ek_gam p z x.2) K :=
      hg.comp continuous_snd.continuousOn (fun x hx => (hKO x hx).2)
    have e : (fun x : ℂ × ℂ => ek_efac p z x.1 x.2) = fun x => -(ek_gam p z x.1 * ek_gam p z x.2) := by
      funext x
      exact ek_efac_of_prime hp _ _ _
    rw [e]
    exact (h1.mul h2).neg
  · have e : (fun x : ℂ × ℂ => ek_efac p z x.1 x.2) = fun _ => 0 := by
      funext x
      exact ek_efac_of_not_prime hp _ _ _
    rw [e]
    exact continuousOn_const

/-- Uniform convergence of the finite Euler products on compact sets. -/
theorem ek_Eprod_tendstoUniformlyOn {z : ℂ} (hz : 0 ≤ z.re) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKO : ∀ x ∈ K, -(1 / 4) < x.1.re ∧ -(1 / 4) < x.2.re) :
    TendstoUniformlyOn (fun n x => ∏ p ∈ Finset.range n, (1 + ek_efac p z x.1 x.2))
      (fun x => ek_Eprod z x.1 x.2) Filter.atTop K := by
  have hprod := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun p (x : ℂ × ℂ) => ek_efac p z x.1 x.2) hK ek_summable_majorant
    (Filter.Eventually.of_forall (fun p x hx =>
      ek_efac_norm_le p hz (le_of_lt (hKO x hx).1) (le_of_lt (hKO x hx).2)))
    (fun p => ek_efac_continuousOn p z hKO)
  exact hprod.tendstoUniformlyOn_finsetRange

/-- The Euler product of the kernel in normalised form. -/
theorem ek_Aker_eq {a b c d : ℂ} (h1 : -(1 / 4) ≤ (b + c).re) (h2 : -(1 / 4) ≤ (a + d).re) :
    Aker a b c d = ek_Eprod (c + d) (b + c) (a + d) := by
  unfold Aker ek_Eprod
  refine tprod_congr (fun p => ?_)
  by_cases hp : p.Prime
  · have hY := ek_one_sub_cpow_ne_zero hp.two_le h1
    have hW := ek_one_sub_cpow_ne_zero hp.two_le h2
    rw [ek_efac_of_prime hp]
    simp only [hp, ↓reduceIte]
    unfold ek_gam
    field_simp
    ring
  · rw [ek_efac_of_not_prime hp, add_zero]
    simp only [hp, ↓reduceIte]

theorem ek_gam_shift_hasDerivAt {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    HasDerivAt (fun t => ek_gam p z (z + t))
      ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hden : 1 - (p : ℂ) ^ (-1 - z) ≠ 0 := ek_one_sub_cpow_ne_zero hp (by linarith)
  have hlin : HasDerivAt (fun t : ℂ => -1 - (z + t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add z).const_sub (-1)
  have hE : HasDerivAt (fun t : ℂ => (p : ℂ) ^ (-1 - (z + t)))
      ((p : ℂ) ^ (-1 - (z + 0)) * Complex.log p * (-1)) 0 := hlin.const_cpow (Or.inl hp0)
  rw [add_zero] at hE
  have hnum := hE.const_sub ((p : ℂ) ^ (-1 - z))
  have hden' := hE.const_sub (1 : ℂ)
  have hdiv := hnum.div hden' (by simpa using hden)
  unfold ek_gam
  convert hdiv using 1
  rw [← Complex.natCast_log]
  simp only [add_zero, sub_self, zero_mul, sub_zero]
  field_simp

theorem ek_pterm_norm_le (p : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖ek_pterm p z‖ ≤ 4 * (64 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hnn : 0 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  by_cases hp : p.Prime
  · have hp2 := hp.two_le
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hx : ‖(p : ℂ) ^ (-1 - z)‖ ≤ (p : ℝ) ^ (-1 : ℝ) := by
      rw [ek_norm_natCast_cpow_neg_one_sub hp2]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hd := ek_one_sub_cpow_norm_ge hp2 (s := z) (by linarith)
    have hlog : Real.log p ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) < 1 / 4)
      have e : (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hq : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 : ℝ) = (p : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    have hnn' : 0 ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hnn'' : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hterm : ‖(Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))‖ ≤
        16 * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
      have hpos' : 0 < ‖1 - (p : ℂ) ^ (-1 - z)‖ := by linarith
      rw [norm_div, norm_mul, div_le_iff₀ hpos', Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog0]
      calc Real.log p * ‖(p : ℂ) ^ (-1 - z)‖
          ≤ (4 * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul hlog hx (norm_nonneg _) (by positivity)
        _ = 16 * (p : ℝ) ^ (-(3 / 4) : ℝ) * (1 / 4) := by
            rw [← hq]
            ring
        _ ≤ 16 * (p : ℝ) ^ (-(3 / 4) : ℝ) * ‖1 - (p : ℂ) ^ (-1 - z)‖ :=
            mul_le_mul_of_nonneg_left hd (by positivity)
    have hq2 : (p : ℝ) ^ (-(3 / 2) : ℝ) =
        (p : ℝ) ^ (-(3 / 4) : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    rw [ek_pterm_of_prime hp, norm_pow, hq2]
    have h := pow_le_pow_left₀ (norm_nonneg _) hterm 2
    calc ‖(Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))‖ ^ 2
        ≤ (16 * (p : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 := h
      _ = 4 * (64 * ((p : ℝ) ^ (-(3 / 4) : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ))) := by ring
  · rw [ek_pterm_of_not_prime hp, norm_zero]
    positivity

theorem ek_summable_pterm {z : ℂ} (hz : 0 ≤ z.re) : Summable (fun p : ℕ => ek_pterm p z) :=
  Summable.of_norm_bounded (ek_summable_majorant.mul_left 4) (fun p => ek_pterm_norm_le p hz)

theorem ek_Pfun_eq (z : ℂ) : Pfun z = deriv Zl (1 + z) - ∑' p : ℕ, ek_pterm p z := rfl

theorem ek_Cfun_eq (z : ℂ) :
    Cfun z = riemannZeta (1 - z) * riemannZeta (1 + z) * ek_Eprod z 0 0 := by
  have h : Aker (-z) 0 0 z = ek_Eprod z 0 0 := by
    rw [ek_Aker_eq (by simp) (by simp)]
    simp
  unfold Cfun
  rw [h]

end

end GouLegendre
