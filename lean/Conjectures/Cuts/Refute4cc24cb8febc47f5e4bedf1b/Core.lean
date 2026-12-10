import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDiscreteAngularMeanSquare
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.Algebra
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.AbelPsi
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.PrincipalLower
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.AntidiagUpper

namespace RefuteMatchingBudget
noncomputable section

open Finset MeasureTheory Set Filter
open scoped Classical

/-! ### Character prime sums, orthogonality, and finite-window transfer -/

def charPrimeSum (p N j : ℕ) (χ : DirichletCharacter ℂ p) (η θ : ℝ) : ℂ :=
  ∑' n : ℕ, (χ (n : ZMod p) * (aReal N j η n : ℂ)) *
    Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_dirichlet_le_one {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) (x : ZMod p) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : (χ u) ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ u‖ ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
    have h1 : ‖χ u‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
        linarith
      · have := one_lt_pow₀ hgt hpos.ne'
        linarith
    exact h1.le
  · rw [MulChar.map_nonunit χ hx, norm_zero]
    exact zero_le_one

private lemma char_neg_one_eq_ofReal_re {p : ℕ} (χ : DirichletCharacter ℂ p) :
    χ (-1 : ZMod p) = ((χ (-1 : ZMod p)).re : ℂ) := by
  rcases χ.even_or_odd with h | h
  · change χ (-1 : ZMod p) = 1 at h
    simp [h]
  · change χ (-1 : ZMod p) = -1 at h
    simp [h]

private lemma char_neg_one_abs_re {p : ℕ} (χ : DirichletCharacter ℂ p) :
    |(χ (-1 : ZMod p)).re| = 1 := by
  rcases χ.even_or_odd with h | h
  · change χ (-1 : ZMod p) = 1 at h
    simp [h]
  · change χ (-1 : ZMod p) = -1 at h
    simp [h]

private lemma charPrimeSum_one {p N j : ℕ} (hp : p.Prime) (η θ : ℝ) :
    charPrimeSum p N j (1 : DirichletCharacter ℂ p) η θ = principalSum p N j η θ := by
  unfold charPrimeSum principalSum
  refine tsum_congr fun n => ?_
  split_ifs with hdvd
  · have hz : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    have hnu : ¬ IsUnit ((0 : ZMod p)) := by
      have : Fact p.Prime := ⟨hp⟩
      exact not_isUnit_zero
    rw [hz, MulChar.map_nonunit _ hnu, zero_mul]
  · have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hdvd).symm
    have hu : IsUnit ((n : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr hcop
    rw [MulChar.one_apply hu, one_mul]

private lemma charPrimeSum_continuous {p N j : ℕ} [NeZero p] (hN : 0 < N)
    (χ : DirichletCharacter ℂ p) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    Continuous (charPrimeSum p N j χ η) := by
  unfold charPrimeSum
  refine continuous_tsum (fun n => by fun_prop) (summable_aReal (j := j) hN hη1) fun n θ => ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (aReal_nonneg hη1 n)]
  calc
    ‖χ (n : ZMod p)‖ * aReal N j η n ≤ 1 * aReal N j η n :=
      mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ _) (aReal_nonneg hη1 n)
    _ = aReal N j η n := one_mul _

private lemma norm_charPrimeSum_le {p N j : ℕ} [NeZero p] (hN : 0 < N)
    (χ : DirichletCharacter ℂ p) {η : ℝ} (hη1 : η ≤ 1 / 16) (θ : ℝ) :
    ‖charPrimeSum p N j χ η θ‖ ≤ ∑' n : ℕ, aReal N j η n := by
  unfold charPrimeSum
  have hs : Summable (fun n : ℕ =>
      ‖(χ (n : ZMod p) * (aReal N j η n : ℂ)) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_aReal (j := j) hN hη1)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (aReal_nonneg hη1 n)]
    exact (mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ _) (aReal_nonneg hη1 n)).trans_eq
      (one_mul _)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine hs.tsum_le_tsum (fun n => ?_) (summable_aReal (j := j) hN hη1)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (aReal_nonneg hη1 n)]
  exact (mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ _) (aReal_nonneg hη1 n)).trans_eq
    (one_mul _)

private lemma sum_all_char_sign_avg {p N j : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (hN : 0 < N)
    {η : ℝ} (hη1 : η ≤ 1 / 16) :
    (∑ χ : DirichletCharacter ℂ p, (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η)) =
      antidiagSum p N j η := by
  let a : DirichletCharacter ℂ p → ℕ → ℂ := fun χ n => χ (n : ZMod p) * (aReal N j η n : ℂ)
  let w : ℕ × ℕ → ℝ := fun q =>
    aReal N j η q.1 * aReal N j η q.2 *
      (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2
  have ha_sum : ∀ χ : DirichletCharacter ℂ p, Summable (fun n : ℕ => ‖a χ n‖) := by
    intro χ
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_aReal (j := j) hN hη1)
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n)]
    exact (mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ _) (aReal_nonneg hη1 n)).trans_eq
      (one_mul _)
  have hprod_sum : Summable (fun q : ℕ × ℕ => aReal N j η q.1 * aReal N j η q.2) :=
    (summable_aReal (j := j) hN hη1).mul_of_nonneg (summable_aReal (j := j) hN hη1)
      (aReal_nonneg hη1) (aReal_nonneg hη1)
  have hterm_sum : ∀ χ : DirichletCharacter ℂ p,
      Summable (fun q : ℕ × ℕ =>
        χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
          (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))) := by
    intro χ
    refine Summable.of_norm_bounded (g := fun q : ℕ × ℕ => aReal N j η q.1 * aReal N j η q.2)
      hprod_sum fun q => ?_
    dsimp only [a]
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (aReal_nonneg hη1 q.1), Real.norm_of_nonneg (aReal_nonneg hη1 q.2),
      Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_dirichlet_le_one χ (-1 : ZMod p)
    have h2 := norm_dirichlet_le_one χ (q.1 : ZMod p)
    have h3 := norm_dirichlet_le_one χ (q.2 : ZMod p)
    have hs : (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))
      rw [← sq_abs]
      nlinarith only [this, abs_nonneg (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)))]
    have ha1 := aReal_nonneg hη1 q.1 (N := N) (j := j)
    have ha2 := aReal_nonneg hη1 q.2 (N := N) (j := j)
    calc
      ‖χ (-1 : ZMod p)‖ * (‖χ (q.1 : ZMod p)‖ * aReal N j η q.1 *
          (‖χ (q.2 : ZMod p)‖ * aReal N j η q.2) *
          Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) ^ 2)
          ≤ 1 * (1 * aReal N j η q.1 * (1 * aReal N j η q.2) * 1) := by gcongr
      _ = aReal N j η q.1 * aReal N j η q.2 := by ring
  have havg_eq : ∀ χ : DirichletCharacter ℂ p,
      (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η) =
        (∑' q : ℕ × ℕ, χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
          (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))).re := by
    intro χ
    have hdisc := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDiscreteAngularMeanSquare
      N hN (a χ) (ha_sum χ)
    dsimp only at hdisc
    have hdef : avgDef (charPrimeSum p N j χ η) =
        ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|) *
          ‖∑' n : ℕ, a χ n *
            Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := rfl
    rw [hdef, hdisc, tsum_mul_left]
    have hre : (χ (-1 : ZMod p)).re *
        (∑' q : ℕ × ℕ, a χ q.1 * star (a χ q.2) *
          (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ)).re =
        (((χ (-1 : ZMod p)).re : ℂ) *
          ∑' q : ℕ × ℕ, a χ q.1 * star (a χ q.2) *
            (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ)).re := by
      simp [Complex.mul_re]
    rw [hre, ← char_neg_one_eq_ofReal_re χ]
  calc
    (∑ χ : DirichletCharacter ℂ p, (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η))
        = ∑ χ : DirichletCharacter ℂ p,
            (∑' q : ℕ × ℕ, χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
              (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))).re :=
      Finset.sum_congr rfl fun χ _ => havg_eq χ
    _ = (∑ χ : DirichletCharacter ℂ p,
          ∑' q : ℕ × ℕ, χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
            (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))).re :=
      (Complex.re_sum _ _).symm
    _ = (∑' q : ℕ × ℕ, ∑ χ : DirichletCharacter ℂ p,
          χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
            (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))).re := by
      rw [← Summable.tsum_finsetSum (fun χ _ => hterm_sum χ)]
    _ = (∑' q : ℕ × ℕ,
          ((if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then ((p - 1 : ℕ) : ℝ) * w q else 0 : ℝ) : ℂ)).re := by
      congr 1
      refine tsum_congr fun q => ?_
      have hfactor : (∑ χ : DirichletCharacter ℂ p,
            χ (-1 : ZMod p) * (a χ q.1 * star (a χ q.2) *
              (((Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 : ℝ) : ℂ))) =
          (∑ χ : DirichletCharacter ℂ p,
            ((χ (-1 : ZMod p)).re : ℂ) * (χ (q.1 : ZMod p) * star (χ (q.2 : ZMod p)))) * (w q : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        dsimp only [a, w]
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← char_neg_one_eq_ofReal_re χ]
        push_cast
        ring
      rw [hfactor, sum_char_sign_mul_star hp hp3 q.1 q.2]
      split_ifs <;> simp
    _ = ∑' q : ℕ × ℕ, if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then ((p - 1 : ℕ) : ℝ) * w q else 0 := by
      have hw_sum : Summable (fun q : ℕ × ℕ =>
          if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then ((p - 1 : ℕ) : ℝ) * w q else 0) := by
        refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_)
          (hprod_sum.mul_left ((p - 1 : ℕ) : ℝ))
        · split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)) (sq_nonneg _))
          · exact le_rfl
        · split_ifs
          · dsimp only [w]
            have hs : (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2 ≤ 1 := by
              have := Real.abs_sinc_le_one (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))
              rw [← sq_abs]
              nlinarith only [this, abs_nonneg (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)))]
            calc
              ((p - 1 : ℕ) : ℝ) * (aReal N j η q.1 * aReal N j η q.2 *
                  Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) ^ 2)
                  ≤ ((p - 1 : ℕ) : ℝ) * (aReal N j η q.1 * aReal N j η q.2 * 1) := by
                have := aReal_nonneg hη1 q.1 (N := N) (j := j)
                have := aReal_nonneg hη1 q.2 (N := N) (j := j)
                gcongr
              _ = ((p - 1 : ℕ) : ℝ) * (aReal N j η q.1 * aReal N j η q.2) := by ring
          · exact mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _))
      have hmap := Complex.ofRealCLM.map_tsum hw_sum
      change (∑' q : ℕ × ℕ, Complex.ofRealCLM
        (if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then ((p - 1 : ℕ) : ℝ) * w q else 0)).re = _
      rw [← hmap]
      simp
    _ = antidiagSum p N j η := by
      unfold antidiagSum
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      split_ifs <;> simp [w, hp1]

private lemma neg_prim_sum_charPrimeSum {p N j : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (hN : 0 < N)
    {η : ℝ} (hη1 : η ≤ 1 / 16) :
    -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive),
        (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η)) =
      avgDef (principalSum p N j η) - antidiagSum p N j η := by
  rw [prim_eq_univ_erase_one hp]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ p => (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η))
    (Finset.mem_univ (1 : DirichletCharacter ℂ p))
  rw [sum_all_char_sign_avg hp hp3 hN hη1] at h1
  have hone_val : ((1 : DirichletCharacter ℂ p) (-1 : ZMod p)).re = 1 := by
    have hu : IsUnit (-1 : ZMod p) := isUnit_one.neg
    rw [MulChar.one_apply hu]
    simp
  have hone_sum : charPrimeSum p N j (1 : DirichletCharacter ℂ p) η = principalSum p N j η := by
    ext θ
    exact charPrimeSum_one hp η θ
  rw [hone_val, one_mul, hone_sum] at h1
  linarith

/-! ### Finite-window transfer bound from `Jn` to `charPrimeSum` -/

private lemma avgDef_sub_le_of_pointwise {f g : ℝ → ℂ} {D M : ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hbf : ∃ Bf : ℝ, ∀ θ, ‖f θ‖ ≤ Bf) (hbg : ∀ θ, ‖g θ‖ ≤ M)
    (hD : 0 ≤ D) (_hM : 0 ≤ M)
    (hpt : ∀ θ : ℝ, |θ| ≤ 1 → ‖f θ + g θ‖ ≤ D) :
    |avgDef f - avgDef g| ≤ D * (2 * M + D) := by
  obtain ⟨Bf, hBf⟩ := hbf
  have hif := integrableOn_avg_of_bound hmf hBf
  have hig := integrableOn_avg_of_bound hmg hbg
  have hsub : avgDef f - avgDef g =
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2) := by
    unfold avgDef
    rw [← integral_sub hif hig]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => by ring
  have htent : (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|)) = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ConcentratedKernel84.triangle_integral
  have hi_diff : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2))
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
    have : (fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)) =
        fun θ => (1 - |θ|) * ‖f θ‖ ^ 2 - (1 - |θ|) * ‖g θ‖ ^ 2 := by ext θ; ring
    rw [this]
    exact hif.sub hig
  have hi_rhs : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (D * (2 * M + D)))
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    ((continuous_const.sub continuous_abs).mul continuous_const).integrableOn_Icc
  rw [hsub]
  have h1 := norm_integral_le_integral_norm
    (f := fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2))
    (μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))
  simp only [Real.norm_eq_abs] at h1
  have h2 : (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, |(1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)|) ≤
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|) * (D * (2 * M + D)) := by
    refine setIntegral_mono_on hi_diff.abs hi_rhs measurableSet_Icc fun θ hθ => ?_
    have hθ1 : |θ| ≤ 1 := abs_le.mpr hθ
    have hw : 0 ≤ 1 - |θ| := sub_nonneg.mpr hθ1
    rw [abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hdiff : |‖f θ‖ - ‖g θ‖| ≤ D := by
      have htri : |‖f θ‖ - ‖-g θ‖| ≤ ‖f θ - (-g θ)‖ := abs_norm_sub_norm_le (f θ) (-g θ)
      rw [norm_neg, sub_neg_eq_add] at htri
      exact htri.trans (hpt θ hθ1)
    have hf_le : ‖f θ‖ ≤ M + D := by
      have := (abs_le.mp hdiff).2
      linarith [hbg θ]
    have hfac : ‖f θ‖ ^ 2 - ‖g θ‖ ^ 2 = (‖f θ‖ - ‖g θ‖) * (‖f θ‖ + ‖g θ‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum_le : ‖f θ‖ + ‖g θ‖ ≤ 2 * M + D := by linarith [hbg θ]
    exact mul_le_mul hdiff hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) hD
  rw [integral_mul_const, htent, one_mul] at h2
  exact h1.trans h2

private lemma tail_delta_bound {p N j : ℕ}
    (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ}
    (hη0 : (2 : ℝ) ^ (-24 : ℝ) ≤ η) (hη1 : η ≤ 1 / 16) :
    let R := 80 * Real.log (2 * (p : ℝ)) + 440 + (2 : ℝ) ^ 40 * Real.sqrt (2 * (p : ℝ)) / η ^ 2
    let gammaMoment := fun k : ℕ => (k.factorial : ℝ) / (84 : ℝ) ^ (k + 1)
    let A := fun k : ℕ => (k : ℝ) + 1 + 5 / 2
    let Q := fun k m : ℕ =>
      (A k) ^ 2 * gammaMoment (k + m) + (2 * A k + 1) * 91 * gammaMoment (k + m + 1) +
        91 ^ 2 * gammaMoment (k + m + 2)
    let tailConstant := fun M k : ℕ =>
      (5 / 2 : ℝ) * (1 / (M : ℝ)) ^ (k + 1) * Real.exp (-84 / (M : ℝ)) + 2 * Q k 0
    2 ≤ R ∧
    tailConstant N j * (2 / R) * (4 + Real.log ((p : ℝ) * (2 + R)) / 2) ≤
      (2 / 100000 : ℝ) * ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) /
        Real.sqrt (N : ℝ) := by
  intro R gammaMoment A Q tailConstant
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN2 : N ≤ 8000000000000000000 := by omega
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2p_eq : 2 * (p : ℝ) = (N : ℝ) := by exact_mod_cast hN.symm
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hη0
  have hηsq_ub : η ^ 2 ≤ (1 / 256 : ℝ) := by
    have := pow_le_pow_left₀ hη_pos.le hη1 2
    linarith
  have hηsq_lb : (1 / (2 : ℝ) ^ 48) ≤ η ^ 2 := by
    have h1 : ((2 : ℝ) ^ (-24 : ℝ)) ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hη0 2
    have h2 : ((2 : ℝ) ^ (-24 : ℝ)) ^ 2 = 1 / (2 : ℝ) ^ 48 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-24 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      have : (-24 : ℝ) * (2 : ℕ) = -((48 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    exact h2.symm.trans_le h1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogN_ub : Real.log (N : ℝ) ≤ 44 := by
    have := Real.log_le_log hNr_pos (show (N : ℝ) ≤ 8000000000000000000 by exact_mod_cast hN2)
    linarith [log_8e18_lt]
  have hsqN_lb : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNr_pos.le]
    exact_mod_cast hN1
  have hsqN_ub : Real.sqrt (N : ℝ) ≤ 3000000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (N : ℝ) ≤ 8000000000000000000 := by exact_mod_cast hN2
    linarith
  -- Lower bound on R: R ≥ 2^48 * √N
  have hR_lb : (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) ≤ R := by
    dsimp only [R]
    rw [h2p_eq]
    have hdiv : (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ 40 * Real.sqrt (N : ℝ) / η ^ 2 := by
      rw [le_div_iff₀ (pow_pos hη_pos 2)]
      calc
        (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) * η ^ 2
            ≤ (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) * (1 / 256) := by gcongr
        _ = (2 : ℝ) ^ 40 * Real.sqrt (N : ℝ) := by ring
    linarith
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) := by
      calc
        (2 : ℝ) ≤ (2 : ℝ) ^ 48 * 2000000000 := by norm_num
        _ ≤ (2 : ℝ) ^ 48 * Real.sqrt (N : ℝ) := by gcongr
    linarith
  refine ⟨hR2, ?_⟩
  -- Upper bound on 4 + log(p * (2 + R)) / 2 ≤ 100
  have hlog_R : 4 + Real.log ((p : ℝ) * (2 + R)) / 2 ≤ 100 := by
    have hR_ub : 2 + R ≤ (2 : ℝ) ^ 122 := by
      dsimp only [R]
      rw [h2p_eq]
      have hdiv : (2 : ℝ) ^ 40 * Real.sqrt (N : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ 88 * 3000000000 := by
        rw [div_le_iff₀ (pow_pos hη_pos 2)]
        calc
          (2 : ℝ) ^ 40 * Real.sqrt (N : ℝ)
              ≤ (2 : ℝ) ^ 40 * 3000000000 := by gcongr
          _ = (2 : ℝ) ^ 88 * 3000000000 * (1 / (2 : ℝ) ^ 48) := by norm_num
          _ ≤ (2 : ℝ) ^ 88 * 3000000000 * η ^ 2 := by gcongr
      have hnum : 2 + 80 * 44 + 440 + (2 : ℝ) ^ 88 * 3000000000 ≤ (2 : ℝ) ^ 122 := by norm_num
      linarith
    have hp_ub : (p : ℝ) ≤ (2 : ℝ) ^ 62 := by
      have : (p : ℝ) ≤ 4000000000000000000 := by exact_mod_cast hp2
      linarith [show (4000000000000000000 : ℝ) ≤ (2 : ℝ) ^ 62 by norm_num]
    have hprod_ub : (p : ℝ) * (2 + R) ≤ (2 : ℝ) ^ 184 := by
      calc
        (p : ℝ) * (2 + R) ≤ (2 : ℝ) ^ 62 * (2 : ℝ) ^ 122 := by gcongr
        _ = (2 : ℝ) ^ 184 := by norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hlog_prod : Real.log ((p : ℝ) * (2 + R)) ≤ 184 := by
      calc
        Real.log ((p : ℝ) * (2 + R)) ≤ Real.log ((2 : ℝ) ^ 184) :=
          Real.log_le_log (by positivity) hprod_ub
        _ = 184 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 184 * 1 := by gcongr
        _ = 184 := mul_one _
    linarith
  -- Upper bound on tailConstant N j
  set B : ℝ := (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by positivity))
  have hj60 : (j : ℝ) ≤ 60 := by exact_mod_cast hj
  have hfac_B : ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) ≤ 1220 * B := by
    have := factorial_div_84_le_gamma hj
    dsimp only [B]
    linarith
  have htail_le : tailConstant N j ≤ 20000000 * B := by
    set F : ℝ := ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)
    have hF_nn : 0 ≤ F := by dsimp only [F]; positivity
    have hgm0 : gammaMoment j ≤ F := by
      dsimp only [gammaMoment, F]
      gcongr
      exact Nat.le_succ j
    have hgm1 : gammaMoment (j + 1) = (1 / 84 : ℝ) * F := by
      dsimp only [gammaMoment, F]
      rw [pow_succ]; ring
    have hgm2 : gammaMoment (j + 2) ≤ (1 / 100 : ℝ) * F := by
      dsimp only [gammaMoment, F]
      have hfac2 : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
        rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
      have hpow2 : (84 : ℝ) ^ (j + 2 + 1) = 84 ^ 2 * (84 : ℝ) ^ (j + 1) := by
        rw [show j + 2 + 1 = (j + 1) + 2 by omega, pow_add]; ring
      rw [hfac2, hpow2]
      calc
        ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) / (84 ^ 2 * (84 : ℝ) ^ (j + 1))
            = (((j : ℝ) + 2) / 84 ^ 2) * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) := by ring
        _ ≤ (1 / 100 : ℝ) * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) := by
          have : ((j : ℝ) + 2) / 84 ^ 2 ≤ 1 / 100 := by linarith
          gcongr
    have hA_le : A j ≤ 64 := by dsimp only [A]; linarith
    have hA_nn : 0 ≤ A j := by dsimp only [A]; positivity
    have hQ_le : Q j 0 ≤ 5000 * F := by
      dsimp only [Q]
      simp only [add_zero]
      have ht1 : (A j) ^ 2 * gammaMoment j ≤ 64 ^ 2 * F := by gcongr
      have ht2 : (2 * A j + 1) * 91 * gammaMoment (j + 1) ≤ (2 * 64 + 1) * 91 * ((1 / 84 : ℝ) * F) := by
        rw [hgm1]; gcongr
      have ht3 : 91 ^ 2 * gammaMoment (j + 2) ≤ 91 ^ 2 * ((1 / 100 : ℝ) * F) := by gcongr
      linarith
    have hfirst : (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) ≤ 3 * F := by
      have hexp1 : Real.exp (-84 / (N : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hNr_pos.le)
      have hN84 : 1 / (N : ℝ) ≤ 1 / 84 := by
        have : (84 : ℝ) ≤ (N : ℝ) := by
          have : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith
        exact one_div_le_one_div_of_le (by norm_num) this
      have hfac1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
      calc
        (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ))
            ≤ (5 / 2 : ℝ) * (1 / 84 : ℝ) ^ (j + 1) * 1 := by gcongr
        _ = (5 / 2 : ℝ) * (1 / (84 : ℝ) ^ (j + 1)) := by rw [one_div_pow, mul_one]
        _ ≤ 3 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) := by gcongr; norm_num
    dsimp only [tailConstant]
    have h1 : (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) + 2 * Q j 0 ≤
        10003 * F := by linarith
    calc
      (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) + 2 * Q j 0
          ≤ 10003 * F := h1
      _ ≤ 10003 * (1220 * B) := by gcongr
      _ ≤ 20000000 * B := by linarith
  have hlog_nn : 0 ≤ 4 + Real.log ((p : ℝ) * (2 + R)) / 2 := by
    have : 1 ≤ (p : ℝ) * (2 + R) := by
      have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      nlinarith only [hp1r, hR2]
    have := Real.log_nonneg this
    linarith
  have htail_nn : 0 ≤ tailConstant N j := by dsimp only [tailConstant, Q, gammaMoment, A]; positivity
  have h2R_le : 2 / R ≤ 2 / ((2 : ℝ) ^ 48 * Real.sqrt (N : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hR_lb
  calc
    tailConstant N j * (2 / R) * (4 + Real.log ((p : ℝ) * (2 + R)) / 2)
        ≤ (20000000 * B) * (2 / ((2 : ℝ) ^ 48 * Real.sqrt (N : ℝ))) * 100 := by gcongr
    _ = ((4000000000 : ℝ) / (2 : ℝ) ^ 48) * B / Real.sqrt (N : ℝ) := by ring
    _ ≤ (2 / 100000 : ℝ) * B / Real.sqrt (N : ℝ) := by
      have hnum : (4000000000 : ℝ) / (2 : ℝ) ^ 48 ≤ 2 / 100000 := by norm_num
      gcongr

private lemma transfer_sum_bound (hpsi : SchoenfeldPsiHyp) {p N j : ℕ} [NeZero p]
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ}
    (hη0 : (2 : ℝ) ^ (-24 : ℝ) ≤ η) (hη1 : η ≤ 1 / 16)
    (Jfixed : DirichletCharacter ℂ p → ℝ → ℂ)
    (hmeas : ∀ χ : DirichletCharacter ℂ p, χ.IsPrimitive → Measurable (Jfixed χ))
    (hbnd : ∀ χ : DirichletCharacter ℂ p, χ.IsPrimitive → ∃ M : ℝ, ∀ θ, ‖Jfixed χ θ‖ ≤ M)
    (hpt : ∀ χ : DirichletCharacter ℂ p, χ.IsPrimitive → ∀ θ : ℝ, |θ| ≤ 1 →
      ‖Jfixed χ θ + charPrimeSum p N j χ η θ‖ ≤
        (2 / 100000 : ℝ) * ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) /
          Real.sqrt (N : ℝ)) :
    |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive),
        (χ (-1 : ZMod p)).re * avgDef (Jfixed χ)) -
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive),
        (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η))| ≤
      (1 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1 : 4000000000000000000 ≤ N := by omega
  set B : ℝ := (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by positivity))
  set D : ℝ := (2 / 100000 : ℝ) * B / Real.sqrt (N : ℝ)
  set M : ℝ := 2 * Real.sqrt (N : ℝ) * B
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hS_bnd : ∀ χ : DirichletCharacter ℂ p, ∀ θ : ℝ, ‖charPrimeSum p N j χ η θ‖ ≤ M := fun χ θ =>
    (norm_charPrimeSum_le hN_pos χ hη1 θ).trans
      ((sum_aReal_le hpsi hp hp1 hp2 hN hj hη1).trans_eq (by dsimp only [M, B]; ring))
  have hD_le_M : D ≤ Real.sqrt (N : ℝ) * B := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt zero_le_one hNr_pos.le]; exact_mod_cast (by omega : 1 ≤ N)
    dsimp only [D]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNr_pos)]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
      nlinarith only [hsq1]
    calc
      (2 / 100000 : ℝ) * B ≤ B := by linarith
      _ = 1 * B := (one_mul B).symm
      _ ≤ (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * B := mul_le_mul_of_nonneg_right hsq2 hB_pos.le
      _ = Real.sqrt (N : ℝ) * B * Real.sqrt (N : ℝ) := by ring
  have hDM : D * (2 * M + D) ≤ (1 / 10000 : ℝ) * B ^ 2 := by
    have hsum : 2 * M + D ≤ 5 * Real.sqrt (N : ℝ) * B := by dsimp only [M]; linarith
    have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
    calc
      D * (2 * M + D) ≤ D * (5 * Real.sqrt (N : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum hD_nn
      _ = (2 / 100000 : ℝ) * B / Real.sqrt (N : ℝ) * (5 * Real.sqrt (N : ℝ) * B) := rfl
      _ = (1 / 10000 : ℝ) * B ^ 2 := by field_simp [hsq_ne]; ring
  set prim := Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive)
  have hcard : (prim.card : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : prim.card ≤ Fintype.card (DirichletCharacter ℂ p) := Finset.card_le_univ prim
    have h2 : Fintype.card (DirichletCharacter ℂ p) = p.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
    have h3 : p.totient ≤ p := Nat.totient_le p
    have h4 : prim.card ≤ p := h1.trans (h2.le.trans h3)
    have h5 : (prim.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast h4
    have h6 : (N : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hN
    linarith
  have hsum_err : |(∑ χ ∈ prim, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ)) -
      (∑ χ ∈ prim, (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η))| ≤
      (1 / 20000 : ℝ) * (N : ℝ) * B ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_sum : (∑ χ ∈ prim, |(χ (-1 : ZMod p)).re * avgDef (Jfixed χ) -
          (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η)|) ≤
        ∑ _χ ∈ prim, (1 / 10000 : ℝ) * B ^ 2 := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
      rw [← mul_sub, abs_mul, char_neg_one_abs_re, one_mul]
      exact (avgDef_sub_le_of_pointwise (hmeas χ hprim)
        (charPrimeSum_continuous hN_pos χ hη1).measurable (hbnd χ hprim)
        (hS_bnd χ) hD_nn hM_nn (hpt χ hprim)).trans hDM
    calc
      (∑ χ ∈ prim, |(χ (-1 : ZMod p)).re * avgDef (Jfixed χ) -
          (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η)|)
          ≤ ∑ _χ ∈ prim, (1 / 10000 : ℝ) * B ^ 2 := hpt_sum
      _ = (prim.card : ℝ) * ((1 / 10000 : ℝ) * B ^ 2) := by simp
      _ ≤ ((N : ℝ) / 2) * ((1 / 10000 : ℝ) * B ^ 2) := by gcongr
      _ = (1 / 20000 : ℝ) * (N : ℝ) * B ^ 2 := by ring
  -- Compare (1 / 20000) * N * B^2 ≤ (1 / 1000) * T1_j
  have hB2 : B ^ 2 = (1 / ((7056 : ℝ) ^ (j + 1) * 84)) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2))) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : -((j : ℝ) + 3 / 2) * (2 : ℕ) = -(((2 * j + 3 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    congr 2
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hratio : 1 / ((7056 : ℝ) ^ (j + 1) * 84) ≤
      2 * ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ))) := by
    have hpow : ((7066 : ℝ) / 7056) ^ (j + 1) ≤ (11 / 10 : ℝ) := by
      have h1 : ((7066 : ℝ) / 7056) ^ (j + 1) ≤ ((7066 : ℝ) / 7056) ^ (61 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : ((7066 : ℝ) / 7056) ^ (61 : ℕ) ≤ 11 / 10 := by norm_num
      exact h1.trans h2
    rw [div_pow, div_le_iff₀ (by positivity)] at hpow
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      (7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)
          ≤ ((11 / 10 : ℝ) * (7056 : ℝ) ^ (j + 1)) * (8406 / 100 : ℝ) := by gcongr
      _ = ((11 / 10 : ℝ) * (8406 / 100 : ℝ) / 84) * ((7056 : ℝ) ^ (j + 1) * 84) := by ring
      _ ≤ (2 * (3 / 4 : ℝ)) * ((7056 : ℝ) ^ (j + 1) * 84) := by
        have : (11 / 10 : ℝ) * (8406 / 100 : ℝ) / 84 ≤ 2 * (3 / 4 : ℝ) := by norm_num
        gcongr
  have hT1_lb : B ^ 2 ≤
      2 * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
    rw [hB2]
    have h2nd : 0 ≤ (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)) := by positivity
    have hsum : 1 / ((7056 : ℝ) ^ (j + 1) * 84) ≤
        2 * ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by linarith
    calc
      1 / ((7056 : ℝ) ^ (j + 1) * 84) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2
          ≤ (2 * ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)))) *
              (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 := by gcongr
      _ = _ := by ring
  refine hsum_err.trans ?_
  calc
    (1 / 20000 : ℝ) * (N : ℝ) * B ^ 2
        ≤ (1 / 20000 : ℝ) * (N : ℝ) *
            (2 * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
              ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)))) := by gcongr
    _ = (1 / 10000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
            (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by ring
    _ ≤ (1 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
            (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by gcongr; norm_num

/-! ### Main refutation core theorem -/

def FinitePrimeMomentTailHyp : Prop := (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    let gammaMoment := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*gammaMoment (j+k)+(2*A j+1)*91*gammaMoment (j+k+1)+91^2*gammaMoment (j+k+2)
    let tailConstant := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (R η θ : ℝ), 2 ≤ R → 0 < η → η ≤ 1/16 → |θ| ≤ 1 →
        ‖(((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ+(∑' n : ℕ, coeff q N j χ η θ n)‖ ≤
          tailConstant N j*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2))

theorem refute_core :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
    SchoenfeldPsiHyp →
    FinitePrimeMomentTailHyp →
    ¬ (by
      classical
      exact
        let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
        let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
        let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
          if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
        let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
          (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
        let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
          deriv χ.LFunction z / χ.LFunction z
        let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
          (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
        let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
          if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
        let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
          ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
        let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
          let a : ℝ := (P q χ).re
          let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
          let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
          (e : ℂ)*Z q χ R u+(b : ℂ)
        let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
          let a := P q χ
          let s := point η y
          let S := point (5/2) y
          (G ((S+a)/2)-G ((s+a)/2))/2 +
            ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
              then K q χ η y γ else 0
        let sinc : ℝ → ℝ := fun x =>
          if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
        let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
        let W : ℂ → ℂ → ℂ := fun s t =>
          Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
            Complex.Gamma (s+t+1) * mellin w (s+t+1)
        let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
            (j : ℕ) (R η θ : ℝ) =>
          ∫ u : ℝ in Set.Ioi (0 : ℝ),
            let x := Real.exp u/(N : ℝ)
            B q χ R η u *
              ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
        let prim := fun (q : ℕ) [NeZero q] =>
          Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
        let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
          (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
            ∑ j ∈ Finset.range 65,
              let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
              let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
              (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
        let Pmain := fun N : ℕ =>
          (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
            (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
        let R := fun (q : ℕ) (η : ℝ) =>
          80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
        let E := fun (N : ℕ) (η : ℝ) =>
          (N : ℝ)^(2*η)/(N.totient : ℝ)*(Real.exp 84/4)*
            (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
              if hq : q = 0 then 0 else
                ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R q η) η θ)
        let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
            (j : ℕ) (R η θ : ℝ) =>
          (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
        let wj := fun (ρ : ℝ) (j : ℕ) =>
          (Nat.choose 64 j : ℝ)*ρ^(2*(j : ℝ)-64)
        let avg := fun (f : ℝ → ℂ) =>
          ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖f θ‖^2
        let valid := fun (q : ℕ) [NeZero q]
            (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
          (∀ v ∈ pairs, ∀ u ∈ pairs, v.1 = u.1 ∨ v.2 = u.2 → v = u) ∧
            (∀ v ∈ pairs, v.1 ∈ prim q ∧ v.2 ∈ prim q ∧
              v.1 (-1 : ZMod q) = 1 ∧ v.2 (-1 : ZMod q) = -1)
        let cost := fun (q N : ℕ) [NeZero q] (η ρ : ℝ)
            (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
          let rest := (prim q \ pairs.image Prod.fst) \ pairs.image Prod.snd
          let Jfixed := fun χ j => Jn q N χ j (R q η) η
          let lossD := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wj ρ j*
            avg (fun θ => Jfixed v.1 j θ-Jfixed v.2 j θ)
          let lossA := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, 2*wj ρ j*
            (avg (Jfixed v.1 j)+avg (Jfixed v.2 j))
          let lossU := ∑ χ ∈ rest, ∑ j ∈ Finset.range 65, wj ρ j*avg (Jfixed χ j)
          Real.sqrt (lossD*lossA)+lossU
        let wholeCost := fun (N : ℕ) (η : ℝ) (ρ : ℕ → ℝ)
            (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
          Real.exp 84 * ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
            if hq : q = 0 then 0 else @cost q N ⟨hq⟩ η (ρ q) (pairs q)
        let certified := fun (N : ℕ) (η : ℝ) (ρ : ℕ → ℝ)
            (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
          (∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), 0 < ρ q) ∧
          (∀ (q : ℕ) [NeZero q], q ∈ N.divisors.filter (fun q => 3 ≤ q) → valid q (pairs q)) ∧
          wholeCost N η ρ pairs ≤ (11/20 : ℝ)*(N : ℝ)
        ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
          ∃ (η : ℝ) (ρ : ℕ → ℝ)
            (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)),
            (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ certified N η ρ pairs) := by
  intro hGRH hpsi htail_hyp hclaim
  dsimp only [FinitePrimeMomentTailHyp] at htail_hyp
  dsimp only at hclaim
  -- Pick prime p with 2e18 < p ≤ 4e18 and set N = 2 * p
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul 2000000000000000000 (by norm_num)
  have hp2' : p ≤ 4000000000000000000 := by omega
  set N : ℕ := 2 * p with hN_def
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN_even : Even N := ⟨p, by omega⟩
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨η, ρ, pairs, hη0, hη1, hρ_pos_all, hvalid_all, hbudget⟩ := hclaim N hN1 hN_even
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hη0
  have hp_mem : p ∈ N.divisors.filter (fun q => 3 ≤ q) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨2, by omega⟩, by omega⟩, by omega⟩
  have hρp : 0 < ρ p := hρ_pos_all p hp_mem
  have hvalidp := hvalid_all p hp_mem
  -- Local abbreviations matching the frozen statement at q = p
  let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
  let P := fun (χ : DirichletCharacter ℂ p) => if χ (-1 : ZMod p) = 1 then (0 : ℂ) else 1
  let M := fun (χ : DirichletCharacter ℂ p) (γ : ℝ) =>
    (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
  let Rval : ℝ := 80*Real.log (2*(p : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(p : ℝ))/η^2
  let mχ := fun (χ : DirichletCharacter ℂ p) (γ : ℝ) =>
    if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ Rval then M χ γ else 0
  let Zχ := fun (χ : DirichletCharacter ℂ p) (u : ℝ) =>
    ∑' γ : ℝ, (mχ χ γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
  let Bχ := fun (χ : DirichletCharacter ℂ p) (u : ℝ) =>
    let a : ℝ := (P χ).re
    let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
    let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
    (e : ℂ)*Zχ χ u+(b : ℂ)
  let Jfixed : DirichletCharacter ℂ p → ℕ → ℝ → ℂ := fun χ j θ =>
    (((N : ℝ)^η : ℝ) : ℂ) * ∫ u : ℝ in Set.Ioi (0 : ℝ),
      let x := Real.exp u/(N : ℝ)
      Bχ χ u * ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
  let primP := Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive)
  let restP := (primP \ (pairs p).image Prod.fst) \ (pairs p).image Prod.snd
  let lossDp := ∑ v ∈ pairs p, ∑ j ∈ Finset.range 65, wjDef (ρ p) j *
    avgDef (fun θ => Jfixed v.1 j θ - Jfixed v.2 j θ)
  let lossAp := ∑ v ∈ pairs p, ∑ j ∈ Finset.range 65, 2 * wjDef (ρ p) j *
    (avgDef (Jfixed v.1 j) + avgDef (Jfixed v.2 j))
  let lossUp := ∑ χ ∈ restP, ∑ j ∈ Finset.range 65, wjDef (ρ p) j * avgDef (Jfixed χ j)
  -- Drop q ≠ p from wholeCost (every divisor term is nonnegative)
  have hdrop : Real.exp 84 * (Real.sqrt (lossDp * lossAp) + lossUp) ≤ (11 / 20 : ℝ) * (N : ℝ) := by
    have hterm_nn : ∀ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        0 ≤ (if hq : q = 0 then (0 : ℝ) else
          let _ : NeZero q := ⟨hq⟩
          let restq := (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) \
            (pairs q).image Prod.fst) \ (pairs q).image Prod.snd
          let Jq := fun (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) =>
            (((N : ℝ)^η : ℝ) : ℂ) * ∫ u : ℝ in Set.Ioi (0 : ℝ),
              let x := Real.exp u/(N : ℝ)
              let a : ℝ := (if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1).re
              let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
              let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
              let Rq := 80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
              let Zq := ∑' γ : ℝ,
                ((if χ.completedLFunction (((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I) = 0 ∧ |γ| ≤ Rq
                  then (analyticOrderAt χ.completedLFunction (((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I)).toNat
                  else 0 : ℕ) : ℂ) * Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
              ((e : ℂ)*Zq+(b : ℂ)) * ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
          let lossDq := ∑ v ∈ pairs q, ∑ j ∈ Finset.range 65, wjDef (ρ q) j *
            avgDef (fun θ => Jq v.1 j θ - Jq v.2 j θ)
          let lossAq := ∑ v ∈ pairs q, ∑ j ∈ Finset.range 65, 2 * wjDef (ρ q) j *
            (avgDef (Jq v.1 j) + avgDef (Jq v.2 j))
          let lossUq := ∑ χ ∈ restq, ∑ j ∈ Finset.range 65, wjDef (ρ q) j * avgDef (Jq χ j)
          Real.sqrt (lossDq * lossAq) + lossUq) := by
      intro q hq_mem
      split_ifs with hq0
      · exact le_rfl
      · have hρq : 0 < ρ q := hρ_pos_all q hq_mem
        refine add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun χ _ =>
          Finset.sum_nonneg fun j hj => mul_nonneg
            (wjDef_pos hρq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le (avgDef_nonneg _))
    have hsingle := Finset.single_le_sum hterm_nn hp_mem
    have hp0 : p ≠ 0 := hp.ne_zero
    simp only [hp0, ↓reduceDIte] at hsingle
    have hmul : Real.exp 84 * (Real.sqrt (lossDp * lossAp) + lossUp) ≤
        Real.exp 84 * (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then (0 : ℝ) else
            let _ : NeZero q := ⟨hq⟩
            let restq := (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) \
              (pairs q).image Prod.fst) \ (pairs q).image Prod.snd
            let Jq := fun (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) =>
              (((N : ℝ)^η : ℝ) : ℂ) * ∫ u : ℝ in Set.Ioi (0 : ℝ),
                let x := Real.exp u/(N : ℝ)
                let a : ℝ := (if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1).re
                let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
                let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
                let Rq := 80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
                let Zq := ∑' γ : ℝ,
                  ((if χ.completedLFunction (((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I) = 0 ∧ |γ| ≤ Rq
                    then (analyticOrderAt χ.completedLFunction (((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I)).toNat
                    else 0 : ℕ) : ℂ) * Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
                ((e : ℂ)*Zq+(b : ℂ)) * ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
                  Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
            let lossDq := ∑ v ∈ pairs q, ∑ j ∈ Finset.range 65, wjDef (ρ q) j *
              avgDef (fun θ => Jq v.1 j θ - Jq v.2 j θ)
            let lossAq := ∑ v ∈ pairs q, ∑ j ∈ Finset.range 65, 2 * wjDef (ρ q) j *
              (avgDef (Jq v.1 j) + avgDef (Jq v.2 j))
            let lossUq := ∑ χ ∈ restq, ∑ j ∈ Finset.range 65, wjDef (ρ q) j * avgDef (Jq χ j)
            Real.sqrt (lossDq * lossAq) + lossUq) :=
      mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
    exact hmul.trans hbudget
  -- Regularity of Jfixed via FixedParityLipschitz.raw_meas and raw_bounds
  have hJ_eq_raw : ∀ (χ : DirichletCharacter ℂ p) (j : ℕ),
      Jfixed χ j = FixedParityLipschitz.scale ((N : ℝ) ^ η)
        (FixedParityLipschitz.raw (N : ℝ) (P χ).re (mχ χ) η) j := by
    intro χ j
    ext θ
    simp only [Jfixed, Bχ, Zχ, mχ, M, P, point, FixedParityLipschitz.scale,
      FixedParityLipschitz.raw, EtaMoment.J, EtaMoment.weight, ZeroLaplace.gap,
      ZeroLaplace.density, AnchoredDecay.X, AnchoredDecay.c,
      FixedParityLipschitz.waveSum, ZeroLaplace.wave, mul_assoc]
  have hJ_meas : ∀ χ ∈ primP, ∀ j ∈ Finset.range 65, Measurable (Jfixed χ j) := by
    intro χ _ j _
    rw [hJ_eq_raw χ j]
    exact measurable_const.mul (FixedParityLipschitz.raw_meas (N : ℝ) (P χ).re (mχ χ) η j)
  have hJ_bnd : ∀ χ ∈ primP, ∀ j ∈ Finset.range 65, ∃ M0 : ℝ, ∀ θ, ‖Jfixed χ j θ‖ ≤ M0 := by
    intro χ _ j _
    refine ⟨FixedParityLipschitz.amp (mχ χ) j, fun θ => ?_⟩
    rw [hJ_eq_raw χ j]
    have ha : 0 ≤ (P χ).re := by dsimp only [P]; split_ifs <;> simp
    exact (FixedParityLipschitz.raw_bounds (mχ χ) hNr_pos ha hη_pos hη1 hη_pos hη1 j θ).1
  -- Apply Algebra.cost_lower_of_partition on activeSet
  have hcost_lb : (∑ j ∈ activeSet, wjDef (ρ p) j *
      (-(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)))) ≤
      Real.sqrt (lossDp * lossAp) + lossUp := by
    have hmatch : ∀ v ∈ pairs p, v.1 ∈ primP ∧ v.2 ∈ primP ∧
        (v.1 (-1 : ZMod p)).re = 1 ∧ (v.2 (-1 : ZMod p)).re = -1 := by
      intro v hv
      obtain ⟨h1, h2, h3, h4⟩ := hvalidp.2 v hv
      exact ⟨h1, h2, by simp [h3], by simp [h4]⟩
    exact cost_lower_of_partition primP (pairs p) (fun χ => (χ (-1 : ZMod p)).re) Jfixed
      (ρ p) hρp hvalidp.1 hmatch (fun χ _ => char_neg_one_abs_re χ) hJ_meas hJ_bnd
      activeSet activeSet_subset
  -- Per-j lower bound on exp 84 * wjDef (ρ p) j * (- ∑ χ ∈ primP, sign χ * avgDef (Jfixed χ j))
  have hper_j : ∀ j ∈ activeSet,
      (N : ℝ) * ((ρ p) ^ (2 * (j : ℝ) - 64) * cleanCoeff j) ≤
        Real.exp 84 * (wjDef (ρ p) j *
          (-(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)))) := by
    intro j hj
    have hj60 : j ≤ 60 := by
      simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨hR2, hdelta_le⟩ := tail_delta_bound hp1 hp2' hN_def hj60 hη0 hη1
    -- Pointwise transfer via AlpogeRouteRatiosSqrtConcentratedFinitePrimeMomentTail
    have hpt_j : ∀ χ : DirichletCharacter ℂ p, χ.IsPrimitive → ∀ θ : ℝ, |θ| ≤ 1 →
        ‖Jfixed χ j θ + charPrimeSum p N j χ η θ‖ ≤
          (2 / 100000 : ℝ) * ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) /
            Real.sqrt (N : ℝ) := by
      intro χ hprim θ hθ
      have htail := htail_hyp
        hGRH p N j (by omega) (by omega) χ hprim Rval η θ hR2 hη_pos hη1 hθ
      have hsum_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
            χ (n : ZMod p) *
              (((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
                (1 - (n : ℝ) ^ (η - 5 / 2)) * ((n : ℝ) / (N : ℝ)) ^ (j + 1) : ℝ) : ℂ) *
              Complex.exp (-((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) *
                (((n : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
          charPrimeSum p N j χ η θ := by
        unfold charPrimeSum
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [aReal]
        · simp only [hn, ite_false]
          unfold aReal
          simp only [hn, ite_false]
          have hexp : Complex.exp (-((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) *
              (((n : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
              (Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
                Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hexp]
          push_cast
          ring
      rw [hsum_eq] at htail
      exact htail.trans hdelta_le
    have htr := transfer_sum_bound hpsi hp hp1 hp2' hN_def hj60 hη0 hη1
      (fun χ => Jfixed χ j) (fun χ hprim => hJ_meas χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩) j
        (Finset.mem_range.mpr (by omega)))
      (fun χ hprim => hJ_bnd χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩) j
        (Finset.mem_range.mpr (by omega)))
      hpt_j
    have hpr_lb := principal_avg_lower hpsi hp hp1 hp2' hN_def hj60 hη1
    have han_ub := antidiagSum_upper hpsi hp hp1 hp2' hN_def hj hη1
    have horth := neg_prim_sum_charPrimeSum hp (by omega) hN_pos hη1 (j := j)
    set T1 : ℝ := (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
      ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
        (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)))
    set Aeven : ℝ := (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) * (N : ℝ) *
      (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) *
      Real.exp (-84) *
      (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) + 1 / 1000000)
    have hT1_nn : 0 ≤ T1 := by dsimp only [T1]; positivity
    have hdiff_lb : (99 / 100 : ℝ) * T1 - Aeven ≤
        -(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)) := by
      have habs := (abs_le.mp htr).2
      have hpr_lb' : (995 / 1000 : ℝ) * T1 ≤ avgDef (principalSum p N j η) :=
        (by dsimp only [T1]; ring : (995 / 1000 : ℝ) * T1 = _).trans_le hpr_lb
      have han_ub' : antidiagSum p N j η ≤ (1 / 1000 : ℝ) * T1 + Aeven :=
        han_ub.trans_eq (by dsimp only [T1, Aeven]; ring)
      have htr' : (∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)) -
          (∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (charPrimeSum p N j χ η)) ≤
          (1 / 1000 : ℝ) * T1 :=
        habs.trans_eq (by dsimp only [T1]; ring)
      linarith
    have hmargin := cleanCoeff_le_margin j hj
    have he_mul : Real.exp 84 * ((99 / 100 : ℝ) * T1 - Aeven) =
        (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          ((99 / 100 : ℝ) * Real.exp 84 *
              ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
            (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
              (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
                1 / 1000000)) := by
      have hexp_cancel : Real.exp 84 * Real.exp (-84) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [T1, Aeven]
      calc
        Real.exp 84 * ((99 / 100 : ℝ) * ((N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
              ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)))) -
            (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) * (N : ℝ) *
              (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) *
              Real.exp (-84) *
              (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) + 1 / 1000000))
            = (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
                ((99 / 100 : ℝ) * Real.exp 84 *
                    ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                      (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
                  (Real.exp 84 * Real.exp (-84)) *
                    ((101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
                      (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
                        1 / 1000000))) := by ring
        _ = _ := by rw [hexp_cancel, one_mul]
    have hw_nn : 0 ≤ wjDef (ρ p) j := (wjDef_pos hρp (by omega)).le
    calc
      (N : ℝ) * ((ρ p) ^ (2 * (j : ℝ) - 64) * cleanCoeff j)
          ≤ (N : ℝ) * ((ρ p) ^ (2 * (j : ℝ) - 64) *
              ((Nat.choose 64 j : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
                ((99 / 100 : ℝ) * Real.exp 84 *
                    ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                      (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
                  (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
                    (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
                      1 / 1000000)))) := by
        have hr_nn : 0 ≤ (ρ p) ^ (2 * (j : ℝ) - 64) := (Real.rpow_pos_of_pos hρp _).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmargin hr_nn) hNr_pos.le
      _ = wjDef (ρ p) j * (Real.exp 84 * ((99 / 100 : ℝ) * T1 - Aeven)) := by
        rw [he_mul]; unfold wjDef; ring
      _ = Real.exp 84 * (wjDef (ρ p) j * ((99 / 100 : ℝ) * T1 - Aeven)) := by ring
      _ ≤ Real.exp 84 * (wjDef (ρ p) j *
            (-(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_lb hw_nn) (Real.exp_pos _).le
  -- Sum over activeSet and contradict the 11/20 budget via rho_sum_gt_eleven_twentieths
  have hsum_gt : (11 / 20 : ℝ) * (N : ℝ) <
      Real.exp 84 * (Real.sqrt (lossDp * lossAp) + lossUp) := by
    have hrho := rho_sum_gt_eleven_twentieths hρp
    calc
      (11 / 20 : ℝ) * (N : ℝ)
          = (N : ℝ) * (11 / 20 : ℝ) := by ring
      _ < (N : ℝ) * ∑ j ∈ activeSet, (ρ p) ^ (2 * (j : ℝ) - 64) * cleanCoeff j :=
        mul_lt_mul_of_pos_left hrho hNr_pos
      _ = ∑ j ∈ activeSet, (N : ℝ) * ((ρ p) ^ (2 * (j : ℝ) - 64) * cleanCoeff j) :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ activeSet, Real.exp 84 * (wjDef (ρ p) j *
            (-(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j)))) :=
        Finset.sum_le_sum hper_j
      _ = Real.exp 84 * ∑ j ∈ activeSet, wjDef (ρ p) j *
            (-(∑ χ ∈ primP, (χ (-1 : ZMod p)).re * avgDef (Jfixed χ j))) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp 84 * (Real.sqrt (lossDp * lossAp) + lossUp) :=
        mul_le_mul_of_nonneg_left hcost_lb (Real.exp_pos _).le
  linarith

end
end RefuteMatchingBudget
