import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Mellin
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Parity

/-!
Helpers for the family ERROR TERM, part 1: joint continuity of the Euler products `Aq`, `Gq`, of
`Zq` and of `Efun` along continuous maps, and the calculus of the mixed coefficient `mixCoeff`
(linearity on functions continuous on the torus, trivial bound, product formula).
-/

namespace GouB2

/-! ### Continuity of infinite products -/

lemma et_tprod_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (f : ℕ → X → ℂ) (u : ℕ → ℝ) (hu : Summable u) (hb : ∀ n x, ‖f n x‖ ≤ u n)
    (hc : ∀ n, Continuous (f n)) : Continuous (fun x => ∏' n : ℕ, (1 + f n x)) := by
  have h := hu.hasProdLocallyUniformlyOn_nat_one_add (K := Set.univ) isOpen_univ
    (Filter.Eventually.of_forall fun n x _ => hb n x) (fun n => (hc n).continuousOn)
  have h2 := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h
  rw [← continuousOn_univ]
  exact h2.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun s =>
    (continuous_finsetProd s fun i _ => continuous_const.add (hc i)).continuousOn))

lemma et_aqTerm_continuous {X : Type*} [TopologicalSpace X] (q : ℕ) (A B C D : X → ℂ)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    (h2 : ∀ x, 0 < (A x + D x).re) (h3 : ∀ x, 0 < (B x + C x).re) (n : ℕ) :
    Continuous (fun x => aqTerm q (A x) (B x) (C x) (D x) n) := by
  by_cases h : Nat.Prime n ∧ ¬ n ∣ q
  · have e : (fun x => aqTerm q (A x) (B x) (C x) (D x) n) = fun x =>
        ((1 - (n : ℂ) ^ (-(C x) - D x)) * (1 - (n : ℂ) ^ (-(A x) - D x) -
          (n : ℂ) ^ (-(B x) - C x) + (n : ℂ) ^ (-(C x) - D x))) /
          ((1 - (n : ℂ) ^ (-(A x) - D x)) * (1 - (n : ℂ) ^ (-(B x) - C x))) - 1 := by
      funext x
      simp only [aqTerm, if_pos h]
    rw [e]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have cX : Continuous (fun x => (n : ℂ) ^ (-(C x) - D x)) :=
      (hC.neg.sub hD).const_cpow (Or.inl hn0)
    have cA : Continuous (fun x => (n : ℂ) ^ (-(A x) - D x)) :=
      (hA.neg.sub hD).const_cpow (Or.inl hn0)
    have cB : Continuous (fun x => (n : ℂ) ^ (-(B x) - C x)) :=
      (hB.neg.sub hC).const_cpow (Or.inl hn0)
    refine (((continuous_const.sub cX).mul (((continuous_const.sub cA).sub cB).add cX)).div₀
      ((continuous_const.sub cA).mul (continuous_const.sub cB)) (fun x => ?_)).sub
      continuous_const
    have nA := local_ne_zero n h.1 (A x + D x) (h2 x)
    have nB := local_ne_zero n h.1 (B x + C x) (h3 x)
    rw [show -(A x + D x) = -(A x) - D x by ring] at nA
    rw [show -(B x + C x) = -(B x) - C x by ring] at nB
    exact mul_ne_zero nA nB
  · have e : (fun x => aqTerm q (A x) (B x) (C x) (D x) n) = fun _ => (0 : ℂ) := by
      funext x
      simp only [aqTerm, if_neg h]
    rw [e]
    exact continuous_const

/-- `Aq` is continuous along continuous maps staying in the region of absolute convergence. -/
lemma et_Aq_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (q : ℕ)
    (A B C D : X → ℂ) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (h1 : ∀ x, 3 / 4 ≤ (C x + D x).re) (h2 : ∀ x, 3 / 4 ≤ (A x + D x).re)
    (h3 : ∀ x, 3 / 4 ≤ (B x + C x).re) :
    Continuous (fun x => Aq q (A x) (B x) (C x) (D x)) := by
  have e : (fun x => Aq q (A x) (B x) (C x) (D x)) =
      fun x => ∏' n : ℕ, (1 + aqTerm q (A x) (B x) (C x) (D x) n) := by
    funext x
    exact Aq_eq_tprod q _ _ _ _
  rw [e]
  exact et_tprod_continuous _ _ summable_aq_majorant
    (fun n x => norm_aqTerm_le q _ _ _ _ (h1 x) (h2 x) (h3 x) n)
    (fun n => et_aqTerm_continuous q A B C D hA hB hC hD (fun x => by linarith [h2 x])
      (fun x => by linarith [h3 x]) n)

/-- `Gq` is continuous along continuous maps into a vertical line `Re z = σ`, `0 < σ ≤ 1`. -/
lemma et_Gq_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (q : ℕ)
    (Z : X → ℂ) (hZ : Continuous Z) (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1)
    (hre : ∀ x, (Z x).re = σ) : Continuous (fun x => Gq q (Z x)) := by
  have e : (fun x => Gq q (Z x)) = fun x => ∏' n : ℕ, (1 + gqTerm q (Z x) n) := by
    funext x
    exact Gq_eq_tprod q _
  rw [e]
  have hsum : Summable (fun n : ℕ => 8 * (n : ℝ) ^ (-1 - σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 8
  refine et_tprod_continuous _ _ hsum (fun n x => ?_) (fun n => ?_)
  · have h := norm_gqTerm_le q (Z x) (by rw [hre x]; exact h0.le) (by rw [hre x]; exact h1) n
    rwa [hre x] at h
  · by_cases h : Nat.Prime n ∧ ¬ n ∣ q
    · have e2 : (fun x => gqTerm q (Z x) n) = fun x =>
          (1 - 2 / (n : ℂ) + (n : ℂ) ^ (-1 - Z x)) / (1 - 1 / (n : ℂ)) ^ 2 - 1 := by
        funext x
        simp only [gqTerm, if_pos h, Fp]
      rw [e2]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
      exact ((continuous_const.add
        ((continuous_const.sub hZ).const_cpow (Or.inl hn0))).div_const _).sub continuous_const
    · have e2 : (fun x => gqTerm q (Z x) n) = fun _ => (0 : ℂ) := by
        funext x
        simp only [gqTerm, if_neg h]
      rw [e2]
      exact continuous_const

/-- `Efun` is continuous (it is entire). -/
lemma et_Efun_continuous : Continuous Efun := by
  have hc : Continuous (fun p : ℂ × ℝ =>
      ((1 - |p.2| : ℝ) : ℂ) * Complex.exp (cxi p.2) * (cxi p.2) ^ (-p.1)) := by
    have h1 : Continuous (fun p : ℂ × ℝ => ((1 - |p.2| : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun p : ℂ × ℝ => cxi p.2) := mel_continuous_cxi.comp continuous_snd
    have h3 : Continuous (fun p : ℂ × ℝ => (cxi p.2) ^ (-p.1)) :=
      h2.cpow continuous_fst.neg
        (fun p => Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [mel_cxi_re]; norm_num)))
    exact (h1.mul h2.cexp).mul h3
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (z : ℂ) (ξ : ℝ) => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-z))
    hc (-1) 1
  exact h

/-! ### `zetaQ` and `Zq` -/

lemma et_zetaQ_ne_zero (q : ℕ) (w : ℂ) (hw : 1 < w.re) : zetaQ q w ≠ 0 := by
  unfold zetaQ
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hw)
    (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  exact local_ne_zero p (Nat.prime_of_mem_primeFactors hp) w (by linarith)

lemma et_zetaQ_ne_zero_GRH (hGRH : GRH) (q : ℕ) (w : ℂ) (hw : 1 / 2 < w.re) :
    zetaQ q w ≠ 0 := by
  unfold zetaQ
  refine mul_ne_zero (zeta_ne_zero_of_GRH hGRH w hw)
    (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  exact local_ne_zero p (Nat.prime_of_mem_primeFactors hp) w (by linarith)

lemma et_zetaQ_continuous {X : Type*} [TopologicalSpace X] (q : ℕ) (W : X → ℂ)
    (hW : Continuous W) (hne : ∀ x, W x ≠ 1) : Continuous (fun x => zetaQ q (W x)) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  exact (differentiableAt_zetaQ q (W x) (hne x)).continuousAt.comp_of_eq hW.continuousAt rfl

/-- `Zq` is continuous along continuous maps avoiding the pole and the zeros of the four zeta
factors, in the region of absolute convergence of `Aq`. -/
lemma et_Zq_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (q : ℕ)
    (A B C D : X → ℂ) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (n1 : ∀ x, A x + B x ≠ 1) (n2 : ∀ x, C x + D x ≠ 1)
    (n3 : ∀ x, A x + D x ≠ 1) (n4 : ∀ x, B x + C x ≠ 1)
    (z3 : ∀ x, zetaQ q (A x + D x) ≠ 0) (z4 : ∀ x, zetaQ q (B x + C x) ≠ 0)
    (h1 : ∀ x, 3 / 4 ≤ (C x + D x).re) (h2 : ∀ x, 3 / 4 ≤ (A x + D x).re)
    (h3 : ∀ x, 3 / 4 ≤ (B x + C x).re) :
    Continuous (fun x => Zq q (A x) (B x) (C x) (D x)) := by
  unfold Zq
  exact (((et_zetaQ_continuous q _ (hA.add hB) n1).mul
    (et_zetaQ_continuous q _ (hC.add hD) n2)).div₀
    ((et_zetaQ_continuous q _ (hA.add hD) n3).mul (et_zetaQ_continuous q _ (hB.add hC) n4))
    (fun x => mul_ne_zero (z3 x) (z4 x))).mul
    (et_Aq_continuous q A B C D hA hB hC hD h1 h2 h3)

/-! ### Calculus of the mixed coefficient -/

/-- The integrand of `mixCoeff` in the two angles. -/
noncomputable def etG (r : ℝ) (f : ℂ → ℂ → ℂ) (θ1 θ2 : ℝ) : ℂ :=
  deriv (circleMap (0 : ℂ) r) θ2 • (f (circleMap 0 r θ1) (circleMap 0 r θ2) /
    ((circleMap 0 r θ1) ^ 2 * (circleMap 0 r θ2) ^ 2))

lemma et_mix_param (r : ℝ) (f : ℂ → ℂ → ℂ) :
    mixCoeff r f = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 *
      ∫ θ1 in (0 : ℝ)..2 * Real.pi, deriv (circleMap (0 : ℂ) r) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2 := rfl

lemma et_deriv_circleMap_continuous (r : ℝ) :
    Continuous (fun θ : ℝ => deriv (circleMap (0 : ℂ) r) θ) := by
  have e : (fun θ : ℝ => deriv (circleMap (0 : ℂ) r) θ) =
      fun θ => circleMap 0 r θ * Complex.I := by
    funext θ
    exact deriv_circleMap 0 r θ
  rw [e]
  exact (continuous_circleMap 0 r).mul continuous_const

lemma et_G_continuous (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f (circleMap 0 r p.1) (circleMap 0 r p.2))) :
    Continuous (fun p : ℝ × ℝ => etG r f p.1 p.2) := by
  have hcm : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
  have hd := et_deriv_circleMap_continuous r
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  unfold etG
  exact (hd.comp continuous_snd).smul (hf.div₀
    (((hcm.comp continuous_fst).pow 2).mul ((hcm.comp continuous_snd).pow 2))
    (fun p => mul_ne_zero (pow_ne_zero 2 (hne p.1)) (pow_ne_zero 2 (hne p.2))))

/-- Additivity of `mixCoeff` over finite sums of functions continuous on the torus. -/
lemma et_mix_sum (r : ℝ) (hr : 0 < r) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ => f i (circleMap 0 r p.1) (circleMap 0 r p.2))) :
    mixCoeff r (fun u v => ∑ i ∈ s, f i u v) = ∑ i ∈ s, mixCoeff r (f i) := by
  have hd := et_deriv_circleMap_continuous r
  have cf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ => etG r (f i) p.1 p.2) :=
    fun i hi => et_G_continuous r hr (f i) (hf i hi)
  have inner : ∀ θ1 : ℝ,
      (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => ∑ i ∈ s, f i u v) θ1 θ2) =
      ∑ i ∈ s, ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (f i) θ1 θ2 := by
    intro θ1
    have hint : ∀ i ∈ s, IntervalIntegrable (fun θ2 : ℝ => etG r (f i) θ1 θ2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      fun i hi => ((cf i hi).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum hint]
    refine intervalIntegral.integral_congr (fun θ2 _ => ?_)
    simp only [etG, smul_eq_mul]
    rw [Finset.sum_div, Finset.mul_sum]
  have cI : ∀ i ∈ s, Continuous
      (fun θ1 : ℝ => ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (f i) θ1 θ2) :=
    fun i hi => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ1 θ2 => etG r (f i) θ1 θ2) (cf i hi) 0 (2 * Real.pi)
  have hout : ∀ i ∈ s, IntervalIntegrable (fun θ1 : ℝ => deriv (circleMap (0 : ℂ) r) θ1 •
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (f i) θ1 θ2) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun i hi => (hd.smul (cI i hi)).intervalIntegrable _ _
  simp only [et_mix_param]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hout]
  congr 1
  refine intervalIntegral.integral_congr (fun θ1 _ => ?_)
  show deriv (circleMap (0 : ℂ) r) θ1 •
      (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => ∑ i ∈ s, f i u v) θ1 θ2) =
    ∑ i ∈ s, deriv (circleMap (0 : ℂ) r) θ1 • ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (f i) θ1 θ2
  rw [inner θ1, Finset.smul_sum]

/-- Subtraction for `mixCoeff` on functions continuous on the torus. -/
lemma et_mix_sub (r : ℝ) (hr : 0 < r) (f g : ℂ → ℂ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f (circleMap 0 r p.1) (circleMap 0 r p.2)))
    (hg : Continuous (fun p : ℝ × ℝ => g (circleMap 0 r p.1) (circleMap 0 r p.2))) :
    mixCoeff r (fun u v => f u v - g u v) = mixCoeff r f - mixCoeff r g := by
  have hd := et_deriv_circleMap_continuous r
  have cf := et_G_continuous r hr f hf
  have cg := et_G_continuous r hr g hg
  have inner : ∀ θ1 : ℝ,
      (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => f u v - g u v) θ1 θ2) =
      (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2) -
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r g θ1 θ2 := by
    intro θ1
    have hfi : IntervalIntegrable (fun θ2 : ℝ => etG r f θ1 θ2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (cf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hgi : IntervalIntegrable (fun θ2 : ℝ => etG r g θ1 θ2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (cg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hfi hgi]
    refine intervalIntegral.integral_congr (fun θ2 _ => ?_)
    simp only [etG, smul_eq_mul]
    ring
  have If : Continuous (fun θ1 : ℝ => ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ1 θ2 => etG r f θ1 θ2) cf 0 (2 * Real.pi)
  have Ig : Continuous (fun θ1 : ℝ => ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r g θ1 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ1 θ2 => etG r g θ1 θ2) cg 0 (2 * Real.pi)
  have hfo : IntervalIntegrable (fun θ1 : ℝ => deriv (circleMap (0 : ℂ) r) θ1 •
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hd.smul If).intervalIntegrable _ _
  have hgo : IntervalIntegrable (fun θ1 : ℝ => deriv (circleMap (0 : ℂ) r) θ1 •
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r g θ1 θ2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hd.smul Ig).intervalIntegrable _ _
  simp only [et_mix_param]
  rw [← mul_sub, ← intervalIntegral.integral_sub hfo hgo]
  congr 1
  refine intervalIntegral.integral_congr (fun θ1 _ => ?_)
  show deriv (circleMap (0 : ℂ) r) θ1 •
      (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => f u v - g u v) θ1 θ2) =
    deriv (circleMap (0 : ℂ) r) θ1 • (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2) -
      deriv (circleMap (0 : ℂ) r) θ1 • ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r g θ1 θ2
  rw [inner θ1, smul_sub]

/-- Scalars come out of `mixCoeff` (no hypothesis needed). -/
lemma et_mix_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ → ℂ) :
    mixCoeff r (fun u v => c * f u v) = c * mixCoeff r f := by
  have inner : ∀ θ1 : ℝ, (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => c * f u v) θ1 θ2) =
      c * ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2 := by
    intro θ1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ2 _ => ?_)
    simp only [etG, smul_eq_mul]
    ring
  have outer : (∫ θ1 in (0 : ℝ)..2 * Real.pi, deriv (circleMap (0 : ℂ) r) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => c * f u v) θ1 θ2) =
      c * ∫ θ1 in (0 : ℝ)..2 * Real.pi, deriv (circleMap (0 : ℂ) r) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ1 _ => ?_)
    show deriv (circleMap (0 : ℂ) r) θ1 •
        (∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (fun u v => c * f u v) θ1 θ2) =
      c * (deriv (circleMap (0 : ℂ) r) θ1 • ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r f θ1 θ2)
    rw [inner θ1, smul_eq_mul, smul_eq_mul]
    ring
  rw [et_mix_param, et_mix_param, outer]
  ring

/-- Trivial bound for the mixed coefficient. -/
lemma et_mix_norm_le (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ → ℂ) (B : ℝ)
    (hB : ∀ u v : ℂ, ‖u‖ = r → ‖v‖ = r → ‖f u v‖ ≤ B) : ‖mixCoeff r f‖ ≤ B / r ^ 2 := by
  unfold mixCoeff
  rw [norm_mul]
  have hnorm : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2‖ = ((2 * Real.pi)⁻¹) ^ 2 := by
    rw [norm_pow, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hnorm]
  have h1 : ‖circleIntegral (fun u => circleIntegral (fun v => f u v / (u ^ 2 * v ^ 2)) 0 r) 0 r‖ ≤
      2 * Real.pi * r * (2 * Real.pi * r * (B / (r ^ 2 * r ^ 2))) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
    intro u hu
    apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
    intro v hv
    have hu' : ‖u‖ = r := mem_sphere_zero_iff_norm.mp hu
    have hv' : ‖v‖ = r := mem_sphere_zero_iff_norm.mp hv
    rw [norm_div, norm_mul, norm_pow, norm_pow, hu', hv']
    gcongr
    exact hB u v hu' hv'
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  have hpi := Real.pi_ne_zero
  have hr0 := hr.ne'
  field_simp

lemma et_circle_deriv (r : ℝ) (hr : 0 < r) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    circleIntegral (fun u => g u / u ^ 2) 0 r = (2 * (Real.pi : ℂ) * Complex.I) * deriv g 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (U := Set.univ) isOpen_univ (c := 0) (w₀ := 0) (R := r) (f := g) (Set.subset_univ _)
    hg.differentiableOn (Metric.mem_ball_self hr)
  have e : circleIntegral (fun u => g u / u ^ 2) 0 r =
      circleIntegral (fun z => ((z - 0) ^ 2)⁻¹ • g z) 0 r := by
    refine circleIntegral.integral_congr hr.le (fun z _ => ?_)
    simp only [smul_eq_mul, sub_zero]
    rw [div_eq_inv_mul]
  rw [e, ← h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]

/-- The mixed coefficient of a product of two entire functions of one variable each. -/
lemma et_mix_prod (r : ℝ) (hr : 0 < r) (g h : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) : mixCoeff r (fun u v => g u * h v) = deriv g 0 * deriv h 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have inner : ∀ u : ℂ, circleIntegral (fun v => g u * h v / (u ^ 2 * v ^ 2)) 0 r =
      (g u / u ^ 2) * ((2 * (Real.pi : ℂ) * Complex.I) * deriv h 0) := by
    intro u
    rw [← et_circle_deriv r hr h hh, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le (fun v _ => ?_)
    show g u * h v / (u ^ 2 * v ^ 2) = g u / u ^ 2 * (h v / v ^ 2)
    rw [div_mul_div_comm]
  have outer : circleIntegral
      (fun u => circleIntegral (fun v => g u * h v / (u ^ 2 * v ^ 2)) 0 r) 0 r =
      (2 * (Real.pi : ℂ) * Complex.I) * deriv h 0 *
        ((2 * (Real.pi : ℂ) * Complex.I) * deriv g 0) := by
    rw [← et_circle_deriv r hr g hg, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le (fun u _ => ?_)
    show circleIntegral (fun v => g u * h v / (u ^ 2 * v ^ 2)) 0 r =
      (2 * (Real.pi : ℂ) * Complex.I) * deriv h 0 * (g u / u ^ 2)
    rw [inner u]
    ring
  have key : ∀ c a b : ℂ, c ≠ 0 → (c⁻¹) ^ 2 * (c * b * (c * a)) = a * b := by
    intro c a b hc
    field_simp
  unfold mixCoeff
  rw [outer]
  exact key _ _ _ hI


/-! ### Small facts shared by the three lemmas of the family -/

lemma et_ne_one_of_re {w : ℂ} (h : 1 < w.re) : w ≠ 1 := by
  intro h1
  rw [h1, Complex.one_re] at h
  exact lt_irrefl _ h

lemma et_cm_norm (r : ℝ) (hr : 0 < r) (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r :=
  mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere (0 : ℂ) hr.le θ)

/-- `X_e(a) X_e(1-a) = 1`. -/
lemma et_Xqe_mul (q e : ℕ) (hq : 0 < q) (a : ℂ) (h0 : 0 < a.re) (h1 : a.re < 1) :
    Xqe q e a * Xqe q e (1 - a) = 1 := by
  have hb : ((q : ℂ) / (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast Real.pi_ne_zero)
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have r1 : ((a + (e : ℂ)) / 2).re = (a.re + (e : ℝ)) / 2 := by simp
  have r2 : ((1 - a + (e : ℂ)) / 2).re = (1 - a.re + (e : ℝ)) / 2 := by simp
  have g1 : Complex.Gamma ((a + (e : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [r1]; linarith)
  have g2 : Complex.Gamma ((1 - a + (e : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [r2]; linarith)
  have hc : ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - a) *
      ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - (1 - a)) = 1 := by
    rw [← Complex.cpow_add _ _ hb, show (1 : ℂ) / 2 - a + (1 / 2 - (1 - a)) = 0 by ring,
      Complex.cpow_zero]
  have e1 : ∀ P Q G1 G2 : ℂ, G1 ≠ 0 → G2 ≠ 0 → P * Q = 1 → P * G2 / G1 * (Q * G1 / G2) = 1 := by
    intro P Q G1 G2 hG1 hG2 hPQ
    have h : P * G2 / G1 * (Q * G1 / G2) = P * Q := by field_simp
    rw [h, hPQ]
  unfold Xqe
  rw [show (1 : ℂ) - (1 - a) + (e : ℂ) = a + e by ring]
  exact e1 _ _ _ _ g1 g2 hc

/-- Every primitive character is even or odd. -/
lemma et_card_prim (q : ℕ) [NeZero q] :
    ((prim q).card : ℂ) = (Me q 0 : ℂ) + (Me q 1 : ℂ) := by
  classical
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have hne' : (-1 : ℂ) ≠ 1 := by norm_num
  unfold Me
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  rcases χ.even_or_odd with h | h
  · have h1 : χ (-1 : ZMod q) = 1 := h
    simp [h1, hne]
  · have h1 : χ (-1 : ZMod q) = -1 := h
    simp [h1, hne']

/-- `Δ(q)` is the sum of `χ(-1)` over the primitive characters. -/
lemma et_Delta_eq_sum (q : ℕ) [NeZero q] : Delta q = ∑ χ ∈ prim q, χ (-1 : ZMod q) := by
  classical
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have hne' : (-1 : ℂ) ≠ 1 := by norm_num
  unfold Delta Me
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  rcases χ.even_or_odd with h | h
  · have h1 : χ (-1 : ZMod q) = 1 := h
    simp [h1, hne]
  · have h1 : χ (-1 : ZMod q) = -1 := h
    simp [h1, hne']

/-- Continuity of the diagonal kernel `Zq (s+u) (t+v) s t` along continuous maps. -/
lemma et_Zq_diag_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (η : ℝ) (hη : 0 < η) (q : ℕ) (S T U V : X → ℂ) (hS : Continuous S) (hT : Continuous T)
    (hU : Continuous U) (hV : Continuous V) (hSr : ∀ p, (S p).re = 1 / 2 + η)
    (hTr : ∀ p, (T p).re = 1 / 2 + η) (hUn : ∀ p, ‖U p‖ ≤ η / 8) (hVn : ∀ p, ‖V p‖ ≤ η / 8) :
    Continuous (fun p => Zq q (S p + U p) (T p + V p) (S p) (T p)) := by
  have hu : ∀ p, -(η / 8) ≤ (U p).re :=
    fun p => (abs_le.mp ((Complex.abs_re_le_norm (U p)).trans (hUn p))).1
  have hv : ∀ p, -(η / 8) ≤ (V p).re :=
    fun p => (abs_le.mp ((Complex.abs_re_le_norm (V p)).trans (hVn p))).1
  have g1 : ∀ p, 1 < (S p + U p + (T p + V p)).re := by
    intro p
    simp only [Complex.add_re]
    rw [hSr, hTr]
    linarith [hu p, hv p]
  have g2 : ∀ p, 1 < (S p + T p).re := by
    intro p
    simp only [Complex.add_re]
    rw [hSr, hTr]
    linarith
  have g3 : ∀ p, 1 < (S p + U p + T p).re := by
    intro p
    simp only [Complex.add_re]
    rw [hSr, hTr]
    linarith [hu p]
  have g4 : ∀ p, 1 < (T p + V p + S p).re := by
    intro p
    simp only [Complex.add_re]
    rw [hSr, hTr]
    linarith [hv p]
  exact et_Zq_continuous q (fun p => S p + U p) (fun p => T p + V p) S T (hS.add hU)
    (hT.add hV) hS hT
    (fun p => et_ne_one_of_re (g1 p)) (fun p => et_ne_one_of_re (g2 p))
    (fun p => et_ne_one_of_re (g3 p)) (fun p => et_ne_one_of_re (g4 p))
    (fun p => et_zetaQ_ne_zero q _ (g3 p)) (fun p => et_zetaQ_ne_zero q _ (g4 p))
    (fun p => by linarith [g2 p]) (fun p => by linarith [g3 p]) (fun p => by linarith [g4 p])

end GouB2
