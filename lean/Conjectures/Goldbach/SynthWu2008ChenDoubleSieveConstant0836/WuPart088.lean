import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart085
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart086

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthPairKernel

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def pairTop (t : ℝ) : ℝ := (1 - t) / 2

noncomputable def pairKernel (t v : ℝ) : ℝ := 1 / (1 - t - min v (pairTop t))

noncomputable def pairLower7 (t : ℝ) : ℝ := max t (1 / 10)

noncomputable def pairLower8 (_t : ℝ) : ℝ := 1 / 3

noncomputable def pairInner (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in l t..pairTop t, pairKernel t v / v

theorem pair_min_lipschitz (c x y : ℝ) : |min x c - min y c| ≤ |x - y| := by
  by_cases hx : x ≤ c <;> by_cases hy : y ≤ c
  · simp only [min_eq_left hx, min_eq_left hy, le_refl]
  · rw [min_eq_left hx, min_eq_right (le_of_not_ge hy)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right (le_of_not_ge hx), min_eq_left hy]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp only [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy),
      sub_self, abs_zero, abs_nonneg]

theorem pairTop_bounds {t : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) :
    pairTop t ∈ Icc (1 / 10 : ℝ) (1 / 2) := by
  dsimp [pairTop]
  constructor <;> linarith [ht.1, ht.2]

theorem pairTop_lipschitz (x y : ℝ) : |pairTop x - pairTop y| = |x - y| / 2 := by
  unfold pairTop
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]

theorem pairLower7_bounds {t : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) :
    pairLower7 t ∈ Icc (1 / 10 : ℝ) (1 / 2) ∧ pairLower7 t ≤ pairTop t := by
  dsimp [pairLower7, pairTop]
  exact ⟨⟨le_max_right _ _, max_le (by linarith [ht.2]) (by norm_num)⟩,
    max_le (by linarith [ht.2]) (by linarith [ht.2])⟩

theorem pairLower7_lipschitz (x y : ℝ) : |pairLower7 x - pairLower7 y| ≤ |x - y| := by
  have h := pair_min_lipschitz (- (1 / 10)) (-x) (-y)
  simpa only [pairLower7, min_neg_neg, neg_sub_neg, abs_sub_comm] using h

theorem pairLower8_bounds {t : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) :
    pairLower8 t ∈ Icc (1 / 10 : ℝ) (1 / 2) ∧ pairLower8 t ≤ pairTop t := by
  dsimp [pairLower8, pairTop]
  exact ⟨⟨by norm_num, by norm_num⟩, by linarith [ht.2]⟩

theorem pairLower8_lipschitz (x y : ℝ) : |pairLower8 x - pairLower8 y| ≤ |x - y| := by
  simp only [pairLower8, sub_self, abs_zero, abs_nonneg]

theorem pairKernel_den {t v : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) :
    1 / 5 ≤ 1 - t - min v (pairTop t) := by
  have h := min_le_right v (pairTop t)
  dsimp [pairTop] at h ⊢
  linarith [ht.2]

theorem pairKernel_bound {t : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) (v : ℝ) :
    0 ≤ pairKernel t v ∧ |pairKernel t v| ≤ 5 := by
  have hd := pairKernel_den (v := v) ht
  have hp : 0 ≤ pairKernel t v := one_div_nonneg.mpr (by linarith)
  refine ⟨hp, ?_⟩
  rw [abs_of_nonneg hp]
  exact (div_le_iff₀ (by linarith : 0 < 1 - t - min v (pairTop t))).mpr (by linarith)

theorem pairKernel_lipschitz_second {t : ℝ}
    (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) (x y : ℝ) :
    |pairKernel t x - pairKernel t y| ≤ 25 * |x - y| := by
  have h := ninthMain_inverse_lipschitz (pairKernel_den (v := x) ht)
    (pairKernel_den (v := y) ht)
  rw [show (1 - t - min x (pairTop t)) - (1 - t - min y (pairTop t)) =
    min y (pairTop t) - min x (pairTop t) by ring, abs_sub_comm (min y (pairTop t))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pair_min_lipschitz _ x y) (by norm_num))

theorem pairKernel_lipschitz_first {x y : ℝ}
    (hx : x ∈ Icc (1 / 15 : ℝ) (1 / 3)) (hy : y ∈ Icc (1 / 15 : ℝ) (1 / 3)) (v : ℝ) :
    |pairKernel x v - pairKernel y v| ≤ 50 * |x - y| := by
  have h := ninthMain_inverse_lipschitz (pairKernel_den (v := v) hx)
    (pairKernel_den (v := v) hy)
  have hc := pair_min_lipschitz v (pairTop x) (pairTop y)
  rw [min_comm (pairTop x) v, min_comm (pairTop y) v, pairTop_lipschitz] at hc
  have htri := abs_add_le (y - x) (min v (pairTop y) - min v (pairTop x))
  rw [abs_sub_comm y x, abs_sub_comm (min v (pairTop y))] at htri
  rw [show (1 - x - min v (pairTop x)) - (1 - y - min v (pairTop y)) =
    (y - x) + (min v (pairTop y) - min v (pairTop x)) by ring] at h
  change |pairKernel x v - pairKernel y v| ≤ _ at h
  nlinarith [abs_nonneg (x-y)]

theorem pairKernel_continuous {t : ℝ} (ht : t ∈ Icc (1 / 15 : ℝ) (1 / 3)) :
    ContinuousOn (pairKernel t) (Icc (1 / 10 : ℝ) (1 / 2)) :=
  primeOrdered_continuous_of_lipschitz (fun x _ y _ => pairKernel_lipschitz_second ht x y)

theorem pairInner_regular (l : ℝ → ℝ)
    (hb : ∀ t ∈ Icc (1 / 15 : ℝ) (1 / 3), l t ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hl : ∀ x ∈ Icc (1 / 15 : ℝ) (1 / 3), ∀ y ∈ Icc (1 / 15 : ℝ) (1 / 3),
      |l x - l y| ≤ |x - y|) :
    (∀ t ∈ Icc (1 / 15 : ℝ) (1 / 3), |pairInner l t| ≤ 20) ∧
    (∀ x ∈ Icc (1 / 15 : ℝ) (1 / 3), ∀ y ∈ Icc (1 / 15 : ℝ) (1 / 3),
      |pairInner l x - pairInner l y| ≤ 300 * |x - y|) := by
  constructor
  · intro t ht
    simpa only [pairInner, show (4 : ℝ) * 5 = 20 by norm_num] using
      primeOrdered_integral_norm_le_four (hb t ht) (pairTop_bounds ht) (by norm_num)
        (fun v _ => (pairKernel_bound ht v).2)
  · intro x hx y hy
    have hc := pairKernel_continuous hy
    have hi (a b : ℝ) (ha : a ∈ Icc (1 / 10 : ℝ) (1 / 2))
        (hb' : b ∈ Icc (1 / 10 : ℝ) (1 / 2)) := primeOrdered_integrable hc ha hb'
    have h1 := primeOrdered_integral_sub_bound (pairKernel_continuous hx) hc
      (hb x hx) (pairTop_bounds hx) (by positivity : 0 ≤ 50 * |x-y|)
      (fun v _ => pairKernel_lipschitz_first hx hy v)
    have h2 := primeOrdered_integral_norm_le (hb y hy) (hb x hx)
      (fun v _ => (pairKernel_bound hy v).2)
    have h3 := primeOrdered_integral_norm_le (pairTop_bounds hy) (pairTop_bounds hx)
      (fun v _ => (pairKernel_bound hy v).2)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hi _ _ (hb y hy) (hb x hx)) (hi _ _ (hb x hx) (pairTop_bounds hx))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hi _ _ (hb y hy) (pairTop_bounds hy))
      (hi _ _ (pairTop_bounds hy) (pairTop_bounds hx))
    have heq : (∫ v in l x..pairTop x, pairKernel y v / v) -
        (∫ v in l y..pairTop y, pairKernel y v / v) =
        (∫ v in pairTop y..pairTop x, pairKernel y v / v) -
        (∫ v in l y..l x, pairKernel y v / v) := by linarith
    have htri := abs_sub_le
      (∫ v in l x..pairTop x, pairKernel x v / v)
      (∫ v in l x..pairTop x, pairKernel y v / v)
      (∫ v in l y..pairTop y, pairKernel y v / v)
    rw [heq] at htri
    have htri2 := abs_sub_le (∫ v in pairTop y..pairTop x, pairKernel y v / v) 0
      (∫ v in l y..l x, pairKernel y v / v)
    simp only [sub_zero, zero_sub, abs_neg] at htri2
    rw [pairTop_lipschitz] at h3
    have hll := hl x hx y hy
    change |pairInner l x - pairInner l y| ≤ _
    dsimp only [pairInner]
    nlinarith [abs_nonneg (x-y)]

theorem pairInner_continuous (l : ℝ → ℝ)
    (hb : ∀ t ∈ Icc (1 / 15 : ℝ) (1 / 3), l t ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hl : ∀ x ∈ Icc (1 / 15 : ℝ) (1 / 3), ∀ y ∈ Icc (1 / 15 : ℝ) (1 / 3),
      |l x - l y| ≤ |x - y|) :
    ContinuousOn (pairInner l) (Icc (1 / 15 : ℝ) (1 / 3)) := by
  apply (LipschitzOnWith.of_dist_le_mul (K := (300 : NNReal)) ?_).continuousOn
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using (pairInner_regular l hb hl).2

theorem pairInner_div_eq_slice (l : ℝ → ℝ) (t : ℝ) (h : l t ≤ pairTop t) :
    pairInner l t / t = ∫ v in l t..pairTop t, classicalKernel t v := by
  unfold pairInner
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le h] at hv
  simp only [pairKernel, min_eq_left hv.2, classicalKernel, div_div]
  congr 1
  ring

theorem J7_eq_pairInner : J7 = ∫ t in sigma..(1 / 3), pairInner pairLower7 t / t := by
  rw [J7_eq_triangle_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le classical_parameters.2.2.le] at ht
  have hlow : pairLower7 t = t := max_eq_left (by have := ht.1; norm_num [sigma, alpha] at this ⊢; linarith)
  have h := pairInner_div_eq_slice pairLower7 t (by rw [hlow]; dsimp [pairTop]; linarith [ht.2])
  rw [hlow] at h
  exact h.symm

theorem J8_eq_pairInner : J8 = ∫ t in alpha..(1 / 3), pairInner pairLower8 t / t := by
  rw [J8_eq_triangle_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (classical_parameters.2.1.le.trans classical_parameters.2.2.le)] at ht
  exact (pairInner_div_eq_slice pairLower8 t (by dsimp [pairLower8, pairTop]; linarith [ht.2])).symm

theorem pairInner8_eq_log {t : ℝ} (ht : t ∈ Icc alpha (1 / 3 : ℝ)) :
    pairInner pairLower8 t = log (2 - 3 * t) / (1 - t) := by
  have ht0 : 0 < t := classical_parameters.1.trans_le ht.1
  have he := pairInner_div_eq_slice pairLower8 t
    (by dsimp [pairLower8, pairTop]; linarith [ht.2])
  change pairInner pairLower8 t / t =
    ∫ v in (1 / 3 : ℝ)..((1-t)/2), classicalKernel t v at he
  rw [eighth_slice ht] at he
  have halg : log (2 - 3 * t) / (t * (1 - t)) =
      (log (2 - 3 * t) / (1 - t)) / t := by
    rw [div_div, mul_comm (1-t) t]
  rw [halg] at he
  exact (div_left_inj₀ ht0.ne').mp he

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthPairQuadrature

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def pairNested (N : ℕ) (A : ℝ) (l : ℝ → ℝ) : ℝ :=
  primeOrderedClosedSum N A (1 / 3) (fun t =>
    primeOrderedClosedSum N (l t) (pairTop t) (pairKernel t))

theorem pair_low_density_bound {A : ℝ} (hA : 1 / 15 ≤ A) (hAB : A ≤ 1 / 3) :
    (∫ t in A..(1 / 3 : ℝ), 1 / t) ≤ 4 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A) (b := (1 / 3 : ℝ)) (C := 15) (f := fun t : ℝ => 1 / t) (by
      intro t ht
      rw [uIoc_of_le hAB] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr ht0.le)]
      exact (div_le_iff₀ ht0).mpr (by linarith [ht.1]))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at h
  have hh := (le_abs_self _).trans h
  linarith

theorem pairNested_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (A : ℝ) (l : ℝ → ℝ),
      1 / 15 ≤ A → A ≤ 1 / 3 →
      (∀ t ∈ Icc (1 / 15 : ℝ) (1 / 3),
        l t ∈ Icc (1 / 10 : ℝ) (1 / 2) ∧ l t ≤ pairTop t) →
      (∀ x ∈ Icc (1 / 15 : ℝ) (1 / 3), ∀ y ∈ Icc (1 / 15 : ℝ) (1 / 3),
        |l x - l y| ≤ |x - y|) →
      pairNested N A l ≤ (∫ t in A..(1 / 3), pairInner l t / t) + ε := by
  let η := ε / 6
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨To, _, hTo⟩ := classical_low_weighted_uniform 20 300 η (by norm_num) (by norm_num) hη
  obtain ⟨Tm, _, hTm⟩ := classical_low_weighted_uniform 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop To, eventually_ge_atTop Tm,
    eventually_ge_atTop (2 : ℕ), tendsto_natCast_atTop_atTop.eventually
      (primeOrdered_weighted_uniform 5 25 η (by norm_num) (by norm_num) hη)]
    with N hNo hNm hN hinner
  intro A l hA hAB hb hl
  have hlb := fun t ht => (hb t ht).1
  have hmass : (∑ a ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ)),
      1 / (a : ℝ)) ≤ 5 := by
    have h := hTm N hNm (fun _ => 1) A (1 / 3) continuousOn_const
      (by intro t _; norm_num) (by intro x _ y _; simp) hA hAB le_rfl
    have hh := (abs_lt.mp h).2
    change (∑ a ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ)),
      1 / (a : ℝ)) - (∫ t in A..(1 / 3), 1 / t) < 1 at hh
    linarith [pair_low_density_bound hA hAB]
  have hreplace : pairNested N A l ≤
      primeOrderedClosedSum N A (1 / 3) (pairInner l) + 5 * η := by
    have hsum : pairNested N A l ≤
        ∑ a ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ)),
          (pairInner l (ninthMainCoordinate N a) + η) / a := by
      unfold pairNested
      rw [primeOrderedClosedSum]
      apply sum_le_sum
      intro a ha
      have hc := ninthMain_coordinate_mem (by omega) ha
      have hc' : ninthMainCoordinate N a ∈ Icc (1 / 15 : ℝ) (1 / 3) :=
        ⟨hA.trans hc.1, hc.2⟩
      have hq := hinner (pairKernel (ninthMainCoordinate N a))
        (l (ninthMainCoordinate N a)) (pairTop (ninthMainCoordinate N a))
        (pairKernel_continuous hc') (fun v _ => (pairKernel_bound hc' v).2)
        (fun x _ y _ => pairKernel_lipschitz_second hc' x y)
        (hb _ hc').1.1 (hb _ hc').2 (pairTop_bounds hc').2
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg a)
      have hh := (abs_lt.mp hq).2
      change _ - pairInner l (ninthMainCoordinate N a) < η at hh
      dsimp only [ninthMainCoordinate] at hh ⊢
      linarith
    have he : (∑ a ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ)),
        (pairInner l (ninthMainCoordinate N a) + η) / a) =
        primeOrderedClosedSum N A (1 / 3) (pairInner l) +
        η * ∑ a ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ)), 1 / (a : ℝ) := by
      simp only [add_div, sum_add_distrib, mul_sum, mul_one_div, primeOrderedClosedSum,
        ninthMainCoordinate]
    rw [he] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hmass hη.le]
  have ho := hTo N hNo (pairInner l) A (1 / 3) (pairInner_continuous l hlb hl)
    (pairInner_regular l hlb hl).1 (pairInner_regular l hlb hl).2 hA hAB le_rfl
  have ho' := (abs_lt.mp ho).2
  dsimp only [η] at *
  linarith

theorem pair_prime_mem {N p : ℕ} {a b : ℝ} (hN : 1 < N) (hp : p.Prime)
    (hc : ninthMainCoordinate N p ∈ Icc a b) :
    p ∈ primesIcc ((N : ℝ) ^ a) ((N : ℝ) ^ b) := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine (mem_primesIcc (rpow_nonneg hN0.le b)).mpr ⟨hp, ?_, ?_⟩
  · apply (log_le_log_iff (rpow_pos_of_pos hN0 a) hp0).mp
    rw [log_rpow hN0]
    exact (le_div_iff₀ (log_pos hNR)).mp hc.1
  · apply (log_le_log_iff hp0 (rpow_pos_of_pos hN0 b)).mp
    rw [log_rpow hN0]
    exact (div_le_iff₀ (log_pos hNR)).mp hc.2

theorem classicalPairSum_le_pairNested {N : ℕ} (hN : 1 < N)
    (S : Finset (ℕ × ℕ)) (A : ℝ) (l : ℝ → ℝ) (hA : 1 / 15 ≤ A)
    (hS : ∀ p ∈ S, p.1.Prime ∧ p.2.Prime ∧
      ninthMainCoordinate N p.1 ∈ Icc A (1 / 3) ∧
      ninthMainCoordinate N p.2 ∈ Icc (l (ninthMainCoordinate N p.1))
        (pairTop (ninthMainCoordinate N p.1))) :
    classicalPairSum N S ≤ pairNested N A l := by
  let Aset := primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ (1 / 3 : ℝ))
  let B := fun a => primesIcc ((N : ℝ) ^ (l (ninthMainCoordinate N a)))
    ((N : ℝ) ^ pairTop (ninthMainCoordinate N a))
  let i := fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : Sigma (fun _ : ℕ => ℕ))
  let f := fun x : Sigma (fun _ : ℕ => ℕ) =>
    pairKernel (ninthMainCoordinate N x.1) (ninthMainCoordinate N x.2) / ((x.1 : ℝ) * x.2)
  have hinj : Set.InjOn i S := by
    intro x _ y _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h)
  have hsub : S.image i ⊆ Aset.sigma B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb, hca, hcb⟩ := hS p hp
    exact mem_sigma.mpr ⟨pair_prime_mem hN ha hca, pair_prime_mem hN hb hcb⟩
  have hpos : ∀ x ∈ Aset.sigma B, 0 ≤ f x := by
    intro x hx
    obtain ⟨ha, _⟩ := mem_sigma.mp hx
    have hc := ninthMain_coordinate_mem hN ha
    exact div_nonneg (pairKernel_bound ⟨hA.trans hc.1, hc.2⟩ _).1 (by positivity)
  calc
    classicalPairSum N S = ∑ x ∈ S.image i, f x := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro p hp
      obtain ⟨_, _, _, hcb⟩ := hS p hp
      dsimp only [f, i, pairKernel]
      rw [min_eq_left hcb.2]
    _ ≤ ∑ x ∈ Aset.sigma B, f x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hpos x hx)
    _ = pairNested N A l := by
      rw [sum_sigma]
      unfold pairNested primeOrderedClosedSum
      apply sum_congr rfl
      intro a _
      rw [sum_div]
      apply sum_congr rfl
      intro b _
      dsimp only [f, ninthMainCoordinate]
      rw [div_div, mul_comm (b : ℝ) (a : ℝ)]

theorem seventhPairSum_le_nested {N : ℕ} (hN : 512 ≤ N) :
    classicalPairSum N (seventhPairs N) ≤ pairNested N sigma pairLower7 := by
  apply classicalPairSum_le_pairNested (by omega) _ _ _ (by norm_num [sigma, alpha])
  intro p hp
  obtain ⟨ha, hb, _⟩ := seventh_classicalPairGeometry hN p hp
  obtain ⟨hl, hu, hab, hv⟩ := seventh_pair_log_domain (by omega) hp
  refine ⟨ha, hb, ⟨hl, hu.le⟩, ?_, hv.le⟩
  change max (ninthMainCoordinate N p.1) (1 / 10) ≤ ninthMainCoordinate N p.2
  apply max_le hab.le
  have hs : (1 / 10 : ℝ) ≤ sigma := by norm_num [sigma, alpha]
  exact hs.trans (hl.trans hab.le)

theorem eighthPairSum_le_nested {N : ℕ} (hN : 512 ≤ N) :
    classicalPairSum N (eighthPairs N) ≤ pairNested N alpha pairLower8 := by
  apply classicalPairSum_le_pairNested (by omega) _ _ _ (by norm_num [alpha])
  intro p hp
  obtain ⟨ha, hb, _⟩ := eighth_classicalPairGeometry hN p hp
  obtain ⟨hl, hu, hv, htop⟩ := eighth_pair_log_domain (by omega) hp
  exact ⟨ha, hb, ⟨hl, hu.le⟩, hv, htop.le⟩

theorem seventh_eighth_pairSum_le_J_add_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      classicalPairSum N (seventhPairs N) ≤ J7 + ε ∧
      classicalPairSum N (eighthPairs N) ≤ J8 + ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (pairNested_eventually_le hε)
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN
  have h512 : 512 ≤ N := (le_max_right _ _).trans hN
  have h := hT N ((le_max_left _ _).trans hN)
  have h7 := h sigma pairLower7 (by norm_num [sigma, alpha]) classical_parameters.2.2.le
    (fun t ht => pairLower7_bounds ht) (fun x _ y _ => pairLower7_lipschitz x y)
  have h8 := h alpha pairLower8 (by norm_num [alpha])
    (classical_parameters.2.1.le.trans classical_parameters.2.2.le)
    (fun t ht => pairLower8_bounds ht) (fun x _ y _ => pairLower8_lipschitz x y)
  rw [← J7_eq_pairInner] at h7
  rw [← J8_eq_pairInner] at h8
  exact ⟨(seventhPairSum_le_nested h512).trans h7, (eighthPairSum_le_nested h512).trans h8⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalSharpMass

namespace Wu2008DoubleSieve.SeventhEighth

open Real Filter

open scoped Topology

theorem seventh_eighth_classicalMass_le_J_add_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      classicalMass N (seventhPairs N) ≤ (J7 + ε) * N / log N ∧
      classicalMass N (eighthPairs N) ≤ (J8 + ε) * N / log N := by
  let η := min 1 (ε / (J7 + J8 + 2))
  have hJ7 := J7_nonneg
  have hJ8 := J8_nonneg
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηE : η * (J7 + J8 + 2) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < J7 + J8 + 2)).mp (min_le_right _ _)
  have hc7 : (1 + η) * (J7 + η) ≤ J7 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le hJ8]
  have hc8 : (1 + η) * (J8 + η) ≤ J8 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le hJ7]
  obtain ⟨Tp, hTp512, hTp⟩ := seventh_eighth_mass_sharp_pair_bound hη
  obtain ⟨Tq, _, hTq⟩ := seventh_eighth_pairSum_le_J_add_epsilon hη
  refine ⟨max Tp Tq, hTp512.trans (le_max_left _ _), ?_⟩
  intro N hN
  have hNp := (le_max_left _ _).trans hN
  have hNq := (le_max_right _ _).trans hN
  have h512 := hTp512.trans hNp
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hp7, hp8⟩ := hTp N hNp
  obtain ⟨hq7, hq8⟩ := hTq N hNq
  have htransfer (X P J : ℝ)
      (hp : X ≤ (1 + η) * ((N : ℝ) / log N) * P)
      (hq : P ≤ J + η) (hc : (1 + η) * (J + η) ≤ J + ε) :
      X ≤ (J + ε) * N / log N := by
    calc
      X ≤ (1 + η) * ((N : ℝ) / log N) * P := hp
      _ ≤ (1 + η) * ((N : ℝ) / log N) * (J + η) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((1 + η) * (J + η)) * ((N : ℝ) / log N) := by ring
      _ ≤ (J + ε) * ((N : ℝ) / log N) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  exact ⟨htransfer _ _ _ hp7 hq7 hc7, htransfer _ _ _ hp8 hq8 hc8⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalCoefficient

namespace Wu2008DoubleSieve.SeventhEighth

open Real

theorem seventh_eighth_physical_classical_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((physicalT7 N).card : ℝ) ≤ (8 * J7 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ∧
      ((physicalT8 N).card : ℝ) ≤ (8 * J8 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  let η := min 1 (ε / (J7 + J8 + 10))
  have h7 := J7_nonneg
  have h8 := J8_nonneg
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (J7 + J8 + 10) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < J7 + J8 + 10)).mp (min_le_right _ _)
  have hc7 : (8 + η) * (J7 + η) + η ≤ 8 * J7 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le h8]
  have hc8 : (8 + η) * (J8 + η) + η ≤ 8 * J8 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le h7]
  obtain ⟨Ts, hTs, hs⟩ := seventh_eighth_physical_upper_classicalMass hη
  obtain ⟨Tm, _, hm⟩ := seventh_eighth_classicalMass_le_J_add_epsilon hη
  refine ⟨max Ts Tm, hTs.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hNs := (le_max_left Ts Tm).trans hN
  have hNm := (le_max_right Ts Tm).trans hN
  have h512 := hTs.trans hNs
  have hNpos : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := (wuSingularSeries_pos N hNpos).le
  obtain ⟨hs7, hs8⟩ := hs N hNs he
  obtain ⟨hm7, hm8⟩ := hm N hNm
  have transfer (X M J : ℝ)
      (hx : X ≤ ((8 + η) * wuSingularSeries N / log N) * M +
        η * wuSingularSeries N * N / log N ^ (2 : ℕ))
      (hmass : M ≤ (J + η) * N / log N)
      (hc : (8 + η) * (J + η) + η ≤ 8 * J + ε) :
      X ≤ (8 * J + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    calc
      X ≤ ((8 + η) * wuSingularSeries N / log N) * ((J + η) * N / log N) +
          η * wuSingularSeries N * N / log N ^ (2 : ℕ) :=
        hx.trans (add_le_add
          (mul_le_mul_of_nonneg_left hmass
            (show 0 ≤ (8 + η) * wuSingularSeries N / log N by positivity)) le_rfl)
      _ = ((8 + η) * (J + η) + η) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
        field_simp
      _ ≤ _ := by gcongr
  exact ⟨transfer _ _ _ hs7 hm7 hc7, transfer _ _ _ hs8 hm8 hc8⟩

theorem seventh_eighth_weighted_classical_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      2 * ((physicalT7 N).card : ℝ) + ((physicalT8 N).card : ℝ) ≤
        (16 * J7 + 8 * J8 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  obtain ⟨T, hT, hu⟩ := seventh_eighth_physical_classical_upper (show 0 < ε / 3 by positivity)
  refine ⟨T, hT, ?_⟩
  intro N hN he
  obtain ⟨h7, h8⟩ := hu N hN he
  ring_nf at h7 h8 ⊢
  linarith only [h7, h8]

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixTotalMass

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter Set LiLiuPrereqBuchstab

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem outer_closed {N p : ℕ} (hp : p ∈ P N) :
    p ∈ primesIcc ((N : ℝ)^left) ((N : ℝ)^right) := by
  obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeWindow.mp hp
  exact (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mpr ⟨hpp,hlo,hhi.le⟩

theorem outer_log_bound {N p : ℕ} (hN : 2 ≤ N) (hp : p ∈ P N) :
    log (p : ℝ)/log N ≤ right := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  apply (div_le_iff₀ hl).mpr
  rw [← log_rpow hN0]
  exact log_le_log (by exact_mod_cast (mem_primeWindow.mp hp).1.pos)
    (mem_primeWindow.mp hp).2.2.2.le

theorem B6_total_mass {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      0 ≤ B6 N δ ∧ B6 N δ ≤ 480*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := SingleUpperPrimePayment.reciprocal_mass_bound
  obtain ⟨T2,_,hT2⟩ := SingleUpperPrimePayment.denominator_payment (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T3,_,hT3⟩ := SingleUpperPrimePayment.trueLi_upper (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N hN _he
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hN4 : 4 ≤ N := hT14.trans hN1
  have hNge : 2 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hNge)
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hNge)
  have hden (p : ℕ) (hp : p ∈ P N) :
      2 < p ∧ 1/((p : ℝ)-2) ≤ 2/p := by
    have hd := hT2 N hN2 p (mem_primeWindow.mp hp).1
      ((rpow_le_rpow_of_exponent_le hNr (show (1/15 : ℝ) ≤ left by norm_num [left])).trans
        (mem_primeWindow.mp hp).2.2.1)
    exact ⟨hd.1, by norm_num at hd ⊢; exact hd.2.1⟩
  have hsum : (∑ p ∈ P N, 1/((p : ℝ)-2)) ≤ 10 := by
    calc
      _ ≤ ∑ p ∈ P N, 2/(p : ℝ) := sum_le_sum (fun p hp => (hden p hp).2)
      _ = 2 * ∑ p ∈ P N, 1/(p : ℝ) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 2 * ∑ p ∈ primesIcc ((N : ℝ)^left) ((N : ℝ)^right), 1/(p : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (fun p hp => outer_closed hp) (by intros; positivity)
      _ ≤ 10 := by
        have hh := hT1 N hN1 left right (by norm_num [left])
          (by norm_num [left,right]) (by norm_num [right])
        linarith
  have hc (p : ℕ) (hp : p ∈ P N) :
      (1/6 : ℝ) ≤ (1/2-δ)-log (p : ℝ)/log N := by
    have hh := outer_log_bound hNge hp
    norm_num [right] at hh
    linarith
  have hweighted : (∑ p ∈ P N, 1/(((p : ℝ)-2)*((1/2-δ)-log (p : ℝ)/log N))) ≤ 60 := by
    calc
      _ ≤ ∑ p ∈ P N, 6*(1/((p : ℝ)-2)) := by
        apply sum_le_sum
        intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (hden p hp).1
        have hcp : 0 < (1/2-δ)-log (p : ℝ)/log N := lt_of_lt_of_le (by norm_num) (hc p hp)
        have hi : 1/((1/2-δ)-log (p : ℝ)/log N) ≤ 6 :=
          (div_le_iff₀ hcp).mpr (by linarith [hc p hp])
        calc
          _ = (1/((p : ℝ)-2))*(1/((1/2-δ)-log (p : ℝ)/log N)) := by
            simp only [one_div, mul_inv_rev]; ring
          _ ≤ (1/((p : ℝ)-2))*6 := mul_le_mul_of_nonneg_left hi (by positivity)
          _ = _ := by ring
      _ = 6 * ∑ p ∈ P N, 1/((p : ℝ)-2) := (mul_sum ..).symm
      _ ≤ 60 := by linarith
  have hcoef : 4*logarithmicIntegral N*wuSingularSeries N/log N ≤
      8*truncatedSixthMassScale N := by
    calc
      _ ≤ 4*((1+1)*(N : ℝ)/log N)*wuSingularSeries N/log N :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT3 N hN3) (by norm_num)) hC)
          hlog.le
      _ = _ := by unfold truncatedSixthMassScale; ring
  refine ⟨?_, ?_⟩
  · rw [B6_sum]; exact sum_nonneg (fun p hp => thetaAtom_nonneg hNge hδ hδhi hp)
  · rw [B6, SingleUpperNormalization.theta_single_exact hNge (P N)
      (fun p hp => ⟨(mem_primeWindow.mp hp).1,(hden p hp).1,(mem_primeWindow.mp hp).2.1⟩)]
    calc
      _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*60 :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ ≤ (8*truncatedSixthMassScale N)*60 := mul_le_mul_of_nonneg_right hcoef (by norm_num)
      _ = _ := by ring

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixEndpoint

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter Set

open scoped Classical Topology

theorem normalized_main_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N : ℕ, T ≤ N → Even N →
        J*B6 N δ-ε*truncatedSixthMassScale N ≤ normalizedMain N δ η := by
  let η := min 1 (ε/(3840*(|kernelMass|+1)))
  have hk : 0 < |kernelMass|+1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηbound : η*(3840*(|kernelMass|+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcost : 4*η*|kernelMass|+ε/960 ≤ ε/480 := by
    have haux : 0 ≤ η := hη.le
    nlinarith
  obtain ⟨T1,hT14,hT1⟩ := normalized_integral_relative hδ hδhi hη.le hη1
    (show 0 < ε/960 by positivity)
  obtain ⟨T2,_,hT2⟩ := B6_total_mass hδ hδhi
  refine ⟨η,hη,hη1,max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hi := hT1 N (by omega) he
  have hm := hT2 N (by omega) he
  have hs : 0 ≤ truncatedSixthMassScale N := by
    have hC := (wuSingularSeries_pos N (by omega : 0 < N)).le
    unfold truncatedSixthMassScale
    positivity
  have hfee : (4*η*kernelMass+ε/960)*B6 N δ ≤ ε*truncatedSixthMassScale N := by
    calc
      _ ≤ (4*η*|kernelMass|+ε/960)*B6 N δ := by
        apply mul_le_mul_of_nonneg_right _ hm.1
        have := mul_le_mul_of_nonneg_left (le_abs_self kernelMass) (show 0 ≤ 4*η by positivity)
        linarith
      _ ≤ (4*η*|kernelMass|+ε/960)*(480*truncatedSixthMassScale N) :=
        mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ ≤ (ε/480)*(480*truncatedSixthMassScale N) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := by ring
  nlinarith

theorem omega2_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      J*B6 N δ-ε*truncatedSixthMassScale N ≤ O2 N δ := by
  obtain ⟨η,hη,hη1,T1,hT14,hT1⟩ := normalized_main_paid hδ hδhi (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := omega2_normalized_paid hδ hδhi hη hη1 (half_pos hε)
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hm := hT1 N (by omega) he
  have ho := hT2 N (by omega) he
  linarith

theorem count_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      2*C6 N ≤ O1 N δ-J*B6 N δ+O3 N δ+ε*truncatedSixthMassScale N := by
  obtain ⟨T,hT4,hT⟩ := omega2_integral_paid hδ hδhi hε
  refine ⟨T,hT4,?_⟩
  intro N hN he
  have ho := hT N hN he
  have hm := count_finite (by omega : 2 ≤ N) hδ hδhi
  linarith

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3Switching

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter

open scoped Classical Topology

noncomputable def W (N : ℕ) : Fin 1 → Finset ℕ := fun _ => P N

@[simp] theorem support (N : ℕ) : boxConvolutionSupport (W N) = P N :=
  SingleUpperCounts.single_support (P N)

@[simp] theorem coeff {N p : ℕ} (hp : p ∈ P N) : convolutionCoeff (W N) p = 1 := by
  exact (SingleUpperCounts.single_coeff (P N) p).trans (ite_eq_left hp)

theorem weighted_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ boxConvolutionSupport (W N), (convolutionCoeff (W N) p : ℝ)*f p) =
      ∑ p ∈ P N, f p := SingleUpperCounts.single_weighted_sum (P N) f

theorem support_pos {N p : ℕ} (hp : p ∈ boxConvolutionSupport (W N)) : 0 < p :=
  (mem_primeWindow.mp ((support N) ▸ hp)).1.pos

theorem O3_eq (N : ℕ) (δ : ℝ) : O3 N δ = wuOmega3Sum N δ s S (W N) := by
  exact (weighted_sum N (fun p => wuOmega3 N p δ s S)).symm

theorem switching_finite {N : ℕ} {δ : ℝ} (hN : 4 ≤ N) (he : Even N) :
    O3 N δ ≤ omega3SwitchedSiftedCount N δ s S
      (sqrt ((N : ℝ)^(1/2-δ))) (W N) + omega3BadDCount N δ s S (W N) +
      omega3ExceptionalOutputCount N δ s S (W N) := by
  rw [O3_eq]
  exact wuOmega3Sum_le_switched_add_badD_add_exceptional hN he
    (fun _ hp => support_pos hp)

theorem support_geometry {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    0 < p ∧ p ≤ N ∧ (p : ℝ) ≤ (N : ℝ)^(1/2-δ) ∧
      1 < R N δ p ∧ R N δ p ≤ N ∧ (N : ℝ)^(1/6 : ℝ) ≤ R N δ p := by
  have hpp := (mem_primeWindow.mp hp).1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.pos
  have hQ : (N : ℝ)^(1/2-δ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNr
      (show 1/2-δ ≤ 1 by linarith)
  have hpQ : (p : ℝ) ≤ (N : ℝ)^(1/2-δ) :=
    (mem_primeWindow.mp hp).2.2.2.le.trans
      (rpow_le_rpow_of_exponent_le hNr (by norm_num [right]; linarith))
  have hr := ratio_bounds hN hδ hδhi hp
  refine ⟨hpp.pos, ?_, hpQ, hr.1, (div_le_self (by positivity) hp1).trans hQ, ?_⟩
  · exact_mod_cast hpQ.trans hQ
  · exact (rpow_le_rpow_of_exponent_le hNr (by norm_num [right]; linarith)).trans hr.2.2

theorem phi_bounds {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    2 < omega3XPhi N p δ ∧ omega3XPhi N p δ ≤ 6 := by
  have hg := support_geometry hN hδ hδhi hp
  have hN0 : (0 : ℝ) < N := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hg.1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hg.1
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hlR : 0 < log (R N δ p) := log_pos hg.2.2.2.1
  have hlp : 0 ≤ log (p : ℝ) := log_nonneg hp1
  have hlower := log_le_log (rpow_pos_of_pos hN0 _) hg.2.2.2.2.2
  rw [log_rpow hN0] at hlower
  have hlogR : log (R N δ p) = (1/2-δ)*log N-log p := by
    rw [R, log_div (rpow_pos_of_pos hN0 _).ne' hp0.ne', log_rpow hN0]
  have hlogNp : log ((N : ℝ)/p) = log N-log p := log_div hN0.ne' hp0.ne'
  change 2 < log ((N : ℝ)/p)/log (R N δ p) ∧
    log ((N : ℝ)/p)/log (R N δ p) ≤ 6
  constructor
  · rw [lt_div_iff₀ hlR, hlogR, hlogNp]
    nlinarith [mul_pos hδ hlN]
  · rw [div_le_iff₀ hlR, hlogNp]
    linarith

theorem integral_le_envelope {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    0 ≤ omega3XIntegral s S (omega3XPhi N p δ) ∧
      omega3XIntegral s S (omega3XPhi N p δ) ≤ omega3XIntegralEnvelope s S := by
  have hφ := (phi_bounds hN hδ hδhi hp).1.le
  exact ⟨omega3XIntegral_nonneg (by norm_num [s]) (by norm_num [s,S])
    (by norm_num [S]) hφ, omega3XIntegral_le_envelope (by norm_num [s])
    (by norm_num [s,S]) (by norm_num [S]) hφ⟩

theorem switched_density {δ ρ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      omega3SwitchedSiftedCount N δ s S (sqrt ((N : ℝ)^(1/2-δ))) (W N) ≤
        omega3SieveX N δ s S (W N) *
          (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
            wuSingularSeries N/log N) +
        omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S
          (sqrt ((N : ℝ)^(1/2-δ))) (W N) +
        omega3SieveR2 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S
          (sqrt ((N : ℝ)^(1/2-δ))) (W N) := by
  obtain ⟨T,hT4,hT⟩ := omega3_switched_upper_source_density hδ
    (show δ < 1/2 by linarith) hρ
  refine ⟨T,hT4,?_⟩
  intro N hN he
  exact (omega3_switched_sifted_le_closed N δ s S _ (W N)
    (fun _ hp => support_pos hp)).trans (hT N hN he 1 s S (W N))

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3Payment

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

theorem theta_lower {N : ℕ} {δ : ℝ} (hN : 4 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    2*liuUniversalProduct*(N : ℝ)/log N^2 * boxConvolutionReciprocalMass (W N) ≤
      B6 N δ := by
  apply boxTheta_lower_of_support (W N) hN (fun _ hp => support_pos hp)
  intro p hp
  rw [support] at hp
  have hg := support_geometry (by omega) hδ hδhi hp
  exact ⟨hg.2.2.2.1,hg.2.2.2.2.1⟩

theorem power_mass_paid {δ ε C ρ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      (C*((N : ℝ)/(N : ℝ)^ρ))*boxConvolutionReciprocalMass (W N) ≤ ε*B6 N δ := by
  have hU := liuUniversalProduct_pos
  obtain ⟨T,hT⟩ := eventually_atTop.mp (box_eventually_log_power_budget 2
    (show 0 < C/(2*ε*liuUniversalProduct) by positivity) hρ)
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN
  have hN4 : 4 ≤ N := by omega
  have hpay := hT N (by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : C*((N : ℝ)/(N : ℝ)^ρ) ≤
      ε*(2*liuUniversalProduct*(N : ℝ)/log N^2) := by
    calc
      _ ≤ C*((N : ℝ)/((C/(2*ε*liuUniversalProduct))*log (N : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hpay) hC.le
      _ = _ := by field_simp
  have hm : 0 ≤ boxConvolutionReciprocalMass (W N) :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ (ε*(2*liuUniversalProduct*(N : ℝ)/log N^2))*boxConvolutionReciprocalMass (W N) :=
      mul_le_mul_of_nonneg_right hcoef hm
    _ = ε*((2*liuUniversalProduct*(N : ℝ)/log N^2)*boxConvolutionReciprocalMass (W N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (theta_lower hN4 hδ hδhi) hε.le

theorem badD_bound {N : ℕ} {δ : ℝ} (hN : 4 ≤ N) (he : Even N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    omega3BadDCount N δ s S (W N) ≤
      (25^4*((N : ℝ)/(N : ℝ)^(1/25 : ℝ)))*boxConvolutionReciprocalMass (W N) := by
  have hl (p : ℕ) (hp : p ∈ boxConvolutionSupport (W N)) :
      (N : ℝ)^(1/25 : ℝ) ≤ wuLocalCutoff N δ p S := by
    rw [support] at hp
    exact inner_lower_cutoff (by omega) hδ hδhi hp
  have hf := omega3_badDCount_le_reciprocal_mass (s := s) (t := S) (η := 1/25)
    (W N) hN he (by norm_num)
    (fun p hp => by
      rw [support] at hp
      exact ⟨(support_geometry (by omega) hδ hδhi hp).1,
        (support_geometry (by omega) hδ hδhi hp).2.1⟩) hl (by
      intro p hp q hq
      rw [support] at hp
      have hpp := (mem_primeWindow.mp hp).1
      have hqp : q = p := by simpa only [hpp.primeFactors, mem_singleton] using hq
      subst q
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      exact (rpow_le_rpow_of_exponent_le hNr (by norm_num [left])).trans
        (mem_primeWindow.mp hp).2.2.1)
  norm_num at hf ⊢
  exact hf

theorem exceptional_bound {N : ℕ} {δ : ℝ} (hN : 4 ≤ N) (he : Even N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    omega3ExceptionalOutputCount N δ s S (W N) ≤
      (4*25^3*((N : ℝ)/(N : ℝ)^δ))*boxConvolutionReciprocalMass (W N) := by
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have hf := omega3_exceptional_count_le (s := s) (t := S) (η := 1/25)
    (W N) hN he (by norm_num) (fun p hp => by
      rw [support] at hp
      exact inner_lower_cutoff hN2 hδ hδhi hp)
  have hmass : (∑ p ∈ boxConvolutionSupport (W N), (convolutionCoeff (W N) p : ℝ)) ≤
      (N : ℝ)^(1/2-δ)*boxConvolutionReciprocalMass (W N) := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpP : p ∈ P N := (support N) ▸ hp
    have hg := support_geometry hN2 hδ hδhi hpP
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hg.1
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp0).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hg.2.2.1
      (Nat.cast_nonneg (convolutionCoeff (W N) p))
  have hrec : 0 ≤ boxConvolutionReciprocalMass (W N) :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow : sqrt (N : ℝ)*(N : ℝ)^(1/2-δ) = (N : ℝ)/(N : ℝ)^δ := by
    rw [sqrt_eq_rpow, ← rpow_add hNr]
    calc
      _ = (N : ℝ)^(1-δ) := by congr 1; ring
      _ = _ := by rw [rpow_sub hNr,rpow_one]
  apply hf.trans
  calc
    _ = (25^3*((omega3ExceptionalOutputs N δ).card : ℝ))*
        ∑ p ∈ boxConvolutionSupport (W N), (convolutionCoeff (W N) p : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      norm_num
      ring
    _ ≤ (25^3*(4*sqrt (N : ℝ)))*((N : ℝ)^(1/2-δ)*boxConvolutionReciprocalMass (W N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (omega3ExceptionalOutputs_card_le (by omega) hδ.le) (by positivity)) hmass
        (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← hpow]; ring

theorem switching_theta_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ omega3SwitchedSiftedCount N δ s S
        (sqrt ((N : ℝ)^(1/2-δ))) (W N)+ε*B6 N δ := by
  obtain ⟨T1,hT14,hT1⟩ := power_mass_paid hδ hδhi (half_pos hε)
    (show (0 : ℝ) < 25^4 by norm_num) (show (0 : ℝ) < 1/25 by norm_num)
  obtain ⟨T2,_,hT2⟩ := power_mass_paid hδ hδhi (half_pos hε)
    (show (0 : ℝ) < 4*25^3 by norm_num) hδ
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := by omega
  have hd := (badD_bound hN4 he hδ hδhi).trans (hT1 N (by omega))
  have hx := (exceptional_bound hN4 he hδ hδhi).trans (hT2 N (by omega))
  have hf := switching_finite (δ := δ) hN4 he
  linarith

theorem switching_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ omega3SwitchedSiftedCount N δ s S
        (sqrt ((N : ℝ)^(1/2-δ))) (W N)+ε*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := switching_theta_paid hδ hδhi (show 0 < ε/480 by positivity)
  obtain ⟨T2,_,hT2⟩ := B6_total_mass hδ hδhi
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hf := hT1 N (by omega) he
  have hm := mul_le_mul_of_nonneg_left (hT2 N (by omega) he).2 (show 0 ≤ ε/480 by positivity)
  nlinarith

theorem O3_actualX_paid {δ ρ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ omega3SieveX N δ s S (W N) *
        (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
          wuSingularSeries N/log N) +
      omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S
        (sqrt ((N : ℝ)^(1/2-δ))) (W N) +
      omega3SieveR2 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S
        (sqrt ((N : ℝ)^(1/2-δ))) (W N) + ε*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := switching_paid hδ hδhi hε
  obtain ⟨T2,_,hT2⟩ := switched_density hδ hδhi hρ
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hs := hT1 N (by omega) he
  have hd := hT2 N (by omega) he
  linarith

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3Integral

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem ordered_quadrature {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ p ∈ P N,
      |primeOrderedTripleSum (R N δ p) (1/S) (1/s)
        (primeOrderedBuchstabWeight (omega3XPhi N p δ)) -
        omega3XIntegral s S (omega3XPhi N p δ)| < ε := by
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp
    (primeOrdered_buchstab_uniform 6 ε (by norm_num) hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1/6 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R0))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN p hp
  have hN2 : 2 ≤ N := by omega
  have hg := support_geometry hN2 hδ hδhi hp
  have hφ := phi_bounds hN2 hδ hδhi hp
  exact hR0 _ ((hT N (by omega)).trans hg.2.2.2.2.2) _ _ _ hφ.1.le hφ.2
    (by norm_num [S]) (by norm_num [s,S]) (by norm_num [s])

theorem buchstab_le_ordered {N d : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hd : d ∈ P N) :
    (∑ p ∈ omega3XPrimes N δ s S d,
      let x := omega3XScale N d p.1 p.2.1 p.2.2
      x*buchstab (log x/log p.2.1)/log p.2.1) ≤
        (N : ℝ)/((d : ℝ)*log (R N δ d))*
          primeOrderedTripleSum (R N δ d) (1/S) (1/s)
            (primeOrderedBuchstabWeight (omega3XPhi N d δ)) := by
  have hR : 1 < R N δ d := (ratio_bounds hN hδ hδhi hd).1
  have hd0 : 0 < d := (mem_primeWindow.mp hd).1.pos
  have hφ : 2 ≤ omega3XPhi N d δ := (phi_bounds hN hδ hδhi hd).1.le
  have hA : 1/10 ≤ 1/S := by norm_num [S]
  have hB : 1/s ≤ 1/2 := by norm_num [s]
  let f := fun p1 p2 p3 : ℕ => (N : ℝ)/((d : ℝ)*log (R N δ d))*
    (primeOrderedBuchstabWeight (omega3XPhi N d δ)
      (log p1/log (R N δ d)) (log p2/log (R N δ d)) (log p3/log (R N δ d))/
      ((p1 : ℝ)*p2*p3))
  have hf : ∀ p1 ∈ primesIcc (wuLocalCutoff N δ d S) (wuLocalCutoff N δ d s),
      ∀ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
      ∀ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), 0 ≤ f p1 p2 p3 := by
    intro p1 hp1 p2 hp2 p3 hp3
    have hR0 : 0 ≤ R N δ d := by linarith
    have h1 := (mem_primesIcc (rpow_nonneg hR0 (1/s))).mp hp1
    have h2 := (mem_primesIoc (rpow_nonneg hR0 (1/s))).mp hp2
    have h3 := (mem_primesIoc (rpow_nonneg hR0 (1/s))).mp hp3
    have hm1 := omega3XPrime_coordinate_mem hR hp1
    have hm2 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1/s))).mpr ⟨h2.1,h1.2.1.trans h2.2.1.le,h2.2.2⟩)
    have hm3 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1/s))).mpr
      ⟨h3.1,(h1.2.1.trans h2.2.1.le).trans h3.2.1.le,h3.2.2⟩)
    have hw := buchstab_pos (omega3X_argument_bounds hφ
      ⟨hA.trans hm1.1,hm1.2.trans hB⟩ ⟨hA.trans hm2.1,hm2.2.trans hB⟩
      ⟨hA.trans hm3.1,hm3.2.trans hB⟩).2.2
    have hlR := log_pos hR
    have hl2 : 0 < log (p2 : ℝ) := log_pos (by exact_mod_cast h2.1.one_lt)
    dsimp [f,primeOrderedBuchstabWeight]
    positivity
  calc
    _ = ∑ p ∈ omega3XPrimes N δ s S d, f p.1 p.2.1 p.2.2 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨h2,h1,_,h3,_,_⟩ := mem_omega3XPrimes.mp hp
      exact omega3XPrime_buchstab_term_eq (by omega) hd0
        (mem_primeWindow.mp h1).1 (mem_primeWindow.mp h2).1 h3 hR
    _ ≤ _ := (omega3XPrime_sum_le_nested f hf).trans_eq (by
      simp only [primeOrderedTripleSum,f,mul_sum,wuLocalCutoff,R])

theorem buchstab_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3XBuchstabMain N δ s S (W N) ≤ omega3XIntegralMain N δ s S (W N) +
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by
  obtain ⟨T,hT4,hT⟩ := ordered_quadrature hδ hδhi (show 0 < ε/6 by positivity)
  refine ⟨T,hT4,?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN2)
  unfold omega3XBuchstabMain omega3XIntegralMain boxConvolutionReciprocalMass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hdP : d ∈ P N := (support N) ▸ hd
  rw [coeff hdP]
  simp only [Nat.cast_one,one_mul]
  have hg := support_geometry hN2 hδ hδhi hdP
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have hlR := log_pos hg.2.2.2.1
  have hlo := log_le_log (rpow_pos_of_pos hN0 _) hg.2.2.2.2.2
  rw [log_rpow hN0] at hlo
  have he := le_of_lt ((abs_lt.mp (hT N hN d hdP)).2)
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (N : ℝ)/((d : ℝ)*log (R N δ d)) by positivity)
  have hfee : (N : ℝ)/((d : ℝ)*log (R N δ d))*(ε/6) ≤
      ε*((N : ℝ)/log N)/d := by
    calc
      _ ≤ (N : ℝ)/((d : ℝ)*((1/6)*log N))*(ε/6) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
          (mul_le_mul_of_nonneg_left hlo hd0.le)
      _ = _ := by ring
  have hb := buchstab_le_ordered hN2 hδ hδhi hdP
  change _ ≤ (N : ℝ)*(1/((d : ℝ)*log (R N δ d))*
    omega3XIntegral s S (omega3XPhi N d δ)) + ε*((N : ℝ)/log N)*(1/d)
  ring_nf at hb hmul hfee ⊢
  linarith

theorem integral_main_envelope {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    omega3XIntegralMain N δ s S (W N) ≤ (N : ℝ)*omega3XIntegralEnvelope s S *
      ∑ d ∈ boxConvolutionSupport (W N),
        (convolutionCoeff (W N) d : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)) := by
  unfold omega3XIntegralMain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hdP : d ∈ P N := (support N) ▸ hd
  have hl := log_pos (ratio_bounds hN hδ hδhi hdP).1
  have he := (integral_le_envelope hN hδ hδhi hdP).2
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left he
    (show 0 ≤ (convolutionCoeff (W N) d : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)) by
      change 0 ≤ (convolutionCoeff (W N) d : ℝ)/((d : ℝ)*log (R N δ d))
      positivity)

theorem integral_scaled {δ K τ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hK : 0 ≤ K) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3XIntegralMain N δ s S (W N)*(K*wuSingularSeries N/log N) ≤
        ((1+τ)*K/4*omega3XIntegralEnvelope s S)*B6 N δ := by
  obtain ⟨T,hT4,hT⟩ := omega3X_trueLi_sharp_lower hτ
  refine ⟨T,hT4,?_⟩
  intro N hN
  let E := omega3XIntegralEnvelope s S
  let A := ∑ d ∈ boxConvolutionSupport (W N),
    (convolutionCoeff (W N) d : ℝ)/((d : ℝ)*log (R N δ d))
  let U := ∑ d ∈ boxConvolutionSupport (W N),
    (convolutionCoeff (W N) d : ℝ)*wuSingularSeries (d*N)/
      ((Nat.totient d : ℝ)*log (R N δ d))
  have hN4 : 4 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hC0 := wuSingularSeries_pos N hN0
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast hN2)
  have hE : 0 ≤ E := (omega3XIntegralEnvelope_bounds (by norm_num [s])
    (by norm_num [s,S]) (by norm_num [S])).1
  have hA : 0 ≤ A := sum_nonneg fun d hd => by
    have hl := log_pos (ratio_bounds hN2 hδ hδhi ((support N) ▸ hd)).1
    positivity
  have hS : wuSingularSeries N*A ≤ U := by
    dsimp [A,U]
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 := support_pos hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    have htpos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have htot : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hl := log_pos (ratio_bounds hN2 hδ hδhi ((support N) ▸ hd)).1
    have hC := wuSingularSeries_le_mul hN0 hd0
    have hCd := hC0.trans_le hC
    calc
      _ = (convolutionCoeff (W N) d : ℝ)*wuSingularSeries N/((d : ℝ)*log (R N δ d)) := by ring
      _ ≤ _ := by gcongr
  have hU : 0 ≤ U := (mul_nonneg hC0.le hA).trans hS
  have he := integral_main_envelope hN2 hδ hδhi
  change omega3XIntegralMain N δ s S (W N) ≤ (N : ℝ)*E*A at he
  calc
    _ ≤ ((N : ℝ)*E*A)*(K*wuSingularSeries N/log N) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E*K)*((N : ℝ)/log N)*(wuSingularSeries N*A) := by ring
    _ ≤ (E*K)*((N : ℝ)/log N)*U := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (E*K)*((1+τ)*logarithmicIntegral N)*U := by
      gcongr
      exact hT N hN
    _ = _ := by
      change (E*K)*((1+τ)*logarithmicIntegral N)*U =
        ((1+τ)*K/4*E)*(4*logarithmicIntegral N*U)
      ring

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3R1

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter

open scoped Classical Topology

theorem cofactor_profile_geometry {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) {c : Omega3CofactorIndex}
    (hc : c ∈ omega3CofactorLabels N δ s S (W N)) :
    0 < omega3CofactorValue c ∧ omega3CofactorValue c ≤ N ∧
    (N : ℝ)^(1/25 : ℝ) ≤ omega3CofactorValue c ∧
    (omega3CofactorValue c : ℝ) ≤ (N : ℝ)^(1-1/25 : ℝ) ∧
    (c.2.1 : ℝ) ≤ min ((N : ℝ)/omega3CofactorValue c) (wuLocalCutoff N δ c.1 s) ∧
    (omega3CofactorValue c : ℝ)*
      min ((N : ℝ)/omega3CofactorValue c) (wuLocalCutoff N δ c.1 s) ≤ N := by
  rcases c with ⟨d,p2,p1,n⟩
  obtain ⟨hd,h2,h1,_,hn,hsize,_⟩ := mem_omega3CofactorLabels.mp hc
  have hd0 := support_pos hd
  have hp1 := (mem_primeWindow.mp h1).1.pos
  have hp2 := (mem_primeWindow.mp h2).1.pos
  have hepos : 0 < omega3CofactorValue ⟨d,p2,p1,n⟩ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd0 hn) hp1) hp2
  have her : (0 : ℝ) < omega3CofactorValue ⟨d,p2,p1,n⟩ := by exact_mod_cast hepos
  have hl : (N : ℝ)^(1/25 : ℝ) ≤ p2 :=
    (inner_lower_cutoff hN hδ hδhi ((support N) ▸ hd)).trans
      (mem_primeWindow.mp h2).2.2.1
  have hpe : p2 ≤ omega3CofactorValue ⟨d,p2,p1,n⟩ :=
    Nat.le_mul_of_pos_left p2 (Nat.mul_pos (Nat.mul_pos hd0 hn) hp1)
  have heN : omega3CofactorValue ⟨d,p2,p1,n⟩ ≤ N :=
    (Nat.le_mul_of_pos_right _ hp2).trans hsize
  have hsizeR : (omega3CofactorValue ⟨d,p2,p1,n⟩ : ℝ)*p2 ≤ N := by exact_mod_cast hsize
  refine ⟨hepos,heN,hl.trans (by exact_mod_cast hpe),
    omega3_cofactor_power_gap (by omega) hl hsize,?_,?_⟩
  · exact le_min ((le_div_iff₀ her).mpr (by simpa only [mul_comm] using hsizeR))
      (mem_primeWindow.mp h2).2.2.2.le
  · have hu := (le_div_iff₀ her).mp
      (min_le_left ((N : ℝ)/omega3CofactorValue ⟨d,p2,p1,n⟩) (wuLocalCutoff N δ d s))
    simpa only [mul_comm] using hu

theorem cofactor_fibre_weight {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (e : ℕ) :
    (∑ c ∈ omega3LayerFibre (omega3CofactorLabels N δ s S (W N)) e,
      (convolutionCoeff (W N) c.1 : ℝ)) ≤ (25 : ℝ)^3 := by
  by_cases hne : (omega3LayerFibre (omega3CofactorLabels N δ s S (W N)) e).Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    have hg := cofactor_profile_geometry hN hδ hδhi hc
    have hb := omega3_cofactor_subcarrier_weight_le (k := 1) (η := 1/25)
      (W N) (fun d => wuLocalCutoff N δ d S) (fun d => wuLocalCutoff N δ d s)
      _ (omega3_cofactor_labels_subset N δ s S (W N) e) (by omega) (by omega)
      (he ▸ hg.1) (he ▸ hg.2.1) (by norm_num) (by
        intro j p hp
        change p ∈ P N at hp
        refine ⟨(mem_primeWindow.mp hp).1,?_⟩
        exact (rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num [left])).trans (mem_primeWindow.mp hp).2.2.1) (by
        intro d hd
        exact inner_lower_cutoff hN hδ hδhi ((support N) ▸ hd))
    norm_num [omega3LayerFibre] at hb ⊢
    exact hb
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity

theorem cofactor_fibre_card {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (e : ℕ) :
    (omega3LayerFibre (omega3CofactorLabels N δ s S (W N)) e).card ≤ 25^3 := by
  exact_mod_cast (omega3_cofactor_fibre_card_le_weight N δ s S (W N) e).trans
    (cofactor_fibre_weight hN hδ hδhi e)

theorem layer_coefficient_one {N j e : ℕ} {δ : ℝ}
    (he : e ∈ omega3LayerSupport (omega3CofactorLabels N δ s S (W N)) j) :
    omega3LayerCoefficient (W N) (omega3CofactorLabels N δ s S (W N)) j e = 1 := by
  rw [omega3LayerCoefficient_eq (W N) he]
  have hc := (omega3LayerLabel_mem he).1
  have hd := (mem_omega3CofactorLabels.mp hc).1
  rw [coeff ((support N) ▸ hd),Nat.cast_one]

theorem R1_log_saving {δ A : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Z : ℝ,
      omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S Z (W N) ≤
        C*N/log (N : ℝ)^A := by
  obtain ⟨C,hC,T,hT4,hT⟩ := omega3_balanced_interval_distribution A (1/25) 1
    hA (by norm_num) (by norm_num) hδ
  refine ⟨(25 : ℝ)^3*C,by positivity,T,hT4,?_⟩
  intro N hN Z
  have hN2 : 2 ≤ N := by omega
  let L := omega3CofactorLabels N δ s S (W N)
  have hj (j : ℕ) :
      (∑ q ∈ omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z,
        (3 : ℝ)^q.primeFactors.card *
          |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
            omega3LayerCoefficient (W N) L j e *
              omega3ProfileError N q e (omega3LayerLower L j e)
                (omega3LayerUpper N δ s L j e)|) ≤ C*N/log (N : ℝ)^A := by
    apply hT N hN (omega3LayerSupport L j) (omega3LayerCoefficient (W N) L j)
      (omega3LayerLower L j) (omega3LayerUpper N δ s L j)
    · intro e he
      have hc := omega3LayerLabel_mem he
      have hg := cofactor_profile_geometry hN2 hδ hδhi hc.1
      exact hc.2 ▸ ⟨hg.2.2.1,hg.2.2.2.1⟩
    · intro e he
      rw [layer_coefficient_one he,abs_one]
    · intro e he
      have hc := omega3LayerLabel_mem he
      have hg := cofactor_profile_geometry hN2 hδ hδhi hc.1
      refine ⟨omega3LayerLower_two he,?_,?_⟩
      · simpa only [omega3LayerLower,omega3LayerUpper,hc.2] using hg.2.2.2.2.1
      · simpa only [omega3LayerUpper,hc.2] using hg.2.2.2.2.2
  calc
    _ ≤ ∑ j ∈ range (25^3),
        ∑ q ∈ omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z,
          (3 : ℝ)^q.primeFactors.card *
            |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
              omega3LayerCoefficient (W N) L j e *
                omega3ProfileError N q e (omega3LayerLower L j e)
                  (omega3LayerUpper N δ s L j e)| :=
      omega3SieveR1_le_layers (W N) (cofactor_fibre_card hN2 hδ hδhi)
        (fun _ hc => (cofactor_profile_geometry hN2 hδ hδhi hc).1)
    _ ≤ ∑ _j ∈ range (25^3), C*N/log (N : ℝ)^A := sum_le_sum (fun j _ => hj j)
    _ = _ := by simp; ring

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3Remainders

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter

open scoped Classical Topology

theorem R1_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Z : ℝ,
      omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S Z (W N) ≤
        ε*truncatedSixthMassScale N := by
  obtain ⟨C,hC,T,_,hBV⟩ := R1_log_saving hδ hδhi (show (0 : ℝ) < 3 by norm_num)
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C/(ε*wuSingularSeries 1))))
  refine ⟨max 4 (max T M),le_max_left _ _,?_⟩
  intro N hN Z
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hseries : wuSingularSeries 1 ≤ wuSingularSeries N :=
    wuSingularSeries_le_of_dvd (by norm_num) (by omega) (one_dvd N)
  have hbudget : C/log (N : ℝ) ≤ ε*wuSingularSeries N := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hC1)).mp (hM N (by omega))
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hseries hε.le) hlog.le
    dsimp only [Function.comp_apply] at h
    nlinarith
  have hb := hBV N (by omega) Z
  have hb' : omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S Z (W N) ≤
      C*N/log (N : ℝ)^(3 : ℕ) := by convert hb using 1; norm_num
  calc
    _ ≤ C*N/log (N : ℝ)^(3 : ℕ) := hb'
    _ = (C/log (N : ℝ))*((N : ℝ)/log (N : ℝ)^2) := by ring
    _ ≤ (ε*wuSingularSeries N)*((N : ℝ)/log (N : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by unfold truncatedSixthMassScale; ring

theorem cofactor_prime_lower {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) {c : Omega3CofactorIndex}
    (hc : c ∈ omega3CofactorLabels N δ s S (W N)) :
    ∀ q, q.Prime → q ∣ omega3CofactorValue c → (N : ℝ)^(1/25 : ℝ) ≤ q := by
  rcases c with ⟨d,p2,p1,n⟩
  obtain ⟨hd,h2,h1,_,_,_,hgood⟩ := mem_omega3CofactorLabels.mp hc
  have hdP : d ∈ P N := (support N) ▸ hd
  have hlow := inner_lower_cutoff hN hδ hδhi hdP
  intro q hq hqe
  exact omega3_cofactor_prime_lower (mem_primeWindow.mp h1).1 (mem_primeWindow.mp h2).1
    (fun r hr hrd => by
      have heq : r = d := (Nat.dvd_prime (mem_primeWindow.mp hdP).1).mp hrd |>.resolve_left hr.ne_one
      subst r
      exact (rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [left])).trans
          (mem_primeWindow.mp hdP).2.2.1)
    (hlow.trans (mem_primeWindow.mp h1).2.2.1)
    (hlow.trans (mem_primeWindow.mp h2).2.2.1) hgood.2.2 hq hqe

theorem power_log_scale_paid (m : ℕ) {ε C η : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      C*N*log N^m/(N : ℝ)^η ≤ ε*truncatedSixthMassScale N := by
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget (m+2)
      (show 0 < C/(ε*wuSingularSeries 1) by positivity) hη)
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hseries : wuSingularSeries 1 ≤ wuSingularSeries N :=
    wuSingularSeries_le_of_dvd (by norm_num) (by omega) (one_dvd N)
  calc
    _ ≤ C*N*log N^m/((C/(ε*wuSingularSeries 1))*log (N : ℝ)^(m+2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hT N (by omega))
    _ = ε*wuSingularSeries 1*((N : ℝ)/log N^2) := by rw [pow_add]; field_simp
    _ ≤ ε*wuSingularSeries N*((N : ℝ)/log N^2) := by gcongr
    _ = _ := by unfold truncatedSixthMassScale; ring

theorem R2_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3SieveR2 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s S
        (sqrt ((N : ℝ)^(1/2-δ))) (W N) ≤ ε*truncatedSixthMassScale N := by
  obtain ⟨C,hC,hbound⟩ := omega3_non_coprime_euler_bound
  obtain ⟨T1,hT14,hT1⟩ := power_log_scale_paid 5 hε
    (show 0 < 2*C*(25 : ℝ)^3/log 2 by positivity) (show (0 : ℝ) < 1/25 by norm_num)
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hlog1 := hT2 N (by omega)
  dsimp only [Function.comp_apply] at hlog1
  have hg := omega3_source_sieve_geometry hN2 hδ (show δ < 1/2 by linarith)
  have hm : ∀ q ∈ omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1)
      (sqrt ((N : ℝ)^(1/2-δ))), q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hg.2.2.2.2.2.2.1
    omega
  have hb := hbound N (by omega) 1 δ s S (sqrt ((N : ℝ)^(1/2-δ)))
    ((N : ℝ)^(1/25 : ℝ)) ((25 : ℝ)^3) (W N)
    (omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) (sqrt ((N : ℝ)^(1/2-δ))))
    hg.2.2.2.1 (by positivity) (by positivity) (filter_subset _ _) hm
    (fun c hc => ⟨(cofactor_profile_geometry hN2 hδ hδhi hc).1,
      (cofactor_profile_geometry hN2 hδ hδhi hc).2.1,cofactor_prime_lower hN2 hδ hδhi hc⟩)
    (cofactor_fibre_weight hN2 hδ hδhi)
  calc
    _ ≤ C*(25 : ℝ)^3*N*((1+log N)*log N^4/((N : ℝ)^(1/25 : ℝ)*log 2)) := hb
    _ ≤ C*(25 : ℝ)^3*N*((2*log N)*log N^4/((N : ℝ)^(1/25 : ℝ)*log 2)) := by
      gcongr
      linarith
    _ = (2*C*(25 : ℝ)^3/log 2)*N*log N^5/(N : ℝ)^(1/25 : ℝ) := by ring
    _ ≤ _ := hT1 N (by omega)

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega1Rosser

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def singleMain (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, (logarithmicIntegral N / (Nat.totient p : ℝ)) *
    ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p) (z N δ p)

noncomputable def singleRemainder (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p) (z N δ p)

theorem single_level_geometry {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    1 < wuVariableRosserLevel N δ p ∧ z N δ p ≤ (wuVariableRosserLevel N δ p : ℝ) := by
  have hr := ratio_bounds hN hδ hδhi hp
  have hz : z N δ p ≤ R N δ p := by
    calc
      _ ≤ (R N δ p)^(1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hr.1.le (by norm_num [S])
      _ = _ := rpow_one _
  have hf : R N δ p < (wuVariableRosserLevel N δ p : ℝ) := by
    unfold R wuVariableRosserLevel
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ)^(1/2-δ)/(p : ℝ))
  refine ⟨?_, hz.trans hf.le⟩
  exact_mod_cast hr.1.trans hf

theorem omega1_finite_upper {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    O1 N δ ≤ 2*singleMain N δ + 2*singleRemainder N δ := by
  unfold O1 wuOmega1 singleMain singleRemainder
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hg := single_level_geometry hN hδ hδhi hp
  have hf := ordinaryRosser_upper_finite (N := N) (d := p) hg.1 hg.2
  change (sourceSieveCount N p (p*N) (z N δ p) : ℝ) ≤ _ at hf
  change 2*(sourceSieveCount N p (p*N) (z N δ p) : ℝ) ≤ _
  linarith

theorem single_remainder_small {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |singleRemainder N δ| ≤ ε*truncatedSixthMassScale N := by
  obtain ⟨C, hC, T, hBV⟩ := SingleUpperCounts.global_signed_bv
    (show 0 < left by norm_num [left]) hδ (show (0 : ℝ) < 3 by norm_num)
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (C/(ε*wuSingularSeries 1))))
  refine ⟨max 4 (max T M), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_left T M).trans ((le_max_right _ _).trans hN)
  have hNM : M ≤ N := (le_max_right T M).trans ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hseries : wuSingularSeries 1 ≤ wuSingularSeries N :=
    wuSingularSeries_le_of_dvd (by norm_num) (by omega) (one_dvd N)
  have hbudget : C/log (N : ℝ) ≤ ε*wuSingularSeries N := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hC1)).mp (hM N hNM)
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hseries hε.le) hlog.le
    nlinarith
  have hb := hBV N hNT (P N)
    (fun p hp => ⟨(mem_primeWindow.mp hp).1, (mem_primeWindow.mp hp).2.1,
      (mem_primeWindow.mp hp).2.2.1⟩)
    true (wuVariableRosserLevel N δ) (z N δ)
    (fun p _ => (wuVariableRosserLevel_eq_combined N p δ).le)
  change |singleRemainder N δ| ≤ C*N/log (N : ℝ)^(3 : ℝ) at hb
  have hb' : |singleRemainder N δ| ≤ C*N/log (N : ℝ)^(3 : ℕ) := by
    convert hb using 1
    norm_num
  calc
    _ ≤ C*N/log (N : ℝ)^(3 : ℕ) := hb'
    _ = (C/log (N : ℝ))*((N : ℝ)/log (N : ℝ)^(2 : ℕ)) := by ring
    _ ≤ (ε*wuSingularSeries N)*((N : ℝ)/log (N : ℝ)^(2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by unfold truncatedSixthMassScale; ring

theorem omega1_rosser_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      O1 N δ ≤ 2*singleMain N δ + ε*truncatedSixthMassScale N := by
  obtain ⟨T,hT4,hT⟩ := single_remainder_small hδ (half_pos hε)
  refine ⟨T,hT4,?_⟩
  intro N hN
  have hf := omega1_finite_upper (by omega : 2 ≤ N) hδ hδhi
  have hr := (le_abs_self (singleRemainder N δ)).trans (hT N hN)
  linarith

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPrimeIntegral

namespace Wu2008DoubleSieve.HighSix

open Finset Set Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable def primeWeight (δ t : ℝ) : ℝ := 1/((1/2-δ)-t)

noncomputable def primeIntegral (δ : ℝ) : ℝ :=
  ∫ t in left..right, 1/(t*((1/2-δ)-t))

noncomputable def closedPrimes (N : ℕ) := primesIcc ((N : ℝ)^left) ((N : ℝ)^right)

noncomputable def reciprocalMain (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, primeWeight δ (log p/log N)/(p : ℝ)

theorem primeWeight_eq_single {δ t : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc left right) :
    SingleUpperQuadrature.weight δ t = primeWeight δ t := by
  have ht' : t ∈ Icc (1/15 : ℝ) (1/3) := by
    constructor <;> norm_num [left,right] at ht ⊢ <;> linarith [ht.1,ht.2]
  have ha := SingleUpperQuadrature.argument_mem hδ hδhi ht'
  have ha3 : ((1/2-δ)-t)/truncatedSixthLowerAlpha ≤ 3 := by
    apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).mpr
    norm_num [truncatedSixthLowerAlpha,left] at ht ⊢
    linarith [ht.1]
  have hA : wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) = 1 := by
    generalize hu : ((1/2-δ)-t)/truncatedSixthLowerAlpha = u at *
    unfold wuUpperCoefficient
    rw [MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F_eq_of_le_three ha3]
    field_simp [(show u ≠ 0 by linarith [ha.1]),
      (exp_pos eulerMascheroniConstant).ne']
  simp only [SingleUpperQuadrature.weight,primeWeight,hA]

theorem closed_coordinate {N p : ℕ} (hN : 2 ≤ N) (hp : p ∈ closedPrimes N) :
    log (p : ℝ)/log N ∈ Icc left right := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  obtain ⟨hpp,hlo,hhi⟩ := (mem_primesIcc (rpow_nonneg hN0.le right)).mp hp
  constructor
  · apply (le_div_iff₀ hl).mpr
    rw [← log_rpow hN0]
    exact log_le_log (by positivity) hlo
  · apply (div_le_iff₀ hl).mpr
    rw [← log_rpow hN0]
    exact log_le_log (by exact_mod_cast hpp.pos) hhi

theorem primeWeight_bounds {δ t : ℝ} (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc left right) : 0 ≤ primeWeight δ t ∧ primeWeight δ t ≤ 10 := by
  have hd : (1/10 : ℝ) ≤ (1/2-δ)-t := by
    norm_num [right] at ht
    linarith [ht.2]
  have hp : 0 < (1/2-δ)-t := by linarith
  exact ⟨by unfold primeWeight; positivity,
    (div_le_iff₀ hp).mpr (by linarith)⟩

theorem closed_prime_integral {δ ε : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |(∑ p ∈ closedPrimes N, primeWeight δ (log p/log N)/(p : ℝ)) - primeIntegral δ| ≤ ε := by
  obtain ⟨T,hT4,hT⟩ := SingleUpperQuadrature.weighted_prime_quadrature hε
  refine ⟨T,hT4,?_⟩
  intro N hN
  have h := hT N hN δ left right hδ hδhi (by norm_num [left])
    (by norm_num [left,right]) (by norm_num [right])
  have he : (∫ t in left..right, SingleUpperQuadrature.weight δ t/t) = primeIntegral δ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num [left,right])] at ht
    dsimp only
    rw [primeWeight_eq_single hδ hδhi ht]
    simp only [primeWeight,div_eq_mul_inv,mul_inv_rev,one_mul]
  rw [he] at h
  have hs : (∑ p ∈ closedPrimes N, SingleUpperQuadrature.weight δ (log p/log N)/(p : ℝ)) =
      ∑ p ∈ closedPrimes N, primeWeight δ (log p/log N)/(p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [primeWeight_eq_single hδ hδhi (closed_coordinate (by omega) hp)]
  exact (hs ▸ h).le

theorem missing_card {N : ℕ} (hN : 2 ≤ N) :
    (((closedPrimes N \ P N).card : ℕ) : ℝ) ≤ 1/left+1 := by
  have hN0 : 0 < N := by omega
  let E := (closedPrimes N).filter (fun p : ℕ => (p : ℝ) = (N : ℝ)^right)
  have he : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have hs : closedPrimes N \ P N ⊆ largePrimeDivisors N ((N : ℝ)^left) ∪ E := by
    intro p hp
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hpp,hlo,hhi⟩ := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) right)).mp hc
    by_cases hd : p ∣ N
    · exact mem_union_left _ (mem_largePrimeDivisors.mpr ⟨hpp,hd,hN0.ne',hlo⟩)
    · apply Finset.mem_union_right
      apply mem_filter.mpr
      refine ⟨hc,le_antisymm hhi ?_⟩
      by_contra hh
      have hpN : p ∈ P N := mem_primeWindow.mpr
        ⟨hpp,hpp.coprime_iff_not_dvd.mpr hd,hlo,lt_of_not_ge hh⟩
      exact hn hpN
  have hc := (Finset.card_le_card hs).trans (card_union_le _ _)
  have hcR : ((closedPrimes N \ P N).card : ℝ) ≤
      (largePrimeDivisors N ((N : ℝ)^left)).card + 1 := by exact_mod_cast (by omega :
        (closedPrimes N \ P N).card ≤ (largePrimeDivisors N ((N : ℝ)^left)).card+1)
  have hd := largePrimeDivisors_card_le_inv (κ := left) (by omega) hN0 le_rfl (by norm_num [left])
  linarith

theorem reciprocal_mask_error {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδhi : δ ≤ 1/100) :
    |(∑ p ∈ closedPrimes N, primeWeight δ (log p/log N)/(p : ℝ)) - reciprocalMain N δ| ≤
      (1/left+1)*10/(N : ℝ)^left := by
  have hpow : 0 < (N : ℝ)^left := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hsub : P N ⊆ closedPrimes N := fun _ hp => outer_closed hp
  rw [reciprocalMain, ← sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ p ∈ closedPrimes N \ P N, |primeWeight δ (log p/log N)/(p : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ closedPrimes N \ P N, 10/(N : ℝ)^left := by
      apply sum_le_sum
      intro p hp
      have hc := (mem_sdiff.mp hp).1
      have hp' := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) right)).mp hc
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
      have hw := primeWeight_bounds hδhi (closed_coordinate hN hc)
      rw [abs_div,abs_of_nonneg hw.1,abs_of_pos hp0]
      exact (div_le_div_of_nonneg_right hw.2 hp0.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hpow hp'.2.1)
    _ = ((closedPrimes N \ P N).card : ℝ)*(10/(N : ℝ)^left) := by simp
    _ ≤ (1/left+1)*(10/(N : ℝ)^left) :=
      mul_le_mul_of_nonneg_right (missing_card hN) (by positivity)
    _ = _ := by ring

theorem reciprocal_integral {δ ε : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |reciprocalMain N δ-primeIntegral δ| ≤ ε := by
  obtain ⟨T1,hT14,hT1⟩ := closed_prime_integral hδ hδhi (half_pos hε)
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ)^left) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [left])).comp tendsto_natCast_atTop_atTop
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (hgrow.eventually (eventually_ge_atTop ((1/left+1)*10/(ε/2))))
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hp : 0 < (N : ℝ)^left := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hb : (1/left+1)*10/(N : ℝ)^left ≤ ε/2 := by
    apply (div_le_iff₀ hp).mpr
    have hh := (div_le_iff₀ (half_pos hε)).mp (hT2 N (by omega))
    linarith
  have hm := (reciprocal_mask_error hN2 hδhi).trans hb
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add hm (hT1 N (by omega))).trans (by linarith))

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3XGeometry

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem X_triple_geometry {N d p1 p2 p3 : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hd : d ∈ P N)
    (hp : (p1,p2,p3) ∈ omega3XPrimes N δ s S d) :
    0 < omega3XScale N d p1 p2 p3 ∧ (2 : ℝ) ≤ p2 ∧
    (p2 : ℝ) < omega3XScale N d p1 p2 p3 ∧
    (N : ℝ)^(1/25 : ℝ) ≤ p2 ∧
    (N : ℝ)^(1/25 : ℝ) ≤ omega3XScale N d p1 p2 p3 ∧
    omega3XScale N d p1 p2 p3 ≤ N ∧
    1+4*δ/(1/2-δ) < log (omega3XScale N d p1 p2 p3)/log p2 ∧
    log (omega3XScale N d p1 p2 p3)/log p2 ≤ 25 := by
  obtain ⟨hp2,hp1,_,hp3,h23,h3s⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hdpos := (mem_primeWindow.mp hd).1.pos
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have h10 : (0 : ℝ) < p1 := by exact_mod_cast h1.1.pos
  have h21 : (1 : ℝ) < p2 := by exact_mod_cast h2.1.one_lt
  have h20 : (0 : ℝ) < p2 := by positivity
  have hd0 : (0 : ℝ) < d := by linarith
  have h30 : (0 : ℝ) < p3 := by exact_mod_cast hp3.pos
  have hc : 0 < 1/2-δ := by linarith
  have hx : 0 < omega3XScale N d p1 p2 p3 := by unfold omega3XScale; positivity
  have hcut : wuLocalCutoff N δ d s ≤ (R N δ d)^(1/2 : ℝ) :=
    rpow_le_rpow_of_exponent_le (ratio_bounds hN hδ hδhi hd).1.le (by norm_num [s])
  have hgap := omega3X_log_gap hN1 hd1 h10 h21 h1.2.2.2
    (by exact_mod_cast h23) (h3s.trans hcut) hδ (show δ < 1/2 by linarith)
  change 1+4*δ/(1/2-δ) < log (omega3XScale N d p1 p2 p3)/log p2 at hgap
  have hlog2 : 0 < log (p2 : ℝ) := log_pos h21
  have hg0 : 0 < 4*δ/(1/2-δ) := by positivity
  have hxy : (p2 : ℝ) < omega3XScale N d p1 p2 p3 := by
    have hu : 1 < log (omega3XScale N d p1 p2 p3)/log p2 := by linarith
    have hl : log (p2 : ℝ) < log (omega3XScale N d p1 p2 p3) := by
      simpa only [one_mul] using (lt_div_iff₀ hlog2).mp hu
    exact (log_lt_log_iff h20 hx).mp hl
  have hyg := (inner_lower_cutoff hN hδ hδhi hd).trans h2.2.2.1
  have hden : 1 ≤ (d : ℝ)*p1*p2*p3 := by
    have hn : 1 ≤ d*p1*p2*p3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdpos h1.1.pos) h2.1.pos) hp3.pos
    exact_mod_cast hn
  have hxN : omega3XScale N d p1 p2 p3 ≤ N := div_le_self hN0.le hden
  have hlowlog := log_le_log (rpow_pos_of_pos hN0 _) hyg
  rw [log_rpow hN0] at hlowlog
  have hhighlog := log_le_log hx hxN
  refine ⟨hx,by exact_mod_cast h2.1.two_le,hxy,hyg,hyg.trans hxy.le,hxN,hgap,?_⟩
  apply (div_le_iff₀ hlog2).mpr
  linarith

theorem X_buchstab_uniform {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ d ∈ P N,
      ∀ p ∈ omega3XPrimes N δ s S d,
        let x := omega3XScale N d p.1 p.2.1 p.2.2
        let y := (p.2.1 : ℝ)
        let B := x*buchstab (log x/log y)/log y
        primeErrorStart ≤ y ∧ 0 < B ∧ |(roughCount x y : ℝ)-B| ≤ ε*(x/log y) := by
  let u0 : ℝ := 1+2*δ/(1/2-δ)
  have hc : 0 < 1/2-δ := by linarith
  have hu0 : 1 < u0 := by
    have hp : 0 < 2*δ/(1/2-δ) := by positivity
    dsimp [u0]
    linarith
  obtain ⟨X,_,hX⟩ := roughCount_uniform_buchstab_fixed 26 (by norm_num) hu0 hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1/25 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max X primeErrorStart)))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN d hd p hp
  obtain ⟨_,hy,hyx,hyg,hxg,_,hgap,hcap⟩ := X_triple_geometry (by omega) hδ hδhi hd hp
  have hu : log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1 ∈ Set.Icc u0 (26 : ℝ) := by
    constructor
    · dsimp [u0]
      have : 0 ≤ 2*δ/(1/2-δ) := by positivity
      have he : 4*δ/(1/2-δ) = 2*(2*δ/(1/2-δ)) := by ring
      rw [he] at hgap
      linarith
    · linarith
  have hgrowth := hT N (by omega)
  have hxX := ((le_max_left X primeErrorStart).trans hgrowth).trans hxg
  have hyStart := ((le_max_right X primeErrorStart).trans hgrowth).trans hyg
  have hy1 : (1 : ℝ) < p.2.1 := by linarith
  obtain ⟨_,_,_,hcoord,hnorm⟩ := omega3X_buchstab_coordinates hy1 hyx.le
  obtain ⟨hpos,hrel⟩ := hX _ hxX _ hu
  rw [← hcoord,hnorm] at hrel
  rw [hnorm] at hpos
  refine ⟨hyStart,hpos,?_⟩
  let B := omega3XScale N d p.1 p.2.1 p.2.2*
    buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1)/log p.2.1
  have heq : (roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)/B-1 =
      ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)-B)/B := by
    have hB : B ≠ 0 := hpos.ne'
    field_simp
  change |(roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)/B-1| < ε at hrel
  rw [heq,abs_div,abs_of_pos hpos] at hrel
  exact ((div_lt_iff₀ hpos).mp hrel).le.trans
    (mul_le_mul_of_nonneg_left (omega3X_buchstab_main_term_bounds hy1 hyx.le).2 hε.le)

theorem X_prime_interval {N d : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hd : d ∈ P N)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ omega3XPrimes N δ s S d) :
    p.1 ∈ primesIcc ((N : ℝ)^(1/25 : ℝ)) N ∧
    p.2.1 ∈ primesIcc ((N : ℝ)^(1/25 : ℝ)) N ∧
    p.2.2 ∈ primesIcc ((N : ℝ)^(1/25 : ℝ)) N := by
  rcases p with ⟨p1,p2,p3⟩
  obtain ⟨hp2,hp1,hp3N,hp3,h23,_⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have h12 : p1 < p2 := by exact_mod_cast h1.2.2.2
  have hlow := inner_lower_cutoff hN hδ hδhi hd
  refine ⟨(mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨h1.1,hlow.trans h1.2.2.1,?_⟩,
    (mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨h2.1,hlow.trans h2.2.2.1,?_⟩,
    (mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨hp3,?_,?_⟩⟩
  · exact_mod_cast (h12.le.trans h23.le).trans hp3N
  · exact_mod_cast h23.le.trans hp3N
  · exact (hlow.trans h2.2.2.1).trans (by exact_mod_cast h23.le)
  · exact_mod_cast hp3N

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3ActualX

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem X_scale_mass {N d : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hd : d ∈ P N)
    (hstart : primeErrorStart ≤ (N : ℝ)^(1/25 : ℝ)) :
    (∑ p ∈ omega3XPrimes N δ s S d,
      omega3XScale N d p.1 p.2.1 p.2.2/log p.2.1) ≤
        ((125 : ℝ)^3*25)*((N : ℝ)/d/log N) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hsum := omega3X_prime_triple_reciprocal_le (η := 1/25) hN (by norm_num) hstart
    (omega3XPrimes N δ s S d) (fun p hp => X_prime_interval hN hδ hδhi hd hp)
  calc
    _ ≤ ∑ p ∈ omega3XPrimes N δ s S d,
        ((N : ℝ)/d/((1/25)*log N))*(1/((p.1 : ℝ)*p.2.1*p.2.2)) := by
      apply sum_le_sum
      intro p hp
      have hP := X_prime_interval hN hδ hδhi hd hp
      have hlow := ((mem_primesIcc hN0.le).mp hP.2.1).2.1
      have hlog := log_le_log (rpow_pos_of_pos hN0 _) hlow
      rw [log_rpow hN0] at hlog
      calc
        _ ≤ omega3XScale N d p.1 p.2.1 p.2.2/((1/25)*log N) :=
          div_le_div_of_nonneg_left (by unfold omega3XScale; positivity) (by positivity) hlog
        _ = _ := by unfold omega3XScale; ring
    _ = ((N : ℝ)/d/((1/25)*log N))*
        ∑ p ∈ omega3XPrimes N δ s S d, 1/((p.1 : ℝ)*p.2.1*p.2.2) := (mul_sum ..).symm
    _ ≤ ((N : ℝ)/d/((1/25)*log N))*(5/(1/25))^3 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem X_repeated_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3XRepeatedMajorant N δ s S (W N) ≤
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (omega3_repeated_scalar_budget (show (0 : ℝ) < 1/25 by norm_num) hε)
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hsource : omega3XRepeatedMajorant N δ s S (W N) ≤
      (((N : ℝ)/(N : ℝ)^(1/25 : ℝ))*(1+log N)^3)*boxConvolutionReciprocalMass (W N) := by
    unfold omega3XRepeatedMajorant omega3XScale
    apply omega3_repeated_weighted_floor_le _ _ (rpow_pos_of_pos (by positivity) _)
    · intro d hd
      exact support_pos hd
    · intro d _ a ha
      exact omega3XPrimes_mem_Icc ha
    · intro d hd a ha
      have h1 := (mem_omega3XPrimes.mp ha).2.1
      exact (inner_lower_cutoff hN2 hδ hδhi ((support N) ▸ hd)).trans
        (mem_primeWindow.mp h1).2.2.1
  have hm : 0 ≤ boxConvolutionReciprocalMass (W N) :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  exact hsource.trans (mul_le_mul_of_nonneg_right (hT N (by omega)) hm)

theorem X_rough_buchstab_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3XRoughMajorant N δ s S (W N) ≤ omega3XBuchstabMain N δ s S (W N)+
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by
  let C : ℝ := 125^3*25
  have hC : 0 < C := by norm_num [C]
  obtain ⟨T1,hT14,hT1⟩ := X_buchstab_uniform hδ hδhi (div_pos hε hC)
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1/25 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop primeErrorStart))
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have herr : omega3XRoughMajorant N δ s S (W N) ≤ omega3XBuchstabMain N δ s S (W N)+
      (ε/C)*(∑ d ∈ boxConvolutionSupport (W N), (convolutionCoeff (W N) d : ℝ)*
        ∑ p ∈ omega3XPrimes N δ s S d, omega3XScale N d p.1 p.2.1 p.2.2/log p.2.1) := by
    unfold omega3XRoughMajorant omega3XBuchstabMain
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro p hp
    have h := (hT1 N (by omega) d ((support N) ▸ hd) p hp).2.2
    have he := (le_abs_self ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)-
      omega3XScale N d p.1 p.2.1 p.2.2*
        buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1)/log p.2.1)).trans h
    have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (convolutionCoeff (W N) d) : (0 : ℝ) ≤ _)
    nlinarith only [hm]
  have hmass : (∑ d ∈ boxConvolutionSupport (W N), (convolutionCoeff (W N) d : ℝ)*
      ∑ p ∈ omega3XPrimes N δ s S d, omega3XScale N d p.1 p.2.1 p.2.2/log p.2.1) ≤
      C*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    calc
      _ ≤ (convolutionCoeff (W N) d : ℝ)*(C*((N : ℝ)/d/log N)) :=
        mul_le_mul_of_nonneg_left
          (X_scale_mass hN2 hδ hδhi ((support N) ▸ hd) (hT2 N (by omega))) (Nat.cast_nonneg _)
      _ = _ := by ring
  have he := mul_le_mul_of_nonneg_left hmass (div_pos hε hC).le
  have hcancel : (ε/C)*(C*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N)) =
      ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by field_simp
  rw [hcancel] at he
  exact herr.trans (add_le_add le_rfl he)

theorem actualX_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      omega3SieveX N δ s S (W N) ≤ omega3XIntegralMain N δ s S (W N)+
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N) := by
  obtain ⟨T1,hT14,hT1⟩ := X_repeated_paid hδ hδhi (show 0 < ε/3 by positivity)
  obtain ⟨T2,_,hT2⟩ := X_rough_buchstab_paid hδ hδhi (show 0 < ε/3 by positivity)
  obtain ⟨T3,_,hT3⟩ := buchstab_integral_paid hδ hδhi (show 0 < ε/3 by positivity)
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  have hf := omega3SieveX_le_rough_add_repeated N δ s S (W N) (fun _ hd => support_pos hd)
  have h1 := hT1 N (by omega)
  have h2 := hT2 N (by omega)
  have h3 := hT3 N (by omega)
  linarith

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixThetaIntegral

namespace Wu2008DoubleSieve.HighSix

open Finset Set Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def subTwoMain (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, primeWeight δ (log p/log N)/((p : ℝ)-2)

noncomputable def liRatio (N : ℕ) : ℝ := logarithmicIntegral N*log N/(N : ℝ)

theorem subTwo_reciprocal {δ ε : ℝ} (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |subTwoMain N δ-reciprocalMain N δ| ≤ ε := by
  let τ := ε/50
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨T1,hT14,hT1⟩ := SingleUpperPrimePayment.denominator_payment hτ
  obtain ⟨T2,_,hT2⟩ := SingleUpperPrimePayment.reciprocal_mass_bound
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hden (p : ℕ) (hp : p ∈ P N) := hT1 N (by omega) p (mem_primeWindow.mp hp).1
    ((rpow_le_rpow_of_exponent_le hNr (show (1/15 : ℝ) ≤ left by norm_num [left])).trans
      (mem_primeWindow.mp hp).2.2.1)
  have hb : (∑ p ∈ P N, 1/(p : ℝ)) ≤ 5 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (fun _ hp => outer_closed hp)
      (by intros; positivity))
    exact hT2 N (by omega) left right (by norm_num [left])
      (by norm_num [left,right]) (by norm_num [right])
  rw [subTwoMain,reciprocalMain,← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P N, |primeWeight δ (log p/log N)/((p : ℝ)-2)-
        primeWeight δ (log p/log N)/(p : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P N, 10*τ*(1/(p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (hden p hp).1
      have hw := primeWeight_bounds hδhi (closed_coordinate hN2 (outer_closed hp))
      have hd0 : 0 ≤ 1/((p : ℝ)-2)-1/(p : ℝ) := sub_nonneg.mpr
        (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hd1 : 1/((p : ℝ)-2)-1/(p : ℝ) ≤ τ*(1/(p : ℝ)) := by
        have hh := (hden p hp).2.1
        ring_nf at hh ⊢
        linarith
      rw [show primeWeight δ (log p/log N)/((p : ℝ)-2)-primeWeight δ (log p/log N)/(p : ℝ) =
        primeWeight δ (log p/log N)*(1/((p : ℝ)-2)-1/(p : ℝ)) by ring,
        abs_of_nonneg (mul_nonneg hw.1 hd0)]
      calc
        _ ≤ 10*(τ*(1/(p : ℝ))) := mul_le_mul hw.2 hd1 hd0 (by norm_num)
        _ = _ := by ring
    _ = (10*τ)*∑ p ∈ P N, 1/(p : ℝ) := (mul_sum ..).symm
    _ ≤ (10*τ)*5 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε := by dsimp [τ]; ring

theorem subTwo_integral {δ ε : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |subTwoMain N δ-primeIntegral δ| ≤ ε := by
  obtain ⟨T1,hT14,hT1⟩ := subTwo_reciprocal hδhi (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := reciprocal_integral hδ hδhi (half_pos hε)
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (hT1 N (by omega)) (hT2 N (by omega))).trans (by linarith))

theorem trueLi_relative {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → |liRatio N-1| ≤ ε := by
  obtain ⟨C,_hC,hrem⟩ := MathlibNt.SieveTheory.LiuWeight.eventually_abs_liuLogarithmicIntegralRemainder_le 0
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hrem)
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (C/ε)))
  refine ⟨max 4 (max T S),le_max_left _ _,?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh : |logarithmicIntegral N-(N : ℝ)/log N| ≤ C*N/log (N : ℝ)^2 :=
    hT N (by omega) (by exact_mod_cast (show 2 ≤ N by omega))
  have hc : C/log (N : ℝ) ≤ ε := by
    apply (div_le_iff₀ hl).mpr
    have hb := (div_le_iff₀ hε).mp (hS N (by omega))
    linarith
  have he : liRatio N-1 = (logarithmicIntegral N-(N : ℝ)/log N)*(log N/(N : ℝ)) := by
    unfold liRatio
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hl hNr)]
  calc
    _ ≤ (C*N/log (N : ℝ)^2)*(log N/(N : ℝ)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = C/log (N : ℝ) := by field_simp
    _ ≤ ε := hc

theorem B6_exact {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (he : Even N) :
    B6 N δ = 4*liRatio N*subTwoMain N δ*truncatedSixthMassScale N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [B6,SingleUpperNormalization.theta_single_exact hN (P N) (by
    intro p hp
    have hpp := (mem_primeWindow.mp hp).1
    have hcop := (mem_primeWindow.mp hp).2.1
    have hp2 : 2 < p := by
      have hd : 2 ∣ N := even_iff_two_dvd.mp he
      have hpne : p ≠ 2 := by intro h; subst p; exact hpp.coprime_iff_not_dvd.mp hcop hd
      have := hpp.two_le
      omega
    exact ⟨hpp,hp2,hcop⟩)]
  have hs : (∑ p ∈ P N, 1/(((p : ℝ)-2)*((1/2-δ)-log p/log N))) = subTwoMain N δ := by
    apply sum_congr rfl
    intro p _hp
    simp only [primeWeight,div_eq_mul_inv,mul_inv_rev,one_mul]
  rw [hs]
  unfold liRatio truncatedSixthMassScale
  field_simp

theorem B6_integral_error {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      |B6 N δ-4*primeIntegral δ*truncatedSixthMassScale N| ≤ ε*truncatedSixthMassScale N := by
  let η := ε/(16*(|primeIntegral δ|+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨T1,hT14,hT1⟩ := subTwo_integral hδ.le hδhi hη
  obtain ⟨T2,_,hT2⟩ := trueLi_relative hη
  obtain ⟨T3,_,hT3⟩ := trueLi_relative (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN2 : 2 ≤ N := by omega
  have hscale : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    have := (wuSingularSeries_pos N (show 0 < N by omega)).le
    positivity
  have hq := hT1 N (by omega)
  have hr := hT2 N (by omega)
  have hr1 := hT3 N (by omega)
  have hr2 : |liRatio N| ≤ 2 := by
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hr1).1],by linarith [(abs_le.mp hr1).2]⟩)
  have hb : |4*liRatio N*subTwoMain N δ-4*primeIntegral δ| ≤ ε := by
    rw [show 4*liRatio N*subTwoMain N δ-4*primeIntegral δ =
      4*liRatio N*(subTwoMain N δ-primeIntegral δ)+4*primeIntegral δ*(liRatio N-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have ha := mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ 4)) hq
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4*2)
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*|primeIntegral δ| by positivity)
    have hηeq : 16*(|primeIntegral δ|+1)*η = ε := by dsimp [η]; field_simp
    have hn := mul_nonneg (abs_nonneg (primeIntegral δ)) hη.le
    nlinarith only [ha,hh,hηeq,hn,hη.le]
  rw [B6_exact hN2 he,← sub_mul,abs_mul,abs_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_right hb hscale

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega3Endpoint

namespace Wu2008DoubleSieve.HighSix.Omega3Upper

open Finset Real Filter

open scoped Classical Topology

theorem theta_lower_singular {N : ℕ} {δ : ℝ} (hN : 4 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    2*wuSingularSeries N*(N : ℝ)/log N^2*boxConvolutionReciprocalMass (W N) ≤ B6 N δ := by
  apply boxTheta_lower_singular_of_support (W N) hN (fun _ hp => support_pos hp)
  intro p hp
  have hg := support_geometry (by omega) hδ hδhi ((support N) ▸ hp)
  exact ⟨hg.2.2.2.1,hg.2.2.2.2.1⟩

theorem actualX_scaled_paid {δ K ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      omega3SieveX N δ s S (W N)*(K*wuSingularSeries N/log N) ≤
        omega3XIntegralMain N δ s S (W N)*(K*wuSingularSeries N/log N)+
          ε*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := actualX_integral_paid hδ hδhi
    (show 0 < ε/(240*K) by positivity)
  obtain ⟨T2,_,hT2⟩ := B6_total_mass hδ hδhi
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := by omega
  have hC := wuSingularSeries_pos N (by omega)
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hr := mul_le_mul_of_nonneg_right (hT1 N (by omega))
    (show 0 ≤ K*wuSingularSeries N/log N by positivity)
  have ht := mul_le_mul_of_nonneg_left (theta_lower_singular hN4 hδ hδhi)
    (show 0 ≤ ε/480 by positivity)
  have hm := mul_le_mul_of_nonneg_left (hT2 N (by omega) he).2
    (show 0 ≤ ε/480 by positivity)
  have hc : (ε/(240*K)*((N : ℝ)/log N)*boxConvolutionReciprocalMass (W N))*
      (K*wuSingularSeries N/log N) =
      (ε/480)*(2*wuSingularSeries N*(N : ℝ)/log N^2*boxConvolutionReciprocalMass (W N)) := by
    field_simp
    ring
  rw [add_mul,hc] at hr
  linarith

theorem O3_X_only {δ ρ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ omega3SieveX N δ s S (W N)*
        (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))*wuSingularSeries N/log N)+
          ε*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := O3_actualX_paid hδ hδhi hρ (show 0 < ε/3 by positivity)
  obtain ⟨T2,_,hT2⟩ := R1_paid hδ hδhi (show 0 < ε/3 by positivity)
  obtain ⟨T3,_,hT3⟩ := R2_paid hδ hδhi (show 0 < ε/3 by positivity)
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have h1 := hT1 N (by omega) he
  have h2 := hT2 N (by omega) (sqrt ((N : ℝ)^(1/2-δ)))
  have h3 := hT3 N (by omega)
  linarith

theorem O3_integral_slack {δ ρ τ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ ((1+τ)*((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))/4*
        omega3XIntegralEnvelope s S)*B6 N δ+ε*truncatedSixthMassScale N := by
  have hK := omega3X_fixed_density_factor_pos (show δ < 1/2 by linarith) hρ
  obtain ⟨T1,hT14,hT1⟩ := O3_X_only hδ hδhi hρ (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := actualX_scaled_paid hδ hδhi hK (half_pos hε)
  obtain ⟨T3,_,hT3⟩ := integral_scaled hδ hδhi hK.le hτ
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have h1 := hT1 N (by omega) he
  have h2 := hT2 N (by omega) he
  have h3 := hT3 N (by omega)
  linarith

theorem density_slack_choice {δ ε : ℝ} (hε : 0 < ε) :
    ∃ ρ τ : ℝ, 0 < ρ ∧ 0 < τ ∧
      (1+τ)*((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))/4*
        omega3XIntegralEnvelope s S ≤
      (2/(1-2*δ))*omega3XIntegralEnvelope s S+ε := by
  let f : ℝ → ℝ := fun r =>
    (1+r)*((1+r)*(1+r*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))/4*
      omega3XIntegralEnvelope s S
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  obtain ⟨r,hr,hbound⟩ := Metric.continuousAt_iff.mp hc ε hε
  have hdist : dist (r/2) (0 : ℝ) < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    linarith
  have hb := (abs_lt.mp (show |f (r/2)-f 0| < ε by
    simpa only [Real.dist_eq] using hbound hdist)).2
  refine ⟨r/2,r/2,half_pos hr,half_pos hr,?_⟩
  have hf0 : f 0 = (2/(1-2*δ))*omega3XIntegralEnvelope s S := by dsimp [f]; ring
  rw [hf0] at hb
  change f (r/2) ≤ _
  linarith

theorem O3_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O3 N δ ≤ (2/(1-2*δ))*omega3XIntegralEnvelope s S*B6 N δ+
        ε*truncatedSixthMassScale N := by
  obtain ⟨ρ,τ,hρ,hτ,hslack⟩ := density_slack_choice (δ := δ) (show 0 < ε/960 by positivity)
  obtain ⟨T1,hT14,hT1⟩ := O3_integral_slack hδ hδhi hρ hτ (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := B6_total_mass hδ hδhi
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have h1 := hT1 N (by omega) he
  have hm := hT2 N (by omega) he
  have hs := mul_le_mul_of_nonneg_right hslack hm.1
  have hp := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ ε/960 by positivity)
  nlinarith

end Wu2008DoubleSieve.HighSix.Omega3Upper

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixOmega1Upper

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem single_modulus_envelope {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    ((p*N : ℕ) : ℝ) ≤ (z N δ p)^(50 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpN : p ≤ N := by
    have h := (mem_primeWindow.mp hp).2.2.2.le.trans
      (rpow_le_rpow_of_exponent_le hN1 (show right ≤ 1 by norm_num [right]))
    rw [rpow_one] at h
    exact_mod_cast h
  calc
    _ ≤ (N : ℝ)^(2 : ℝ) := by
      norm_cast
      nlinarith
    _ = ((N : ℝ)^(1/25 : ℝ))^(50 : ℝ) := by
      rw [← rpow_mul (Nat.cast_nonneg N)]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) (inner_lower_cutoff hN hδ hδhi hp) (by norm_num)

theorem single_normalized_point_upper {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ p : ℕ, p ∈ P N →
      ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p) (z N δ p) ≤
        (wuUpperCoefficient S+6*η)*(4*wuSingularSeries (p*N)/log (R N δ p)) := by
  have hρ : 0 < exp eulerMascheroniConstant*η/2 := by positivity
  obtain ⟨Z, hdensity⟩ := ordinaryRosser_upper_density_canonical_extended_local hρ
  obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp
    (eventually_localSieveProduct_relative 50 η (by norm_num) hη)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ)^(1/25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/25)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hpow.eventually (eventually_ge_atTop (max 2 (max Z Z1))))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he p hp
  have hN2 : 2 ≤ N := by omega
  have hz := (hT N (by omega)).trans (inner_lower_cutoff hN2 hδ hδhi hp)
  have hz2 : 2 ≤ z N δ p := (le_max_left _ _).trans hz
  have hzZ : Z ≤ z N δ p := (le_max_left Z Z1).trans ((le_max_right _ _).trans hz)
  have hzZ1 : Z1 ≤ z N δ p := (le_max_right Z Z1).trans ((le_max_right _ _).trans hz)
  have hr := ratio_bounds hN2 hδ hδhi hp
  have hR0 : 0 < R N δ p := zero_lt_one.trans hr.1
  have hlR : 0 < log (R N δ p) := log_pos hr.1
  have hlz : log (z N δ p) = (1/S)*log (R N δ p) := log_rpow hR0 _
  have hS : S ≠ 0 := by norm_num [S]
  have hsarg : S = log (R N δ p)/log (z N δ p) := by
    rw [hlz]
    field_simp
  have hM0 : 0 < p*N := Nat.mul_pos (mem_primeWindow.mp hp).1.pos (by omega)
  have hlocal := hZ1 (z N δ p) hzZ1 (p*N) hM0 (he.mul_left p)
    (single_modulus_envelope hN2 hδ hδhi hp)
  have hnormal : 2*S*wuSingularSeries (p*N)/(exp eulerMascheroniConstant*log (R N δ p)) =
      2*exp (-eulerMascheroniConstant)*wuSingularSeries (p*N)/log (z N δ p) := by
    rw [hlz, exp_neg]
    field_simp
  rw [← hnormal] at hlocal
  have hn0 : 0 < 2*S*wuSingularSeries (p*N)/(exp eulerMascheroniConstant*log (R N δ p)) := by
    have := wuSingularSeries_pos _ hM0
    have : 0 < S := by norm_num [S]
    positivity
  have hprod : localSieveProduct (p*N) (z N δ p) ≤
      (1+η)*(2*S*wuSingularSeries (p*N)/(exp eulerMascheroniConstant*log (R N δ p))) := by
    apply (div_le_iff₀ hn0).mp
    linarith [(le_abs_self (_ : ℝ)).trans hlocal]
  have hF : 0 ≤ jr1965F S+exp eulerMascheroniConstant*η/2 := by
    exact add_nonneg (jr1965F_pos (by norm_num [S])).le hρ.le
  have hd := hdensity N p he (z N δ p) (R N δ p) S hzZ hz2 hR0 hsarg
    (by norm_num [S]) (by norm_num [S])
  have hn := canonical_upper_extended_normalization_budget
    (show 1 ≤ S by norm_num [S]) (show S ≤ 4 by norm_num [S])
    (wuSingularSeries_pos _ hM0).le hlR hη.le hη1
  exact hd.trans ((mul_le_mul_of_nonneg_left hprod hF).trans hn)

theorem single_normalized_main_upper {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      singleMain N δ ≤ (wuUpperCoefficient S+6*η)*B6 N δ := by
  obtain ⟨T,hT4,hT⟩ := single_normalized_point_upper hδ hδhi hη hη1
  refine ⟨T,hT4,?_⟩
  intro N hN he
  rw [B6_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast (show 2 ≤ N by omega))
  have h := mul_le_mul_of_nonneg_left (hT N hN he p hp)
    (div_nonneg hli (Nat.cast_nonneg (Nat.totient p)))
  convert h using 1
  unfold thetaAtom
  ring

theorem omega1_upper_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      O1 N δ ≤ 2*wuUpperCoefficient S*B6 N δ + ε*truncatedSixthMassScale N := by
  let η := min 1 (ε/11520)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηfee : 5760*η ≤ ε/2 := by
    have h := min_le_right 1 (ε/11520)
    dsimp [η]
    linarith
  obtain ⟨T1,hT14,hT1⟩ := single_normalized_main_upper hδ hδhi hη hη1
  obtain ⟨T2,_,hT2⟩ := omega1_rosser_paid hδ hδhi (half_pos hε)
  obtain ⟨T3,_,hT3⟩ := B6_total_mass hδ hδhi
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hm := hT1 N (by omega) he
  have ho := hT2 N (by omega)
  have hb := hT3 N (by omega) he
  have hs : 0 ≤ truncatedSixthMassScale N := by
    have hC := (wuSingularSeries_pos N (by omega : 0 < N)).le
    unfold truncatedSixthMassScale
    positivity
  have hfee : 12*η*B6 N δ ≤ (ε/2)*truncatedSixthMassScale N := by
    calc
      _ ≤ 12*η*(480*truncatedSixthMassScale N) :=
        mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = (5760*η)*truncatedSixthMassScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηfee hs
  nlinarith

theorem count_omega1_integral_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      2*C6 N ≤ (2*wuUpperCoefficient S-J)*B6 N δ + O3 N δ +
        ε*truncatedSixthMassScale N := by
  obtain ⟨T1,hT14,hT1⟩ := omega1_upper_paid hδ hδhi (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := count_integral_paid hδ hδhi (half_pos hε)
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have ho := hT1 N (by omega) he
  have hc := hT2 N (by omega) he
  nlinarith

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPsiCoefficient

namespace Wu2008DoubleSieve.HighSix

open Real

theorem psi_coefficient (δ : ℝ) :
    wuUpperCoefficient S-J/2+omega3XIntegralEnvelope s S/(1-2*δ) =
      1-firstFunctionalGainPsi δ s S := by
  have hA : wuUpperCoefficient s = 1 := by
    unfold wuUpperCoefficient
    rw [MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F_eq_of_le_three
      (show s ≤ 3 by norm_num [s])]
    have hs : s ≠ 0 := by norm_num [s]
    field_simp [hs, (exp_pos eulerMascheroniConstant).ne']
  unfold firstFunctionalGainPsi
  rw [hA]
  change _ = 1-(1-wuUpperCoefficient S+(1/2)*J-omega3XIntegralEnvelope s S/(1-2*δ))
  ring

theorem psi_source_penalty {δ : ℝ} (hδhi : δ ≤ 1/100) :
    firstFunctionalGainPsi δ s S = firstFunctionalGainPsiOne s S -
      (2*δ/(1-2*δ))*omega3XIntegralEnvelope s S :=
  firstFunctionalGainPsi_eq_source_sub_penalty (by linarith)
    (by norm_num [s]) (by norm_num [s]) (by norm_num [S]) (by norm_num [S])

theorem C6_psi_B6_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      C6 N ≤ (1-firstFunctionalGainPsi δ s S)*B6 N δ+
        ε*truncatedSixthMassScale N := by
  obtain ⟨T₁,hT₁,h₁⟩ := count_omega1_integral_paid hδ hδhi hε
  obtain ⟨T₂,_,h₂⟩ := Omega3Upper.O3_integral_paid hδ hδhi hε
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro N hN he
  have ha := h₁ N ((le_max_left _ _).trans hN) he
  have hb := h₂ N ((le_max_right _ _).trans hN) he
  rw [← psi_coefficient]
  ring_nf at ha hb ⊢
  linarith only [ha,hb]

end Wu2008DoubleSieve.HighSix

end
