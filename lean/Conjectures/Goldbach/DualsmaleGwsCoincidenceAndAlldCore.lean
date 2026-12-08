import Conjectures.Goldbach.GraceWalshSzegoClosedBall
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore_aux

open scoped BigOperators

section Conjunct1

private noncomputable def symmF (n : ℕ) (c : Fin (n + 1) → ℂ) (z : Fin n → ℂ) : ℂ :=
  Finset.sum Finset.univ (fun k : Fin (n + 1) =>
    c k * Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k.1)
      (fun S => Finset.prod S (fun j => z j)))

private noncomputable def symmMvPoly (n : ℕ) (c : Fin (n + 1) → ℂ) : MvPolynomial (Fin n) ℂ :=
  Finset.sum Finset.univ (fun k : Fin (n + 1) =>
    MvPolynomial.C (c k) *
      Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k.1)
        (fun S => Finset.prod S (fun j => MvPolynomial.X j)))

private lemma symmMvPoly_eval (n : ℕ) (c : Fin (n + 1) → ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (symmMvPoly n c) = symmF n c z := by
  simp [symmMvPoly, symmF, map_sum, map_mul, map_prod]

private lemma symmMvPoly_symm (n : ℕ) (c : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (symmMvPoly n c) = symmMvPoly n c := by
  simp only [symmMvPoly, map_sum, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
  refine Finset.sum_congr rfl (fun k _ => congrArg _ ?_)
  refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
    · ext x
      simp
  · intro S _
    rw [Finset.prod_map]
    rfl

private lemma degreeOf_prod_X_le (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    MvPolynomial.degreeOf i (Finset.prod S (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))) ≤
      if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    by_cases hia : i = a
    · subst hia
      have his : i ∉ s := ha
      simp only [Finset.mem_insert_self, ↓reduceIte, his] at ih ⊢
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).degreeOf i ≤ 1 := by
        rw [MvPolynomial.degreeOf_X_self]
      omega
    · have hX : (MvPolynomial.X a : MvPolynomial (Fin n) ℂ).degreeOf i = 0 :=
        MvPolynomial.degreeOf_X_of_ne hia
      rw [hX, zero_add]
      have hmem : (i ∈ insert a s) ↔ (i ∈ s) := by simp [hia]
      simpa [hmem] using ih

private lemma symmMvPoly_deg (n : ℕ) (c : Fin (n + 1) → ℂ) (i : Fin n) :
    MvPolynomial.degreeOf i (symmMvPoly n c) ≤ 1 := by
  unfold symmMvPoly
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  refine Finset.sup_le (fun k _ => ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  refine Finset.sup_le (fun S _ => ?_)
  refine (degreeOf_prod_X_le n S i).trans ?_
  split_ifs <;> omega

private lemma symmF_closedBall (n : ℕ) (c : Fin (n + 1) → ℂ) (hn : 1 ≤ n)
    (a : ℂ) (r : ℝ) (hr : 0 ≤ r) (z : Fin n → ℂ) (hz : ∀ j : Fin n, z j ∈ Metric.closedBall a r) :
    ∃ w ∈ Metric.closedBall a r, symmF n c z = symmF n c (fun _ => w) := by
  obtain ⟨w, hw, heq⟩ := Conjectures.Goldbach.GraceWalshSzegoClosedBall n hn (symmMvPoly n c)
    (symmMvPoly_symm n c) (symmMvPoly_deg n c) a r hr z hz
  refine ⟨w, hw, ?_⟩
  rw [← symmMvPoly_eval, ← symmMvPoly_eval, heq]

private noncomputable def diagSymmPoly (n : ℕ) (c : Fin (n + 1) → ℂ) : Polynomial ℂ :=
  Finset.sum Finset.univ (fun k : Fin (n + 1) =>
    Polynomial.C (c k * ((Nat.choose n k.1 : ℕ) : ℂ)) * Polynomial.X ^ k.1)

private lemma symmF_diag (n : ℕ) (c : Fin (n + 1) → ℂ) (w : ℂ) :
    symmF n c (fun _ => w) = (diagSymmPoly n c).eval w := by
  simp only [symmF, diagSymmPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hprod : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.1,
      Finset.prod S (fun _ : Fin n => w) = w ^ k.1 := by
    intro S hS
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma complex_mem_closedBall_real_radius (x : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hx : ‖x‖ ^ 2 ≤ 2 * R * x.re) : x ∈ Metric.closedBall (R : ℂ) R := by
  rw [Metric.mem_closedBall, Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) hR]
  have hsq : ‖x - (R : ℂ)‖ ^ 2 = ‖x‖ ^ 2 - 2 * R * x.re + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  linarith

private lemma re_nonneg_of_mem_closedBall_real_radius (x : ℂ) (R : ℝ)
    (hx : x ∈ Metric.closedBall (R : ℂ) R) : 0 ≤ x.re := by
  rw [Metric.mem_closedBall, dist_comm, Complex.dist_eq] at hx
  have h1 : R - x.re = ((R : ℂ) - x).re := by simp
  have h2 : ((R : ℂ) - x).re ≤ ‖(R : ℂ) - x‖ := Complex.re_le_norm _
  linarith

private lemma symmF_halfPlane (n : ℕ) (c : Fin (n + 1) → ℂ) (hn : 1 ≤ n)
    (α : ℂ) (t : ℝ) (z : Fin n → ℂ) (hα : α ≠ 0) (hz : ∀ j : Fin n, t ≤ (α * z j).re) :
    ∃ w : ℂ, t ≤ (α * w).re ∧ symmF n c z = symmF n c (fun _ => w) := by
  classical
  let Q₀ : Polynomial ℂ := diagSymmPoly n c - Polynomial.C (symmF n c z)
  by_cases hQ₀ : Q₀ = 0
  · let j₀ : Fin n := ⟨0, by omega⟩
    refine ⟨z j₀, hz j₀, ?_⟩
    rw [symmF_diag]
    have hsub := congrArg (Polynomial.eval (z j₀)) hQ₀
    simp only [Q₀, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero] at hsub
    exact hsub.symm
  · have hm : ∀ m : ℕ, ∃ w ∈ Q₀.roots.toFinset,
        t - 1 / ((m : ℝ) + 1) ≤ (α * w).re ∧ symmF n c z = symmF n c (fun _ => w) := by
      intro m
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let u : Fin n → ℂ := fun j => α * z j - (t : ℂ)
      let R : ℝ := (1 + Finset.sum Finset.univ (fun j : Fin n => ‖u j + (ε : ℂ)‖ ^ 2)) / (2 * ε)
      have hR : 0 < R := by positivity
      let a : ℂ := α⁻¹ * ((R - ε + t : ℝ) : ℂ)
      let r : ℝ := R / ‖α‖
      have hr : 0 ≤ r := div_nonneg hR.le (norm_nonneg _)
      have hzball : ∀ j : Fin n, z j ∈ Metric.closedBall a r := by
        intro j
        have hure : 0 ≤ (u j).re := by
          simp only [u, Complex.sub_re, Complex.ofReal_re]
          linarith [hz j]
        have hureε : ε ≤ (u j + (ε : ℂ)).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        have hsum_ge : ‖u j + (ε : ℂ)‖ ^ 2 ≤
            Finset.sum Finset.univ (fun i : Fin n => ‖u i + (ε : ℂ)‖ ^ 2) :=
          Finset.single_le_sum (fun i _ => sq_nonneg ‖u i + (ε : ℂ)‖) (Finset.mem_univ j)
        have h2Rε : 2 * R * ε =
            1 + Finset.sum Finset.univ (fun i : Fin n => ‖u i + (ε : ℂ)‖ ^ 2) := by
          dsimp [R]
          have h2ε : 2 * ε ≠ 0 := by positivity
          field_simp [h2ε]
        have huball : u j + (ε : ℂ) ∈ Metric.closedBall (R : ℂ) R := by
          refine complex_mem_closedBall_real_radius _ R hR.le ?_
          have h1 : 2 * R * ε ≤ 2 * R * (u j + (ε : ℂ)).re :=
            mul_le_mul_of_nonneg_left hureε (by linarith)
          linarith
        rw [Metric.mem_closedBall, Complex.dist_eq] at huball ⊢
        have hdiff : z j - a = α⁻¹ * (u j + (ε : ℂ) - (R : ℂ)) := by
          dsimp [a, u]
          push_cast
          field_simp [hα]
          ring
        rw [hdiff, norm_mul, norm_inv, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right huball (norm_nonneg _)
      obtain ⟨w, hwball, hweq⟩ := symmF_closedBall n c hn a r hr z hzball
      have hw_u : α * w - (t : ℂ) + (ε : ℂ) ∈ Metric.closedBall (R : ℂ) R := by
        rw [Metric.mem_closedBall, Complex.dist_eq] at hwball ⊢
        have hdiff : α * w - (t : ℂ) + (ε : ℂ) - (R : ℂ) = α * (w - a) := by
          dsimp [a]
          push_cast
          field_simp [hα]
          ring
        rw [hdiff, norm_mul]
        have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
        calc ‖α‖ * ‖w - a‖ ≤ ‖α‖ * (R / ‖α‖) := mul_le_mul_of_nonneg_left hwball hαpos.le
          _ = R := mul_div_cancel₀ R hαpos.ne'
      have hwre : t - ε ≤ (α * w).re := by
        have h0 := re_nonneg_of_mem_closedBall_real_radius _ R hw_u
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h0
        linarith
      have hwroot : w ∈ Q₀.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ₀, Polynomial.IsRoot]
        simp only [Q₀, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
        rw [← symmF_diag, ← hweq]
      exact ⟨w, hwroot, hwre, hweq⟩
    choose f hfmem hfre hfeq using hm
    let g : ℕ → Q₀.roots.toFinset := fun m => ⟨f m, hfmem m⟩
    obtain ⟨⟨w, hwmem⟩, hinf⟩ := Finite.exists_infinite_fiber g
    have hweq : symmF n c z = symmF n c (fun _ => w) := by
      obtain ⟨m, hm⟩ := hinf.nonempty
      have hfm : f m = w := congrArg Subtype.val hm
      rw [← hfm]
      exact hfeq m
    refine ⟨w, ?_, hweq⟩
    by_contra hlt
    push Not at hlt
    have hpos : 0 < t - (α * w).re := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    obtain ⟨m, hm_eq, hm_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
    have hfm : f m = w := congrArg Subtype.val hm_eq
    have hre := hfre m
    rw [hfm] at hre
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (N : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm_gt
      linarith
    linarith

private lemma conjunct1 :
    ∀ (n : ℕ) (c : Fin (n + 1) → ℂ), 1 ≤ n →
      let F : (Fin n → ℂ) → ℂ := fun z =>
        Finset.sum Finset.univ (fun k : Fin (n + 1) =>
          c k * Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k.1)
            (fun S => Finset.prod S (fun j => z j)));
      (∀ (a : ℂ) (r : ℝ) (z : Fin n → ℂ), 0 ≤ r →
        (∀ j : Fin n, z j ∈ Metric.closedBall a r) →
        ∃ w ∈ Metric.closedBall a r, F z = F (fun _ => w)) ∧
      (∀ (α : ℂ) (t : ℝ) (z : Fin n → ℂ), α ≠ 0 →
        (∀ j : Fin n, t ≤ (α * z j).re) →
        ∃ w : ℂ, t ≤ (α * w).re ∧ F z = F (fun _ => w)) := by
  intro n c hn
  exact ⟨fun a r z hr hz => symmF_closedBall n c hn a r hr z hz,
         fun α t z hα hz => symmF_halfPlane n c hn α t z hα hz⟩

end Conjunct1

section Conjunct3

private noncomputable def J (b : ℕ) (w : ℂ) : ℂ :=
  intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b)
    0 1 MeasureTheory.volume

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
  (hasDerivAt_id t).ofReal_comp

private lemma hasDerivAt_one_sub_t (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1) t := by
  have h : (fun s : ℝ => ((1 - s : ℝ) : ℂ)) = fun s : ℝ => (1 : ℂ) - (s : ℂ) := by
    funext s; push_cast; ring
  rw [h]
  exact ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_ofReal_complex t)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_w_mul_t (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - w * (s : ℂ)) (-w) t := by
  have h1 : HasDerivAt (fun s : ℝ => w * (s : ℂ)) w t :=
    ((hasDerivAt_ofReal_complex t).const_mul w).congr_deriv (by ring)
  exact ((hasDerivAt_const t (1 : ℂ)).sub h1).congr_deriv (by ring)

private lemma hasDerivAt_q (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * (1 - w * (s : ℂ)))
      (-(1 + w) + 2 * w * (t : ℂ)) t := by
  have hd := (hasDerivAt_one_sub_t t).mul (hasDerivAt_one_sub_w_mul_t w t)
  convert hd using 1
  push_cast
  ring

private lemma J_zero (w : ℂ) : J 0 w = 1 := by
  simp [J]

private lemma J_succ_recurrence_raw (b : ℕ) (hb : 1 ≤ b) (w : ℂ) :
    2 * ((2 * b + 1 : ℕ) : ℂ) * w * J b w + (b : ℂ) * (1 - w) ^ 2 * J (b - 1) w = 1 + w := by
  let q : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (1 - w * (t : ℂ))
  let W : ℝ → ℂ := fun t => (-(1 + w) + 2 * w * (t : ℂ)) * (q t) ^ b
  let dW : ℝ → ℂ := fun t =>
    2 * ((2 * b + 1 : ℕ) : ℂ) * w * (q t) ^ b + (b : ℂ) * (1 - w) ^ 2 * (q t) ^ (b - 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt W (dW t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -(1 + w) + 2 * w * (s : ℂ)) (2 * w) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * w * (s : ℂ)) (2 * w) t := by
        convert (hasDerivAt_ofReal_complex t).const_mul (2 * w) using 1
        ring
      convert (hasDerivAt_const t (-(1 + w))).add h1 using 1
      ring
    have hpow : HasDerivAt (fun s : ℝ => (q s) ^ b)
        ((b : ℂ) * (q t) ^ (b - 1) * (-(1 + w) + 2 * w * (t : ℂ))) t :=
      (hasDerivAt_q w t).pow b
    have hmul := hlin.mul hpow
    convert hmul using 1
    have hqpow : q t ^ b = q t * q t ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [pow_succ']
    dsimp [dW, q] at *
    rw [hqpow]
    push_cast
    ring
  have hcont_dW : Continuous dW := by
    have hqcont : Continuous q :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))
    exact ((continuous_const.mul (hqcont.pow b)).add
      (continuous_const.mul (hqcont.pow (b - 1))))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_dW.intervalIntegrable 0 1)
  have hW1 : W 1 = 0 := by
    have hb0 : b ≠ 0 := by omega
    simp [W, q, hb0]
  have hW0 : W 0 = -(1 + w) := by
    simp [W, q]
  rw [hW1, hW0, zero_sub, neg_neg] at hint
  have hcont1 : Continuous (fun t : ℝ => (q t) ^ b) :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))).pow b)
  have hcont2 : Continuous (fun t : ℝ => (q t) ^ (b - 1)) :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))).pow (b - 1))
  have hsplit : intervalIntegral dW 0 1 MeasureTheory.volume =
      2 * ((2 * b + 1 : ℕ) : ℂ) * w * J b w + (b : ℂ) * (1 - w) ^ 2 * J (b - 1) w := by
    dsimp [dW]
    rw [intervalIntegral.integral_add
      ((hcont1.const_mul _).intervalIntegrable 0 1)
      ((hcont2.const_mul _).intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hJ : ∀ k : ℕ, intervalIntegral (fun t : ℝ => (q t) ^ k) 0 1 MeasureTheory.volume = J k w := by
      intro k
      simp only [J, q, mul_pow]
    rw [hJ b, hJ (b - 1)]
  rw [← hsplit, hint]

private lemma mul_star_eq_one (w : ℂ) (hw : ‖w‖ = 1) : w * star w = 1 := by
  have h := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq, hw] at h
  simpa using h

private lemma one_sub_sq_mul_star (w : ℂ) (hw : ‖w‖ = 1) :
    (1 - w) ^ 2 * star w = -((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : w * star w = 1 := mul_star_eq_one w hw
  have hnorm : ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) = (1 - w) * star (1 - w) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj (1 - w)).symm
  rw [hnorm]
  have hstar : star ((1 : ℂ) - w) = 1 - star w := by simp
  rw [hstar]
  calc (1 - w) ^ 2 * star w = star w - 2 * (w * star w) + w * (w * star w) := by ring
    _ = star w - 2 * 1 + w * 1 := by rw [hmul]
    _ = -1 + star w + w - 1 := by ring
    _ = -1 + star w + w - w * star w := by rw [hmul]
    _ = -((1 - w) * (1 - star w)) := by ring

private lemma J_succ_recurrence (b : ℕ) (hb : 1 ≤ b) (w : ℂ) (hw : ‖w‖ = 1) :
    2 * ((2 * b + 1 : ℕ) : ℂ) * J b w =
      (1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) * (b : ℂ) * J (b - 1) w := by
  have hraw := J_succ_recurrence_raw b hb w
  have hmul := congrArg (fun z => z * star w) hraw
  have hw1 : w * star w = 1 := mul_star_eq_one w hw
  have hs := one_sub_sq_mul_star w hw
  calc 2 * ((2 * b + 1 : ℕ) : ℂ) * J b w
      = 2 * ((2 * b + 1 : ℕ) : ℂ) * (w * star w) * J b w := by rw [hw1, mul_one]
    _ = (2 * ((2 * b + 1 : ℕ) : ℂ) * w * J b w + (b : ℂ) * (1 - w) ^ 2 * J (b - 1) w) * star w -
          (b : ℂ) * ((1 - w) ^ 2 * star w) * J (b - 1) w := by ring
    _ = (1 + w) * star w - (b : ℂ) * (-((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ)) * J (b - 1) w := by
          rw [hraw, hs]
    _ = star w + w * star w + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) * (b : ℂ) * J (b - 1) w := by ring
    _ = (1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) * (b : ℂ) * J (b - 1) w := by
          rw [hw1]; ring

private lemma choose_two_mul_dvd (k : ℕ) : k + 1 ∣ Nat.choose (2 * k) k := by
  have h := Nat.choose_succ_right_eq (2 * k) k
  have hsub : 2 * k - k = k := by omega
  rw [hsub] at h
  have hle : Nat.choose (2 * k) (k + 1) ≤ Nat.choose (2 * k) k := by
    have hmul : (k + 1) * Nat.choose (2 * k) (k + 1) ≤ (k + 1) * Nat.choose (2 * k) k := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  refine ⟨Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1), ?_⟩
  zify [hle]
  linarith

private lemma catalan_cast (k : ℕ) :
    ((Nat.choose (2 * k) k / (k + 1) : ℕ) : ℝ) =
      (Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_div (choose_two_mul_dvd k) (by positivity)]

private lemma central_binom_succ (b : ℕ) :
    (b + 1) * Nat.choose (2 * (b + 1)) (b + 1) = 2 * (2 * b + 1) * Nat.choose (2 * b) b := by
  have h1 : (2 * b + 1) * Nat.choose (2 * b) b = Nat.choose (2 * b + 1) (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq (2 * b) b
  have h2 : (2 * b + 2) * Nat.choose (2 * b + 1) b = Nat.choose (2 * b + 2) (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq (2 * b + 1) b
  have hsym : Nat.choose (2 * b + 1) b = Nat.choose (2 * b + 1) (b + 1) := by
    rw [← Nat.choose_symm (by omega : b ≤ 2 * b + 1)]
    congr 1
    omega
  rw [hsym] at h2
  have hmul : (b + 1) * ((b + 1) * Nat.choose (2 * (b + 1)) (b + 1)) =
      (b + 1) * (2 * (2 * b + 1) * Nat.choose (2 * b) b) := by
    rw [show 2 * (b + 1) = 2 * b + 2 by omega]
    calc (b + 1) * ((b + 1) * Nat.choose (2 * b + 2) (b + 1))
        = (b + 1) * (Nat.choose (2 * b + 2) (b + 1) * (b + 1)) := by ring
      _ = (b + 1) * ((2 * b + 2) * Nat.choose (2 * b + 1) (b + 1)) := by rw [h2]
      _ = (2 * b + 2) * (Nat.choose (2 * b + 1) (b + 1) * (b + 1)) := by ring
      _ = (2 * b + 2) * ((2 * b + 1) * Nat.choose (2 * b) b) := by rw [h1]
      _ = (b + 1) * (2 * (2 * b + 1) * Nat.choose (2 * b) b) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) hmul

private lemma one_add_star_re (w : ℂ) (hw : ‖w‖ = 1) :
    (1 + star w).re = 2 - ‖(1 : ℂ) - w‖ ^ 2 / 2 := by
  have h1 : ‖w‖ ^ 2 = 1 := by rw [hw]; norm_num
  rw [← Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖(1 : ℂ) - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub]
    ring
  rw [Complex.normSq_apply] at h1
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  linarith

private lemma J_unit_circle_re (b : ℕ) (hb : 1 ≤ b) (w : ℂ) (hw : ‖w‖ = 1) :
    (((2 * b + 1 : ℕ) : ℂ) * J b w).re =
      1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) *
        Finset.sum (Finset.Icc 1 b) (fun m =>
          ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) *
            ‖(1 : ℂ) - w‖ ^ (2 * m)) := by
  induction b, hb using Nat.le_induction with
  | base =>
    have hrec := J_succ_recurrence 1 (le_refl 1) w hw
    have hJ0 : J 0 w = 1 := J_zero w
    have hre := congrArg Complex.re hrec
    have hstar := one_add_star_re w hw
    have hre_lhs : (2 * ((2 * 1 + 1 : ℕ) : ℂ) * J 1 w).re =
        2 * (((3 : ℕ) : ℂ) * J 1 w).re := by
      have hcomm : 2 * ((2 * 1 + 1 : ℕ) : ℂ) * J 1 w =
          ((2 : ℝ) : ℂ) * (((3 : ℕ) : ℂ) * J 1 w) := by norm_num; ring
      rw [hcomm, Complex.re_ofReal_mul]
    have hre_rhs : ((1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) * (1 : ℂ) * J 0 w).re =
        (1 + star w).re + ‖(1 : ℂ) - w‖ ^ 2 := by
      rw [hJ0, mul_one, mul_one, Complex.add_re, Complex.ofReal_re]
    simp only [Nat.cast_one] at hre
    rw [Nat.sub_self] at hre
    rw [hre_lhs, hre_rhs, hstar] at hre
    have hsum : Finset.sum (Finset.Icc 1 1) (fun m =>
        ((Nat.choose (2 * (1 - m)) (1 - m) / (1 - m + 1) : ℕ) : ℝ) *
          ‖(1 : ℂ) - w‖ ^ (2 * m)) = ‖(1 : ℂ) - w‖ ^ 2 := by
      simp
    rw [hsum]
    have hch : (Nat.choose 2 1 : ℝ) = 2 := by norm_num [Nat.choose]
    rw [hch]
    linarith
  | succ b hb ih =>
    have hrec := J_succ_recurrence (b + 1) (by omega) w hw
    rw [Nat.add_sub_cancel] at hrec
    have hre := congrArg Complex.re hrec
    have hstar := one_add_star_re w hw
    have hre_lhs : (2 * ((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w).re =
        2 * (((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w).re := by
      have hcomm : 2 * ((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w =
          ((2 : ℝ) : ℂ) * (((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w) := by
        push_cast; ring
      rw [hcomm, Complex.re_ofReal_mul]
    have hre_rhs : ((1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) *
        ((b + 1 : ℕ) : ℂ) * J b w).re =
        (1 + star w).re + (‖(1 : ℂ) - w‖ ^ 2 * ((b + 1 : ℕ) : ℝ)) * (J b w).re := by
      have hcomm : (1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) * ((b + 1 : ℕ) : ℂ) * J b w =
          (1 + star w) + (((‖(1 : ℂ) - w‖ ^ 2 * ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * J b w := by
        push_cast; ring
      rw [hcomm, Complex.add_re, Complex.re_ofReal_mul]
    rw [hre_lhs, hre_rhs, hstar] at hre
    have hJb_re : (J b w).re = (((2 * b + 1 : ℕ) : ℂ) * J b w).re / ((2 * b + 1 : ℕ) : ℝ) := by
      have hmul : (((2 * b + 1 : ℕ) : ℂ) * J b w).re = ((2 * b + 1 : ℕ) : ℝ) * (J b w).re := by
        have hcomm : ((2 * b + 1 : ℕ) : ℂ) * J b w =
            (((2 * b + 1 : ℕ) : ℝ) : ℂ) * J b w := by norm_cast
        rw [hcomm, Complex.re_ofReal_mul]
      have hpos : ((2 * b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hpos, mul_comm, hmul]
    rw [hJb_re, ih] at hre
    set d : ℝ := ‖(1 : ℂ) - w‖ ^ 2
    have hCb_pos : (0 : ℝ) < (Nat.choose (2 * b) b : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : b ≤ 2 * b)
    have hCb1_pos : (0 : ℝ) < (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : b + 1 ≤ 2 * (b + 1))
    have hcent : ((b + 1 : ℕ) : ℝ) * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) =
        2 * ((2 * b + 1 : ℕ) : ℝ) * (Nat.choose (2 * b) b : ℝ) := by
      exact_mod_cast central_binom_succ b
    have hsplit_sum :
        Finset.sum (Finset.Icc 1 (b + 1)) (fun m =>
          ((Nat.choose (2 * (b + 1 - m)) (b + 1 - m) / (b + 1 - m + 1) : ℕ) : ℝ) *
            ‖(1 : ℂ) - w‖ ^ (2 * m)) =
        ((Nat.choose (2 * b) b / (b + 1) : ℕ) : ℝ) * d +
          d * Finset.sum (Finset.Icc 1 b) (fun m =>
            ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) *
              ‖(1 : ℂ) - w‖ ^ (2 * m)) := by
      have hIcc : Finset.Icc 1 (b + 1) = insert 1 ((Finset.Icc 1 b).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ_eq_add_one]
        constructor
        · intro ⟨hm1, hmb⟩
          rcases eq_or_lt_of_le hm1 with rfl | hmgt
          · exact Or.inl rfl
          · exact Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨a, ⟨ha1, hab⟩, rfl⟩) <;> omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_map, Finset.mul_sum]
      simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel, Nat.succ_eq_add_one,
        mul_one, d]
      congr 1
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      have hsub : b + 1 - (m + 1) = b - m := by omega
      rw [hsub]
      have hpow : ‖(1 : ℂ) - w‖ ^ (2 * (m + 1)) = ‖(1 : ℂ) - w‖ ^ 2 * ‖(1 : ℂ) - w‖ ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
      rw [hpow]
      ring
    rw [hsplit_sum, catalan_cast b]
    have h2b1 : ((2 * b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hCb_ne : (Nat.choose (2 * b) b : ℝ) ≠ 0 := hCb_pos.ne'
    have hCb1_ne : (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) ≠ 0 := hCb1_pos.ne'
    have hratio : ((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ)) =
        (Nat.choose (2 * b) b : ℝ) / (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) := by
      field_simp [h2b1, hCb1_ne]
      linarith [hcent]
    have hcat_coeff : (1 / (2 * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ))) *
        ((Nat.choose (2 * b) b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
        ((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ)) - 1 / 4 := by
      field_simp [hCb1_ne, hb1, h2b1]
      have hcent' : ((b : ℝ) + 1) * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) =
          2 * (2 * (b : ℝ) + 1) * (Nat.choose (2 * b) b : ℝ) := by
        simpa using hcent
      push_cast
      nlinarith [hcent']
    set S := Finset.sum (Finset.Icc 1 b) (fun m =>
      ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) * ‖(1 : ℂ) - w‖ ^ (2 * m))
    have hstep1 : (((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w).re =
        1 - d / 4 + (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
          (1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S) := by
      have hre' : 2 * (((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w).re =
          2 * (1 - d / 4 + (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
            (1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S)) := by
        calc 2 * (((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w).re
            = 2 - d / 2 + d * ((b + 1 : ℕ) : ℝ) *
                ((1 + 1 / (2 * (Nat.choose (2 * b) b : ℝ)) * S) / ((2 * b + 1 : ℕ) : ℝ)) := hre
          _ = 2 * (1 - d / 4 + (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
                (1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S)) := by ring
      linarith
    rw [hstep1]
    have hmain : (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
        (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S =
        (1 / (2 * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ))) * (d * S) := by
      rw [hratio]
      field_simp [hCb_ne, hCb1_ne]
    calc 1 - d / 4 + (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
          (1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S)
        = 1 + ((((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) - 1 / 4) * d +
            (((b + 1 : ℕ) : ℝ) / (2 * ((2 * b + 1 : ℕ) : ℝ))) * d *
              (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * S := by ring
      _ = 1 + (1 / (2 * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ))) *
            ((Nat.choose (2 * b) b : ℝ) / ((b + 1 : ℕ) : ℝ)) * d +
            (1 / (2 * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ))) * (d * S) := by
          rw [hcat_coeff, hmain]
      _ = 1 + (1 / (2 * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ))) *
            ((Nat.choose (2 * b) b : ℝ) / ((b + 1 : ℕ) : ℝ) * d + d * S) := by ring

private lemma conjunct3 :
    ∀ (b : ℕ) (φ : ℝ), 1 ≤ b →
      let w : ℂ := Complex.exp ((φ : ℂ) * Complex.I);
      (((2 * b + 1 : ℕ) : ℂ) *
        intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b)
          0 1 MeasureTheory.volume).re =
        1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) *
          Finset.sum (Finset.Icc 1 b) (fun m =>
            ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) *
              ‖(1 : ℂ) - w‖ ^ (2 * m)) := by
  intro b φ hb
  dsimp only
  have hw : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  exact J_unit_circle_re b hb (Complex.exp ((φ : ℂ) * Complex.I)) hw

end Conjunct3

section Conjunct2Helpers

private lemma integral_pow_complex (m : ℕ) :
    intervalIntegral (fun t : ℝ => (t : ℂ) ^ m) 0 1 MeasureTheory.volume =
      1 / ((m + 1 : ℕ) : ℂ) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t : ℂ) ^ m) t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
      convert (hasDerivAt_ofReal_complex t).pow (m + 1) using 1
      push_cast; ring
    have hdiv := hpow.div_const ((m + 1 : ℕ) : ℂ)
    convert hdiv using 1
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hne]
  have hcont : Continuous (fun t : ℝ => (t : ℂ) ^ m) :=
    Complex.continuous_ofReal.pow m
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hint]
  simp [F]

private lemma integral_one_sub_pow_real (n : ℕ) :
    intervalIntegral (fun t : ℝ => (1 - t) ^ n) 0 1 MeasureTheory.volume =
      1 / ((n + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t => -(1 - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => -(1 - s) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℝ) * (1 - t) ^ n * (-1))) t :=
      (h1.pow (n + 1)).neg
    have h3 := h2.div_const ((n + 1 : ℕ) : ℝ)
    convert h3 using 1
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hcont : Continuous (fun t : ℝ => (1 - t) ^ n) :=
    (continuous_const.sub continuous_id).pow n
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hint]
  simp [F]
  ring

private lemma v_eq_integral (n : ℕ) (_hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0)
    (k : Fin n) :
    let P' : Polynomial ℂ :=
      Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X);
    let P : Polynomial ℂ :=
      Finset.sum (Finset.range (n + 1)) (fun m =>
        Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1));
    ((n + 1 : ℕ) : ℂ) * P.eval (ζ k) / ζ k =
      ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
        0 1 MeasureTheory.volume := by
  intro P' P
  have hdeg : P'.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc Finset.sum Finset.univ (fun j : Fin n =>
          ((1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X).natDegree)
        ≤ Finset.sum Finset.univ (fun _ : Fin n => 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact (Polynomial.natDegree_sub_le _ _).trans (by
            simpa using (Polynomial.natDegree_C_mul_X_pow_le (ζ j)⁻¹ 1))
      _ = n := by simp
  have hP'sum : P' = Finset.sum (Finset.range (n + 1)) (fun m =>
      Polynomial.C (P'.coeff m) * Polynomial.X ^ m) :=
    Polynomial.as_sum_range_C_mul_X_pow' P' (by omega)
  have hPeval : P.eval (ζ k) / ζ k =
      Finset.sum (Finset.range (n + 1)) (fun m =>
        P'.coeff m * (ζ k) ^ m * (1 / ((m + 1 : ℕ) : ℂ))) := by
    have hζk : ζ k ≠ 0 := hζ k
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [pow_succ']
    field_simp [hζk]
  have hint : intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
      0 1 MeasureTheory.volume =
      Finset.sum (Finset.range (n + 1)) (fun m =>
        P'.coeff m * (ζ k) ^ m * (1 / ((m + 1 : ℕ) : ℂ))) := by
    have hfun : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j))) =
        fun t : ℝ => Finset.sum (Finset.range (n + 1)) (fun m =>
          (P'.coeff m * (ζ k) ^ m) * (t : ℂ) ^ m) := by
      funext t
      have heval1 : P'.eval ((t : ℂ) * ζ k) =
          Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) := by
        simp only [P', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [div_eq_mul_inv]
        ring
      rw [← heval1]
      conv_lhs => rw [hP'sum]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow_complex]
    · intro m _
      exact ((Complex.continuous_ofReal.pow m).const_mul _).intervalIntegrable 0 1
  rw [mul_div_assoc, hPeval, hint]

private lemma prod_one_sub_mul_eq (m : ℕ) (t : ℂ) (w : Fin m → ℂ) :
    Finset.prod Finset.univ (fun i : Fin m => 1 - t * w i) =
      Finset.sum Finset.univ (fun k : Fin (m + 1) =>
        (-t) ^ k.1 * Finset.sum ((Finset.univ : Finset (Fin m)).powersetCard k.1)
          (fun S => Finset.prod S (fun i => w i))) := by
  have h1 : Finset.prod Finset.univ (fun i : Fin m => 1 - t * w i) =
      Finset.prod Finset.univ (fun i : Fin m => 1 + (-t * w i)) := by
    refine Finset.prod_congr rfl (fun i _ => by ring)
  rw [h1, Finset.prod_one_add]
  rw [Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = k.1 := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma collapse_integral (a m : ℕ) (hm : 1 ≤ m) (c₀ : ℂ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (w : Fin m → ℂ) (hw : ∀ i : Fin m, w i ∈ Metric.closedBall c₀ r₀) :
    ∃ w₀ ∈ Metric.closedBall c₀ r₀,
      intervalIntegral
        (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * w i))
        0 1 MeasureTheory.volume =
      intervalIntegral
        (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (1 - (t : ℂ) * w₀) ^ m)
        0 1 MeasureTheory.volume := by
  let coeff : Fin (m + 1) → ℂ := fun k =>
    intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (-(t : ℂ)) ^ k.1)
      0 1 MeasureTheory.volume
  have heq_F : ∀ y : Fin m → ℂ,
      intervalIntegral
        (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * y i))
        0 1 MeasureTheory.volume = symmF m coeff y := by
    intro y
    have hfun : (fun t : ℝ =>
        ((1 - t : ℝ) : ℂ) ^ a * Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * y i)) =
        fun t : ℝ => Finset.sum Finset.univ (fun k : Fin (m + 1) =>
          (Finset.sum ((Finset.univ : Finset (Fin m)).powersetCard k.1)
            (fun S => Finset.prod S (fun i => y i))) *
          (((1 - t : ℝ) : ℂ) ^ a * (-(t : ℂ)) ^ k.1)) := by
      funext t
      rw [prod_one_sub_mul_eq m (t : ℂ) y, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hfun, intervalIntegral.integral_finsetSum]
    · simp only [symmF, coeff]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul, mul_comm]
    · intro k _
      have hcont : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (-(t : ℂ)) ^ k.1) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow a).mul
          ((Complex.continuous_ofReal.neg).pow k.1)
      exact (hcont.const_mul _).intervalIntegrable 0 1
  obtain ⟨w₀, hw₀, hsymm⟩ := symmF_closedBall m coeff hm c₀ r₀ hr₀ w hw
  refine ⟨w₀, hw₀, ?_⟩
  rw [heq_F w, hsymm, ← heq_F (fun _ => w₀)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma re_ge_on_closedBall_of_sphere (c₀ : ℂ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) (B : ℝ)
    (hB : ∀ w ∈ Metric.sphere c₀ r₀, B ≤ (G w).re) :
    ∀ w ∈ Metric.closedBall c₀ r₀, B ≤ (G w).re := by
  intro w hw
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · rw [Metric.closedBall_zero, Set.mem_singleton_iff] at hw
    rw [hw]
    exact hB c₀ (by simp)
  · let f : ℂ → ℂ := fun z => Complex.exp (-G z)
    have hf : Differentiable ℂ f := (hG.neg).cexp
    have hfront : ∀ z ∈ frontier (Metric.ball c₀ r₀), ‖f z‖ ≤ Real.exp (-B) := by
      intro z hz
      rw [frontier_ball c₀ hr₀_pos.ne'] at hz
      have hGz : B ≤ (G z).re := hB z hz
      simp only [f, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
      linarith
    have hwcl : w ∈ closure (Metric.ball c₀ r₀) := by
      rwa [closure_ball c₀ hr₀_pos.ne']
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball) (hf.diffContOnCl) hfront hwcl
    simp only [f, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp] at hle
    linarith

private lemma differentiable_betaInt (a m : ℕ) :
    Differentiable ℂ (fun w : ℂ =>
      intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (1 - (t : ℂ) * w) ^ m)
        0 1 MeasureTheory.volume) := by
  have hfun : (fun w : ℂ =>
      intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (1 - (t : ℂ) * w) ^ m)
        0 1 MeasureTheory.volume) =
      fun w : ℂ => Finset.sum (Finset.range (m + 1)) (fun j =>
        (Nat.choose m j : ℂ) * (-1 : ℂ) ^ j *
          intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (t : ℂ) ^ j)
            0 1 MeasureTheory.volume * w ^ j) := by
    funext w
    have hint : (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (1 - (t : ℂ) * w) ^ m) =
        fun t : ℝ => Finset.sum (Finset.range (m + 1)) (fun j =>
          ((Nat.choose m j : ℂ) * (-1 : ℂ) ^ j * w ^ j) *
            (((1 - t : ℝ) : ℂ) ^ a * (t : ℂ) ^ j)) := by
      funext t
      have hsub : 1 - (t : ℂ) * w = (-((t : ℂ) * w)) + 1 := by ring
      rw [hsub, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hint, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro j _
      have hcont : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ a * (t : ℂ) ^ j) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow a).mul
          (Complex.continuous_ofReal.pow j)
      exact (hcont.const_mul _).intervalIntegrable 0 1
  rw [hfun]
  refine Differentiable.fun_sum (fun j _ => ?_)
  exact (differentiable_id.pow j).const_mul _

end Conjunct2Helpers

section Subclaim2a

private lemma inv_mem_closedBall_half (z : ℂ) (hz : 1 ≤ z.re) :
    z⁻¹ ∈ Metric.closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    linarith
  have hnorm_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hre : (z⁻¹).re = z.re / Complex.normSq z := by
    simp [Complex.inv_re, Complex.normSq_apply]
  have hnorm : ‖z⁻¹‖ ^ 2 = 1 / Complex.normSq z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_inv, one_div]
  refine complex_mem_closedBall_real_radius z⁻¹ (1 / 2) (by norm_num) ?_
  rw [hnorm, hre]
  have h1 : 2 * (1 / 2 : ℝ) * (z.re / Complex.normSq z) = z.re / Complex.normSq z := by ring
  rw [h1]
  exact div_le_div_of_nonneg_right hz hnorm_pos.le

private noncomputable def g2a (m : ℕ) (w : ℂ) : ℂ :=
  ((m + 2 : ℕ) : ℂ) *
    intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) * (1 - (t : ℂ) * w) ^ m)
      0 1 MeasureTheory.volume

private lemma g2a_differentiable (m : ℕ) : Differentiable ℂ (g2a m) := by
  have h : g2a m = fun w : ℂ => ((m + 2 : ℕ) : ℂ) *
      intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ 1 * (1 - (t : ℂ) * w) ^ m)
        0 1 MeasureTheory.volume := by
    funext w
    simp [g2a]
  rw [h]
  exact (differentiable_betaInt 1 m).const_mul _

private lemma g2a_mul_eq (m : ℕ) (w : ℂ) :
    ((m + 1 : ℕ) : ℂ) * w ^ 2 * g2a m w =
      ((m + 2 : ℕ) : ℂ) * w - 1 + (1 - w) ^ (m + 2) := by
  let G₀ : ℝ → ℂ := fun t =>
    (1 - w * (t : ℂ)) ^ (m + 1) *
      ((1 - ((m + 2 : ℕ) : ℂ) * w) + ((m + 1 : ℕ) : ℂ) * w * (t : ℂ))
  let dG₀ : ℝ → ℂ := fun t =>
    ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * w ^ 2 *
      (((1 - t : ℝ) : ℂ) * (1 - (t : ℂ) * w) ^ m)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G₀ (dG₀ t) t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ => (1 - w * (s : ℂ)) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - w * (t : ℂ)) ^ m * (-w)) t :=
      (hasDerivAt_one_sub_w_mul_t w t).pow (m + 1)
    have hlin : HasDerivAt (fun s : ℝ =>
        (1 - ((m + 2 : ℕ) : ℂ) * w) + ((m + 1 : ℕ) : ℂ) * w * (s : ℂ))
        (((m + 1 : ℕ) : ℂ) * w) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((m + 1 : ℕ) : ℂ) * w * (s : ℂ))
          (((m + 1 : ℕ) : ℂ) * w) t := by
        convert (hasDerivAt_ofReal_complex t).const_mul (((m + 1 : ℕ) : ℂ) * w) using 1
        ring
      convert (hasDerivAt_const t (1 - ((m + 2 : ℕ) : ℂ) * w)).add h1 using 1
      ring
    have hmul := hpow.mul hlin
    convert hmul using 1
    dsimp [dG₀]
    rw [pow_succ']
    push_cast
    ring
  have hcont : Continuous dG₀ := by
    refine Continuous.const_mul ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow m)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hG1 : G₀ 1 = (1 - w) ^ (m + 2) := by
    dsimp [G₀]
    rw [pow_succ']
    push_cast
    ring
  have hG0 : G₀ 0 = 1 - ((m + 2 : ℕ) : ℂ) * w := by
    simp [G₀]
  rw [hG1, hG0] at hint
  have hint2 : intervalIntegral dG₀ 0 1 MeasureTheory.volume =
      ((m + 1 : ℕ) : ℂ) * w ^ 2 * g2a m w := by
    dsimp [dG₀, g2a]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hint2] at hint
  rw [hint]
  ring

private lemma g2a_re_ge_one_sphere (m : ℕ) (hm : 1 ≤ m) (w : ℂ)
    (hw : w ∈ Metric.sphere ((1 / 2 : ℝ) : ℂ) (1 / 2)) : 1 ≤ (g2a m w).re := by
  by_cases hw0 : w = 0
  · subst hw0
    have hfun : (fun t : ℝ => ((1 - t : ℝ) : ℂ) * (1 - (t : ℂ) * 0) ^ m) =
        fun t : ℝ => (((1 - t) ^ 1 : ℝ) : ℂ) := by
      funext t
      simp
    have hg0 : g2a m 0 = ((m + 2 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      dsimp [g2a]
      rw [hfun, intervalIntegral.integral_ofReal, integral_one_sub_pow_real 1]
      norm_num
    rw [hg0]
    have hre : (((m + 2 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ)).re = ((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      have hcomm : ((m + 2 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          (((m + 2 : ℕ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by norm_cast
      rw [hcomm, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  · have hmul := g2a_mul_eq m w
    have hnorm_w : Complex.normSq w = w.re := by
      rw [Metric.mem_sphere, Complex.dist_eq] at hw
      have hsq : ‖w - ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hw]
      rw [← Complex.normSq_eq_norm_sq] at hsq
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hsq
      rw [Complex.normSq_apply]
      linarith
    let u : ℂ := w⁻¹
    have hu_re : u.re = 1 := by
      dsimp [u]
      rw [Complex.inv_re, hnorm_w]
      have hre_pos : w.re ≠ 0 := by
        intro h
        rw [h] at hnorm_w
        exact hw0 (Complex.normSq_eq_zero.mp hnorm_w)
      exact div_self hre_pos
    let y : ℝ := u.im
    have hu_eq : u = 1 + (y : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hu_re]
      · simp [y]
    have h1w : 1 - w = (y : ℂ) * Complex.I * w := by
      have huw : u * w = 1 := inv_mul_cancel₀ hw0
      have hsub : (u - 1) * w = 1 - w := by
        rw [sub_mul, huw, one_mul]
      rw [← hsub, hu_eq]
      ring
    have h1w_pow : (1 - w) ^ (m + 2) = -((y ^ 2 : ℝ) : ℂ) * w ^ 2 * (1 - w) ^ m := by
      rw [show m + 2 = 2 + m by omega, pow_add]
      conv_lhs => arg 1; rw [h1w]
      push_cast
      calc ((y : ℂ) * Complex.I * w) ^ 2 * (1 - w) ^ m
          = (y : ℂ) ^ 2 * (Complex.I ^ 2) * w ^ 2 * (1 - w) ^ m := by ring
        _ = -((y : ℂ) ^ 2) * w ^ 2 * (1 - w) ^ m := by rw [Complex.I_sq]; ring
    have hg : g2a m w =
        (((m + 2 : ℕ) : ℂ) * u - u ^ 2 - ((y ^ 2 : ℝ) : ℂ) * (1 - w) ^ m) / ((m + 1 : ℕ) : ℂ) := by
      have hm1_c : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [eq_div_iff hm1_c]
      have hstep : (g2a m w * ((m + 1 : ℕ) : ℂ)) * w ^ 2 =
          (((m + 2 : ℕ) : ℂ) * u - u ^ 2 - ((y ^ 2 : ℝ) : ℂ) * (1 - w) ^ m) * w ^ 2 := by
        calc (g2a m w * ((m + 1 : ℕ) : ℂ)) * w ^ 2
            = ((m + 1 : ℕ) : ℂ) * w ^ 2 * g2a m w := by ring
          _ = ((m + 2 : ℕ) : ℂ) * w - 1 + (1 - w) ^ (m + 2) := hmul
          _ = ((m + 2 : ℕ) : ℂ) * w - 1 - ((y ^ 2 : ℝ) : ℂ) * w ^ 2 * (1 - w) ^ m := by
              rw [h1w_pow]; ring
          _ = (((m + 2 : ℕ) : ℂ) * u - u ^ 2 - ((y ^ 2 : ℝ) : ℂ) * (1 - w) ^ m) * w ^ 2 := by
              have huw : u * w = 1 := inv_mul_cancel₀ hw0
              have huw2 : u ^ 2 * w ^ 2 = 1 := by
                calc u ^ 2 * w ^ 2 = (u * w) ^ 2 := by ring
                  _ = 1 := by rw [huw, one_pow]
              calc ((m + 2 : ℕ) : ℂ) * w - 1 - ((y ^ 2 : ℝ) : ℂ) * w ^ 2 * (1 - w) ^ m
                  = ((m + 2 : ℕ) : ℂ) * ((u * w) * w) - u ^ 2 * w ^ 2 -
                      ((y ^ 2 : ℝ) : ℂ) * w ^ 2 * (1 - w) ^ m := by rw [huw, huw2, one_mul]
                _ = (((m + 2 : ℕ) : ℂ) * u - u ^ 2 - ((y ^ 2 : ℝ) : ℂ) * (1 - w) ^ m) * w ^ 2 := by
                    ring
      exact mul_right_cancel₀ (pow_ne_zero 2 hw0) hstep
    have hre_g : (g2a m w).re =
        1 + (y ^ 2 / ((m + 1 : ℕ) : ℝ)) * (1 - ((1 - w) ^ m).re) := by
      rw [hg]
      have hdiv : ∀ z : ℂ, (z / ((m + 1 : ℕ) : ℂ)).re = z.re / ((m + 1 : ℕ) : ℝ) := by
        intro z
        have h : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
        rw [h, Complex.div_ofReal_re]
      rw [hdiv]
      have hnum : (((m + 2 : ℕ) : ℂ) * u - u ^ 2 - ((y ^ 2 : ℝ) : ℂ) * (1 - w) ^ m).re =
          ((m + 1 : ℕ) : ℝ) + y ^ 2 * (1 - ((1 - w) ^ m).re) := by
        rw [hu_eq]
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add]
        rw [sq]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        push_cast
        ring
      rw [hnum]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1]
    have hnorm_1w : ‖1 - w‖ ≤ 1 := by
      rw [Metric.mem_sphere, Complex.dist_eq] at hw
      calc ‖1 - w‖ = ‖((1 / 2 : ℝ) : ℂ) + (((1 / 2 : ℝ) : ℂ) - w)‖ := by
            congr 1; push_cast; ring
        _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ) - w‖ := norm_add_le _ _
        _ = 1 / 2 + ‖w - ((1 / 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
        _ = 1 := by rw [hw]; norm_num
    have hpow_re : ((1 - w) ^ m).re ≤ 1 := by
      calc ((1 - w) ^ m).re ≤ ‖(1 - w) ^ m‖ := Complex.re_le_norm _
        _ = ‖1 - w‖ ^ m := norm_pow _ _
        _ ≤ 1 ^ m := pow_le_pow_left₀ (norm_nonneg _) hnorm_1w m
        _ = 1 := one_pow m
    rw [hre_g]
    have hprod_nonneg : 0 ≤ (y ^ 2 / ((m + 1 : ℕ) : ℝ)) * (1 - ((1 - w) ^ m).re) :=
      mul_nonneg (div_nonneg (sq_nonneg y) (by positivity)) (sub_nonneg.mpr hpow_re)
    linarith

private lemma subclaim2a (n : ℕ) (hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0)
    (k : Fin n) (hk : ∀ j : Fin n, 1 ≤ (ζ j / ζ k).re) :
    1 ≤ (((n + 1 : ℕ) : ℂ) * intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
      0 1 MeasureTheory.volume).re := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hprod : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin 1 => 1 - (t : ℂ) * (ζ k / ζ j))) =
        fun t : ℝ => (((1 - t : ℝ) : ℂ)) := by
      funext t
      have hjk : ∀ j : Fin 1, j = k := fun j => Subsingleton.elim j k
      simp [hjk 0, div_self (hζ k)]
    rw [hprod, intervalIntegral.integral_ofReal]
    have hint1 : intervalIntegral (fun t : ℝ => 1 - t) 0 1 MeasureTheory.volume = 1 / 2 := by
      simpa using integral_one_sub_pow_real 1
    rw [hint1]
    norm_num
  · let m : ℕ := n - 1
    have hm : 1 ≤ m := by omega
    have hnm : n = m + 1 := by omega
    let S : Finset (Fin n) := Finset.univ.erase k
    have hScard : S.card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    let e : Fin m ≃ S := (Finset.equivFinOfCardEq hScard).symm
    let w : Fin m → ℂ := fun i => ζ k / ζ (e i).1
    have hw_ball : ∀ i : Fin m, w i ∈ Metric.closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2) := by
      intro i
      have hwinv : w i = (ζ (e i).1 / ζ k)⁻¹ := by simp [w]
      rw [hwinv]
      exact inv_mem_closedBall_half _ (hk (e i).1)
    have hprod_eq : ∀ t : ℝ,
        Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) =
          ((1 - t : ℝ) : ℂ) ^ 1 * Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * w i) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j))
        (Finset.mem_univ k)]
      have hdiag : 1 - (t : ℂ) * (ζ k / ζ k) = ((1 - t : ℝ) : ℂ) ^ 1 := by
        rw [div_self (hζ k), mul_one, pow_one]
        push_cast
        ring
      rw [hdiag]
      congr 1
      have hsub := Finset.prod_coe_sort S (fun j => 1 - (t : ℂ) * (ζ k / ζ j))
      rw [← hsub]
      exact (Equiv.prod_comp e (fun j : S => 1 - (t : ℂ) * (ζ k / ζ j.1))).symm
    obtain ⟨w₀, hw₀, hcol⟩ :=
      collapse_integral 1 m hm ((1 / 2 : ℝ) : ℂ) (1 / 2) (by norm_num) w hw_ball
    have hfull : ((n + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
        0 1 MeasureTheory.volume = g2a m w₀ := by
      have hfun : (fun t : ℝ =>
          Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j))) =
          fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ 1 *
            Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * w i) := by
        funext t; exact hprod_eq t
      rw [hfun, hcol]
      simp only [g2a, hnm, pow_one]
    rw [hfull]
    exact re_ge_on_closedBall_of_sphere ((1 / 2 : ℝ) : ℂ) (1 / 2) (by norm_num)
      (g2a m) (g2a_differentiable m) 1 (g2a_re_ge_one_sphere m hm) w₀ hw₀

end Subclaim2a

section Subclaim2b

private lemma multiset_star_prod_nonneg :
    ∀ (N : ℕ) (M : Multiset ℂ), M.card = N → M.map star = M → (∀ w ∈ M, ‖w‖ ≤ 1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (M.map (fun w => 1 - (t : ℂ) * w)).prod.im = 0 ∧
        (1 - t) ^ M.card ≤ (M.map (fun w => 1 - (t : ℂ) * w)).prod.re := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro M hcard hsym hnorm t ht
    rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · obtain ⟨w, hwM⟩ := Multiset.exists_mem_of_ne_zero hM0
      by_cases hwim : w.im = 0
      · have hstar_w : star w = w := by
          apply Complex.ext
          · simp
          · simp [hwim]
        let M' := M.erase w
        have hcons : w ::ₘ M' = M := Multiset.cons_erase hwM
        have hsym' : M'.map star = M' := by
          have h1 : (w ::ₘ M').map star = w ::ₘ M' := by rw [hcons]; exact hsym
          rw [Multiset.map_cons, hstar_w] at h1
          exact (Multiset.cons_inj_right w).mp h1
        have hcard' : M'.card + 1 = N := by
          rw [← hcard, ← hcons, Multiset.card_cons]
        have hnorm' : ∀ u ∈ M', ‖u‖ ≤ 1 := fun u hu => hnorm u (hcons ▸ Multiset.mem_cons_of_mem hu)
        obtain ⟨him', hre'⟩ := ih M'.card (by omega) M' rfl hsym' hnorm' t ht
        have hprod : (M.map (fun u => 1 - (t : ℂ) * u)).prod =
            (1 - (t : ℂ) * w) * (M'.map (fun u => 1 - (t : ℂ) * u)).prod := by
          rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
        rw [hprod]
        have hfac_im : (1 - (t : ℂ) * w).im = 0 := by
          simp [hwim]
        have hfac_re : (1 - (t : ℂ) * w).re = 1 - t * w.re := by
          simp [hwim]
        have hwre_le : w.re ≤ 1 := (Complex.re_le_norm w).trans (hnorm w hwM)
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hfac_ge : 1 - t ≤ (1 - (t : ℂ) * w).re := by
          rw [hfac_re]
          nlinarith
        constructor
        · simp [Complex.mul_im, hfac_im, him']
        · rw [← hcons, Multiset.card_cons, pow_succ']
          simp only [Complex.mul_re, hfac_im, him', mul_zero, sub_zero]
          exact mul_le_mul hfac_ge hre' (pow_nonneg h1t_nonneg _) (le_trans h1t_nonneg hfac_ge)
      · have hstar_ne : star w ≠ w := by
          intro h
          have him := congrArg Complex.im h
          simp only [Complex.star_def, Complex.conj_im] at him
          exact hwim (by linarith)
        have hstarM : star w ∈ M := by
          rw [← hsym]
          exact Multiset.mem_map_of_mem star hwM
        let M₁ := M.erase w
        have hcons1 : w ::ₘ M₁ = M := Multiset.cons_erase hwM
        have hstarM₁ : star w ∈ M₁ := (Multiset.mem_erase_of_ne hstar_ne).mpr hstarM
        let M' := M₁.erase (star w)
        have hcons2 : star w ::ₘ M' = M₁ := Multiset.cons_erase hstarM₁
        have hcons : w ::ₘ star w ::ₘ M' = M := by rw [hcons2, hcons1]
        have hsym' : M'.map star = M' := by
          have h1 : (w ::ₘ star w ::ₘ M').map star = w ::ₘ star w ::ₘ M' := by
            rw [hcons]; exact hsym
          rw [Multiset.map_cons, Multiset.map_cons, star_star, Multiset.cons_swap] at h1
          exact (Multiset.cons_inj_right (star w)).mp ((Multiset.cons_inj_right w).mp h1)
        have hcard' : M'.card + 2 = N := by
          rw [← hcard, ← hcons, Multiset.card_cons, Multiset.card_cons]
        have hnorm' : ∀ u ∈ M', ‖u‖ ≤ 1 := fun u hu =>
          hnorm u (hcons ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu))
        obtain ⟨him', hre'⟩ := ih M'.card (by omega) M' rfl hsym' hnorm' t ht
        have hprod : (M.map (fun u => 1 - (t : ℂ) * u)).prod =
            ((1 - (t : ℂ) * w) * (1 - (t : ℂ) * star w)) *
              (M'.map (fun u => 1 - (t : ℂ) * u)).prod := by
          rw [← hcons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            mul_assoc]
        rw [hprod]
        have hpair : (1 - (t : ℂ) * w) * (1 - (t : ℂ) * star w) =
            ((‖1 - (t : ℂ) * w‖ ^ 2 : ℝ) : ℂ) := by
          have hstar_fac : (starRingEnd ℂ) (1 - (t : ℂ) * w) = 1 - (t : ℂ) * star w := by simp
          rw [← hstar_fac, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hpair]
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hnorm_tw : ‖(t : ℂ) * w‖ ≤ t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
          exact mul_le_of_le_one_right ht0 (hnorm w hwM)
        have h1t_le : 1 - t ≤ ‖1 - (t : ℂ) * w‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
          rw [norm_one] at htri
          linarith
        have hsq_le : (1 - t) ^ 2 ≤ ‖1 - (t : ℂ) * w‖ ^ 2 :=
          pow_le_pow_left₀ h1t_nonneg h1t_le 2
        constructor
        · rw [Complex.mul_im, Complex.ofReal_im, him', zero_mul, mul_zero, add_zero]
        · rw [← hcons, Multiset.card_cons, Multiset.card_cons, show M'.card + 1 + 1 = M'.card + 2 by omega,
            pow_add]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [mul_comm ((1 - t) ^ M'.card) ((1 - t) ^ 2)]
          exact mul_le_mul hsq_le hre' (pow_nonneg h1t_nonneg _) (sq_nonneg _)

private lemma subclaim2b (n : ℕ) (hn : 1 ≤ n) (ζ : Fin n → ℂ) (_hζ : ∀ j : Fin n, ζ j ≠ 0)
    (k : Fin n) (hk : ∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖)
    (hsym : Finset.univ.val.map (fun j : Fin n => star (ζ j / ζ k)) =
      Finset.univ.val.map (fun j : Fin n => ζ j / ζ k)) :
    let v : ℂ := ((n + 1 : ℕ) : ℂ) * intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
      0 1 MeasureTheory.volume;
    v.im = 0 ∧ 1 ≤ v.re := by
  intro v
  let M₀ : Multiset ℂ := Finset.univ.val.map (fun j : Fin n => ζ j / ζ k)
  let M : Multiset ℂ := Finset.univ.val.map (fun j : Fin n => ζ k / ζ j)
  have hM₀_sym : M₀.map star = M₀ := by
    dsimp [M₀]
    rw [Multiset.map_map]
    exact hsym
  have hM_eq : M = M₀.map Inv.inv := by
    dsimp [M, M₀]
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl (fun j _ => ?_)
    simp
  have hM_sym : M.map star = M := by
    rw [hM_eq, Multiset.map_map]
    have h1 : M₀.map (star ∘ Inv.inv) = M₀.map (Inv.inv ∘ star) := by
      refine Multiset.map_congr rfl (fun z _ => by simp)
    rw [h1, ← Multiset.map_map, hM₀_sym]
  have hM_card : M.card = n := by
    simp [M]
  have hM_norm : ∀ w ∈ M, ‖w‖ ≤ 1 := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hw
    rw [norm_div]
    exact div_le_one_of_le₀ (hk j) (norm_nonneg _)
  have hprod_eq : ∀ t : ℝ,
      Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) =
        (M.map (fun w => 1 - (t : ℂ) * w)).prod := by
    intro t
    rw [Finset.prod_eq_multiset_prod]
    dsimp [M]
    rw [Multiset.map_map]
    rfl
  let f : ℝ → ℂ := fun t => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j))
  have hf_cont : Continuous f := by
    refine continuous_finsetProd _ (fun j _ => ?_)
    exact continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hf_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).im = 0 := by
    intro t ht
    dsimp only [f]
    rw [hprod_eq t]
    exact (multiset_star_prod_nonneg n M hM_card hM_sym hM_norm t ht).1
  have hf_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ^ n ≤ (f t).re := by
    intro t ht
    dsimp only [f]
    rw [hprod_eq t, ← hM_card]
    exact (multiset_star_prod_nonneg n M hM_card hM_sym hM_norm t ht).2
  have him_zero : (intervalIntegral f 0 1 MeasureTheory.volume).im = 0 := by
    have hcomm : Complex.imCLM (intervalIntegral f 0 1 MeasureTheory.volume) =
        intervalIntegral (fun t => Complex.imCLM (f t)) 0 1 MeasureTheory.volume :=
      (Complex.imCLM.intervalIntegral_comp_comm hf_int).symm
    change Complex.imCLM (intervalIntegral f 0 1 MeasureTheory.volume) = 0
    rw [hcomm]
    have hcongr : Set.EqOn (fun t => Complex.imCLM (f t)) (fun _ => (0 : ℝ)) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hf_im t ht
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hre_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ (intervalIntegral f 0 1 MeasureTheory.volume).re := by
    have hcomm : Complex.reCLM (intervalIntegral f 0 1 MeasureTheory.volume) =
        intervalIntegral (fun t => Complex.reCLM (f t)) 0 1 MeasureTheory.volume :=
      (Complex.reCLM.intervalIntegral_comp_comm hf_int).symm
    change 1 / ((n + 1 : ℕ) : ℝ) ≤ Complex.reCLM (intervalIntegral f 0 1 MeasureTheory.volume)
    rw [hcomm, ← integral_one_sub_pow_real n]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 1)
      ((Complex.continuous_re.comp hf_cont).intervalIntegrable 0 1) hf_re
  constructor
  · change (((n + 1 : ℕ) : ℂ) * intervalIntegral f 0 1 MeasureTheory.volume).im = 0
    simp [him_zero]
  · change 1 ≤ (((n + 1 : ℕ) : ℂ) * intervalIntegral f 0 1 MeasureTheory.volume).re
    have hv_re : (((n + 1 : ℕ) : ℂ) * intervalIntegral f 0 1 MeasureTheory.volume).re =
        ((n + 1 : ℕ) : ℝ) * (intervalIntegral f 0 1 MeasureTheory.volume).re := by
      simp
    rw [hv_re]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (1 : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by field_simp [hpos.ne']
      _ ≤ ((n + 1 : ℕ) : ℝ) * (intervalIntegral f 0 1 MeasureTheory.volume).re :=
          mul_le_mul_of_nonneg_left hre_ge hpos.le

end Subclaim2b

section Subclaim2c

private noncomputable def B_int (b : ℕ) (w : ℂ) : ℂ :=
  ((2 * b + 2 : ℕ) : ℂ) *
    intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w) ^ (b + 1))
      0 1 MeasureTheory.volume

private lemma B_int_differentiable (b : ℕ) : Differentiable ℂ (B_int b) :=
  (differentiable_betaInt b (b + 1)).const_mul _

private lemma J_differentiable (b : ℕ) : Differentiable ℂ (J b) := by
  have h : J b = fun w : ℂ =>
      intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w) ^ b)
        0 1 MeasureTheory.volume := by
    funext w
    simp only [J, mul_comm w]
  rw [h]
  exact differentiable_betaInt b b

private lemma B_int_eq (b : ℕ) (w : ℂ) :
    B_int b w = 1 + ((b + 1 : ℕ) : ℂ) * (1 - w) * J b w := by
  let q : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (1 - w * (t : ℂ))
  let U : ℝ → ℂ := fun t => -(q t) ^ (b + 1)
  let dU : ℝ → ℂ := fun t =>
    ((2 * b + 2 : ℕ) : ℂ) * (((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w) ^ (b + 1)) -
      ((b + 1 : ℕ) : ℂ) * (1 - w) * (((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt U (dU t) t := by
    intro t _
    have h1 := ((hasDerivAt_q w t).pow (b + 1)).neg
    convert h1 using 1
    dsimp [dU, q]
    rw [mul_pow, pow_succ' (1 - (t : ℂ) * w) b]
    push_cast
    ring
  have hcont1 : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w) ^ (b + 1)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow b).mul
      ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow (b + 1))
  have hcont2 : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow b).mul
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow b)
  have hcont : Continuous dU :=
    (hcont1.const_mul _).sub (hcont2.const_mul _)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hU1 : U 1 = 0 := by
    simp [U, q]
  have hU0 : U 0 = -1 := by
    simp [U, q]
  rw [hU1, hU0, zero_sub, neg_neg] at hint
  have hsplit : intervalIntegral dU 0 1 MeasureTheory.volume =
      B_int b w - ((b + 1 : ℕ) : ℂ) * (1 - w) * J b w := by
    dsimp [dU]
    rw [intervalIntegral.integral_sub ((hcont1.const_mul _).intervalIntegrable 0 1)
      ((hcont2.const_mul _).intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit] at hint
  exact eq_add_of_sub_eq hint

private lemma one_sub_mul_J_re_nonneg (b : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    0 ≤ ((1 - w) * J b w).re := by
  induction b with
  | zero =>
    rw [J_zero, mul_one]
    have hre : w.re ≤ 1 := by
      calc w.re ≤ ‖w‖ := Complex.re_le_norm w
        _ = 1 := hw
    simpa using sub_nonneg.mpr hre
  | succ b ih =>
    have hrec := J_succ_recurrence (b + 1) (by omega) w hw
    rw [Nat.add_sub_cancel] at hrec
    have hmul := congrArg (fun z => (1 - w) * z) hrec
    have hre := congrArg Complex.re hmul
    have hpair_re : ((1 - w) * (1 + star w)).re = 0 := by
      have h1 : (1 - w) * (1 + star w) = star w - w := by
        calc (1 - w) * (1 + star w) = 1 - w + star w - w * star w := by ring
          _ = 1 - w + star w - 1 := by rw [mul_star_eq_one w hw]
          _ = star w - w := by ring
      rw [h1]
      simp
    have hpos : (0 : ℝ) < 2 * ((2 * (b + 1) + 1 : ℕ) : ℝ) := by positivity
    have hre_lhs : ((1 - w) * (2 * ((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w)).re =
        (2 * ((2 * (b + 1) + 1 : ℕ) : ℝ)) * ((1 - w) * J (b + 1) w).re := by
      have hcomm : (1 - w) * (2 * ((2 * (b + 1) + 1 : ℕ) : ℂ) * J (b + 1) w) =
          ((2 * ((2 * (b + 1) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((1 - w) * J (b + 1) w) := by
        push_cast; ring
      rw [hcomm, Complex.re_ofReal_mul]
    have hre_rhs : ((1 - w) * ((1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) *
        ((b + 1 : ℕ) : ℂ) * J b w)).re =
        ((1 - w) * (1 + star w)).re +
          (‖(1 : ℂ) - w‖ ^ 2 * ((b + 1 : ℕ) : ℝ)) * ((1 - w) * J b w).re := by
      have hcomm : (1 - w) * ((1 + star w) + ((‖(1 : ℂ) - w‖ ^ 2 : ℝ) : ℂ) *
          ((b + 1 : ℕ) : ℂ) * J b w) =
          (1 - w) * (1 + star w) +
            (((‖(1 : ℂ) - w‖ ^ 2 * ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * ((1 - w) * J b w) := by
        push_cast; ring
      rw [hcomm, Complex.add_re, Complex.re_ofReal_mul]
    rw [hre_lhs, hre_rhs, hpair_re, zero_add] at hre
    have hrhs_nonneg : 0 ≤ (‖(1 : ℂ) - w‖ ^ 2 * ((b + 1 : ℕ) : ℝ)) * ((1 - w) * J b w).re :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) ih
    nlinarith

private lemma B_int_re_ge_one_closedBall (b : ℕ) (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    1 ≤ (B_int b w).re := by
  refine re_ge_on_closedBall_of_sphere (0 : ℂ) 1 (by norm_num) (B_int b)
    (B_int_differentiable b) 1 ?_ w hw
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [B_int_eq]
  have h1 : (1 + ((b + 1 : ℕ) : ℂ) * (1 - z) * J b z).re =
      1 + ((b + 1 : ℕ) : ℝ) * ((1 - z) * J b z).re := by
    have hcomm : 1 + ((b + 1 : ℕ) : ℂ) * (1 - z) * J b z =
        1 + (((b + 1 : ℕ) : ℝ) : ℂ) * ((1 - z) * J b z) := by
      push_cast; ring
    rw [hcomm, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  rw [h1]
  have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ))
    (one_sub_mul_J_re_nonneg b z hz)
  linarith

private lemma J_re_ge_one_closedBall (b : ℕ) (hb : 1 ≤ b) (w : ℂ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    1 ≤ (((2 * b + 1 : ℕ) : ℂ) * J b w).re := by
  refine re_ge_on_closedBall_of_sphere (0 : ℂ) 1 (by norm_num)
    (fun z => ((2 * b + 1 : ℕ) : ℂ) * J b z) ((J_differentiable b).const_mul _) 1 ?_ w hw
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hz_exp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  have h3 := conjunct3 b (Complex.arg z) hb
  dsimp only at h3
  rw [hz_exp] at h3
  have hJ : (((2 * b + 1 : ℕ) : ℂ) * J b z).re =
      (((2 * b + 1 : ℕ) : ℂ) * intervalIntegral
        (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - z * (t : ℂ)) ^ b)
        0 1 MeasureTheory.volume).re := rfl
  rw [hJ, h3]
  have hpref : 0 ≤ 1 / (2 * (Nat.choose (2 * b) b : ℝ)) := by positivity
  have hsum : 0 ≤ Finset.sum (Finset.Icc 1 b) (fun m =>
      ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) * ‖(1 : ℂ) - z‖ ^ (2 * m)) := by
    refine Finset.sum_nonneg (fun m _ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)
  linarith [mul_nonneg hpref hsum]

private lemma subclaim2c (n : ℕ) (hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0)
    (k : Fin n) (hk : ∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖)
    (hcard : n ≤ 2 * ((Finset.univ.filter (fun j : Fin n => ζ j = ζ k)).card) + 1) :
    1 ≤ (((n + 1 : ℕ) : ℂ) * intervalIntegral
      (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
      0 1 MeasureTheory.volume).re := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hprod : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin 1 => 1 - (t : ℂ) * (ζ k / ζ j))) =
        fun t : ℝ => (((1 - t : ℝ) : ℂ)) := by
      funext t
      have hjk : ∀ j : Fin 1, j = k := fun j => Subsingleton.elim j k
      simp [hjk 0, div_self (hζ k)]
    rw [hprod, intervalIntegral.integral_ofReal]
    have hint1 : intervalIntegral (fun t : ℝ => 1 - t) 0 1 MeasureTheory.volume = 1 / 2 := by
      simpa using integral_one_sub_pow_real 1
    rw [hint1]
    norm_num
  · let E : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ζ j = ζ k)
    let b : ℕ := n / 2
    have hb : 1 ≤ b := by omega
    have hbE : b ≤ E.card := by
      dsimp only [E, b]
      omega
    obtain ⟨S₀, hS₀E, hS₀card⟩ := Finset.exists_subset_card_eq hbE
    let R : Finset (Fin n) := Finset.univ \ S₀
    let m : ℕ := n - b
    have hm : 1 ≤ m := by omega
    have hRcard : R.card = m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin,
        hS₀card]
    let e : Fin m ≃ R := (Finset.equivFinOfCardEq hRcard).symm
    let w : Fin m → ℂ := fun i => ζ k / ζ (e i).1
    have hw_ball : ∀ i : Fin m, w i ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right, norm_div]
      exact div_le_one_of_le₀ (hk (e i).1) (norm_nonneg _)
    have hprod_eq : ∀ t : ℝ,
        Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) =
          ((1 - t : ℝ) : ℂ) ^ b * Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * w i) := by
      intro t
      rw [← Finset.prod_sdiff (Finset.subset_univ S₀), mul_comm]
      have hS₀prod : Finset.prod S₀ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) =
          ((1 - t : ℝ) : ℂ) ^ b := by
        have hcongr : ∀ j ∈ S₀, 1 - (t : ℂ) * (ζ k / ζ j) = ((1 - t : ℝ) : ℂ) := by
          intro j hj
          have hjeq : ζ j = ζ k := (Finset.mem_filter.mp (hS₀E hj)).2
          rw [hjeq, div_self (hζ k), mul_one]
          push_cast; ring
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hS₀card]
      rw [hS₀prod]
      congr 1
      change Finset.prod R (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)) = _
      rw [← Finset.prod_coe_sort R (fun j => 1 - (t : ℂ) * (ζ k / ζ j))]
      exact (Equiv.prod_comp e (fun j : R => 1 - (t : ℂ) * (ζ k / ζ j.1))).symm
    obtain ⟨w₀, hw₀, hcol⟩ :=
      collapse_integral b m hm (0 : ℂ) 1 (by norm_num) w hw_ball
    have hfull : intervalIntegral
        (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j)))
        0 1 MeasureTheory.volume =
        intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w₀) ^ m)
          0 1 MeasureTheory.volume := by
      have hfun : (fun t : ℝ =>
          Finset.prod Finset.univ (fun j : Fin n => 1 - (t : ℂ) * (ζ k / ζ j))) =
          fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b *
            Finset.prod Finset.univ (fun i : Fin m => 1 - (t : ℂ) * w i) := by
        funext t; exact hprod_eq t
      rw [hfun, hcol]
    rw [hfull]
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hb_r : b = r := by omega
      have hm_b : m = b := by omega
      have hn_b : n + 1 = 2 * b + 1 := by omega
      rw [hm_b, hn_b]
      have hJ : intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - (t : ℂ) * w₀) ^ b)
          0 1 MeasureTheory.volume = J b w₀ := by
        simp only [J, mul_comm w₀]
      rw [hJ]
      exact J_re_ge_one_closedBall b hb w₀ hw₀
    · have hb_r : b = r := by omega
      have hm_b : m = b + 1 := by omega
      have hn_b : n + 1 = 2 * b + 2 := by omega
      rw [hm_b, hn_b]
      exact B_int_re_ge_one_closedBall b w₀ hw₀

end Subclaim2c

section Conjunct2

private lemma conjunct2 :
    ∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → (∀ j : Fin n, ζ j ≠ 0) →
      let P' : Polynomial ℂ :=
        Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X);
      let P : Polynomial ℂ :=
        Finset.sum (Finset.range (n + 1)) (fun m =>
          Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1));
      let v : Fin n → ℂ := fun k => ((n + 1 : ℕ) : ℂ) * P.eval (ζ k) / ζ k;
      (∀ k : Fin n, (∀ j : Fin n, 1 ≤ (ζ j / ζ k).re) → 1 ≤ (v k).re) ∧
      (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) →
        (Finset.univ.val.map (fun j : Fin n => star (ζ j / ζ k)) =
          Finset.univ.val.map (fun j : Fin n => ζ j / ζ k)) →
        (v k).im = 0 ∧ 1 ≤ (v k).re) ∧
      (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) →
        n ≤ 2 * ((Finset.univ.filter (fun j : Fin n => ζ j = ζ k)).card) + 1 →
        1 ≤ (v k).re) := by
  intro n ζ hn hζ
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [v_eq_integral n hn ζ hζ k]
    exact subclaim2a n hn ζ hζ k hk
  · intro k hk hsym
    rw [v_eq_integral n hn ζ hζ k]
    exact subclaim2b n hn ζ hζ k hk hsym
  · intro k hk hcard
    rw [v_eq_integral n hn ζ hζ k]
    exact subclaim2c n hn ζ hζ k hk hcard

end Conjunct2

lemma main_proof :
    (∀ (n : ℕ) (c : Fin (n + 1) → ℂ), 1 ≤ n → let F : (Fin n → ℂ) → ℂ := fun z => Finset.sum Finset.univ (fun k : Fin (n + 1) => c k * Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k.1) (fun S => Finset.prod S (fun j => z j))); (∀ (a : ℂ) (r : ℝ) (z : Fin n → ℂ), 0 ≤ r → (∀ j : Fin n, z j ∈ Metric.closedBall a r) → ∃ w ∈ Metric.closedBall a r, F z = F (fun _ => w)) ∧ (∀ (α : ℂ) (t : ℝ) (z : Fin n → ℂ), α ≠ 0 → (∀ j : Fin n, t ≤ (α * z j).re) → ∃ w : ℂ, t ≤ (α * w).re ∧ F z = F (fun _ => w))) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → (∀ j : Fin n, ζ j ≠ 0) → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); let v : Fin n → ℂ := fun k => ((n + 1 : ℕ) : ℂ) * P.eval (ζ k) / ζ k; (∀ k : Fin n, (∀ j : Fin n, 1 ≤ (ζ j / ζ k).re) → 1 ≤ (v k).re) ∧ (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) → (Finset.univ.val.map (fun j : Fin n => star (ζ j / ζ k)) = Finset.univ.val.map (fun j : Fin n => ζ j / ζ k)) → (v k).im = 0 ∧ 1 ≤ (v k).re) ∧ (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) → n ≤ 2 * ((Finset.univ.filter (fun j : Fin n => ζ j = ζ k)).card) + 1 → 1 ≤ (v k).re)) ∧ (∀ (b : ℕ) (φ : ℝ), 1 ≤ b → let w : ℂ := Complex.exp ((φ : ℂ) * Complex.I); (((2 * b + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b) 0 1 MeasureTheory.volume).re = 1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * Finset.sum (Finset.Icc 1 b) (fun m => ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) * ‖(1 : ℂ) - w‖ ^ (2 * m))) :=
  ⟨conjunct1, conjunct2, conjunct3⟩

end Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore_aux

theorem Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore : (by
  classical
  exact (∀ (n : ℕ) (c : Fin (n + 1) → ℂ), 1 ≤ n → let F : (Fin n → ℂ) → ℂ := fun z => Finset.sum Finset.univ (fun k : Fin (n + 1) => c k * Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k.1) (fun S => Finset.prod S (fun j => z j))); (∀ (a : ℂ) (r : ℝ) (z : Fin n → ℂ), 0 ≤ r → (∀ j : Fin n, z j ∈ Metric.closedBall a r) → ∃ w ∈ Metric.closedBall a r, F z = F (fun _ => w)) ∧ (∀ (α : ℂ) (t : ℝ) (z : Fin n → ℂ), α ≠ 0 → (∀ j : Fin n, t ≤ (α * z j).re) → ∃ w : ℂ, t ≤ (α * w).re ∧ F z = F (fun _ => w))) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → (∀ j : Fin n, ζ j ≠ 0) → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); let v : Fin n → ℂ := fun k => ((n + 1 : ℕ) : ℂ) * P.eval (ζ k) / ζ k; (∀ k : Fin n, (∀ j : Fin n, 1 ≤ (ζ j / ζ k).re) → 1 ≤ (v k).re) ∧ (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) → (Finset.univ.val.map (fun j : Fin n => star (ζ j / ζ k)) = Finset.univ.val.map (fun j : Fin n => ζ j / ζ k)) → (v k).im = 0 ∧ 1 ≤ (v k).re) ∧ (∀ k : Fin n, (∀ j : Fin n, ‖ζ k‖ ≤ ‖ζ j‖) → n ≤ 2 * ((Finset.univ.filter (fun j : Fin n => ζ j = ζ k)).card) + 1 → 1 ≤ (v k).re)) ∧ (∀ (b : ℕ) (φ : ℝ), 1 ≤ b → let w : ℂ := Complex.exp ((φ : ℂ) * Complex.I); (((2 * b + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ b * (1 - w * (t : ℂ)) ^ b) 0 1 MeasureTheory.volume).re = 1 + (1 / (2 * (Nat.choose (2 * b) b : ℝ))) * Finset.sum (Finset.Icc 1 b) (fun m => ((Nat.choose (2 * (b - m)) (b - m) / (b - m + 1) : ℕ) : ℝ) * ‖(1 : ℂ) - w‖ ^ (2 * m)))) := by
  exact Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore_aux.main_proof
