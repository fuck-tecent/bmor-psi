import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MainTermAsymptotic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiSpin

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Norm identity for unit-circle difference: ‖exp(2πiθ) - 1‖ = 2 |sin(πθ)|. -/
lemma norm_exp_two_pi_I_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  set α : ℝ := Real.pi * θ
  have harg : 2 * Real.pi * Complex.I * (θ : ℂ) = (((2 * α : ℝ) : ℂ) * Complex.I) := by
    simp only [α, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [harg, Complex.exp_mul_I]
  set z : ℂ := Complex.cos (2 * α : ℝ) + Complex.sin (2 * α : ℝ) * Complex.I - 1
  have hre : z.re = Real.cos (2 * α) - 1 := by
    have hc : Complex.cos ((2 * α : ℝ) : ℂ) = (Real.cos (2 * α) : ℂ) := (Complex.ofReal_cos _).symm
    have hs : Complex.sin ((2 * α : ℝ) : ℂ) = (Real.sin (2 * α) : ℂ) := (Complex.ofReal_sin _).symm
    dsimp only [z]
    rw [hc, hs]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have him : z.im = Real.sin (2 * α) := by
    have hc : Complex.cos ((2 * α : ℝ) : ℂ) = (Real.cos (2 * α) : ℂ) := (Complex.ofReal_cos _).symm
    have hs : Complex.sin ((2 * α : ℝ) : ℂ) = (Real.sin (2 * α) : ℂ) := (Complex.ofReal_sin _).symm
    dsimp only [z]
    rw [hc, hs]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im]
    ring
  have hsq : ‖z‖ ^ 2 = (2 * |Real.sin α|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : Real.sin (2 * α) ^ 2 + Real.cos (2 * α) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * α)
    have hcs0 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hcos2 : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := Real.cos_two_mul' α
    rw [mul_pow, sq_abs]
    nlinarith [hcs, hcs0, hcos2]
  have hlhs : 0 ≤ ‖z‖ := norm_nonneg z
  have hrhs : 0 ≤ 2 * |Real.sin α| := by positivity
  nlinarith [sq_nonneg (‖z‖ - 2 * |Real.sin α|), sq_nonneg (‖z‖ + 2 * |Real.sin α|)]

/-- Lower bound on ‖exp(2πia/q) - 1‖ for 1 <= a <= q - 1. -/
lemma norm_stdAddChar_sub_one_ge {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (ha2 : a < q) :
    4 * ((min a (q - a) : ℕ) : ℝ) / (q : ℝ) ≤
      ‖ZMod.stdAddChar (a : ZMod q) - 1‖ := by
  have hstd : ZMod.stdAddChar (a : ZMod q) =
      Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply]
    have htc := ZMod.toCircle_intCast (N := q) (a : ℤ)
    rw [Int.cast_natCast] at htc
    rw [htc]
    congr 1
    push_cast
    ring
  rw [hstd, norm_exp_two_pi_I_sub_one]
  set m : ℕ := min a (q - a)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hm_le : 2 * m ≤ q := by omega
  have ht_nonneg : 0 ≤ Real.pi * ((m : ℝ) / (q : ℝ)) := by positivity
  have ht_le : Real.pi * ((m : ℝ) / (q : ℝ)) ≤ Real.pi / 2 := by
    have hdiv : (m : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
      have : (2 * m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le
      linarith
    nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (Real.pi * ((a : ℝ) / (q : ℝ)))| =
      Real.sin (Real.pi * ((m : ℝ) / (q : ℝ))) := by
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * ((m : ℝ) / (q : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht_nonneg (by linarith [Real.pi_pos])
    by_cases hle : a ≤ q - a
    · have hm_eq : m = a := min_eq_left hle
      rw [← hm_eq, abs_of_nonneg hsin_nonneg]
    · have hm_eq : m = q - a := min_eq_right (by omega)
      have harg : Real.pi * ((a : ℝ) / (q : ℝ)) =
          Real.pi - Real.pi * ((m : ℝ) / (q : ℝ)) := by
        have hma : (m : ℝ) = (q : ℝ) - (a : ℝ) := by
          rw [hm_eq, Nat.cast_sub (by omega)]
        rw [hma]
        field_simp
        ring
      rw [harg, Real.sin_pi_sub, abs_of_nonneg hsin_nonneg]
  rw [hsin_eq]
  have hml := Real.mul_le_sin ht_nonneg ht_le
  have hsimp : 2 / Real.pi * (Real.pi * ((m : ℝ) / (q : ℝ))) = 2 * (m : ℝ) / (q : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [hsimp] at hml
  have h4 : 4 * (m : ℝ) / (q : ℝ) = 2 * (2 * (m : ℝ) / (q : ℝ)) := by ring
  linarith

/-- Geometric series bound for ZMod.stdAddChar over any contiguous interval. -/
lemma geom_sum_stdAddChar_bound {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (ha2 : a < q) (M L : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q))‖ ≤
      (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
  set r : ℂ := ZMod.stdAddChar (a : ZMod q)
  have hr_norm : ‖r‖ = 1 := by
    dsimp only [r]
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hr_sub_ge : 4 * ((min a (q - a) : ℕ) : ℝ) / (q : ℝ) ≤ ‖r - 1‖ :=
    norm_stdAddChar_sub_one_ge ha1 ha2
  have hm_pos : (0 : ℝ) < ((min a (q - a) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < min a (q - a))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_sub_pos : 0 < ‖r - 1‖ := lt_of_lt_of_le (by positivity) hr_sub_ge
  have hr_ne_one : r ≠ 1 := by
    intro h1
    rw [h1, sub_self, norm_zero] at hr_sub_pos
    exact lt_irrefl 0 hr_sub_pos
  have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q)) =
      r ^ (M + 1) * ∑ k ∈ Finset.range L, r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨M + 1 + k, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hns : M + 1 + (n - (M + 1)) = n := by omega
      rw [← pow_add, hns]
      dsimp only [r]
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      simp [nsmul_eq_mul, mul_comm]
  rw [hsum_eq, geom_sum_eq hr_ne_one, norm_mul, norm_pow, hr_norm, one_pow, one_mul, norm_div]
  have hnum : ‖r ^ L - 1‖ ≤ 2 := by
    calc ‖r ^ L - 1‖ ≤ ‖r ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 ^ L + 1 := by rw [norm_pow, hr_norm, norm_one]
      _ = 2 := by norm_num
  calc ‖r ^ L - 1‖ / ‖r - 1‖
      ≤ 2 / ‖r - 1‖ := div_le_div_of_nonneg_right hnum hr_sub_pos.le
    _ ≤ 2 / (4 * ((min a (q - a) : ℕ) : ℝ) / (q : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hr_sub_ge
    _ = (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by field_simp; ring

/-- Sum of 1 / (2 * min(a, q - a)) for 1 <= a <= q - 1 is at most log q + 1. -/
lemma sum_inv_two_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) ≤
      Real.log (q : ℝ) + 1 := by
  have hsplit : ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (q - 1), ((1 : ℝ) / (2 * (a : ℝ)) + (1 : ℝ) / (2 * ((q - a : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hqa_pos : (0 : ℝ) < ((q - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - a)
    by_cases hle : a ≤ q - a
    · rw [min_eq_left hle]
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < 2 * ((q - a : ℕ) : ℝ))]
    · rw [min_eq_right (by omega : q - a ≤ a)]
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < 2 * (a : ℝ))]
  have hrev : ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((q - a : ℕ) : ℝ)) =
      ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * (a : ℝ)) := by
    refine Finset.sum_bij (fun a _ => q - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨q - b, by simp; omega, by omega⟩
    · intro a _; rfl
  have hsum_eq : ∑ a ∈ Finset.Icc 1 (q - 1),
      ((1 : ℝ) / (2 * (a : ℝ)) + (1 : ℝ) / (2 * ((q - a : ℕ) : ℝ))) =
      ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (a : ℝ) := by
    rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hsub : Finset.Icc 1 (q - 1) ⊆ Finset.Icc 1 q := by
    intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
  have hle_q : ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (a : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 q, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact hsplit.trans (hsum_eq.le.trans (hle_q.trans (sum_Icc_one_div_le_log_add_one q (by omega))))

/-- Polya-Vinogradov inequality for any primitive Dirichlet character mod q >= 2. -/
theorem polya_vinogradov_primitive {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (M L : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)‖ ≤
      Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hχinv_prim : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
    rw [DirichletCharacter.conductor_inv]
    exact hχ
  have hnorm_g : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt (q : ℝ) :=
    DirichletCharacter.norm_gaussSum_stdAddChar hχinv_prim
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hprod_eq : (∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)) *
      gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ a : ZMod q, χ⁻¹ a *
        ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (a * (n : ZMod q)) := by
    rw [Finset.sum_mul]
    have hstep : ∑ n ∈ Finset.Icc (M + 1) (M + L),
        χ (n : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ n ∈ Finset.Icc (M + 1) (M + L),
          ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _
      have hgm := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχinv_prim (n : ZMod q)
      rw [inv_inv] at hgm
      rw [← hgm, gaussSum]
      apply Finset.sum_congr rfl
      intro a _
      rw [AddChar.mulShift_apply, mul_comm (n : ZMod q) a]
    rw [hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  have hnorm_lhs : ‖(∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)) *
      gaussSum χ⁻¹ ZMod.stdAddChar‖ =
      ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ) := by
    rw [norm_mul, hnorm_g]
  have hzero_term : χ⁻¹ (0 : ZMod q) = 0 := by
    have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact MulChar.map_zero χ⁻¹
  have hbound : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
    rw [← hnorm_lhs, hprod_eq]
    have hsum_zmod : ∑ a : ZMod q, χ⁻¹ a *
        ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (a * (n : ZMod q)) =
        ∑ a ∈ Finset.Icc 1 (q - 1), χ⁻¹ (a : ZMod q) *
          ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), hzero_term, zero_mul, zero_add]
      refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
        simp only [Finset.mem_Icc]
        have hlt := ZMod.val_lt a
        have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
        omega
      · intro a₁ _ a₂ _ h
        exact ZMod.val_injective q h
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        refine ⟨(b : ZMod q), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        have := congr_arg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
        omega
      · intro a _
        simp only [ZMod.natCast_zmod_val, Nat.cast_mul]
    rw [hsum_zmod]
    calc ‖∑ a ∈ Finset.Icc 1 (q - 1), χ⁻¹ (a : ZMod q) *
          ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q))‖
        ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          ‖χ⁻¹ (a : ZMod q) *
            ∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [Finset.mem_Icc] at ha
          rw [norm_mul]
          have hχnorm : ‖χ⁻¹ (a : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ _
          have hg := geom_sum_stdAddChar_bound (q := q) ha.1 (by omega) M L
          calc ‖χ⁻¹ (a : ZMod q)‖ *
              ‖∑ n ∈ Finset.Icc (M + 1) (M + L), ZMod.stdAddChar (((a * n : ℕ) : ZMod q))‖
              ≤ 1 * ((q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) :=
                mul_le_mul hχnorm hg (norm_nonneg _) zero_le_one
            _ = (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := one_mul _
  have hrhs : ∑ a ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) ≤
      (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hfac : ∑ a ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) =
        (q : ℝ) * ∑ a ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (sum_inv_two_min_le hq) hq_pos.le
  have hcomb : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ) ≤
      (q : ℝ) * (Real.log (q : ℝ) + 1) := hbound.trans hrhs
  have hdiv : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod q)‖ ≤
      (q : ℝ) * (Real.log (q : ℝ) + 1) / Real.sqrt (q : ℝ) :=
    (le_div_iff₀ hsqrt_pos).mpr hcomb
  have hsq : (q : ℝ) * (Real.log (q : ℝ) + 1) / Real.sqrt (q : ℝ) =
      Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hsq_eq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    rw [div_eq_iff hsqrt_pos.ne', mul_right_comm, hsq_eq]
  rwa [hsq] at hdiv

/-- Polya-Vinogradov inequality for any non-principal Dirichlet character mod m >= 2
(passing to its primitive character via Mobius inversion). -/
theorem polya_vinogradov_nonprincipal {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (M L : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod m)‖ ≤
      (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  set f := χ.conductor
  set ψ := χ.primitiveCharacter
  have hf_dvd : f ∣ m := χ.conductor_dvd_level
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd (by omega)
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hf_ge2 : 2 ≤ f := by
    by_contra hlt
    have hf1 : f = 1 := by omega
    have hfac : χ.FactorsThrough 1 := by
      rw [← hf1]
      exact χ.factorsThrough_conductor
    have h1 : χ = 1 := by
      rcases hfac with ⟨_, χ₀, rfl⟩
      have hχ₀ : χ₀ = 1 := Subsingleton.elim _ _
      rw [hχ₀, DirichletCharacter.changeLevel_one]
    exact hχ h1
  have hχ_eq_mobius : ∀ n : ℕ, χ (n : ZMod m) =
      ∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * ψ (n : ZMod f) else 0 := by
    intro n
    have hcop_iff : IsUnit (n : ZMod m) ↔ Nat.Coprime n m := ZMod.isUnit_iff_coprime n m
    have hmob : ∑ d ∈ m.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0) =
        if Nat.Coprime n m then 1 else 0 := by
      have hfil : ∑ d ∈ m.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0) =
          ∑ d ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdm, hm0⟩, hdn⟩
          exact ⟨⟨hdn, hdm⟩, (Nat.gcd_pos_of_pos_right n (by omega)).ne'⟩
        · rintro ⟨⟨hdn, hdm⟩, _⟩
          exact ⟨⟨hdm, (by omega)⟩, hdn⟩
      rw [hfil]
      have hsum_m : ∑ d ∈ (Nat.gcd n m).divisors, ArithmeticFunction.moebius d =
          if Nat.gcd n m = 1 then 1 else 0 := by
        have h2 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
            (Nat.gcd n m) = ∑ d ∈ (Nat.gcd n m).divisors, ArithmeticFunction.moebius d := by
          rw [ArithmeticFunction.mul_apply,
            Nat.sum_divisorsAntidiagonal (f := fun d k =>
              ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) k)]
          apply Finset.sum_congr rfl
          intro d hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hg_pos : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right n (by omega)
          have hq_pos : 0 < Nat.gcd n m / d := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd)) hd_pos
          simp [ArithmeticFunction.zeta_apply, hq_pos.ne']
        rw [← h2, ArithmeticFunction.moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply]
      rw [hsum_m]
    have hmobC : ∑ d ∈ m.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
        if Nat.Coprime n m then (1 : ℂ) else 0 := by
      have := congr_arg (fun z : ℤ => (z : ℂ)) hmob
      push_cast at this
      simpa only [apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_one] using this
    have hfact : ∑ d ∈ m.divisors,
        (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * ψ (n : ZMod f) else 0) =
        (∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) * ψ (n : ZMod f) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    rw [hfact, hmobC]
    by_cases hcop : Nat.Coprime n m
    · rw [ite_eq_left_iff.mpr (fun h => (h hcop).elim), one_mul]
      have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have := χ.primitiveCharacter_apply_of_isCoprime hcopZ
      simpa only [Int.cast_natCast] using this.symm
    · rw [ite_eq_right_iff.mpr (fun h => (hcop h).elim), zero_mul]
      have hnu : ¬ IsUnit (n : ZMod m) := fun hu => hcop (hcop_iff.mp hu)
      exact MulChar.map_nonunit χ hnu
  have hsum_swap : ∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod m) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
        ∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f) := by
    calc ∑ n ∈ Finset.Icc (M + 1) (M + L), χ (n : ZMod m)
        = ∑ n ∈ Finset.Icc (M + 1) (M + L), ∑ d ∈ m.divisors,
            if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * ψ (n : ZMod f) else 0 := by
          apply Finset.sum_congr rfl; intro n _; exact hχ_eq_mobius n
      _ = ∑ d ∈ m.divisors, ∑ n ∈ Finset.Icc (M + 1) (M + L),
            if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * ψ (n : ZMod f) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
            ∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            simp only [Finset.mem_Icc]
            rcases hn.2 with ⟨k, rfl⟩
            have hk_eq : d * k / d = k := Nat.mul_div_cancel_left k hd_pos
            rw [hk_eq]
            constructor
            · have : M / d < k := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; omega)
              omega
            · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
          · intro n₁ hn₁ n₂ hn₂ h
            simp only [Finset.mem_filter] at hn₁ hn₂
            rcases hn₁.2 with ⟨k₁, rfl⟩
            rcases hn₂.2 with ⟨k₂, rfl⟩
            rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at h
            rw [h]
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
            · have h1 : M < k * d := (Nat.div_lt_iff_lt_mul hd_pos).mp (by omega)
              rw [mul_comm] at h1; omega
            · have h2 : k * d ≤ M + L := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
              rw [mul_comm] at h2; exact h2
          · intro n hn
            simp only [Finset.mem_filter] at hn
            rcases hn.2 with ⟨k, rfl⟩
            rw [Nat.mul_div_cancel_left k hd_pos, Nat.cast_mul, map_mul]
            ring
  rw [hsum_swap]
  have hf_le_m : f ≤ m := Nat.le_of_dvd (by omega) hf_dvd
  have hsqrt_le : Real.sqrt (f : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hf_le_m)
  have hlog_le : Real.log (f : ℝ) + 1 ≤ Real.log (m : ℝ) + 1 := by
    have : Real.log (f : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast hf_pos) (by exact_mod_cast hf_le_m)
    linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
    linarith
  calc ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
        ∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f)‖
      ≤ ∑ d ∈ m.divisors, ‖(ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
          ∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors, Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro d _
        rw [norm_mul, norm_mul]
        have hmu_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have h1 : |ArithmeticFunction.moebius d| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
            · have h0 : ArithmeticFunction.moebius d = 0 := by
                simp [ArithmeticFunction.moebius, hsq]
              rw [h0, abs_zero]
              norm_num
          exact_mod_cast h1
        have hψ_le : ‖ψ (d : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
        have hinner : ‖∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f)‖ ≤
            Real.sqrt (f : ℝ) * (Real.log (f : ℝ) + 1) := by
          by_cases hle : M / d ≤ (M + L) / d
          · set L' := (M + L) / d - M / d
            have heq : (M + L) / d = M / d + L' := by omega
            rw [heq]
            exact polya_vinogradov_primitive hf_ge2 ψ χ.primitiveCharacter_isPrimitive (M / d) L'
          · have hemp : Finset.Icc (M / d + 1) ((M + L) / d) = ∅ := by
              ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, norm_zero]
            positivity
        calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖ψ (d : ZMod f)‖ *
              ‖∑ k ∈ Finset.Icc (M / d + 1) ((M + L) / d), ψ (k : ZMod f)‖
            ≤ 1 * 1 * (Real.sqrt (f : ℝ) * (Real.log (f : ℝ) + 1)) := by
              apply mul_le_mul (mul_le_mul hmu_le hψ_le (norm_nonneg _) zero_le_one)
                hinner (norm_nonneg _) (by positivity)
          _ = Real.sqrt (f : ℝ) * (Real.log (f : ℝ) + 1) := by ring
          _ ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) :=
              mul_le_mul hsqrt_le hlog_le hlogf_nn (Real.sqrt_nonneg _)
    _ = (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The Jacobi symbol n ↦ (jacobiSym n m : ℂ) as a DirichletCharacter ℂ m for odd m >= 1. -/
def jacobiDirichletChar (m : ℕ) [NeZero m] : DirichletCharacter ℂ m where
  toFun a := (jacobiSym (a.val : ℤ) m : ℂ)
  map_one' := by
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have : (1 : ZMod m).val = 1 := ZMod.val_one'' hm1
      rw [this]; simp
  map_mul' a b := by
    have hmod : ((a * b).val : ℤ) % (m : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % (m : ℤ) := by
      have h1 : (a * b).val = (a.val * b.val) % m := ZMod.val_mul a b
      rw [h1]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have hnc : ¬ Nat.Coprime a.val m := by
      intro hcop
      apply ha
      have : (a.val : ZMod m) = a := ZMod.natCast_zmod_val a
      rw [← this]
      exact (ZMod.isUnit_iff_coprime a.val m).mpr hcop
    have hgcd : Nat.gcd a.val m ≠ 1 := hnc
    have h0 : jacobiSym (a.val : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨by exact_mod_cast (NeZero.ne m), ?_⟩
      intro hcop
      apply hgcd
      rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast] at hcop
      exact hcop
    rw [h0, Int.cast_zero]

/-- Evaluating jacobiDirichletChar at a natural number n gives (jacobiSym n m : ℂ). -/
lemma jacobiDirichletChar_natCast (m : ℕ) [NeZero m] (n : ℕ) :
    jacobiDirichletChar m (n : ZMod m) = (jacobiSym (n : ℤ) m : ℂ) := by
  change (jacobiSym ((n : ZMod m).val : ℤ) m : ℂ) = (jacobiSym (n : ℤ) m : ℂ)
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_natCast]
  push_cast
  rw [Int.emod_emod]

/-- For odd non-square m >= 3, jacobiDirichletChar m is non-principal (≠ 1). -/
lemma jacobiDirichletChar_ne_one {m : ℕ} [NeZero m] (hodd : Odd m) (hnsq : ¬ IsSquare m) :
    jacobiDirichletChar m ≠ 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hex_p : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
    by_contra hall
    push Not at hall
    apply hnsq
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self hm_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← Finset.prod_mul_distrib]
    symm
    calc ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2) * p ^ (m.factorization p / 2)
        = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_add]
          congr 1
          rcases hall p hp with ⟨k, hk⟩
          omega
      _ = m := hprod
  rcases hex_p with ⟨p, hp_mem, hp_odd⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have : ¬ Odd m := by
      rcases hp_dvd with ⟨k, rfl⟩
      rw [Nat.odd_iff]; omega
    exact this hodd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp_ne2)
  set a₀ : ℤ := (u.val : ℤ)
  have ha₀ : legendreSym p a₀ = -1 := by
    change quadraticChar (ZMod p) ((u.val : ℤ) : ZMod p) = -1
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hu
  set e := m.factorization p
  set m₁ := p ^ e
  set m₂ := m / m₁
  have hm₁_dvd : m₁ ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = m₁ * m₂ := (Nat.mul_div_cancel' hm₁_dvd).symm
  have hcop12 : Nat.Coprime m₁ m₂ := by
    have hp_ndvd : ¬ p ∣ m₂ := Nat.not_dvd_ordCompl hp hm_pos.ne'
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left e
  set r₁ : ℕ := (a₀ % p).toNat
  have hr₁_eq : (r₁ : ℤ) ≡ a₀ [ZMOD (p : ℤ)] := by
    have hnn : 0 ≤ a₀ % p := Int.emod_nonneg a₀ (by exact_mod_cast hp.ne_zero)
    dsimp only [r₁]
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq a₀ p
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop12 r₁ 1
  have hjac_m₁ : jacobiSym (x : ℤ) m₁ = -1 := by
    dsimp only [m₁]
    rw [jacobiSym.pow_right]
    have hx_mod_p : (x : ℤ) % (p : ℤ) = a₀ % (p : ℤ) := by
      have he1 : 1 ≤ e := by
        have : e ≠ 0 := by
          intro h0
          rw [h0] at hp_odd
          exact Nat.not_odd_zero hp_odd
        omega
      have hp_dvd_m₁ : p ∣ m₁ := dvd_pow_self p (by omega)
      have hx_mod : x ≡ r₁ [MOD p] := hx1.of_dvd hp_dvd_m₁
      have hx_zmod : (x : ℤ) ≡ (r₁ : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr hx_mod
      exact hx_zmod.trans hr₁_eq
    have hjp : jacobiSym (x : ℤ) p = -1 := by
      have h1 : jacobiSym (x : ℤ) p = jacobiSym a₀ p := jacobiSym.mod_left' hx_mod_p
      rw [h1, ← jacobiSym.legendreSym.to_jacobiSym]
      exact ha₀
    rw [hjp]
    exact hp_odd.neg_one_pow
  have hjac_m₂ : jacobiSym (x : ℤ) m₂ = 1 := by
    have hx_zmod : (x : ℤ) % (m₂ : ℤ) = (1 : ℤ) % (m₂ : ℤ) :=
      Int.natCast_modEq_iff.mpr hx2
    rw [jacobiSym.mod_left' hx_zmod, jacobiSym.one_left]
  have hm₂_pos : 0 < m₂ := Nat.div_pos (Nat.le_of_dvd hm_pos hm₁_dvd) (pow_pos hp.pos e)
  have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
  have hjac_m : jacobiSym (x : ℤ) m = -1 := by
    rw [hm_eq, jacobiSym.mul_right, hjac_m₁, hjac_m₂, mul_one]
  intro h1
  have hval := congr_fun (congr_arg DFunLike.coe h1) (x : ZMod m)
  rw [jacobiDirichletChar_natCast, hjac_m] at hval
  have hunit : IsUnit (x : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime]
    have hne0 : jacobiSym (x : ℤ) m ≠ 0 := by rw [hjac_m]; norm_num
    by_contra hnc
    apply hne0
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hm_pos.ne', ?_⟩
    intro hcop
    apply hnc
    simpa [Int.gcd_def, Int.natAbs_natCast] using hcop
  have hone : (1 : DirichletCharacter ℂ m) (x : ZMod m) = 1 := MulChar.one_apply hunit
  rw [hone] at hval
  norm_num at hval

/-- Polya-Vinogradov bound for the Jacobi symbol over any contiguous interval [M+1, M+L]. -/
theorem polya_vinogradov_jacobi_Icc {m : ℕ} (hodd : Odd m) (hm : 2 ≤ m) (hnsq : ¬ IsSquare m)
    (M L : ℕ) :
    |∑ n ∈ Finset.Icc (M + 1) (M + L), (jacobiSym (n : ℤ) m : ℝ)| ≤
      (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  have : NeZero m := ⟨by omega⟩
  have hne : jacobiDirichletChar m ≠ 1 := jacobiDirichletChar_ne_one hodd hnsq
  have hpv := polya_vinogradov_nonprincipal hm (jacobiDirichletChar m) hne M L
  have hcast : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), jacobiDirichletChar m (n : ZMod m)‖ =
      |∑ n ∈ Finset.Icc (M + 1) (M + L), (jacobiSym (n : ℤ) m : ℝ)| := by
    have heq : ∑ n ∈ Finset.Icc (M + 1) (M + L), jacobiDirichletChar m (n : ZMod m) =
        ((∑ n ∈ Finset.Icc (M + 1) (M + L), (jacobiSym (n : ℤ) m : ℝ) : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro n _
      exact jacobiDirichletChar_natCast m n
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rwa [hcast] at hpv

/-- Polya-Vinogradov bound for the Jacobi symbol restricted to a residue class n ≡ r (mod 4)
in [1, N], for any odd non-square m >= 3. -/
theorem polya_vinogradov_jacobi_mod4 {m : ℕ} (hodd : Odd m) (hm : 2 ≤ m) (hnsq : ¬ IsSquare m)
    (N r : ℕ) :
    |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), (jacobiSym (n : ℤ) m : ℝ)| ≤
      (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  have hm_pos : 0 < m := by omega
  have hlog_nn : 0 ≤ Real.log (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    linarith
  by_cases hr : 4 ≤ r
  · have hemp : (Finset.Icc 1 N).filter (fun n => n % 4 = r) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  have hcop4 : Nat.Coprime 4 m := by
    have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; rcases h2 with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  have : NeZero m := ⟨by omega⟩
  set c : ℕ := ((4 : ZMod m)⁻¹ * (r : ZMod m)).val
  have hc_mod : (4 * c : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by
    have h4u : IsUnit (4 : ZMod m) := (ZMod.isUnit_iff_coprime 4 m).mpr hcop4
    have hzeq : ((4 * c : ℕ) : ZMod m) = (r : ZMod m) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ← mul_assoc]
      have hmul : (4 : ZMod m) * (4 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 4 h4u
      rw [hmul, one_mul]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzeq
    exact Int.natCast_modEq_iff.mpr hmod
  have hjac_shift : ∀ k : ℕ, jacobiSym ((4 * k + r : ℕ) : ℤ) m = jacobiSym ((k + c : ℕ) : ℤ) m := by
    intro k
    have hmod : ((4 * k + r : ℕ) : ℤ) % (m : ℤ) = ((2 : ℤ) ^ 2 * ((k + c : ℕ) : ℤ)) % (m : ℤ) := by
      have h1 : ((4 * k + r : ℕ) : ℤ) = 4 * (k : ℤ) + (r : ℤ) := by push_cast; ring
      have h2 : (2 : ℤ) ^ 2 * ((k + c : ℕ) : ℤ) = 4 * (k : ℤ) + (4 * c : ℤ) := by push_cast; ring
      rw [h1, h2, Int.add_emod, Int.add_emod (4 * (k : ℤ)), hc_mod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    have h2sq : jacobiSym ((2 : ℤ) ^ 2) m = 1 := by
      apply jacobiSym.sq_one'
      have hcop2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; rcases h2 with ⟨t, rfl⟩; rcases hodd with ⟨s, hs⟩; omega)
      simpa [Int.gcd_def] using hcop2
    rw [h2sq, one_mul]
  by_cases hemp : (Finset.Icc 1 N).filter (fun n => n % 4 = r) = ∅
  · rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  set kMin : ℕ := if r = 0 then 1 else 0
  set kMax : ℕ := (N - r) / 4
  have hN_ge : r ≤ N := by
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  have hsum_bij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), (jacobiSym (n : ℤ) m : ℝ) =
      ∑ j ∈ Finset.Icc (kMin + c) (kMax + c), (jacobiSym (j : ℤ) m : ℝ) := by
    refine Finset.sum_bij (fun n _ => n / 4 + c) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      dsimp only [kMin, kMax]
      split_ifs <;> omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_filter] at hn₁ hn₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨4 * (j - c) + r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      dsimp only [kMin, kMax] at hj
      split_ifs at hj <;> omega
    · intro n hn
      simp only [Finset.mem_filter] at hn
      have hn_eq : n = 4 * (n / 4) + r := by omega
      conv_lhs => rw [hn_eq]
      rw [hjac_shift (n / 4)]
  rw [hsum_bij]
  by_cases hkc : kMin + c = 0
  · have h0_eq : jacobiSym (0 : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨by omega, ?_⟩
      simp [Int.gcd_def]
      omega
    by_cases hkMax0 : kMax + c = 0
    · rw [hkc, hkMax0]
      simp [h0_eq]
      positivity
    · have hsplit : Finset.Icc (kMin + c) (kMax + c) =
          insert 0 (Finset.Icc 1 (kMax + c)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, h0_eq, Int.cast_zero, zero_add]
      simpa using polya_vinogradov_jacobi_Icc hodd hm hnsq 0 (kMax + c)
  · have hpos : 1 ≤ kMin + c := by omega
    by_cases hle : kMin + c ≤ kMax + c
    · set M := kMin + c - 1
      set L := kMax + c - M
      have h1 : kMin + c = M + 1 := by omega
      have h2 : kMax + c = M + L := by omega
      rw [h1, h2]
      exact polya_vinogradov_jacobi_Icc hodd hm hnsq M L
    · have hemp2 : Finset.Icc (kMin + c) (kMax + c) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp2, Finset.sum_empty, abs_zero]
      positivity

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
