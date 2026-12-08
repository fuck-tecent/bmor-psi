import Mathlib
import Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter

namespace KcLem115V2

theorem core : (∀ (α A : ℝ), 0 < α → α ≤ 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ A → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ t : ℝ, |t| ≤ X → ∀ u v : ℕ, u ≤ v → X ^ α ≤ (u : ℝ) → (v : ℝ) ≤ 2 * X ^ α →
      ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤
      C * X ^ (α / 2) / (Real.log X) ^ A) := by
  intro α A hα0 hα1 hA
  let eps : ℝ := α / 16
  have heps : 0 < eps := by positivity
  obtain ⟨C₁, hC₁, hq9⟩ := GoldbachQuasiRh.q9r (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a; norm_num
  -- Need 16 * C₁ * ((log X)^A * (2 + X))^eps * X^(3α/4 + α/16) * X^(-α/2) ≤ C * X^(α/2) / (log X)^A
  -- Equivalently: 16 * C₁ * (log X)^(A * (1 + eps)) * (2 + X)^eps * X^(-3α/16) ≤ C for all X ≥ 3!
  -- Since (2 + X)^eps ≤ (2 * X)^eps ≤ 2 * X^(α/16), LHS ≤ 32 * C₁ * (log X)^(A*(1+eps)) * X^(-α/8).
  have ht : Filter.Tendsto (fun L : ℝ => L ^ (A * (1 + eps)) * Real.exp (-(α / 8) * L))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A * (1 + eps)) (α / 8) (by positivity)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (ht.eventually (ge_mem_nhds one_pos))
  let X_cut : ℝ := max 3 (Real.exp L₀)
  let C_small : ℝ := 2 * (Real.log X_cut) ^ A
  let C : ℝ := max (32 * C₁) C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX q hq1 hqL inst χ t ht u v huv hu hv => ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogX1 : (1 : ℝ) < Real.log X := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hX)
  have hlogXpos : 0 < Real.log X := by linarith
  have hXa1 : (1 : ℝ) ≤ X ^ α := Real.one_le_rpow (by linarith) hα0.le
  have hu1r : (1 : ℝ) ≤ (u : ℝ) := le_trans hXa1 hu
  have hu1 : 1 ≤ u := by exact_mod_cast hu1r
  have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
  by_cases hXsmall : X ≤ X_cut
  · -- Trivial bound for 3 ≤ X ≤ X_cut: ‖sum‖ ≤ 2 * X^(α/2) ≤ C_small * X^(α/2) / (log X)^A
    have hterm : ∀ n ∈ Finset.Icc u v,
        ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
          ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤ (u : ℝ) ^ (-((1 : ℝ) / 2)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hnu : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hu0 hnu
      have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hcp : ‖(n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        congr 1; norm_num
      have hnu' : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (u : ℝ) ^ (-((1 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hu0 hnu (by norm_num)
      rw [norm_mul, norm_mul, hcp]
      calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-((1 : ℝ) / 2))
          ≤ 1 * 1 * (u : ℝ) ^ (-((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul hμ hχ (norm_nonneg _) zero_le_one) hnu' (Real.rpow_nonneg hn0.le _) (by norm_num)
        _ = (u : ℝ) ^ (-((1 : ℝ) / 2)) := by ring
    have hcard : ((Finset.Icc u v).card : ℝ) ≤ 2 * X ^ α := by
      have h1 : (Finset.Icc u v).card ≤ v := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast h1) hv
    have htriv : ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤ 2 * X ^ (α / 2) := by
      calc _ ≤ ∑ n ∈ Finset.Icc u v, (u : ℝ) ^ (-((1 : ℝ) / 2)) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = ((Finset.Icc u v).card : ℝ) * (u : ℝ) ^ (-((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * X ^ α) * (X ^ α) ^ (-((1 : ℝ) / 2)) :=
            mul_le_mul hcard (Real.rpow_le_rpow_of_nonpos (by positivity) hu (by norm_num))
              (Real.rpow_nonneg hu0.le _) (by positivity)
        _ = 2 * X ^ (α / 2) := by
            rw [mul_assoc, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; congr 2; ring
    have hlog_le : (Real.log X) ^ A ≤ (Real.log X_cut) ^ A :=
      Real.rpow_le_rpow hlogXpos.le (Real.log_le_log hXpos hXsmall) hA.le
    have hC_ge : 2 * (Real.log X) ^ A ≤ C := le_trans (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (le_max_right _ _)
    refine htriv.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
    calc 2 * X ^ (α / 2) * (Real.log X) ^ A = (2 * (Real.log X) ^ A) * X ^ (α / 2) := by ring
      _ ≤ C * X ^ (α / 2) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hXpos.le _)
  · -- Large X > X_cut ≥ exp L₀
    have hL_ge : L₀ ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hXpos]
      have : X_cut < X := lt_of_not_ge hXsmall
      exact le_trans (le_max_right _ _) this.le
    have hdec := hL₀ (Real.log X) hL_ge
    let B : ℝ := 16 * C₁ * ((Real.log X) ^ A * (2 * X)) ^ eps * X ^ (3 * α / 4 + α / 16)
    have hB0 : 0 ≤ B := by positivity
    have hS : ∀ y : ℕ, 1 ≤ y → y ≤ v →
        ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ B / 2 := by
      intro y hy1 hyv
      have h1 := hq9 q 1 y hy1 χ t
      rw [hq0a, Nat.cast_one, mul_one] at h1
      refine h1.trans ?_
      have hqt : (q : ℝ) * (2 + |t|) ≤ (Real.log X) ^ A * (2 * X) :=
        mul_le_mul hqL (by linarith) (by positivity) (by positivity)
      have hqt_r : ((q : ℝ) * (2 + |t|)) ^ eps ≤ ((Real.log X) ^ A * (2 * X)) ^ eps :=
        Real.rpow_le_rpow (by positivity) hqt heps.le
      have hy_r : (y : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 * X ^ (3 * α / 4 + α / 16) := by
        have hy_le : (y : ℝ) ≤ 2 * X ^ α := le_trans (by exact_mod_cast hyv) hv
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg y) hy_le (by positivity : 0 ≤ (3 : ℝ) / 4 + eps)
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hXpos.le _), ← Real.rpow_mul hXpos.le] at h2
        have h2p : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 := by
          have hle1 : (3 : ℝ) / 4 + eps ≤ 1 := by linarith [show eps = α / 16 from rfl]
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle1
          rwa [Real.rpow_one] at this
        have hexp : α * ((3 : ℝ) / 4 + eps) ≤ 3 * α / 4 + α / 16 := by
          have : eps = α / 16 := rfl; nlinarith
        have hXp : X ^ (α * ((3 : ℝ) / 4 + eps)) ≤ X ^ (3 * α / 4 + α / 16) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        exact h2.trans (mul_le_mul h2p hXp (Real.rpow_nonneg hXpos.le _) zero_le_two)
      calc C₁ * ((q : ℝ) * (2 + |t|)) ^ eps * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
          ≤ C₁ * ((Real.log X) ^ A * (2 * X)) ^ eps * (2 * X ^ (3 * α / 4 + α / 16)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqt_r (by positivity)) hy_r
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ ≤ B / 2 := by dsimp only [B]; linarith [show 0 ≤ C₁ * ((Real.log X) ^ A * (2 * X)) ^ eps * X ^ (3 * α / 4 + α / 16) by positivity]
    have hB : ∀ y, u - 1 < y → y ≤ v →
        ‖∑ n ∈ Finset.Ioc (u - 1) y, χ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ B := by
      intro y hy1 hyv
      have e1 : Finset.Icc 1 y = Finset.Ioc 0 y := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      by_cases hu_eq1 : u = 1
      · subst hu_eq1
        simp only [Nat.sub_self]
        rw [← e1]
        exact (hS y (by omega) hyv).trans (by linarith)
      · have e2 : Finset.Icc 1 (u - 1) = Finset.Ioc 0 (u - 1) := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hSy := hS y (by omega) hyv
        have hSu := hS (u - 1) (by omega) (by omega)
        rw [e1] at hSy
        rw [e2] at hSu
        rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (u - 1)) hy1.le] at hSy
        have hsub : ∀ P Q : ℂ, Q = (P + Q) - P := fun P Q => by ring
        rw [hsub (∑ n ∈ Finset.Ioc 0 (u - 1), χ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I))
          (∑ n ∈ Finset.Ioc (u - 1) y, χ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I))]
        exact (norm_sub_le _ _).trans (by linarith)
    have hIcc_Ioc : Finset.Icc u v = Finset.Ioc (u - 1) v := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsum_eq :
        (∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
          ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) =
        ∑ n ∈ Finset.Ioc (u - 1) v,
          (((fun k : ℕ => (k : ℝ) ^ (-((1 : ℝ) / 2))) n : ℝ) : ℂ) *
          (fun k : ℕ => χ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ ((t : ℂ) * Complex.I)) n := by
      rw [hIcc_Ioc]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hcp : (n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) =
          (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [Complex.cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        simp only [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      dsimp only
      rw [ite_eq_left (Nat.coprime_one_right n), hcp]
      ring
    rw [hsum_eq]
    have habel := KCS22.abel_bound
      (fun k : ℕ => χ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ ((t : ℂ) * Complex.I))
      (fun k : ℕ => (k : ℝ) ^ (-((1 : ℝ) / 2))) B (u - 1) v hB0
      (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (fun m hm => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < m by omega))
        (by exact_mod_cast Nat.le_succ m) (by norm_num))
      hB
    have hu_eq : u - 1 + 1 = u := by omega
    rw [hu_eq] at habel
    have hfu : (u : ℝ) ^ (-((1 : ℝ) / 2)) ≤ X ^ (-(α / 2)) := by
      calc (u : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (X ^ α) ^ (-((1 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hXpos α) hu (by norm_num)
        _ = X ^ (-(α / 2)) := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
    refine habel.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
    have h2X : ((Real.log X) ^ A * (2 * X)) ^ eps ≤ 2 * (Real.log X) ^ (A * eps) * X ^ (α / 16) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hlogXpos.le _) (by positivity),
        Real.mul_rpow (by norm_num) hXpos.le, ← Real.rpow_mul hlogXpos.le]
      have h2e : (2 : ℝ) ^ eps ≤ 2 := by
        have hle1 : eps ≤ 1 := by linarith [show eps = α / 16 from rfl]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle1
        rwa [Real.rpow_one] at this
      have hXe : X ^ eps = X ^ (α / 16) := rfl
      rw [hXe]
      calc (Real.log X) ^ (A * eps) * ((2 : ℝ) ^ eps * X ^ (α / 16))
          ≤ (Real.log X) ^ (A * eps) * (2 * X ^ (α / 16)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hXpos.le _))
              (Real.rpow_nonneg hlogXpos.le _)
        _ = 2 * (Real.log X) ^ (A * eps) * X ^ (α / 16) := by ring
    have hlog_comb : (Real.log X) ^ (A * eps) * (Real.log X) ^ A = (Real.log X) ^ (A * (1 + eps)) := by
      rw [← Real.rpow_add hlogXpos]; congr 1; ring
    have hX_comb : X ^ (-(α / 2)) * (X ^ (α / 16) * X ^ (3 * α / 4 + α / 16)) =
        Real.exp (-(α / 8) * Real.log X) * X ^ (α / 2) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, Real.rpow_def_of_pos hXpos,
        Real.rpow_def_of_pos hXpos, ← Real.exp_add]
      congr 1; ring
    have hC32 : 32 * C₁ ≤ C := le_max_left _ _
    calc (u : ℝ) ^ (-((1 : ℝ) / 2)) * B * (Real.log X) ^ A
        ≤ X ^ (-(α / 2)) * B * (Real.log X) ^ A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfu hB0) (Real.rpow_nonneg hlogXpos.le _)
      _ ≤ X ^ (-(α / 2)) * (16 * C₁ * (2 * (Real.log X) ^ (A * eps) * X ^ (α / 16)) * X ^ (3 * α / 4 + α / 16)) * (Real.log X) ^ A := by
          dsimp only [B]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hXpos.le _))
            (Real.rpow_nonneg hlogXpos.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2X (by positivity))
            (Real.rpow_nonneg hXpos.le _)
      _ = 32 * C₁ * ((Real.log X) ^ (A * eps) * (Real.log X) ^ A) *
            (X ^ (-(α / 2)) * (X ^ (α / 16) * X ^ (3 * α / 4 + α / 16))) := by ring
      _ = 32 * C₁ * ((Real.log X) ^ (A * (1 + eps)) * Real.exp (-(α / 8) * Real.log X)) * X ^ (α / 2) := by
          rw [hlog_comb, hX_comb]; ring
      _ ≤ 32 * C₁ * 1 * X ^ (α / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec (by positivity)) (Real.rpow_nonneg hXpos.le _)
      _ = (32 * C₁) * X ^ (α / 2) := by ring
      _ ≤ C * X ^ (α / 2) := mul_le_mul_of_nonneg_right hC32 (Real.rpow_nonneg hXpos.le _)

end KcLem115V2

theorem Conjectures.Goldbach.KcTargetLem115MoebiusCharactersV2 : (∀ (α A : ℝ), 0 < α → α ≤ 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ A → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ t : ℝ, |t| ≤ X → ∀ u v : ℕ, u ≤ v → X ^ α ≤ (u : ℝ) → (v : ℝ) ≤ 2 * X ^ α →
      ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤
      C * X ^ (α / 2) / (Real.log X) ^ A) := by
  exact KcLem115V2.core
