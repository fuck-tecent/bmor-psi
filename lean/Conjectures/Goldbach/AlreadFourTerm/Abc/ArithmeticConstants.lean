import Conjectures.Goldbach.AlreadFourTerm.Abc.DegreeContinuity
import Conjectures.Goldbach.AlreadFourTerm.Abc.LocalFieldQuantities
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M79669 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]
theorem uNeIdeal_2 (hM : NumFieldIdealCond_8) (hL : MaxDerivationCond) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      varLocalHeight u ≤ logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLeLogDiscr : 0 ≤ logDiscr F := by linarith [oneBound_5 F]
  have hNUImpl : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 hNUImpl
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 hNUImpl
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Aux : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, hUBound_3, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (logDiscr F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : varLocalHeight u ≤ logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold varLocalHeight
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (logDiscr F) * t) :=
          Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hOneLeLogDiscr) ht1Aux) hh)
      _ = logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have hspImpl : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 hUBound_3
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [normFinrankEqLog, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 hMatrixBound_9).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hMatrixBound_9, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * varLocalHeight u ≤ finrank ℚ F * logDiscr F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * varLocalHeight u
        ≤ (finrank ℚ F : ℝ) * (logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith
end DvdNotDvdNotUnit
theorem splitAux : ArithCondCond_4 := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLeLogDiscr : 0 ≤ logDiscr F := by linarith [oneBound_5 F]
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceEq_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh hGLeLam hm0 hmdImpl using fun j => uNeIdeal_2 hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have hspanA : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [hspanA, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _
    rw [normFinrankEqLog]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have diffExp : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [diffExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logDiscr F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdImpl j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logDiscr F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * logDiscr F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_8 hr) (mul_nonneg hd.le hOneLeLogDiscr)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : logNorm y ≤ finrank ℚ F * varLocalHeight y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (prodLeSum_4 hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * varLocalHeight (u j) ≤
        (ex r j : ℝ) * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have hAlgNeZero : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceEq_2 j))
      calc (k j : ℝ) * varLocalHeight (u j)
          ≤ k j * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg hOneLeLogDiscr (div_nonneg hAlgNeZero hd.le))
    have hq : logNorm y / finrank ℚ F ≤ varLocalHeight y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * varLocalHeight (u j)
        ≤ ∑ j, (ex r j : ℝ) * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * logDiscr F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * logDiscr F + logNorm y / finrank ℚ F :=
          (add_le_add) (mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_8 hr) hOneLeLogDiscr)
            (div_le_div_of_nonneg_right hAy hd.le)
      _ ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F := by push_cast; linarith
  · have hpr := normFinrankEq u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [normFinrankEqLog y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [hGLeLam j]; linarith) (by linarith)
end Arithmetic.F
end
end
/- P.M59609 -/
section
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
theorem aevalNeZero_5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
variable {F : Type} [Field F] [NumberField F]
theorem RelAevalAllRelData.completionE {s m κ d t : ℕ} {h o : ℝ} {z : LtA (lamEqMatrix d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : RelAevalAllRelData d (lamEqMatrix d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : lamEqMatrix d t * o ≤ h) (j : ℕ) :
    gam d (lamEqMatrix d t) s (lamE s d t) m κ (fun x => varLocalHeight (z x)) j + h ≤
      germFilter d s (lamE s d t) m κ j * intHt (Algebra.norm ℤ (z (mvPIffVal (lamEqMatrix d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have erA : (lamEqMatrix d t : ℝ) = 22 * w := by rw [hw, lamEqMatrix]; push_cast; ring
    have el : (lamE s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, lamE]; push_cast; ring
    have hPowEqDivDiv : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have submoduleGt_4 : h = 22 * w * y := by rw [hy]; field_simp
    have hPrimrecSuccEqZero_6 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← erA]
      exact hr
    have hy0 : 0 ≤ y := ho.trans hPrimrecSuccEqZero_6
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.facBd LtA.aevalEqCoeff (by simp)
    have h2 := fd.facBd LtA.b0A (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [erA, ← hy] at h3 h4
    have e6 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [erA, hPowEqDivDiv, e6] at h5
    have hT : (1 : ℝ) ≤ sm26 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold sm26; positivity))
    have := orthonormalEqNorm (S := varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A)) (a := varLocalHeight (z LtA.coeffGt) + varLocalHeight (z LtA.equivPerm_2))
      (N := intHt (Algebra.norm ℤ (z LtA.maxLeRange))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [gam, germFilter, mvPIffVal]
    rw [Nat.cast_mul, Nat.cast_sub (addLeLamEq s d t), erA, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.facBd LtA.a (by simp)
    have h2 := fd.facBd LtA.b (by simp)
    have h3 := fd.facBd LtA.c (by simp)
    have h4 : (8 * d : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast mulBoundAux_88 d t
    have := addLeMul_29 (κ := κ) (G := sgEquiv d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (sgEquiv d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast addLeSubgroupEquiv hd κ j) (by exact_mod_cast rangeLeSubgroupEquiv hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.notBallCountable
    simp only [gam, germFilter, mvPIffVal]
    rw [Finset.sum_range_succ]
    exact this
theorem liE : MaxCandidateOrderCond := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ finiteDimensionalAux_43 x h0 h1
  by_contra hcon
  have hL := oneBound_5 F
  have hN := abcStatementNonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := unfoldLe d t
  have hr' : (2 : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x +
      (lamEqMatrix d t * (cF d (lamEqMatrix d t) * logDiscr F) + J₀ * logDiscr F + Q * logDiscr F + logDiscr F) < AbcStatement.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [matrixAux_63, logDiscr]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (lamEqMatrix d t) * logDiscr F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have hMulEqLeMulOfOneLeRight_2 : (J₀ : ℝ) ≤ J₀ * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hLogLeJ : (Q : ℝ) ≤ Q * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJ0Aux : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ lamEqMatrix d t * o := mul_le_mul_of_nonneg_right hr' hONonneg_2
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x := by positivity
  have hδ : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (lamEqMatrix d t) finiteDimensionalAux_43 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hh1Impl : 1 ≤ h := by linarith
  have hDenLeH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJA⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJpImpl : 0 < J := by linarith
  obtain ⟨k1A, k2A, k3⟩ := powLeAdd_13 s (lamE s d t) m κ hd hr
  have mat41 : (50 * d : ℝ) ≤ powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := by exact_mod_cast k2A
  have mvPowerSeriesConstantCoeff_5 : ∀ y, 0 ≤ varLocalHeight (z y) / J := fun y => div_nonneg (valueNonneg_7 _) hJpImpl.le
  have normLeHouse : ∀ y, intHt (Algebra.norm ℤ (z y)) ≤ d * varLocalHeight (z y) := fun y => finiteDimensionalAux_43 ▸ normLeFinrank (z y)
  have notBallCountable : intHt (Algebra.norm ℤ (z LtA.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show varLocalHeight (z LtA.c) ≤ 2 * h by linarith [fd.facBd LtA.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [normLeHouse LtA.c]
  have nm : intHt (Algebra.norm ℤ (z LtA.m)) ≤ d * h :=
    (normLeHouse LtA.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hO F finiteDimensionalAux_43 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (lamEqMatrix d t) i)) (mvPIffVal _) (germFilter d s (lamE s d t) m κ)
    (fun y => varLocalHeight (z y) / J) (gam d (lamEqMatrix d t) s (lamE s d t) m κ fun y => varLocalHeight (z y) / J)
    (Algebra.norm ℤ (z LtA.c) * Algebra.norm ℤ (z LtA.m)) (by linarith) (by change Q * logDiscr F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJpImpl.ne').ge, by
      rw [div_le_iff₀ hJpImpl]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((relAux_5 hr i).1.trans k1A), fun a => by
      have := mul_le_mul_of_nonneg_left (logHeightEqLog_2 (F := F) ((relAux_5 hr i).2 a)) hAevalGtElim
      rw [coeff_map, eq_intCast]
      change Q * varLocalHeight _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨k3 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [mvPIffVal]; linarith
      | succ j => simp only [mvPIffVal]; linarith, gamNonneg_2 hd _ _ _ _ _ mvPowerSeriesConstantCoeff_5 j, by
      have h2 := fd.completionE (s := s) (m := m) (κ := κ) hd hONonneg_2 (by linarith) j
      have h3 : 1 / (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJpImpl]
        nlinarith
      rw [gamEq_36 _ _ _ _ _ _ _ hJpImpl, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJpImpl.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((arithmeticBound _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (lamE s d t) m κ d (lamEqMatrix d t) _ hc hd hr (addLeLamEq s d t) le_rfl p hkp _ mvPowerSeriesConstantCoeff_5
  have evalEqMatrix_5 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (LtA (lamEqMatrix d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [evalEqMatrix_5] at hkill
  have hz := hkill _ hmem
  have submodAux_54 := aevalNeZero_5 (hσ (z LtA.c)) fun hdvd => hPDvdM (hdvd.mul_right _)
  have mulNotMemNonunits := aevalNeZero_5 (hσ (z LtA.m)) fun hdvd => hPDvdM (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeffEq_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (submodAux_54 i)))
    (pow_ne_zero _ (pow_ne_zero _ (mulNotMemNonunits i)))) hz
end Arithmetic.modularCard
end
end
/- P.M98778 -/
section
namespace Arithmetic
open modularCard
def lamEqBlockSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ := powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
def matrixBlockSize (B blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixAux_63 cF d t (B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))) ((B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t)) + 1) * blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))
def constantSizeCAux_7 (B constantSizeC : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeC k) + B (constantSizeC k) + 1) * constantSizeC k
def arithmeticAux_246 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n
def NumFieldRulesCondCond (B : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → T.ValConj (B T.k) (B T.k)
def CardCond_5 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
theorem cardCondConstantSizeC {B constantSizeC : ℕ → ℕ} (mBImpl : Monotone B) (hM : NumFieldRulesCondCond B) (hC : CardConstantSizeCCond constantSizeC) :
    CardCond_5 (constantSizeCAux_7 B constantSizeC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))
theorem abcStatementRelativeInequalityAt_3 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : CardCond_5 B) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hc : MvPMonic s memSupportIffCoeffSum kf) (d t : ℕ) :
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  refine liE cF hF hA s _ _ d t _ _ hd (hc (lamE s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) hd (unfoldLe d t)
  rw [lamEqBlockSize]
  generalize powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl))
theorem computableConstantSizeC {B constantSizeC : ℕ → ℕ} (cBImpl : Computable B) (mvPolyBound : Computable constantSizeC) : Computable (constantSizeCAux_7 B constantSizeC) :=
  coeffMemW (coeffEq (coeffEq (cBImpl.comp mvPolyBound) (cBImpl.comp mvPolyBound)) (computableGtC 1)) mvPolyBound
theorem computableBlockSize_2 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (cBImpl : Computable B) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (cm : Computable memSupportIffCoeffSum) (mat23 : Computable kf) : Computable₂ (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf) := by
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2)) := cBImpl.comp h1
  exact computableGtMatrix_2 cc Computable.fst Computable.snd h2 (coeffMemW (coeffEq h2 (computableGtC 1)) h1)
theorem computableAux_25 {A : ℕ → ℕ → ℕ} (isAdicIdeal2 : Computable₂ A) : Computable (arithmeticAux_246 A) :=
  computableGtPow (computableGtC 3) (isAdicIdeal2.comp (computableGtC 1) Computable.id)
end Arithmetic
end
/- P.M49103 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section valEqZero23
end valEqZero23
abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (constantSizeC k)) × (Fin s → Fin (k * k * constantSizeC k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
variable {ι κ φ s k}
def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (constantSizeC k : ℝ≥0)
def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (constantSizeC k : ℝ)
variable (κ)
variable {κ}
variable (κ)
open Classical in
def sections (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
    ((Finset.univ : Finset (ι → Fin (trEnd ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
open Classical in
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 := fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0
open Classical in
def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ sections κ n i ⊓ natAddZeta κ n }
def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j
def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := constantSizeC k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
open Classical in
def univToList_3 : List FinRules := (Finset.univ : Finset (CardZModCond ι φ s k)).toList.map (subgroupElim_2 ι κ φ n s k)
end subgroupElim_2
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
end valBd9
end Arithmetic.ConstTuple
end
end
/- P.M38318 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
def C2Impl : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ smDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) →
        Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
end Arithmetic.ConstTuple
end
end
/- P.M16726 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def finrankSubfield (x x' : sm6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResGeo.PFC p) (smSm3 p dep N y x') : ℝ) -
    Module.finrank (ResGeo.PFC p) (smSm3 p dep N y x ⊓ smSm3 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end
def MvPolyAlgNumbers : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : sm6 (IhCases ι V)),
  x.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x).dualAnnihilator ∧
  comapA p dep N y x x' = finrankSubfield p dep N y x x' ∧
  0 ≤ comapA p dep N y x x' ∧ comapA p dep N y x x' ≤ 1 ∧
  (smSm3 p dep N y x' ≤ smSm3 p dep N y x → comapA p dep N y x x' = 0) ∧
  comapA p dep N y x x'' ≤ comapA p dep N y x x' + comapA p dep N y x' x'' ∧
  comapA p dep N y x (x' ⊓ x'') ≤ comapA p dep N y x x' + comapA p dep N y x x'' ∧
  comapA p dep N y (x ⊔ x') x'' ≤ comapA p dep N y x x'' + comapA p dep N y x' x''
def PrimeDepCond_11 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : sm6 (IhCases ι V)) (F : psIdl (ResGeo.PFC p) dep),
  ev (ResGeo.PFC p) dep (wittVec2 p (ResGeo.PFC p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), ∃ h : F * G ∈ smDep5 p dep (ResGeo.PFC p) N,
      (⟨F * G, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ smSm3 p dep N y x') →
  (Module.finrank (ResGeo.PFC p) (smDep6 p dep (ResGeo.PFC p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) ≤
    comapA p dep N y (.atom (.t v Finset.univ θ)) x'
end Arithmetic.ConstTuple
end
end
/- P.M35376 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
def PrimeDepCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y) (valLtOne2 T) θ ≤
    smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y') (valLtOne2 T') θ
end Arithmetic.ConstTuple
end
end
/- P.M37643 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
def ArithCond_601 : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArBd → 1 ≤ Q → 0 < J → Arithmetic.E.AdmRules T Q J q y e → ∀ v l, 0 ≤ Arithmetic.intHt (y v l) / J ∧ Arithmetic.intHt (y v l) / J ≤ 3
def ArithCond_621 : Prop := ∀ (T : Arithmetic.FinRules) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → Arithmetic.E.AdmRules T Q' J q y e → Arithmetic.E.AdmRules T Q J q y e
def ComputableMonotoneCond_7 : Prop := ∀ RelAevalAllRelData FP : ℕ → ℕ, Computable RelAevalAllRelData → Computable FP → Monotone RelAevalAllRelData → Monotone FP →
  Computable (fun k => FP (2 * k * RelAevalAllRelData (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * RelAevalAllRelData (20 * k ^ 4)) + 1)
end Arithmetic.E.AtomRulesTh
end
/- P.M71588 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
section
variable {ι κ φ : Type} {s : ℕ}
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)
def ijA (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithCarrier ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ ijA q z u j f,
      ((q : ℤ) ^ logMvPoly n k q J * (q : ℤ) ^ (ijA q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ logMvPoly n k q J * (q : ℤ) ^ (ijA q z u j f + 1) -
        ((q : ℤ) ^ logMvPoly n k q J * (q : ℤ) ^ (ijA q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithCarrier ι φ s → ℕ
  | Sum.inl l => logMvPoly n k q J * zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => logMvPoly n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![ijA q z u j f, logMvPoly n k q J * supportSup (zilberHeights n k τ) (u j f), ijA q z u j f + 1,
      logMvPoly n k q J + 1] : Fin 4 → ℕ) a
end
end Arithmetic.E.ConstStmt
end
end
/- P.M54017 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumField
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}
end Pow
section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk
theorem intermediateFieldBound_6 (hs : s ≤ k) : 3 ≤ intermediateFieldAux_2 k s * constantSizeC k := by
  have hk0Aux : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : intermediateFieldAux_2 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [eCImpl]; field_simp
    rw [inrEq_2, mvPolyBound, if_neg one_ne_zero, e1, mvPolyGt, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have h6Aux : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine h6Aux.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h8Aux : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h8Aux
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num
end Arithmetic.ConstTuple.ContainsSpecialLinearNumField
end
end
/- P.M89925 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / constantSizeC k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalEq x i)
open Classical in
def HeightGap (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
def MatPosBits (x : CardZModCond ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => intHt (eval z (u i f)) / J)
def CoreH (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]
end
def ConstantSizeCIntermediateField : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  arTuple k s s / constantSizeC k < (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < intermediateFieldAux_2 k s ∧ 2 ≤ intermediateFieldAux_2 k s * constantSizeC k ∧
  intermediateFieldIoc_2 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → gBA d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBA d n k s + 2) ^ k + 8) ≤ constantSizeC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k ∧
  (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3)
def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < constantSizeC k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd
def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ natIdealEq_2 i f)
def MvPolyCardCond_23 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → CharZeroH k Q J F →
  intHt (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))
def CardMvPolyCond_18 : Prop := MvPolyCardCond_23 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J →
    EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ → MaxSubgroupCond x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (constantSizeC k : ℝ) ≤ intHt (eval z (u i f)) / J) →
    (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)
def CardMvPolyCond_20 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
    ∃ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) ∧ MatPosBits x J z u g τ γ
def CardMvPolyCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ),
    MaxSubgroupCond x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N,
          (⟨_, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i)
def evalDistinct_5 : Prop := MvPolyAlgNumbers → PrimeDepCond_5 → C2Impl → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / constantSizeC k
def EvalDistinctCardCond : Prop := MvPolyAlgNumbers → PrimeDepCond_11 → PrimeDepCond_5 → C2Impl → CardMvPolyCond → evalDistinct_5 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    MaxSubgroupCond x g τ γ → NullSF n s k p z ρ u g τ γ
end Arithmetic.ConstTuple
end
end
/- P.M72764 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)
def IsSuppBelow (y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (w : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (Q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p _ N y w
end
def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (constantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)
def CardMvPolyCond_6 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      IsSuppBelow p N y' (sections κ n i ⊓ natAddZeta κ n) (supId (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
          (monomial B 1)) * A)
def CardMvPolyCond_7 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      IsSuppBelow p N y' (sections κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)
def CardMvPolyCond_8 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        IsSuppBelow p N y' (sections κ n i) (supId (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)
def MvPolyPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B : ProjH (fun _ : κ => n), supId (κ := κ) (φ := φ) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) ∈
    smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)
def ArithConstantTupleCond : Prop := PrimeDepCond_5 → ConstantSizeCIntermediateField → CardPrimeCond_2 → MvPolyPrimeCond_2 → CardMvPolyCond_6 → CardMvPolyCond_7 → CardMvPolyCond_8 → CardMvPolyCond
end Arithmetic.ConstTuple
end
end
/- P.M60053 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}
theorem evalLeSubmodSubmod (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x ⊓ smSm3 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊓ x'.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x ⊔ smSm3 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'
theorem submodSubmodLeDep (x : sm6 (IhCases ι V)) :
    (smSm3 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
      mvPolyIffAeval p dep (ResGeo.PFC p) N (x.eval (submodSubfield_11 p dep N y)) := by
  have h := depIff.1 (evalLeSubmodSubmod (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (smSm3 p dep N y x).dualAnnihilator =
      natEqPoly p dep (ResGeo.PFC p) N ((smSm3 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype) := by
    rw [natEqPoly, Submodule.comap_map_eq_of_injective (smDep5 p dep (ResGeo.PFC p) N).injective_subtype]
  rw [e, depEq_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]
end
theorem submodEqDep_3 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (sm6.atom (IhCases.t v Finset.univ θ) : sm6 (IhCases ι V)).eval (submodSubfield_11 p dep N y) =
      natEqPoly p dep (ResGeo.PFC p) N (smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y v)) (valLtOne2 Finset.univ) (θ * N)) :=
  rfl
theorem depSubmodDep : PrimeDepCond_11 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N),
      F * Q ∈ mvPolyIffAeval p dep (ResGeo.PFC p) N (x'.eval (submodSubfield_11 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (smDep5 p dep (ResGeo.PFC p) N).subtype) hA
    exact submodSubmodLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submodSubfield_11 p dep N y)) (θ := θ * N) hF hb
  rw [← submodEqDep_3 (N := N) (y := y) v θ] at key
  rw [comapA]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
end Arithmetic.ConstTuple
end
end
/- P.M31552 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section depAux_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]
theorem subfieldMembership_16 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
      (monomial B 1) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p)) (ρ c)) := fun c => by
    have h := ArFm.totalEval (SigDep.monotoneDep (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1 (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA
end depAux_159
theorem mvPolyCastRingHom : MvPolyPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact supEq_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supEq_7 (subfieldMembership_16 ρ hρ hn B)
end Arithmetic.ConstTuple
end
end
/- P.M44363 -/
section
namespace Arithmetic.E
open modularCard
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstTuple.constantSizeC k) + 1) * ConstTuple.constantSizeC k
def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
def PrimeZMODCondCond (T : FinRules) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.RulesSumCond_2 p N y' fun v l => intHt (y v l) / J
def ArithCond_649 (F : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → (∀ l, T.τ l ≤ 1) → PrimeZMODCondCond T (F T.k) (F T.k)
def PrimeNeZeroCond_75 (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (σ : ℝ)
      (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧
      ResGeo.LocU (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesSumCond T (fun x x' => RLat.rel (G.sub4 s ζ E σ y' x) (G.sub4 s ζ E σ y' x')) (fun v l => intHt (y v l) / J) (1 / m)
def ConstantMCond (F : ℕ → ℕ) : Prop := ∀ (T : FinRules) (s : UFRep) (m : ℕ), T.ArBd →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → PrimeNeZeroCond_75 T s m (F m) J
def ConstantMCondConstantMCond : Prop := ∀ D P : ℕ → ℕ, DepCardCond_2 D → ConstantMCond P → ArithCond_649 (constantM D P)
def CardComputableCond (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PairwiseIsCoprime ι κ φ n s k (F k) (F k)
def ComputableConstantCCond : Prop := ∃ F : ℕ → ℕ, Computable F ∧ CardCond_5 F
def ConstantCConstantHCond : Prop := ∀ F : ℕ → ℕ, ArithCond_649 F → CardComputableCond (constantC F)
def IsPoslyHomog : Prop := ∀ F : ℕ → ℕ, CardComputableCond F → CardCond_5 (constantH F)
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n A : ℕ, AbcStatement.RelativeAt 1 (1 / (n + 1)) A → AbcStatement.NaturalInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)
theorem derivativeConstantAux {D P : ℕ → ℕ} (hD : DepCardCond_2 D) (hP : ConstantMCond P) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : IsPoslyHomog) :
    CardCond_5 (derivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))
def BlockSizeComputableCond : Prop := ∀ (blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSize → Computable₂ cF → BlockSizeCardCond blockSize → NumFieldLmulCharpolyCond cF →
  CardPrimeCond → MaxCandidateOrderCond → ComputableCond_25 → ComputableConstantCCond → AbcStatement.ComputableRelativeAbc
def AbcStatementComputableRelativeAbc : Prop := AbcStatement.ComputableRelativeAbc → AbcStatement.ComputableNaturalAbc
def ComputableAuxConstantCond : Prop := Computable auxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant D P)
theorem abcStatementComputableRelativeAbc (h : AbcStatement.ComputableRelativeAbc) : AbcStatement.ComputableRelativeAbcFixedExponent :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩
end Arithmetic.E
end
end
/- P.M02726 -/
section
namespace Arithmetic.E.PosMatSubD
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower m n
end Arithmetic.E.PosMatSubD
end
/- P.M79687 -/
section
namespace Arithmetic.E.PosMatSubD
def PrimrecCond : Prop := Primrec₂ fun a b : ℕ => a ^ b
def PrimcodableComputableCond : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)
def PrimcodableComputableCond_2 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)
def ComputableTowerCond : Prop := Computable₂ tower
def TowerCond_12 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ tower m n ∧ (m ≤ m' → n ≤ n' → tower m n ≤ tower m' n') ∧
    tower m (tower m' n) = tower (m + m') n ∧
    ∀ a b : ℕ, a ≤ tower m n → b ≤ tower m n →
      a + b ≤ tower (m + 3) n ∧ a * b ≤ tower (m + 3) n ∧ a ^ b ≤ tower (m + 3) n
end Arithmetic.E.PosMatSubD
end
/- P.M28530 -/
section
namespace Arithmetic.E.MonicCond
def mBImpl (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def inlA2 (N : ℕ) : ℕ := (N + 1) * N
def inlAux_14 (S N : ℕ) : ℕ := inlA2^[S] N
def boundedDegreeMvPoly_6 : ℕ := 6
def mvPolyBound : ℕ := 22
def isAdicIdeal2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
def submodAux_50 : ℕ := isAdicIdeal2 + 3
def inlAux_6 (l : ℕ) : ℕ := mBImpl boundedDegreeMvPoly_6 l
def inlAux_18 (l : ℕ) : ℕ := inlAux_14 (2 * inlAux_6 l) (2 * (8 * (inlAux_6 l + 1) ^ 2 * (l + (isAdicIdeal2 + 2))))
theorem submodEq_49 : submodAux_50 = 54 := rfl
end Arithmetic.E.MonicCond
end
/- P.M09089 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
def PrimeNeZeroCond_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
    (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
      |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ
def DepCond_14 : Prop := G.DepNeZeroDep → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepCondDepCond dep C 1 → ε ≤ 1 → 100 * ((sgEval dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : PPM.WittGeo.BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.SrLam (PPM.WittGeo.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
def MaxMinMaxCond : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxAux_15 b ∧ maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧
    maxAux_15 b * k * minMax_2 b k ≤ 1 / k
def ComparisonConstantMaxCond : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧
  maxSqrt b n (minMax_2 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧
  max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstant b n k
def ArithConstantFamilyCond_12 : Prop := MaxMinMaxCond → ComparisonConstantMaxCond
def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonal
end Arithmetic.E.ConstantFamily
end
end
/- P.M37572 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
theorem primrecUnpaired : PrimrecCond := Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem coeffEqPrimrec : PrimcodableComputableCond := fun _ _ _ _ hf hg =>
  ⟨coeffEq hf hg, coeffMemW hf hg, computableGtPow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩
theorem keyRec : PrimcodableComputableCond_2 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _
theorem keyTower : ComputableTowerCond := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = tower m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (keyRec (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computableGtPow (computableGtC 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _
end Arithmetic.E.PosMatSubD
end
/- P.M41728 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
def ComputableLamEqCond : Prop :=
  PrimrecCond → PrimcodableComputableCond → ∀ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum → Computable kf →
    Computable₂ fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
def ComputableMatrixCond_7 : Prop :=
  PrimrecCond → PrimcodableComputableCond → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => matrixAux_63 cF d t (J d t) (Q d t)
def ComputableBlockSizeCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable blockSize
def ComputableConstantTupleCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable ConstTuple.constantSizeC
def ComputableArithCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable₂ Arithmetic.F.arithmeticAux_18
end Arithmetic.E.PosMatSubD
end
/- P.M70548 -/
section
namespace Arithmetic.E
open modularCard
def constZeroA : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
def A0A : ℕ → ℕ → ℕ := matrixBlockSize constZeroA blockSize F.arithmeticAux_18 MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
def smMat5 : ℕ → ℕ := arithmeticAux_246 A0A
def MonicCondSubmodCond : Prop := MvPMonic MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
section
variable (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : IsPoslyHomog) (hO : BlockSizeCardCond blockSize)
  (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond)
include hD hP h₁ h₂ h₃ hO hF hA hc
theorem abcStatementRelativeInequalityAt_7 (d n : ℕ) : AbcStatement.RelativeAt d (1 / (n + 1)) (A0A d n) :=
  abcStatementRelativeInequalityAt_3 (derivativeConstantAux hD hP h₁ h₂ h₃) hO hF hA hc d n
theorem abcStatementNaturalInequalityAt_7 (hN : NaturalInequalityAtOfLogRadicalBound) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (smMat5 n) :=
  hN n _ (abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)
theorem abcStatementComputableRelativeAbc_5 (continuousGtFderiv : Computable ConstantFamily.comparisonConstantDiagonal) (cBImpl : ComputableAuxConstantCond) (isAdicCompleteSpan : Computable blockSize) (cF : Computable₂ F.arithmeticAux_18)
    (cm : Computable MonicCond.inlAux_6) (mat23 : Computable MonicCond.inlAux_18) (hN : NaturalInequalityAtOfLogRadicalBound) : AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc :=
  have isAdicIdeal2 : Computable₂ A0A := computableBlockSize_2 _ (cBImpl.2 _ _ continuousGtFderiv cBImpl.1) isAdicCompleteSpan cF cm mat23
  ⟨⟨A0A, isAdicIdeal2, abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc⟩, smMat5, computableAux_25 isAdicIdeal2, abcStatementNaturalInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end
end Arithmetic.E
end
/- P.M26400 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace UnpairedMulOneDivCancelTheory
theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith
theorem powBoundAux_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith
theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxAux_15 b := by
  have h : 0 ≤ maxAux_30 b (coeffEqF b) := by unfold maxAux_30 isAdicIdeal2 cVImpl; positivity
  unfold maxAux_15
  have := le_max_right (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
  linarith
theorem maxLePow_25 (b : ℕ) (hb : 1 ≤ b) : maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := powBoundAux_1589 b hb
  have hc0 : |coeffEqF b| = 65 * (b : ℝ) + 5 := by
    unfold coeffEqF
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hB2 (by linarith)
  have pairIdentity : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3A : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxAux_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_30, isAdicIdeal2, cVImpl, hc0]; nlinarith
  have indepAux_40 : maxAux_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_28, maxAux_30, maxAux_45, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hLogBd47 : maxAux_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_22, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have loc62 : maxAux_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_37, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBd47 loc62) indepAux_40) hT
  unfold maxAux_15
  nlinarith
theorem minMaxPos (b k : ℕ) (hk : 1 ≤ k) : 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxAux_15 b * k * minMax_2 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := maxNonneg_7 b
  have hTotalLePow : 0 ≤ maxAux_15 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < maxAux_15 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < minMax_2 b k := by unfold minMax_2; exact lt_min one_pos (lt_min h1 h2)
  have e1 : minMax_2 b k ≤ 1 := by unfold minMax_2; exact min_le_left _ _
  have e2 : minMax_2 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3A : minMax_2 b k ≤ (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3A hTotalLePow
    have h4 : maxAux_15 b * k * ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith
def mat52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def matrixAux_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * mat52 b k + 2 * b)
def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * mat52 b k ^ (b + 2)) ^ (8 * n ^ 2)
def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * mat52 b k ^ 3 * matrixAux_63 b n k ^ 2
theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * mat52 b k ^ 3 * matrixAux_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl
theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)
section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbImpl : b ≤ b') (hnn : n ≤ n') (hkkImpl : k ≤ k')
include hb hk in
theorem matrixPos_14 : 0 < mat52 b k := by
  unfold mat52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbImpl hkkImpl in
theorem matrixBound_254 : mat52 b k ≤ mat52 b' k' := by
  unfold mat52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbImpl
  gcongr
include hb hk hbbImpl hnn hkkImpl in
theorem matrixBound_232 : matrixAux_63 b n k ≤ matrixAux_63 b' n' k' := by
  unfold matrixAux_63
  have := matrixBound_254 hb hbbImpl hkkImpl
  gcongr
include hb hn hk in
theorem matrixPos_15 : 0 < matrixAux_63 b n k := by
  unfold matrixAux_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbImpl hnn hkkImpl in
theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : mat52 b k ^ (b + 2) ≤ mat52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbImpl hkkImpl) (by omega)
  have h3 : 3 ^ (25 + b) * mat52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * mat52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbImpl hnn hkkImpl in
theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbImpl hnn hkkImpl
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  gcongr
include hb hn hk hbbImpl hnn hkkImpl in
theorem comparisonConstantBound : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbImpl hnn hkkImpl) (by omega)
  gcongr
end mono
theorem comparisonConstantEq (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, mat52]
theorem coeffEq {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c
end UnpairedMulOneDivCancelTheory
open UnpairedMulOneDivCancelTheory in
theorem maxNonneg : MaxMinMaxCond :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩
open UnpairedMulOneDivCancelTheory in
theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbImpl hnn hkkImpl
  by_cases h : b * n * k = 0
  · rw [comparisonConstantEq b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbImpl hnn hkkImpl
open UnpairedMulOneDivCancelTheory in
theorem ncardCard_2 : ComputableComparisonConstant := by
  have hidAux : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computableGtPow hidAux (computableGtC 2)
  have hE : Computable fun k : ℕ => mat52 (k ^ 2) k := by
    have h := coeffMemW (coeffMemW (coeffMemW (computableGtC 100) (coeffEq hb (computableGtC 1))) hidAux)
      (coeffEq (coeffMemW (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow hb (computableGtC 2))) (computableGtPow (coeffMemW (computableGtC 2) hb) hb)) hidAux) (computableGtC 1))
    exact h
  have hA : Computable fun k : ℕ => matrixAux_63 (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (computableGtC 4) hidAux) (coeffEq (coeffEq (computableGtC 5) (coeffMemW (coeffEq hb (computableGtC 2)) hE)) (coeffMemW (computableGtC 2) hb))
    exact h
  have hH : Computable fun k : ℕ => computableGt_20 (k ^ 2) k k := by
    have h := computableGtPow (coeffMemW (computableGtPow (computableGtC 3) (coeffEq (computableGtC 25) hb)) (computableGtPow hE (coeffEq hb (computableGtC 2))))
      (coeffMemW (computableGtC 8) (computableGtPow hidAux (computableGtC 2)))
    exact h
  have hY : Computable fun k : ℕ => computableGtMatrix (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 7) hidAux) hH) hb) (computableGtPow hE (computableGtC 3))) (computableGtPow hA (computableGtC 2))
    exact h
  have h := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
    (computableGtC 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
      (computableGtPow hY (coeffMemW (computableGtC 2) hb))) (computableGtC 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'
end Arithmetic.E.ConstantFamily
end
end
/- P.M69720 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
theorem computableComputableGt_4 : ComputableLamEqCond := fun _ _ s _ _ hm hk =>
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)
theorem computableAux_30 : ComputableMatrixCond_7 := fun _ _ _ _ _ hc hJA hQ => computableGtMatrix_2 hc Computable.fst Computable.snd hJA hQ
theorem coeffEqComputable : ComputableBlockSizeCond := fun _ _ =>
  coeffMemW (coeffMemW (computableGtC 32) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 2)))
    (coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtC 128) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 2)))
      (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5))) (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5))))
      (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 3))))
theorem coeffEqComputable_3 : ComputableConstantTupleCond := fun _ _ =>
  computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffEq Computable.id (computableGtC 4))))
theorem coeffEqComputable_4 : ComputableArithCond := fun _ _ =>
  coeffMemW (computableGtC 100) (coeffEq (coeffMemW (computableGtC 100) (computableGtPow (coeffEq Computable.fst (computableGtC 1)) (computableGtC 3)))
    (coeffMemW (coeffEq Computable.fst (computableGtC 1)) (computableGtPow Computable.snd (computableGtC 4))))
end Arithmetic.E.PosMatSubD
end
/- P.M26213 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith
theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)
theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)
def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)
variable {h y c c' a b : ℕ}
theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem BelowA.exp (ha : BelowA h y c a) : BelowA (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem BelowA.up (ha : BelowA h y c a) : BelowA (h + 1) y c a := ha.exp.lam2 Nat.lt_two_pow_self.le
theorem BelowA.belowMax (ha : BelowA (h + 1) y c a) (hb : BelowA h y c' b) : BelowA (h + 1) y (max c c' + 2) (a ^ b) :=
  (BelowA.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.lam2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha
theorem BelowA.belowAux_5 (ha : BelowA h (y + c) c' a) : BelowA h y (c + c') a := by
  rwa [BelowA, ← add_assoc]
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
theorem belowBlockSize : BelowA h y 30 (blockSize k) := by
  have n := @belowBelow h y hy
  have k1A := hk.add (n 1)
  have k2A := hk.add (n 2)
  exact (((n 32).mul (k1A.pow 2)).mul (((((n 128).mul (k2A.pow 2)).mul (k2A.pow 5)).add ((n 16).mul (k2A.pow 5))).add
    ((n 16).mul (k1A.pow 3)))).mono (by decide)
theorem belowConstantFamily_2 : BelowA (h + 1) y 80 (ConstantFamily.comparisonConstantDiagonal k) := by
  have n₀ := @belowBelow h y hy
  have n := @belowBelow (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).belowMax b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).belowMax ((n₀ 25).add b₀)).mul (E.belowMax (b₀.add (n₀ 2)))).belowMax ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.belowMax ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)
theorem belowConstantM : BelowA (h + 3) y 100 (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant k) := by
  have n := @belowBelow (h + 1) y hy
  have D := (belowConstantFamily_2 (le_add_right hy) ((belowBelow hy 20).mul (hk.pow 4)).isTranscendenceBasisA).belowAux_5
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)
theorem belowConstantZero : BelowA (h + 6) y 130 (constZeroA k) := by
  have n := @belowBelow (h + 6) y hy
  have S : BelowA (h + 3) y 12 (ConstTuple.constantSizeC (1000 * k ^ 8)) :=
    (((belowBelow hy 1000).mul (hk.pow 8)).add (belowBelow hy 4)).exp.exp.exp.mono (by decide)
  have M := (belowConstantM (le_add_right hy) S.isTranscendenceBasisA).belowAux_5
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)
omit hy hk
theorem monicCondLePow (S N : ℕ) : MonicCond.inlAux_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [MonicCond.inlAux_14]
  | succ S ih =>
    rw [MonicCond.inlAux_14, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [MonicCond.inlA2, MonicCond.inlAux_14]
    nlinarith
theorem belowLamEq (d t : ℕ) : BelowA 7 (lamE MonicCond.submodAux_50 d t) 300 (A0A d t) := by
  have e : lamE MonicCond.submodAux_50 d t = 100 * lamEqMatrix d t := by rw [lamE, lamEqMatrix, MonicCond.submodEq_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundAux_88 d t
  rw [A0A, matrixBlockSize, lamEqBlockSize, matrixAux_63]
  generalize lamE MonicCond.submodAux_50 d t = l at e ⊢
  generalize lamEqMatrix d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n := @belowBelow 1 l hy
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 (by omega)
  have D : BelowA 0 l 0 d := L.lam2 (by omega)
  have m0 : 2 * MonicCond.inlAux_6 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [MonicCond.inlAux_6, MonicCond.mBImpl, MonicCond.boundedDegreeMvPoly_6, pow_succ]
    omega
  have M : BelowA 0 l 8 (MonicCond.inlAux_6 l) := belowAux (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : BelowA 0 l 8 (2 ^ (2 * MonicCond.inlAux_6 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : BelowA 1 l 30 (MonicCond.inlAux_18 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (MonicCond.isAdicIdeal2 + 2) (by decide))))).add (n₀ 1)).up.belowMax S).lam2 (monicCondLePow _ _)).mono
      (by decide)
  have K : BelowA 1 l 40 (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (MonicCond.inlAux_18 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ MonicCond.submodAux_50 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).belowMax (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (belowBlockSize (le_add_right hy) K.isTranscendenceBasisA).belowAux_5
  have B := (belowConstantZero (le_add_right hy) O.isTranscendenceBasisA).belowAux_5
  have C : BelowA 0 l 20 (r * F.arithmeticAux_18 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @belowBelow 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)
theorem lamEqLePow_2 (d t : ℕ) : lamE MonicCond.submodAux_50 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : lamE MonicCond.submodAux_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamE, MonicCond.submodEq_49]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end LamStmt
open LamStmt
theorem towerBoundAux_4 (d n : ℕ) : A0A d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (belowLamEq d n) (monotoneTower 9 ((Nat.add_le_add_left (by decide) _).trans (lamEqLePow_2 d n)))
theorem towerBoundAux_22 (n : ℕ) : smMat5 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : BelowA 8 (lamE MonicCond.submodAux_50 1 n) 2 3 := belowAux (by rw [pow_add]; have := Nat.two_pow_pos (lamE MonicCond.submodAux_50 1 n); omega)
  exact le_trans ((h3.belowMax (belowLamEq 1 n)).mono (c' := 302) (by decide)) (monotoneTower 10 (lamEqLePow_2 1 n))
theorem relativeAbcWithCoarseTower (h : ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A0A d n)) : RelativeAbcWithCoarseTower := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_4 d n)) (zero_le_one.trans (oneBound_5 F))))
theorem naturalAbcWithCoarseTower (h : ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (smMat5 n)) : NaturalAbcWithCoarseTower := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_22 n)) (by positivity))
end Arithmetic.E
end
/- P.M42898 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.E
abbrev ConstantFamilyCond : Prop := ConstantFamily.ComputableComparisonConstant
abbrev ArithCond_324 : Prop := ComputableAuxConstantCond
end Arithmetic.E.PosMatSubD
end
/- P.M29895 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.E Arithmetic.modularCard
theorem coeffEqComputable_2 : ArithCond_324 := by
  have hC := coeffEqComputable_3 primrecUnpaired coeffEqPrimrec
  refine ⟨(computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffEq (coeffMemW (computableGtC 100000) Computable.id) (computableGtC 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have hmqAux : Computable (constantM D P) :=
    (hP.comp (coeffMemW (coeffMemW (computableGtC 2) Computable.id) (hD.comp (coeffMemW (computableGtC 20) (computableGtPow Computable.id (computableGtC 4)))))).of_eq
      fun k => rfl
  have hcqImpl : Computable (constantC (constantM D P)) := (coeffMemW (coeffEq (hmqAux.comp hC) (computableGtC 1)) hC).of_eq fun k => rfl
  exact (computableGtPow (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow Computable.id (computableGtC 8)))
    (coeffEq (hcqImpl.comp (coeffMemW (computableGtC 1000) (computableGtPow Computable.id (computableGtC 8)))) (computableGtC 1))) (computableGtC 2)).of_eq fun k => rfl
end Arithmetic.E.PosMatSubD
end
/- P.M54509 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
def sublatSub : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)
def RangeStepCond_2 : Prop := ∀ (A : AGG) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w'))
def RangeStepCond_4 : Prop := ∀ (A : AGG) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)
def ArBd : Prop := ∀ (A : AGG) (y : A.M.F) (a : ℤ) (k : ℕ), A.IsFinGenerated y →
  A.IsFinGenerated (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y) ∧ A.IsFinGenerated (AMAlg.natAbsShift (a : ℝ) (k : ℝ≥0) y)
def SupportMonomCond_2 : Prop := ∀ (A : AGG) (d : ArakDeg A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), BinFm.IntStep y ρ →
  d.D (AMAlg.natAbsShift (a : ℝ) (k : ℝ≥0) y) + d.D (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y) = d.D y
def SupportMonomDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.IsFinGenerated y → BinFm.IntStep y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y)
end Arithmetic.E.BdH
namespace Arithmetic.E.BdH
def SublatticeSubCond : Prop := sublatSub → RangeStepCond_2 → RangeStepCond_4
end Arithmetic.E.BdH
end
end
/- P.M56936 -/
section
noncomputable section
namespace Arithmetic.E.BdH
theorem resAux_10 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd => h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
theorem resAux_16 (e1 : E1Impl) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : IntegralAffineCharts) (isHomogEqSum : PrimesLogCond) (prodEqMul : LieSubringCond) (r1 : R1A)
    (r2 : CoeffNormFamCond) (oneLtVal : NumFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_2 :=
  have w := w1A i1A
  have n := evalEqOne oneLtVal fldNorm
  ⟨e1, e2, i1A, w, mk, isHomogEqSum, prodEqMul mk i1A w, r1, r2 r1, oneLtVal, fldNorm, n, resAux_10 n⟩
end Arithmetic.E.BdH
end
end
/- P.M52570 -/
section
noncomputable section
namespace Arithmetic.E.BdH
def SublatticeSubCond_2 : Prop := SpecialClosureComplexity ∧ SubLogCond ∧ AdicIndexBounds ∧ sublatSub ∧ RangeStepCond_2 ∧ RangeStepCond_4 ∧ ArBd ∧ SupportMonomCond_2 ∧ SupportMonomDegCond
theorem e3Aux (e3A : SpecialClosureComplexity) (e3' : SubLogCond) (e4 : AdicIndexBounds) (cs : sublatSub) (cg : RangeStepCond_2) (cc : SublatticeSubCond) (wf : ArBd) (wd : SupportMonomCond_2) (wbA : SupportMonomDegCond) : SublatticeSubCond_2 :=
  ⟨e3A, e3', e4, cs, cg, cc cs cg, wf, wd, wbA⟩
end Arithmetic.E.BdH
end
end
/- P.M54543 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A)
def DisjointRenamingCond (I : Finset MAI) (g : renamingGroup MAI) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K
structure SubgroupEquivBoxPminData (A : AGG) (I : Finset MAI) (Φ : A.M.F → ℝ) (ratFuncSubmodule : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y ratFuncSubmodule → BinFm.IntStep z ratFuncSubmodule → Φ y + Φ z - μ ≤ Φ ((APF.RMA.box (y) (z)))
  inv : ∀ g y, DisjointRenamingCond I g → A.IsFinGenerated y → BinFm.IntStep y ratFuncSubmodule → Φ y - a' * radius y.negShift ≤ Φ (A.toGsGeo.actFil g y)
  le : ∀ y, A.IsFinGenerated y → BinFm.IntStep y ratFuncSubmodule → Φ y ≤ a * radius y.negShift
end Arithmetic.E.ValMvP
end
end
/- P.M27980 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
def fEqFinrank : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.saMvP ((s : ℚ), 1) →
  (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.scale (((E.sumR : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd ((s : ℚ), 1))).pt.1
def IsWeightedHomogSingleCond_2 : Prop := ∀ (A : AGG) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), BinFm.IntStep y R →
  (A.pl ℓ).T.BddDegA ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a)) ≤ ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.scale (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a))) G
def logHeightDistinct : Prop := ∀ (A : AGG) (_ : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) →
  dist ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd (0, 1)))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.sumR / k) * PadicPure.rangeA2 E ℓ
def ComplexityBounds : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : sm6 α, x.ForAllA ok → BdH.submodAux_177 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : sm6 α, x.ForAllA ok → x'.ForAllA ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : sm6 α, x.ForAllA ok → BdH.submodAux_177 x ≤ N → -f (x.eval v) ≤ (3 * BdH.submodAux_177 x - 2) * e) ∧
  ∀ x x' : sm6 α, x.ForAllA ok → x'.ForAllA ok → BdH.submodAux_177 x + BdH.submodAux_177 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (BdH.submodAux_177 x + BdH.submodAux_177 x') * e
end Arithmetic.E.ValMvP
end
end
/- P.M90239 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}
def rangeBd (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBd k) := fun v w h => by
  simp only [rangeBd] at h
  exact Fin.ext (by omega)
def den : valSr → unifOnA
  | .fin _ => 1
  | .inf u => coeffEqSupp u
theorem evalE11 (𝔭 : valSr) (X Y : smVarieties) : 𝔭.natDeg X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valSr.natDeg, den, valSr.finInf]
theorem finInfDen {𝔭 : valSr} (h : 𝔭.SrLam R) : R.FilterExp2 𝔭.finInf ∧ R.FilterExp2 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UFTopUnif.cGt 1⟩, ⟨UFTopUnif.cGt 1, h.2.1⟩]
theorem denNeIsCoprime {𝔭 : valSr} (h : 𝔭.SrLam R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBd k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]
theorem tendstoGtLog {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.filterGtLog
theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.InlH y x.1) (hz : S.InlH z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RMA.radius (y i).negShift ^ 2 -
      k * (L i * RMA.radius (z i).negShift * RMA.radius (y i).negShift) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * idealEqLog x ^ 2 - k * (l * idealEqLog c * idealEqLog x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepH.InlH.tendstoGtLam hy).2.1
  have nz := (IndepH.InlH.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (IndepH.IntLog.tendstoBound_3 hy.1).1).sub ((IndepH.IntLog.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealCondData Z α γ w (k + 1) (rangeBd k) a)
abbrev mulMemMap (S : IndepH R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
theorem mvPolyAux_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemMap S a i) (S.d.D (F.mvPolyAux_7 i)) (RMA.radius (F.mvPolyAux_7 i).negShift) where
  exIsFac v := by rw [F.exIsFac, rangeBd, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.actAbsEq _ (F.rep.1.fin i)
  norm v := by
    have isMaxIffAlgMap : (F.g v i • F.mvPolyAux_7 i).negShift = F.g v i • (F.mvPolyAux_7 i).negShift := by
      rw [GsGeo.arLeftMat, L2F.negShift, GsGeo.sgMatEq]; rfl
    rw [F.z, isMaxIffAlgMap, RMA.radius, RMA.radius, ← dist_smul (F.g v i) (F.mvPolyAux_7 i).negShift 0, GsGeo.arLeftMat _ _ 0,
      GsGeo.exFilter]
theorem mvPolyEq_187 (i : ℕ) : (F.E i).z 0 = F.mvPolyAux_7 i := by
  rw [F.z, F.oneBound_33 0 rfl, Pi.one_apply, one_smul]
theorem tendstoGtLam7 : Tendsto (fun i => log7 S.c₀ (k + 1) (mulMemMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBd12 S (2 * a))
variable {x : S.X} {y : ℕ → S.A.M.F}
theorem valuationSubringBound_6 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (u i, 1))) :
    (valSr.fin u).depth R * idealEqLog x ^ 2 - k * ((valSr.fin u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.fin u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.fin u)).ν (S.inlLeDist a (S.K Z w))) := by
  have zero : (valSr.fin 1).depth R = 0 := by
    simpa [valSr.depth, valSr.u, UFTopUnif.logLeRk2] using UFTopUnif.limsupReal (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have mvP4 := S.valuationSubringEq_4 u 1 u 1 x (S.inlLeDist a (S.K Z w)) (by simp) hu zero (UFTopUnif.cGt 1) (by simp)
  rw [Nat.cast_one, one_smul] at mvP4
  rw [← mvP4]
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPoly_2 hu.2.1 hy F.rep) (tendstoGtLam7 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).fin S.hA.clsA3 hi
theorem valuationSubringBound_4 {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (1, u i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    (valSr.inf u).depth R * idealEqLog x ^ 2 - k * ((valSr.inf u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (S.inlLeDist a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ((k + 1) * mulMemMap S a i) ∧ BinFm.IntStep (F.mvPolyAux_7 i) (mulMemMap S a i) ∧
      (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mulMemMap S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, lamBd12 S (2 * a)] with i e hi hr
    have facBd : (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, facBd, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) facBd, ?_⟩
    · simpa [BinFm.Data.sumR, F.range, mulMemMap] using e.2
    · simpa only [mvPolyEq_187, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendstoGtLog hu).1.mul
    ((S.infAux_3 hu).logBd16 x (S.inlLeDist a (S.K Z w)) y F.mvPolyAux_7 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1
    (G := fun i => S.d.logBd16 (y i) (F.mvPolyAux_7 i) ((k + 1) * mulMemMap S a i) (mulMemMap S a i) (u i)) (lim.congr' ?_)
    (tendstoGtLam7 F) k ?_
  · filter_upwards [log] with i hi
    simp only [valSr.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).degLeN S.hA.clsA3 hi
theorem depthBound_3 {𝔭 : valSr} (h : 𝔭.SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
  have main : 𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ 𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
    cases 𝔭
    exacts [valuationSubringBound_6 F h hy (e.mono fun _ => And.left), valuationSubringBound_4 F h hy e]
  have depth := (tendstoGtLog h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.shortLipschitzWithLe a _, S.csInfLeInlCondLe hy, F.ht]
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end
/- P.M70859 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}
theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendstoGtCoeff * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]
theorem subLeDist_28 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms) (x z z' : S.X) :
    v.limTop x (v.ν z) - v.limTop x (v.ν z') ≤ idealEqLog x * dist z z' := by
  have zero : ∀ p, v.limTop 0 p = 0 := fun p => by simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 x p
  have := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
theorem polyE2 (hn : 0 < R.n) {𝔭 : valSr} (hNeA : α ≠ γ) (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogComponent : 𝔭.SrLam R)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (idealEqLog z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff * idealEqLog z₀) ≤
        𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) := by
  intro z₀ tendstoGtCoeff m
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA hz w (injectiveGtZMod_2 k) a
  rw [evalE11] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, opTgt⟩ := S.distInlCond hn F hZImpl hNeA k.succ_pos (injectiveGtZMod_2 k) hw 𝔭.finInf (den 𝔭)
    (finInfDen hWeightedHomogComponent).1 (finInfDen hWeightedHomogComponent).2 (denNeIsCoprime hWeightedHomogComponent k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendstoGtLog hWeightedHomogComponent).2
  have bGt := S.bGt hWeightedHomogComponent
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast opTgt, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depthBound_3 F hWeightedHomogComponent hy e) pos.le
  have distBd4 := mul_le_mul_of_nonneg_left (sumBound_40 k.cast_nonneg lower) depth
  have move : (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a z₀)) / (k + 1) ≤
      (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) / (k + 1) + tendstoGtCoeff * idealEqLog z₀ := by
    have evalBd := subLeDist_28 bGt x (S.inlLeDist a z₀) z₀
    rw [dist_comm] at evalBd
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendstoGtCoeff)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have moveEqStep := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog z₀ * idealEqLog x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((idealEqLog x ^ 2 - k * (idealEqLog z₀ * idealEqLog x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.natAbsEqMul2, bGt.natAbsEqMul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end
/- P.M16449 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem distGt (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valLePow3.limTop 𝔭 x (S.valLePow3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeA hZImpl hz hWeightedHomogComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    linarith [Real.log_nonneg hJA]
  set m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.inlLeDist a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendstoGtAtTop_11 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * idealEqLog (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, opTgt, elimBd4⟩ := IsCoprimeOneLeftIsCoprimeOneRightTheory.polyE2 (S := S) hn hNeA hZImpl hz' hWeightedHomogComponent hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) elimBd4⟩
private theorem existsFinCasesExacts {x y z : S.A.M.F} (hx : ∃ ρ, BinFm.IntStep x ρ) (hy : ∃ ρ, BinFm.IntStep y ρ)
    (hz : ∃ ρ, BinFm.IntStep z ρ) (v : Fin 3) : ∃ ρ, BinFm.IntStep (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]
private theorem InlH.lab {x : S.filterAux_6} {y} (h : S.InlH y x) (i : ℕ) : ∃ ρ, BinFm.IntStep (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩
variable {S} in
private theorem triLeDist {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) (i : ℕ) :
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i - RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i ≤
      RMA.radius (x' i) / S.lam i + RMA.radius (y' i) / S.lam i + RMA.radius (z' i) / S.lam i := by
  have evalBd := distBound_75 S.A.mass injectiveOnePoint (S.existsFinCasesExacts (InlH.lab S hx i) (InlH.lab S hy i) (InlH.lab S hz i))
    (S.existsFinCasesExacts (InlH.lab S hu i) (InlH.lab S hvAux i) (InlH.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at evalBd
  have triA := dist_triangle (S.triA (x' i) (y' i) (z' i)) (S.triA (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triA).trans evalBd.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right evalBd.2 (Nat.cast_nonneg _)⟩
variable {S} in
private theorem tendstoGtTri_2 {x y z : S.filterAux_6} {x' y' z'} (hx : S.InlH x' x) (hy : S.InlH y' y) (hz : S.InlH z' z) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((InlH.tendstoGtLam hx).1.add (InlH.tendstoGtLam hy).1).add (InlH.tendstoGtLam hz).1
  refine tendstoTendstoGt R.U (C := RMA.radius x + RMA.radius y + RMA.radius z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (RMA.valNN _) (Nat.cast_nonneg _))]
  exact (triLeDist hx hy hz hx hy hz i).2.trans hi
variable {S} in
private theorem triLeDist_3 {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) :
    (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) -
      (ultralimit R.U fun i => RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendstoGtTri_2 hx hy hz).sub (tendstoGtTri_2 hu hvAux hw))
    (((InlH.tendstoGtDist hx hu).add (InlH.tendstoGtDist hy hvAux)).add (InlH.tendstoGtDist hz hw))
    fun i => (triLeDist hx hy hz hu hvAux hw i).1
theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.InlH x' x.1) (hy : S.InlH y' y.1) (hz : S.InlH z' z.1) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := by
  have le := triLeDist_3 hx hy hz (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z)
  have ge := triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [SSImpl, le_antisymm ge le]
  exact tendstoGtTri_2 hx hy hz
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSImpl x y z - S.SSImpl x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep x') (S.inlCondRep y') (S.inlCondRep z')
end IndepH
end APF.Ultralimits
end
end
/- P.M06879 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits Ultralimits.BddDeg ResGeo
section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr
theorem windowSumBounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * winMass η ≤ zeta2 η Λ ∧ zeta2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * winMass η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub2 hη existsCongr (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombToNNRealThry.subLeAdd4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩
end Windows
theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + srMem J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendstoSubringMembership.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJA => ?_) (h.mono fun J hJA => ?_)
  · exact div_le_div_of_nonneg_right hJA.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJA.2 (hl J)).trans_eq (mul_div_assoc _ _ _)
section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr
end Side
theorem primesRes_3 {A : AGG} {d : ArakDeg A} (hB : resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => srMem3 J (Λ J) / lePrimes b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => cardLI θ (srMem J) (Real.log J ^ b)
  have largeAux := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * srMem J < 1 - θ :=
    (tendstoSubringMembership.const_mul 3).eventually_lt_const (by linarith)
  have log11 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n, PrimesResErr d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, largeAux, small, logLePow_6 b one_pos, eventually_ge_atTop 2]
      with J matNeZero ht small range hJA
    obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := memPosMem h0 h1 hη existsCongr hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := matNeZero (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
        (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
        fun l hl => (mem l hl).2.trans logBd17
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [srMem, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (comapSm3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := log11.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendstoGtAtTop_51 (by omega) 2 (largeAux.mono fun J ht => ?_), ?_⟩
  · exact rangeBdNonneg h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity)
  · simpa only [pow_one] using tendstoGtAtTop_51 (b := b) (by omega) 1 (f := fun J => srMem3 J (Λ J))
      (largeAux.mono fun J ht => by
        simpa only [pow_one] using sumLeMul4 h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity))
end APF.PPM.SideWindows
end
end
/- P.M60708 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
def CoprimeAbcStatementCond : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcStatement.ht ((a : ℚ) / c) = Real.log c
def HeightOneSpectrumIdealCond : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)
def InjectiveHeightOneSpectrumCond : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal
def CoprimeAbcStatementCond_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcStatement.logarithmicRadical ((a : ℚ) / c) ≤ Real.log (AbcStatement.naturalRadical (a * b * c))
def ArithCond_185 : Prop := HeightOneSpectrumIdealCond → InjectiveHeightOneSpectrumCond → CoprimeAbcStatementCond_2
def AbcStatementRelativeInequalityAt_7 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcStatement.RelativeAt d ε A → AbcStatement.RelativeAt d ε A'
def AbcStatementRelativeInequalityAt_6 : Prop :=
  CoprimeAbcStatementCond → CoprimeAbcStatementCond_2 → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcStatement.RelativeAt 1 ε A → AbcStatement.NaturalInequalityAt ε ((3 ^ A : ℕ) : ℝ)
end Arithmetic.E.PosMatSubD
end
