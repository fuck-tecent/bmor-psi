import Conjectures.Goldbach.AlreadFourTerm.Abc.IdealNorms
import Conjectures.Goldbach.AlreadFourTerm.Abc.RankComparison2
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M92612 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
theorem UFTopUnif.powBoundAux_359 (R : UFTopUnif) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have lim : Tendsto (fun i => K * R.J i ^ (-(t - s))) (R.U : Filter ℕ) (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp UFTopUnif.tendstoFilter).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hε, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have e : R.J i ^ s = R.J i ^ (-(t - s)) * R.J i ^ t := by rw [← Real.rpow_add hJA]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hJA.le t)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem tendstoGtLam_27 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
theorem oneLeLam_3 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) :=
  (S.tendstoGtLam_27.eventually_ge_atTop 1).and
    ((UFTopUnif.tendstoFilter.eventually_ge_atTop 1).and (S.lamLeExp.filter_mono R.hU))
theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.oneLeLam_3] with i ⟨hl, hJA, _⟩
  positivity
theorem powLeLam_11 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.powBoundAux_359 K h hε, S.oneLeLam_3] with i hi ⟨hl, hJA, _⟩
  rw [Real.rpow_one] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)) hε.le)
theorem logBound_146 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (8 * (2 + B * a) ^ (1 / 8 : ℝ))) (s := 3 / 4) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ ρ h0 hρ
  have J0A : 0 < R.J i := by positivity
  have facBd : ρ * (S.lam i * R.J i) ≤ R.J i ^ (2 : ℝ) := calc
    _ ≤ R.J i ^ (1 / 2 : ℝ) * (R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      gcongr
      exact hLamEqDivEqMulInv.trans (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num))
    _ = _ := by rw [← Real.rpow_add J0A, ← Real.rpow_add J0A]; norm_num
  have arg : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ (2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left facBd (mul_nonneg hB ha)
    have := Real.one_le_rpow hJA zero_le_two
    linarith
  have log : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_log (by positivity) arg).trans ((Real.log_le_rpow_div (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul J0A.le]
    norm_num
    ring
  refine le_trans ?_ hi
  calc _ ≤ C * R.J i ^ (1 / 2 : ℝ) * (8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by gcongr) log (Real.log_nonneg (by
          have : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
          linarith)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add J0A]
      ring
theorem rLeLam_2 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (2 * e ^ 4)) (s := 1 / 5) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ r h0 hr
  have pow : (S.lam i : ℝ) ^ 4 ≤ R.J i ^ (1 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hLamEqDivEqMulInv 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_trans ?_ hi
  calc _ ≤ C * r ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = C * (2 * r ^ 4) := by ring
    _ ≤ C * (2 * (e * S.lam i) ^ 4) := by gcongr
    _ = C * (2 * e ^ 4) * (S.lam i : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr
theorem tendstoGtMax_2 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have up : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 (a + 0)) :=
    S.tendstoGtLam_27.inv_tendsto_atTop.const_add _
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [S.oneLeLam_3] with i ⟨hl, _, _⟩
  · rw [le_div_iff₀ (by positivity), Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have h0 : (0 : ℝ) ≤ a * S.lam i := by positivity
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le
theorem lamBound_33 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually_le_const hc, S.oneLeLam_3] with i hi ⟨hl, _, _⟩
  rwa [div_le_iff₀ (by positivity)] at hi
end IndepH
end APF.Ultralimits
end
end
/- P.M39996 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
open IndepH (valEqZero7)
theorem suppEqSum {A : AGG} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).intE (n k ℓ) = 0) :
    ∃ (ν : AGG.CharZeroInj A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valEqZero7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valEqZero7 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ valEqZero7 (v k') → ℓ ∈ valEqZero7 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ valEqZero7 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => valEqZero7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun isRelBind f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjointSpan : Pairwise fun k k' => Disjoint (valEqZero7 (v k)) (valEqZero7 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (isRelBind h).disjoint_primeFactors (Finset.mem_subtype.1 h₁) (Finset.mem_subtype.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjointSpan h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjointSpan h) (hc ℓ k hℓ) hℓ
    rw [← e]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {u : ℕ → ℕ}
theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
theorem logPos5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valEqZero7 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)
theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valEqZero7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp
theorem valueNonneg_224 (n n' : S.MvPolyAevalCond) (i : ℕ) : 0 ≤ S.logFactor u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (logPos5 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
theorem nBound_24 (n n' n'' : S.MvPolyAevalCond) (i : ℕ) : S.logFactor u n n'' i ≤ 2 * S.logFactor u n n' i + 2 * S.logFactor u n' n'' i := by
  simp only [logFactor, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triA := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triA.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (logPos5 h).le]
theorem distLeLog_15 (n n' : S.MvPolyAevalCond) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logFactor u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (valEqZero7 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (logPos5 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using logPos5 h
    field_simp
  · rw [factorizationEqLog_2, logFactor]
    field_simp
variable (hu : (valSr.fin u).SrLam R)
include hu
theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R)) :=
  hu.2.1.filterGtLog.1
theorem finEq_5 : S.IntegralEqFilterCond u (fun _ _ => L2Pt.o) ∧ (S.surjIffVal (.fin u)).ν 0 = S.mvPEqEval u fun _ _ => L2Pt.o := by
  simpa only [RMA.valEqZero10, GeoPlace.intEq] using (S.finAux_3 hu).inlCond_2 0 _ repEqZero_2
theorem existsLinkFin (Γ : ℕ → Subgroup sgEquiv) (p : (S.surjIffVal (.fin u)).B)
    (hp : ∀ h : ProjVarsAux, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralEqFilterCond u n ∧ S.mvPEqEval u n = p ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finAux_3 hu
  obtain ⟨n, valLePow, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CAT0.distBound_87 (G := Γ i) (X := S.A.X) (valEqZero7 (u i)) (fun _ => logPos5)
    (fun ℓ => (S.A.pl ℓ).integralEqEq_5) (fun _ => L2Pt.o) (fun g ℓ => (S.A.intE3 ℓ g.1 L2Pt.o).2) (n i)
    fun g ℓ => ⟨S.A.B_pl_eq_univ ℓ ▸ Set.mem_univ _, (S.A.intE3 ℓ g.1 _).1.trans (valLePow.1 i ℓ)⟩
  choose n' h mem fix opTgt using one
  obtain ⟨existsCharZeroDet, submoduleGt_4⟩ := link.existsSmulInvSmulCastNeZero (fun i => h i) n valLePow
  have exMatFull := link.distEqPow _ _ existsCharZeroDet valLePow
  rw [← submoduleGt_4, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at exMatFull
  have close : Tendsto (S.logFactor u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.valueNonneg_224 _ _) (fun i => ?_) (by simpa using exMatFull.const_mul 2)
    rw [logFactor, logFactor, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (opTgt i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have sumGtNorm : S.IntegralEqFilterCond u n' := by
    obtain ⟨C, hC⟩ := valLePow.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.nBound_24 (u := u) n' n (fun _ _ => L2Pt.o) i]
  refine ⟨n', sumGtNorm, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.distEqPow _ _ sumGtNorm valLePow) close))
theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolyAevalCond} (hy : S.InlH y x.1) (hn : S.IntegralEqFilterCond u n) :
    Tendsto (fun i => (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R * (S.surjIffVal (.fin u)).limTop x (S.mvPEqEval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finAux_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp
theorem distLeLam2 {n : S.MvPolyAevalCond} (hn : S.IntegralEqFilterCond u n) {a : ℝ}
    (ha : (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) L2Pt.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.filterGtLog.2 dist_nonneg
  have lim := ((tendstoGtLog hu).pow 2).mul ((S.finAux_3 hu).distEqPow _ _ hn (S.finEq_5 hu).1)
  rw [← (S.finEq_5 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.oneLeLam_3]
    with i hi h2 ⟨hl, hJA, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.distLeLog_15 (u := u) n (fun _ _ => L2Pt.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp
end IndepH
end APF.Ultralimits
end
end
/- P.M16581 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.PPM.FramesWeightsTheory
open Ultralimits Ultralimits.UFTopUnif
section Frames
variable {n : ℕ}
theorem zEq_14 (Z : mat2 n → smVarieties) : rkE (0 : Pt unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [rkE]
def isTranscendenceBasisElim_2 (s : Finset (InrD n)) (y : Pt unifOnA) (Z : mat2 n → smVarieties) : mat2 n → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatId • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
theorem emptyEqZ (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]
theorem univEqFinrankEq_2 (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = rkE y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, rkE]
theorem insertEq_6 {s : Finset (InrD n)} {β : InrD n} (hβ : β ∉ s) (y : Pt unifOnA) (Z : mat2 n → smVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
theorem finrankEqDep_3 {P : (mat2 n → smVarieties) → Prop} {y : Pt unifOnA} {Z : mat2 n → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V)) : P (rkE y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
def matrixAux_388 {A : Type} [CommRing A] (y : Pt A) : (mat2 n → A) →+ (mat2 n → A) where
  toFun := rkE y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [rkE]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [rkE, Pi.add_apply, smul_eq_mul]
      ring
    · rfl
theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixAux_388 (n := n) y) := fun v =>
  ⟨rkE (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixAux_388, rkE]⟩
end Frames
section Weights
variable {n : ℕ}
theorem iffCastSuccLtLast {β : InrD n} : β.submatId = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [InrD.submatId]
  · simpa [InrD.submatId] using (Fin.castSucc_lt_last l).ne
theorem nBd2 (hn : 0 < n) (β : InrD n) : β.matDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]
def valIdL (hn : 0 < n) (β : InrD n) : Fin n := ⟨β.matDep, nBd2 hn β⟩
def comapEqVal (s t : InrD n → ℝ≥0) (α : mat2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1
theorem depAux_40 (hn : 0 < n) (s t : InrD n → ℝ≥0) : wt s t = elimAux_19 (fun α => valIdL hn α.1) (comapEqVal s t) := by
  funext q
  simp [wt, elimAux_19, elim7, valIdL, comapEqVal, Fin.ext_iff]
theorem depEqElim (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, false), j) = elim7 (valIdL hn β) (s β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
theorem depEqElim_2 (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, true), j) = elim7 (valIdL hn β) (t β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
theorem depAux_22 (s s' t t' : InrD n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
theorem depAux_36 (ξ : ℝ≥0) (s t : InrD n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
theorem depAux_38 (hn : 0 < n) {s t : InrD n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elim7] using congrFun h ((β, false), valIdL hn β)
  · simpa [depEqElim_2 hn, elim7] using congrFun h ((β, true), valIdL hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
theorem elimEq_20 (hn : 0 < n) {s : InrD n → ℝ≥0} (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elim7 (valIdL hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elim7]
  · simp [wt]
end Weights
theorem aEqZero_7 {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricCone.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄
variable {R : UFTopUnif}
theorem tendstoGtLog_26 : Tendsto (fun i => R.logA17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter
theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJA
  rw [mul_div_cancel_right₀ _ hJA.ne']
theorem logEqZero : R.FilterLogCond R.logA17 ∧ R.logLeRk2 R.logA17 = 0 :=
  tEq_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26
theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCond (fun i => t * R.J i) ∧ R.logLeRk2 (fun i => t * R.J i) = t := by
  refine tEq_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rwa [div_le_iff₀ hJA] at hi
theorem tendstoGtLog_4 {u : unifOnA} (h : R.FilterExp2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExp2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1
theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendstoFilter
theorem expBound_21 {u : unifOnA} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logA17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteIco.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [← add_div, ← add_div, div_le_iff₀ hJA] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJA, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _
theorem filterUpwardsExpBound {X : smVarieties} (h : R.MesUnif X R.logA17) (c : ℤ) : R.MatDer ((c : unifOnA) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 h.finEqRk _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : γ ≠ α)
    (u : unifOnA) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((prodMes.map (Z α i)).prod (prodMes.map ((u • Z γ) i))) :=
  ProbabilityTheoryMeasurableIdTheory.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeA).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()
end APF.PPM.FramesWeightsTheory
end
/- P.M07202 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits FramesWeightsTheory
def zMembership_2 (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : mat2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatId * R.J i
  | (_, true) => R.logA17
variable {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} {Z : mat2 R.n → smVarieties} {y : Pt unifOnA}
private theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 R.n) :
    R.FilterLogCond (zMembership_2 R τ α) ∧ R.logLeRk2 (zMembership_2 R τ α) = comapEqVal (fun β => τ β.submatId) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatId).1 (hτ β.submatId).2, logEqZero]
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCond_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 hτ α).1
  exact ⟨Z, hZImpl⟩
theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntLog R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (hτ l)
theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : IntLog R τ 0 := transLtGt hτ 0
private theorem depAux_69 (hy : IntLog R τ y) {V : mat2 R.n → smVarieties} (h : R.LocMeasureCond_2 V (zMembership_2 R τ)) (β : InrD R.n) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatId).1) (hy β.submatId).2)
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y) : R.LocMeasureCond_2 (rkE y Z) (zMembership_2 R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ)) h fun _ β hV => depAux_69 hy hV β
theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) : R.FilterPrimesPrimes (rkE y Z) fun p => rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := rkE y Z) (fun p => matrixAux_388 (rkBd p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixAux_388, rkE, rkBd]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
def existsFiniteDimensionalFinrank (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : W.X := W.K (rkE y Z) (wt s t)
def submatrixEq_2 (τ : Fin 7 → ℝ≥0) (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatId) 0
variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y)
include hn hτ h
section
include hy
theorem depEq_26 (s s' t t' : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t')) := by
  rw [existsFiniteDimensionalFinrank, depAux_22, W.toLimitGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depAux_36, W.toLimitGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank]
theorem depIff_2 {s t : InrD R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hn]
  refine ⟨aEqZero_7 W.toLimitGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toLimitGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
theorem depEq_20 {s t : InrD R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y β.submatId) (wt s t) (by simp) (LimitGeometry.FamA.famAux_2 hV).1 hV.cardCompTendsto
      (UFTopUnif.cGt 1) (hy β.submatId).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
theorem depEq_21 (s t : InrD R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = matA (existsFiniteDimensionalFinrank W Z y s t) (submatrixEq_2 W τ Z y) := by
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depAux_40 hn (fun β => τ β.submatId) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hn]
  exact ite_eq_right hj.ne'
theorem depEqZero_5 (s t : InrD R.n → ℝ≥0) : matA (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toLimitGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
theorem topDep {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) : W.toLimitGeometry.Top 𝔭 (submatrixEq_2 W τ Z y) := by
  let e : InrD R.n ↪ mat2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatId) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hn]
  exact W.topAux_21 hn hWeightedHomogComponent hd ((finrankEqDep_2 h hy).comp e) (valIdL hn) (t := fun β => τ β.submatId)
    fun β => ⟨(hτ β.submatId).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
theorem depAux_44 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (s s' t t' : InrD R.n → ℝ≥0) :
    W.toLimitGeometry.SmMat3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toLimitGeometry.matrixPos_3 hWeightedHomogComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogComponent hd _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
theorem finEq_2 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (e : y 6 = coeffEqSupp u) {s : InrD R.n → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatDer (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hd (o := valIdL hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depEq_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14, elimEq_20 hn hs, W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
theorem infEq_5 (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hd : (valSr.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixEq_2 W τ Z fun l => (y l : unifOnA)) = W.ν (.inf u) (submatrixEq_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixEq_2, submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  set w := wt (fun β : InrD R.n => τ β.submatId) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hd (valIdL hn β) (hV.addGtLog (β, false)) (hτ β.submatId).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatId * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatId)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toLimitGeometry.distLePow_8 hu (W.univAux_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  simpa using all
end APF.PPM
end
end
/- P.M61670 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero
  mulEqT
  prodGt_11 filterUpwardsExpBound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
def matrixDep_10 (R : UFTopUnif) (τ : ι → ℝ≥0) : mat2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (InrD.submatId β) * R.J i
  | (_, true) => R.logA17
variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMin R τ y)
include hn hd hτ h
end Arithmetic.G
end
end
/- P.M95714 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits RMA
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem zetaEqMul {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SmOnePt ζ κ κ₁ l) {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigAsymptotics.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
theorem addGt_67 {ζ ζ' : BotCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeA : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (opTgt : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : Ar5 ζ κ α γ a k e) :
    Ar5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, LocU fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealThry.updateGt hE hNeA isUnit_one (N v)
  have test := CombToNNRealThry.updateGt hE hNeA hβ χ
  have inj : Function.Injective fun v => oneCl (zMod32 (N v)) := CombToNNRealThry.injGtMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (opTgt E hE)
  have hr : 0 ≤ r := (valNN _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [opTgt E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBd, bound⟩ := distBd22 p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  have hEvalBdE := evalBd.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (opTgt _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBdE bound'
  set h := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set h' := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : cPair h w - cPair h w' ≤ k * r * δ := (matLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ opTgt _ test) dist_nonneg (by positivity))
  have second : cPair w' h - cPair w' h' ≤ (r + δ) * (k * δ) := (matLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBdE dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valNN _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matE w' h, matE w' h'] at second
  rw [matEqRange n κ, matEqRange n κ] at main
  rw [matEqRange n κ', matEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime
variable {R : UFTopUnif} (S : IndepH R) {ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n}
abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1
theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n), (LocU fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lam3,
    IsBigAsymptotics.lamStrictBd (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
variable {S}
theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (opTgt : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeA : α ≠ γ) (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logA := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logA
  filter_upwards [S.rangeAux_3 α γ a k _ hNeA ha analyticAtEqEval, opTgt x hx, size, logA.eventually_le_const analyticAtEqEval, IsBigAsymptotics.lamStrictBd (S := S)]
    with p toLexE opTgt size logA pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeA (fun E => opTgt E a) size toLexE E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logA
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]
theorem distEqFilterPrimes_2 (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [opTgt ε hε, hE] with p opTgt hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (opTgt (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp
theorem distEqFilterPrimes (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 opTgt hE j))
end APF.PPM.SideWindows
end
end
/- P.M23309 -/
section
noncomputable section
namespace Arithmetic
open modularCard
theorem FinRules.ValConj.mono {T : FinRules} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValConj J₀ Q) (hJA : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.ValConj J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJA) hJ') y ⟨hy.zero, hy.adm, fun v hvAux l => le_trans ?_ (hy.small v hvAux l), hy.wt, hy.mvPIffVal⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))
def CardConstantSizeCCond (constantSizeC : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → IntegerPrimeVanishingCriterion ι κ φ n s k ((J₀ + Q + 1) * constantSizeC k) ((Q + 1) * constantSizeC k)
def ComputableCond_25 : Prop := ∃ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum ∧ Computable kf ∧ ∀ l, IsDomIsUnit s l (memSupportIffCoeffSum l) (kf l)
theorem existsArith : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, IsDomIsUnit s l m κ :=
  APF.PPM.WCP.hNeIsHomog
theorem existsConstantSizeCBlockSize {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond cF)
    (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : IsDomIsUnit s (lamE s d t) m κ) :
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t
        ((J₀ + Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)))
        (((Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)) + 1) * blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) m κ hd (unfoldLe d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (LtA (lamEqMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hkkImpl) (h3.trans hkkImpl)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)
theorem abcStatementRelativeInequalityAt_2 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.RelativeAt d ε A) : AbcStatement.RelativeAt d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (abcStatementNonneg x)
  linarith
theorem existsNilCons (hM : ComputableMonotoneCond) (𝒯 : List FinRules) (h : ∀ T ∈ 𝒯, T.ArBd) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.ValConj J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)
theorem abcStatementUniform {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.Uniform := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, mvPEqZero2 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := existsArith
  obtain ⟨m, κ, hc⟩ := hs (lamE s d t)
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, abcStatementRelativeInequalityAt_2 ht.le (h J₀ Q hH)⟩
end Arithmetic
end
end
/- P.M85888 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
def windowTent {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def mvPolyChart (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2
def arithmeticAbelianHeights_7 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def arithmeticAux_18 (d r : ℕ) : ℕ := 100 * (arithmeticAbelianHeights_7 d + (d + 1) * r ^ 4)
def NumFieldLogDiscrCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F
def NumFieldIdealCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w
def NumFieldInfinitePlaceCond_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    varLocalHeight c ≤ AbcStatement.ht X + logDiscr F ∧ varLocalHeight a ≤ AbcStatement.ht X + logDiscr F + B ∧ varLocalHeight (c - a) ≤ AbcStatement.ht X + logDiscr F + B + 1 ∧
    finrank ℚ F * (AbcStatement.ht X - B) ≤ logNorm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * logDiscr F
def CastRingHomSeparableCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  uniqueFactorMonoidAux (Ideal.span {a}) + uniqueFactorMonoidAux (Ideal.span {c - a}) + uniqueFactorMonoidAux (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)
def ArH : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - uniqueFactorMonoidAux (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))
def NumFieldLogCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧ varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F
def NumFieldLogCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F ∧
    varLocalHeight s ≤ finrank ℚ F * varLocalHeight c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
def NumFieldAbcStatementCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (windowTent X) ∧ AbcStatement.ht (windowTent X) ≤ 2 * AbcStatement.ht X + 5
def NumFieldAbcStatementCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement.logarithmicRadical (windowTent X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2
def ArithCond_161 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖mvPolyChart^[i] z‖ →
  ‖mvPolyChart^[j] z‖ ≤ (2 : ℝ) * 16 ^ d
def BddDegA : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → 5 ≤ AbcStatement.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcStatement.ht x ≤ AbcStatement.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X
def RedData : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  ∃ z : LtA r → 𝓞 F, RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticAux_18 (finrank ℚ F) r * logDiscr F) z
def BddDegreeCond_14 : Prop := NumMap → NumFieldAbcStatementCond_8
def BddDegreeCond_4 : Prop := NumFieldAbcStatementCond_8 → NumFieldAbcStatementCond_3 → ArithCond_161 → BddDegA
def ArithCondCond_43 : Prop := NumFieldIdealCond_8 → NumFieldFinrankCond_62 → MaxDerivationCond → NumFieldInfinitePlaceCond_25
def ArithCondCond_4 : Prop := PrimePowerGroupingBound → NumFieldIdealCond_8 → MaxDerivationCond → ArH
def ArithCond_272 : Prop := NumFieldIdealCond_8 → MaxDerivationCond → NumFieldLogCond_30
end Arithmetic.F
end
end
/- P.M11848 -/
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
theorem mvPolyAux_596 (x : σ) : MonomTotalDegreeCond (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem prodMemCard_4 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, MonomTotalDegreeCond (F i) n) :
    MonomTotalDegreeCond (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvPolyAux_621
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Poly
theorem univMvPoly {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : MonomTotalDegreeCond (rkEqSm r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := prodMemCard_4 (n := r ^ 2) Finset.univ (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ ex r j)
    fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (mulMemBall hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this
theorem mvPolyAux_919 {r : ℕ} (hr : 1 ≤ r) : MonomTotalDegreeCond (mvP4 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := prodMemCard_4 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := prodMemCard_4 (n := r ^ 2) Finset.univ
        (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (mulMemBall hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this
theorem relAux_5 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Bd (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have scale := fun v => hP ▸ univMvPoly hr1 v
  have genEq := hP ▸ mvPolyAux_919 hr1
  have x := fun y : LtA r => mvPolyAux_596 y
  have sm41 := fun y : LtA r => (x y).valLePow (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((sm41 LtA.aevalEqCoeff).midFldGt (((scale 0).mul ((scale 2).mul (x (LtA.q 1)))).valLePow (by omega))).midFldGt
      (((scale 0).mul ((((x LtA.equivPerm_2).pow r).mul (scale 1)).mul (x (LtA.q 2)))).valLePow (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (sm41 LtA.b0A).midFldGt ((((scale 1).mul ((scale 2).mul (x (LtA.q 0)))).valLePow (n' := 6 * r ^ 4) (by omega)).midFldGt
      (((scale 1).mul ((((x LtA.coeffGt).pow r).mul (scale 0)).mul (x (LtA.q 2)))).valLePow (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((sm41 LtA.a).midFldGt ((((x LtA.coeffGt).pow r).mul (x LtA.aevalEqCoeff)).valLePow (by omega))).mono (by norm_num)
  · exact ((sm41 LtA.b).midFldGt ((((x LtA.equivPerm_2).pow r).mul (x LtA.b0A)).valLePow (by omega))).mono (by norm_num)
  · have := ((sm41 LtA.c).midFldGt (sm41 LtA.a)).midFldGt (sm41 LtA.b)
    rw [sub_sub] at this
    exact this
  · have := ((sm41 LtA.m).midFldGt (((x LtA.s).mul (x LtA.b)).valLePow (by omega))).midFldGt (((x LtA.t).mul (x LtA.a)).valLePow (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((sm41 LtA.maxLeRange).midFldGt (genEq.valLePow (by omega))).mono (by norm_num)
section Field
variable {F : Type} [Field F] [NumberField F]
theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
theorem logHeightEqLog_2 {c : ℤ} (hc : |c| ≤ 3) : varLocalHeight (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold varLocalHeight
  linarith
end Field
end Arithmetic.modularCard
end
end
/- P.M50505 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
section aux
variable {F : Type} [Field F] [NumberField F]
theorem valueNonneg_452 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
theorem oneLeLogDiscr_2 : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
theorem houseBound_14 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h
theorem lBound_8 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : varLocalHeight x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L
theorem logBound_676 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ varLocalHeight x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold varLocalHeight
  exact Real.log_le_log hpos ((houseBound_14 w _).trans (le_max_right _ _))
theorem infinitePlaceEqNormFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
theorem infinitePlaceEqFinrank_4 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq
theorem multBound_5 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num
theorem kEq_7 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
end aux
theorem finrankFinrankPos_37 : ArithCond_272 := by
  classical
  intro matrixCond_93 _ F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have inlInr : 0 ≤ logNorm y := by
    unfold logNorm
    apply Real.log_nonneg
    have : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
    exact_mod_cast Int.one_le_abs this
  have hOneLeLogDiscr : 1 ≤ logDiscr F := oneLeLogDiscr_2
  set g : InfinitePlace F → ℝ := fun w => (logNorm y / finrank ℚ F - Real.log (w (y : F))) / r with finitePlaceLog_9
  have hrgImpl : ∀ w : InfinitePlace F, (r : ℝ) * g w = logNorm y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [finitePlaceLog_9]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (logNorm y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [finitePlaceLog_9]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, infinitePlaceEqFinrank_4, infinitePlaceEqNormFinrank y hy]
    have : (finrank ℚ F : ℝ) * (logNorm y / finrank ℚ F) = logNorm y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) = finrank ℚ F * logDiscr F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * logDiscr F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, infinitePlaceEqFinrank_4, hg, add_zero]
  have hprodA : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top] <;> simp
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := matrixCond_93 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) hprodA
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have hLogEqBy_94 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ logDiscr F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hLogEqBy_94 w])
  have hsplit : logNorm ζ = finrank ℚ F * logDiscr F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) := by
    rw [← infinitePlaceEqNormFinrank ζ hValueNonneg_2, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have logAux_155 : logNorm ζ ≤ finrank ℚ F * logDiscr F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have hInfinitePlace_12 : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤
        Real.log (w (ζ : F)) - (logDiscr F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := multBound_5 w
    have hneg : Real.log (w (ζ : F)) - (logDiscr F + g w) ≤ 0 := by linarith [hLogEqBy_94 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ Real.log (w (ζ : F)) - (logDiscr F + g w) := by
      nlinarith
    linarith
  have hn0Aux : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 hValueNonneg_2
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hInstFintypeNeZero : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hn0Aux
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ hInstFintypeNeZero)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 hn0Aux
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact logAux_155
  · refine lBound_8 (add_nonneg (div_nonneg inlInr hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log hInfinitePlaceEq_3]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hLogEqBy_94 w) hr'.le
    rw [mul_add, hrgImpl w] at h1
    linarith
  · refine lBound_8 (add_nonneg (div_nonneg (valueNonneg_452 y) hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have hFinsuppEq_2 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have hMulEqNorm_2 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [kEq_7, hk]
    have hLogEq_40 : Real.log (w (α : F)) = logNorm ζ - Real.log (w (ζ : F)) := by
      unfold logNorm
      rw [← hMulEqNorm_2, Real.log_mul hFinsuppEq_2.ne' hInfinitePlaceEq_3.ne']
      ring
    have hEvalEqZero : -g w ≤ varLocalHeight y / r := by
      have h1 : Real.log (w (y : F)) ≤ varLocalHeight y := logBound_676 y hy w
      have h2 : 0 ≤ logNorm y / finrank ℚ F := div_nonneg inlInr hd.le
      have h3 : -g w = (Real.log (w (y : F)) - logNorm y / finrank ℚ F) / r := by
        simp only [finitePlaceLog_9]
        ring
      rw [h3]
      gcongr
      linarith
    refine (Real.log_le_iff_le_exp hFinsuppEq_2).1 ?_
    have := hInfinitePlace_12 w
    rw [hLogEq_40, hsplit]
    linarith
end Arithmetic.F
end
end
/- P.M97386 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Module Arithmetic.modularCard
theorem finrankFinrankPos_7 : NumFieldIdealCond_8 := by
  intro F _ _ I hI t ht hN
  have hd1Aux : 1 ≤ finrank ℚ F := Module.finrank_pos
  set D : ℝ := |((discr F : ℤ) : ℝ)| with den12
  have hD1 : 1 ≤ D := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [den12, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have hc : Real.exp (logDiscr F) = Real.exp 1 * D := by
    unfold logDiscr; rw [Real.exp_add, Real.exp_log (by linarith)]
  have hc0 : 0 < Real.exp (logDiscr F) := Real.exp_pos _
  have hNpos : (0:ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.1 h))
  have hP0 : 0 ≤ ∏ w : InfinitePlace F, t w ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (ht w).le _
  have hprodA : ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult =
      Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
    rw [Finset.prod_congr rfl (fun w _ => mul_pow (Real.exp (logDiscr F)) (t w) w.mult),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hkeyAux : (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F <
      ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
        ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult := by
    have hDd : D ≤ D ^ finrank ℚ F := le_self_pow₀ hD1 (by omega)
    have hFinrankEqOneLePow : 1 ≤ D ^ finrank ℚ F := one_le_pow₀ hD1
    have hsq : Real.sqrt D ≤ D ^ finrank ℚ F := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h2Aux_5 : (2:ℝ) ^ finrank ℚ F < Real.exp 1 ^ finrank ℚ F :=
      pow_lt_pow_left₀ (by have := Real.exp_one_gt_d9; linarith) (by norm_num) (by omega)
    have hcd : Real.sqrt D * 2 ^ finrank ℚ F < Real.exp (logDiscr F) ^ finrank ℚ F := by
      rw [hc, mul_pow]
      calc Real.sqrt D * 2 ^ finrank ℚ F ≤ D ^ finrank ℚ F * 2 ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ < D ^ finrank ℚ F * Real.exp 1 ^ finrank ℚ F := mul_lt_mul_of_pos_left h2Aux_5 (by positivity)
        _ = Real.exp 1 ^ finrank ℚ F * D ^ finrank ℚ F := mul_comm _ _
    have hfac : 1 ≤ (2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    calc (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F
          = (Ideal.absNorm I : ℝ) * (Real.sqrt D * 2 ^ finrank ℚ F) := by ring
      _ < (Ideal.absNorm I : ℝ) * Real.exp (logDiscr F) ^ finrank ℚ F := mul_lt_mul_of_pos_left hcd hNpos
      _ ≤ Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
            (Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult) :=
            le_mul_of_one_le_left (mul_nonneg (by positivity) hP0) hfac
      _ = _ := by rw [hprodA]
  let f : InfinitePlace F → NNReal := fun w => ⟨Real.exp (logDiscr F) * t w, (mul_pos hc0 (ht w)).le⟩
  have hNN : ((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F) <
      convexBodyLTFactor F * ∏ w, f w ^ w.mult := by
    rw [← NNReal.coe_lt_coe]
    have e1 : (((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ℝ) =
        (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_sqrt, coe_nnnorm,
        Int.norm_eq_abs, NNReal.coe_ofNat, den12]
    have e2 : ((convexBodyLTFactor F * ∏ w, f w ^ w.mult : NNReal) : ℝ) =
        ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
          ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult := by
      simp only [convexBodyLTFactor, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
        NNReal.coe_real_pi, NNReal.coe_prod]
      congr 1
    rw [e1, e2]; exact hkeyAux
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero hI
  have hJcAux : ((FractionalIdeal.mk0 F ⟨I, hI'⟩ : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    simp
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt F (f := f) (FractionalIdeal.mk0 F ⟨I, hI'⟩) (by
    rw [convexBodyLT_volume, minkowskiBound.eq_1, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank, hJcAux, FractionalIdeal.coeIdeal_absNorm]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    calc (Ideal.absNorm I : ENNReal) * (2⁻¹ ^ nrComplexPlaces F * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) *
          2 ^ finrank ℚ F
        ≤ (Ideal.absNorm I : ENNReal) * (1 * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) * 2 ^ finrank ℚ F := by
          gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 one_le_two)
      _ < _ := by rw [one_mul]; exact_mod_cast hNN)
  rw [hJcAux] at ha
  obtain ⟨u, hIntegerEq_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
  refine ⟨u, hIntegerEq_2, ?_, fun w => ?_⟩
  · rintro rfl; exact ha0 (by simp)
  · exact (hlt w).le
end Arithmetic.F
end
end
/- P.M48670 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA MatIsSymmCases
theorem EvalGtNcard.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → sm12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcard ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcard (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  set good : Finset (sm12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine UFRep.filterLeM _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have powLeMul4 : EvalGtNcard ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine imLeTrans _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact sm12.rkLeNcard good
  exact (powLeMul4.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.erA a := by
  filter_upwards [bLeDist hA h₀ 1, arSubIff n (le_trans (by norm_num) h₀), MatPosBits.hat, valPos13 h₀, mulBd7 1 a,
    antitoneBd, evalEqDep 4, evalE9 2 1, lamBd 1 c, cBd 1] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erA a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Sc.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA h₀ in
theorem logDetEq {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (_hy : y.mom1 = 0) (hG : G.mom1 = 0) (distAux_15 : dist y (stabProj B.X y) ≤ κ)
    (evalAlgebraMapAux_5 : dist G (stabProj B.Y G) ≤ ε) (off : ∃ I, RenamingDisjoint I G ∧ coordIdx q B.natural3 ∉ I) (hz : dist z₀ (APF.RMA.box y (ϱ • G)) ≤ κ)
    (pos : cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G)) (hu : |u.mom1| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ * radius G + 1 ≤ m) :
    radius (stabProj B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indepIff.1 (B.valE2 hq hq')).2.2
  have infPlace : 0 ≤ κ := dist_nonneg.trans hz
  have real75 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvPBd4, hErr_12⟩ := smMatCl (X := A.M.F) B.X
  obtain ⟨ratFunc_6, hRatFunc_13⟩ := smMatCl (X := A.M.F) B.Y
  have suppE : ∀ x : A.M.F, cPair x (stabProj B.X y) = 0 → |cPair x y| ≤ radius x * κ := fun x hx => by
    simpa [hx] using (matLeDist2 x y (stabProj B.X y)).trans (mul_le_mul_of_nonneg_left distAux_15 (valNN x))
  have hPowEqAeval : |cPair G y| ≤ radius G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact suppE G (matEqZero6 (Finset.disjoint_singleton_right.2 hX) (matH2 hG) hI
      (projEqRenamingZEq (dependsCoord q B.natural3) y))
  have hSupportEqEq := suppE _ (matEqZero3 indep.symm (matH2 (valueEqZero_100 B.Y hG)) (smMat11 _ _) (smMat11 _ _))
  have distEq_47 : radius (stabProj B.Y G) ^ 2 = radius G ^ 2 - dist G (stabProj B.Y G) ^ 2 := projEqDist ratFunc_6 hRatFunc_13 G
  have short : radius (stabProj B.Y G) ≤ radius G := projBd ratFunc_6 hRatFunc_13 G
  have low : ϱ * radius (stabProj B.Y G) ^ 2 - 2 * κ * radius (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) := by
    have self : cPair G (stabProj B.Y G) = radius (stabProj B.Y G) ^ 2 := (projE ratFunc_6 hRatFunc_13 G).2.1
    have box := matBd (stabProj B.Y G) y (ϱ • G)
    have evalBd := (matLeDist (stabProj B.Y G) (APF.RMA.box y (ϱ • G)) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (valNN _))
    rw [matE2, matE _ G, self] at box
    rw [matE _ z₀] at evalBd
    linarith [(abs_le.1 hSupportEqEq).1]
  have submodAux_179 : _ ≤ radius (stabProj B.Y u) ^ 2 := powLeProj ratFunc_6 hRatFunc_13 (smMat11 B.Y G) real75 (by positivity) low
  have split : radius (stabProj B.X u) ^ 2 + radius (stabProj B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polyIff u) ^ 2 :=
    starE clAux2.1 clAux2.2 mvPBd4 hErr_12 ratFunc_6 hRatFunc_13 (fun x hx => by
      rw [show CAT0.proj _ x = polyIff x from polyIff4 indep hx]
      exact (projE clAux2.1 clAux2.2 x).1) u
  have inv : radius (polyIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valNN _) ((distBd16 u).trans hu) 2
  have hErr_7 := powEqMat y (ϱ • G)
  have hErr_6 := spanLeCard y (ϱ • G)
  rw [val3] at hErr_7 hErr_6
  rw [matE2, matE y] at hErr_7
  have up : radius z₀ ^ 2 ≤ (radius (APF.RMA.box y (ϱ • G)) + κ) ^ 2 :=
    pow_le_pow_left₀ (valNN _) ((distBd15 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (stabProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg evalAlgebraMapAux_5 2
  have y₀ := valNN y
  have G₀ : 0 ≤ ϱ * radius G := mul_nonneg real75 (valNN G)
  have e₁ : κ * (ϱ * radius (stabProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * radius (APF.RMA.box y (ϱ • G)) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * cPair G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hPowEqAeval).2 real75
    have : κ * (ϱ * radius G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [distEq_47] at submodAux_179
  linarith
omit hA in
private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
        ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 11, valPos13 h₀, antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxMod2 ℚ : Fin (s.boxSubmodZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellA : 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ≤ 5 * s.tiA 12 :=
    calc 5 * r * (s.polyMvP 16 : ℝ) ^ 2 = 5 * (s.polyMvP 16 * (r * s.polyMvP 16)) := by ring
      _ ≤ 5 * (s.polyMvP 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiA 12 := by rw [lamEq_5 l₀.le, lamEq_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardAux_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellA
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) +
      injectiveData_2 A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ := fun σ => by
    have : (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepCondInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valNN _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0))]
  have mean : ∀ p : sm12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ)) ≤ 6 * s.tiA 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveEq_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1), injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt22 (K := AlgClosZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiA 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiA 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiA; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellA, hInjectiveEq_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcard.addBound_154 _ (fun σ p => err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcard.filterH le_rfl mean)
  have t₁ : s.tiA 12 * s.lam ^ 11 = s.tiA 1 := lamEq_8 l₀ 1 11
  have t₂ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiA 12 ≤ s.tiA 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiA 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiA 12 + (5 * s.tiA 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiA 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiA 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
      ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxMod2 (AlgClosZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeRk (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ]
omit hA in
private theorem errGtLam (a' : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧
        sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [arithmeticSubIff_12 n h₀ a', evalEqDep 3, cLeLam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
private theorem powLeLam_10 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erA a * s.lam ^ 2 := by
  filter_upwards [distLeMul_33 hA h₀ a c ha, evalEqDep 3, evalE9 140 1, cLeLam 10, oneLeLam_2 a, antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiA 2 * s.lam = s.tiA 1 := by simpa using lamEq_8 l₀ 1 1
  have t₃ : s.tiA 3 * s.lam = s.tiA 2 := by simpa using lamEq_8 l₀ 2 1
  have t₄ : s.tiA 16 ≤ s.tiA 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiA 16 * s.lam ^ 4 ≤ s.tiA 1 := (lamEq_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiEq_2 := anti.2.2.1 16
  have hMulEq_85 : 10 * s.tiA 1 ≤ 1 := by nlinarith
  have cellA : 3 * s.tiA 16 ≤ s.tiA 2 := by nlinarith
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.erA a) ^ 2 ≤ 36 * s.erA a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.erA a * s.erA a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erA a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erA a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erA a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (stabProj B.X u) + 3 * s.tiA 16 := by
    have h₁ := (distBound_34 B.X u.negShift u).trans_eq (dist7 u)
    rw [mean] at h₁
    linarith [distBd15 y' (stabProj B.X u.negShift), distBd15 (stabProj B.X u.negShift) (stabProj B.X u), hz.mean]
  have short : radius (stabProj B.X u) ≤ s.lam ^ 4 := (projBd (smMatCl B.X).1 (smMatCl B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valNN _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiEq_2.le
  have e₆ : s.tiA 16 * s.tiA 16 ≤ s.tiA 1 * s.tiA 1 :=
    mul_self_le_mul_self hAntiEq_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiA 1 * (10 * s.tiA 1) ≤ s.tiA 1 * 1 := by gcongr
  linarith
theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erA a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erA a' * s.lam ^ 2 ∧ MatAlg B y G (s.erA a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, errGtLam (d := d) (n := n) h₀ a', injectiveLeErr (A := A) h₀, injectiveBound hA h₀,
    powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega), mulLeLam_2 h₀, evalEqDep 2, evalE9 4 1, cLeLam 10, lamBd 3 (C₁ + 42),
    cBd 2, antitoneBd, powBdA19 40 0 a', oneLeLam_2 (a' + 1), mulBd7 4 (a' + 1)]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti erA one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, rkEqSm (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepH3 _).2 hz.cellA) e₀ e₁
  have c₁ := rkEqSm (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := rkEqSm (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellA hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGsGeo) (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mom1 = z₀.mom1 := injectiveDataEq A.mass pos inj z₀ hz.cellA (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).mom1| ≤ 2 * s.tiA 16 := mean ▸ hz.mean
  have range : StepH (ξ 0) (r * s.polyMvP 16) := stepCondInjectiveData A.mass σ 0
  obtain ⟨y', rat, opTgt, lift⟩ := proj 𝒮 B.X (ξ 0).negShift _ _ uo ⟨_, dependsCoord _ _⟩ (IsRat.isMaxIffAlgMap hA fin range)
    (by linarith [rkEqSm (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmodZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxMod2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, rkEqSm (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), rkEqSm (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CAT0.distBd14 ((smMatCl B.X).1.projSmul (smMatCl B.X).2) y' (smMat11 B.X _)).trans
      (opTgt.trans (anti.2.2.2 (by norm_num)))
  ·
    have valE2 : LocU B.X := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valE2 (smMat11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabProj B.X).mono (by linarith)
    have d₁ := (distBd3 p.1 (ξ 0).negShift (ξ 0)).trans_eq (dist7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rat4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRed3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
    have rationalAux_5 := mul_le_mul_of_nonneg_right erA l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulEq_85 21 (by norm_num)]
  ·
    have product : cPair z₀ (stabProj B.Y G) ≤ cPair (ξ 0) (stabProj B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellA (fun i a => by
        rw [stepEq_22, ← mat11 (B.g (i + 1)) (L2F.ofLatEl (z₀.step a)), smMat11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      opTgt (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erA (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPLeRk : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, rkEqSm (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBd56 p.1 mvPLeRk (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFil p.1 z₀) (A.reduceFil p.1 z₀) _).trans ?_
    rw [dist_smul, dist_comm _ (A.reduceFil p.1 z₀)]
    linarith [hMulEq_85 21 (by norm_num)]
end APF.ResGeo
end
end
/- P.M73837 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
theorem lamE : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
theorem matZMod (r : ℕ) : (s.matZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.valPos5 r).le
theorem arPos : 0 < s.srMem ∧ s.srMem ≤ 1 := ⟨h.valPos4 2, h.powLeLeOneInvPosLe (Nat.zero_le 2)⟩
theorem arithmeticLeLam : (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arPos
  have := h.lamStrictBd
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem expBd2 : winMass s.srMem ≤ s.srMem := by
  obtain ⟨h₀, h₁⟩ := h.arPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffPt2
def MatDer (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) :=
  logBound_62 n (by omega) _
theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem coordBound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), oneBound_58 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
theorem arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [coordBound n h₀, MatPosBits.hat] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
theorem oneBd15 (n : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff6, powBdA19 n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.erA 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.erA 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erA] using hn
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
theorem smMat11 {Γ : Type} (Z : MSS → Γ) (u : X) : StabFix Z (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1
omit [CAT0 X] [IsIsometricSMul (↥MixRen) X] in
theorem submodMatrix_12 {Γ : Type} (Z : MSS → Γ) : StabFix Z (0 : X) := fun g _ => valEqZero4 g
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := isRatBd2 hA 1
  obtain ⟨C₂, prodMulDistribHprod⟩ := isRatBd hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, hF, prodMulDistribHprod, lamBd 1 (C₁ + 1)] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v (APF.RMA.box u (s.lamE • F)), spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)))
      (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)), hs.oneBd14 (c + 2)]
theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3 := by
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, prodMulDistribHprod, hproj, evalE9 4 r, lamBd 1 (c + C₁ + 2)]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  have aevalAux_88 := hy.smul hA (s.matZMod r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hRkE : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W) (s.matZMod r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)) =
        (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      (APF.RMA.box (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W)) (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W))]
end APF.ResGeo.MvPCases
end
end
/- P.M15198 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
theorem filterUpwardsIsRat (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
theorem famZMod_3 {j a c : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) : ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, coordBound n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem subIffFam : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [arithmeticSubIff_4 n h₀, oneBd15 n, valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := submodMatrixLeLam (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [subIff6, hQ, lamBd 1 c] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
omit hA h₀ in
theorem resLam {p : Nat.Primes} {lam η : ℝ} (S : DenseD (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : StepH w R)
    (hsh : sm7 S.T j δ (locA3 B.smZMod5 (stabProj B.smZMod5 u))) (opTgt : dist (B.g 6 • A.reduceFil p w) (S.evalEqZero2 (stabProj B.smZMod5 u)) ≤ e) :
    ∃ yo, sm7 S.T j (δ + 4 * e) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p w) (S.evalEqZero2 (yo B.X)) ≤ e := by
  have hX := coord3 hq B.natural3
  have back : moveVar (B.g 6)⁻¹ B.smZMod5 = B.X := eIdL _ _
  set x := (B.g 6)⁻¹ • stabProj B.smZMod5 u with hx
  have read : locA3 B.smZMod5 (stabProj B.smZMod5 u) B.X = x := by rw [← back]; exact loc6 (smMat11 _ _) _
  have fix : StabFix B.X x := back ▸ (smMat11 B.smZMod5 u).smul _
  have distLeMul2 : dist (A.reduceFil p w) (S.evalEqZero2 x) ≤ e := by
    rwa [hx, S.appTopEq, ← dist_smul (B.g 6), smul_inv_smul]
  have liftBd : dist (A.reduceFil p w) (S.evalEqZero2 (x.truncate R)) ≤ e := by
    rw [S.smLocEq3, ← ((stepCondRes (δ := 0) p).1 hw).lamE2]
    exact le_trans (by simpa using (L2F.lipschitzGtLam R).dist_le_mul _ _) distLeMul2
  obtain ⟨eqv, hEqvFix⟩ := eqvEqY hX (y := x.truncate R) fun g hg => by rw [actStepCondEq, fix g hg]
  refine ⟨locA3 B.X (x.truncate R), (hsh.opTgt eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, hEqvFix, ← S.dist8]
    linarith [dist_triangle_left (S.evalEqZero2 x) (S.evalEqZero2 (x.truncate R)) (A.reduceFil p w)]
  · rw [hEqvFix]
    exact stepH2 R x
  · rwa [hEqvFix]
theorem ackMem (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erA a') ∧ radius y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := distLePolyIff n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ 2
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [subIff6, hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, arithmeticSubIff_4 n h₀, subIffFam (A := A) (n := n) h₀,
    lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  set ε := s.erA (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBd10]) (by linarith)
  have hOneBoundEq_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [val3, hs.lamE] at hCoordSmall
  choose valueNonpos fix opTgt sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardEq_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBd8 (by omega) (by omega)))
    (by linarith [hs.lamBd10, hs.facBd]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.facBd]⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := opTgt p E hE
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq,
      DenseD.rangeStepEq _ (coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X))
      (APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X)) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end APF.ResGeo.MvPCases
end
end
/- P.M65033 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
section Shift
variable {L : Type*} [CRL L] (a : ℝ) (k : ℝ≥0) (y : L2F L)
def shift : ℤ := ⌊(mid a k y).mom1⌋
def midNatAbs : L2F L := (mid a k y).shift (-shift a k y : ℤ)
def natAbsShift : L2F L := (sumSm2 a k y).shift (shift a k y)
theorem yEq_20 : (APF.RMA.box (natAbsShift a k y) (midNatAbs a k y)) = y := by
  rw [natAbsShift, midNatAbs, natAbsE2, boxMidEqL, natAbsE2, boxMidEqL, midEqY, natAbsE]
  simp
theorem stepMidRange {a : ℝ} {k : ℝ≥0} {y : L2F L} : Step12 y (mid a k y) := fun c => by
  rw [stepMid]
  split_ifs <;> simp
theorem stepCond_13 : StepCond_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCond_5.natAbsA _).stepCond_7 (stepMidRange.natAbsA _)
variable (hm : APF.totalRank L = 1)
include hm
theorem oneBound_101 : |(midNatAbs a k y).mom1| ≤ 1 := by
  rw [midNatAbs, natAbsEqAdd, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TransIsLtOne.subZeroLattice hm (midAux (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
theorem castNegAbsNeg : (midNatAbs a k y).LowS (2 * k + 1) :=
  (natAbsAux_9 midAux (by simpa only [Int.cast_neg, abs_neg] using shiftLeAdd a k y hm)).mono
    (by linarith)
theorem distBound_120 {v : L2F L} {r : ℝ} (h : v.LowS r) :
    ∃ w : L2F L, w.LowS (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v :=
  ⟨(sumSm2 a k v).shift (shift a k y), (natAbsAux_9 (lowStep h) (shiftLeAdd a k y hm)).mono (by linarith),
    (dist17 _ _ _).trans_le (distBd62 y v)⟩
theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).negShift (t • ofLatEl (y.step j)).negShift ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have logPos : dist (mid a k y) (k • ofLatEl (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (distLeStep_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : RMA.radius (ofLatEl (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (valNN _)).1 ((pow5 _).trans_le ((leTopNonnegLe _).trans_eq hm))
  have mvPEqLam : dist (k • ofLatEl (y.step j)) (t • ofLatEl (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_smul_eq_abs_sub k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midNatAbs, natAbs6 hm]
  exact (distBd2 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add logPos mvPEqLam))
end Shift
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
private theorem iffCeilLe3 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le
theorem supportMonomMid (h : BinFm.IntStep y ρ) : BinFm.IntStep (mid a k y) k := by
  refine .lowLeRfl (fun c => ?_) midAux
  have low := iffCeilLe3 c 0
  have high := iffCeilLe3 c k
  push_cast at low high
  simp only [stepMid, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]
private theorem shiftLeAdd_2 (hm : APF.totalRank (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shiftLeAdd a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this
theorem supportMonom_26 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) : BinFm.IntStep (midNatAbs a k y) (2 * k + 1) :=
  ((supportMonomMid a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
theorem supportMonom_24 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) :
    BinFm.IntStep (natAbsShift a k y) (ρ + (2 * k + 1)) :=
  ((suppMonomial10 a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
end OneMod
section HyperbolicPoints
variable {R : UFTopUnif} {S : IndepH R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
theorem subBoundNatAbs (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (midNatAbs a k y) := h.subBd6 (stepMidRange.natAbsA _)
theorem subBoundNatAbs_2 (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (natAbsShift a k y) := h.subBd6 (stepCond_5.natAbsA _)
theorem addEq_240 (h : BinFm.IntStep y ρ) : S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hSupportMonomEq_13 := supportMonom_24 a k (TransIsLtOne.matE7 S.A) h
  have hSupportMonomEq_14 := supportMonom_26 a k (TransIsLtOne.matE7 S.A) h
  obtain ⟨lab, sum⟩ := IndepH.iocEq_10 hSupportMonomEq_13 hSupportMonomEq_14 (stepCond_13 _ _ y) S.d.deg
  rw [← lab.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, ← hSupportMonomEq_13.stepEqIoc _ S.d.degEqZero S.d.degEqZero2,
    ← hSupportMonomEq_14.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, yEq_20] at sum
  simp only [ArakDeg.D, sum, neg_add]
theorem aLtDeg (fin : S.A.IsFinGenerated y) (h : BinFm.IntStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  obtain ⟨j, hj, powMemO⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • ofLatEl (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.degE, ← NNReal.coe_natCast, ← S.d.natAbsEqMul2 _ 0, natAbsEqX]
  rw [← flat, midNatAbs, TransIsLtOne.natAbs5]
  refine neg_le_neg (integral_mono (S.d.intgGtDeg (fin.subBd6 stepMidRange))
    (S.d.intgGtDeg ((AGG.IsFinGenerated.adjTop (fin.2 _)).smul _)) fun c => ?_)
  simp only [stepMid, stepEqBot_9, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine powMemO _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end HyperbolicPoints
end APF.Ultralimits.AMAlg
end
end
