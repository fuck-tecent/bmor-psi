import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationMultipleOfEven.P0
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B1
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B2

namespace KCDevMult

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction
open scoped BigOperators Topology Interval Classical

private lemma b4_psi_le_five_mul (x : ℝ) (hx : 1 ≤ x) :
    (∑ k ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt k) ≤ 5 * x := by
  have hPsi := Conjectures.Goldbach.RhSchoenfeldPsi (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))
  by_cases h74 : 74 ≤ x
  · have hbd := (abs_le.mp (hPsi x (by linarith))).2
    have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (by linarith : 0 ≤ x) (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    have hlog2 : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)] at h
      norm_num at h
      rwa [← Real.sqrt_eq_rpow] at h
    have herr : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : Real.sqrt x * (Real.log x) ^ 2 ≤ 16 * x := by
        calc
          Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt x * (16 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlog2 (Real.sqrt_nonneg x)
          _ = 16 * (Real.sqrt x * Real.sqrt x) := by ring
          _ = 16 * x := by rw [hsq]
      nlinarith
    linarith
  · push Not at h74
    have hlog74 : Real.log 74 ≤ 5 := by
      have h1 : (74 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at h2
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      push_cast at h2
      linarith
    calc
      (∑ k ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt k)
          ≤ ∑ _k ∈ Finset.Icc 1 (Nat.floor x), (5 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_le : (k : ℝ) ≤ x :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
            have hvk := ArithmeticFunction.vonMangoldt_le_log (n := k)
            have hlk : Real.log (k : ℝ) ≤ Real.log 74 :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by linarith)
            linarith
      _ = ((Finset.Icc 1 (Nat.floor x)).card : ℝ) * 5 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x * 5 := by
            have hc : (Finset.Icc 1 (Nat.floor x)).card = Nat.floor x := by simp
            rw [hc]
            exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by norm_num)
      _ = 5 * x := by ring

theorem FSum_l2_bound :
    ∃ CF : ℝ, 0 < CF ∧ ∀ N : ℝ, 9 ≤ N →
      (∫ x : AddCircle (1 : ℝ), ‖FSum N x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ CF * N * LVal N := by
  let S_exp : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ))
  have hS_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ))) := by
    have hgeom : Summable (fun j : ℕ => (Real.exp (-1)) ^ j) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine (hgeom.mul_left 4).of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    have he1 : (j : ℝ) + 1 ≤ 2 * Real.exp ((j : ℝ) / 2) := by
      have := Real.add_one_le_exp ((j : ℝ) / 2)
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity)]
    have he2 : ((j : ℝ) + 1) ^ 2 ≤ 4 * Real.exp (j : ℝ) := by
      have h := pow_le_pow_left₀ (by positivity) he1 2
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * ((j : ℝ) / 2) = (j : ℝ) by ring] at h
      linarith
    have hpow : (Real.exp (-1)) ^ j = Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    calc
      ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ))
          ≤ (4 * Real.exp (j : ℝ)) * Real.exp (-2 * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
      _ = 4 * Real.exp (-(j : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hS_nn : 0 ≤ S_exp := tsum_nonneg fun j => by positivity
  refine ⟨20 * S_exp + 1, by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  unfold FSum
  rw [GoldbachDensityCircle.series_energy (GoldbachDensityCircle.mangoldtWeight_summable hN1)]
  let M : ℕ := Nat.ceil N
  have hM_ge : N ≤ (M : ℝ) := Nat.le_ceil N
  have hM_le : (M : ℝ) ≤ 2 * N := by
    have := Nat.ceil_lt_add_one hN0.le
    linarith
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hL_ge1 : 1 ≤ LVal N := by
    unfold LVal
    have h1 : Real.exp 1 < 27 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) (by linarith)).le
  let f (n : ℕ) : ℝ := ‖GoldbachDensityCircle.mangoldtWeight N n‖ ^ 2
  have hf_sum : Summable f := by
    have h1 := GoldbachDensityCircle.mangoldtWeight_summable hN1
    have hdiag : Function.Injective (fun n : ℕ => (n, n)) := fun _ _ h => congrArg Prod.fst h
    exact ((h1.mul_of_nonneg h1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).comp_injective hdiag).congr
      (fun n => by dsimp [f]; ring)
  have hblock_bd (j : ℕ) :
      (∑ n ∈ Finset.Ico (j * M) ((j + 1) * M), f n) ≤
        20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N := by
    have hterm : ∀ n ∈ Finset.Ico (j * M) ((j + 1) * M),
        f n ≤ ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
      have hfn : f n = (ArithmeticFunction.vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by
        dsimp [f]
        rw [GoldbachDensity.damped_norm, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 2; ring
      rw [hfn]
      have hexp : Real.exp (-2 * (n : ℝ) / N) ≤ Real.exp (-2 * (j : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hn_ge : (j : ℝ) * N ≤ (n : ℝ) := by
          have h1 : (j : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
          nlinarith
        have hdiv : (j : ℝ) ≤ (n : ℝ) / N := (le_div_iff₀ hN0).mpr hn_ge
        linarith [show -2 * (n : ℝ) / N = -2 * ((n : ℝ) / N) by ring]
      by_cases hn0 : n = 0
      · subst hn0; simp
      have hv_le : ArithmeticFunction.vonMangoldt n ≤ ((j : ℝ) + 1) * LVal N := by
        have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have hn_le : (n : ℝ) ≤ 2 * ((j : ℝ) + 1) * N := by
          have hlt : (n : ℝ) ≤ (((j + 1) * M : ℕ) : ℝ) := by exact_mod_cast hhi.le
          push_cast at hlt
          nlinarith
        have hlog : Real.log (n : ℝ) ≤ Real.log (2 * ((j : ℝ) + 1) * N) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn_le
        have hlog_split : Real.log (2 * ((j : ℝ) + 1) * N) ≤ ((j : ℝ) + 1) * LVal N := by
          rw [show 2 * ((j : ℝ) + 1) * N = ((j : ℝ) + 1) * (2 * N) by ring,
            Real.log_mul (by positivity) (by positivity)]
          have hlj : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)]
          have hl2N : Real.log (2 * N) ≤ LVal N :=
            Real.log_le_log (by positivity) (by linarith)
          nlinarith [hL_ge1]
        linarith
      have hv_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      calc
        (ArithmeticFunction.vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
            = ArithmeticFunction.vonMangoldt n * Real.exp (-2 * (n : ℝ) / N) *
                ArithmeticFunction.vonMangoldt n := by ring
        _ ≤ (((j : ℝ) + 1) * LVal N) * Real.exp (-2 * (j : ℝ)) *
              ArithmeticFunction.vonMangoldt n := by gcongr
    calc
      (∑ n ∈ Finset.Ico (j * M) ((j + 1) * M), f n)
          ≤ ∑ n ∈ Finset.Ico (j * M) ((j + 1) * M),
              ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) * ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum hterm
      _ = ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) *
            ∑ n ∈ Finset.Ico (j * M) ((j + 1) * M), ArithmeticFunction.vonMangoldt n :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) *
            ∑ n ∈ Finset.Icc 1 ((j + 1) * M), ArithmeticFunction.vonMangoldt n := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hzero : (∑ n ∈ (Finset.Ico (j * M) ((j + 1) * M)).filter (fun n => 1 ≤ n),
                ArithmeticFunction.vonMangoldt n) =
                ∑ n ∈ Finset.Ico (j * M) ((j + 1) * M), ArithmeticFunction.vonMangoldt n := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro n hmem hnot
              have hn0 : n = 0 := by
                by_contra h
                exact hnot (Finset.mem_filter.mpr ⟨hmem, by omega⟩)
              simp [hn0]
            rw [← hzero]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              obtain ⟨hIco, h1⟩ := Finset.mem_filter.mp hn
              exact Finset.mem_Icc.mpr ⟨h1, (Finset.mem_Ico.mp hIco).2.le⟩
            · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) * (5 * (((j + 1) * M : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hge1 : (1 : ℝ) ≤ (((j + 1) * M : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ (j + 1) * M by nlinarith)
            have h5 := b4_psi_le_five_mul (((j + 1) * M : ℕ) : ℝ) hge1
            rwa [Nat.floor_natCast] at h5
      _ ≤ ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) * (10 * ((j : ℝ) + 1) * N) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            push_cast; nlinarith
      _ ≤ 20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N := by
            have hnn : 0 ≤ ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N := by positivity
            linarith [show ((j : ℝ) + 1) * LVal N * Real.exp (-2 * (j : ℝ)) * (10 * ((j : ℝ) + 1) * N) =
              10 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N by ring]
  have htsum_eq : (∑' n : ℕ, f n) ≤ ∑' j : ℕ, 20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N := by
    have hsum_rhs : Summable (fun j : ℕ => 20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N) :=
      (hS_sum.mul_left (20 * N * LVal N)).congr fun j => by ring
    apply le_of_tendsto (hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_id.atTop_mul_const' hM_pos))
    refine Eventually.of_forall fun K => ?_
    have hpart : (∑ n ∈ Finset.range (K * M), f n) =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (j * M) ((j + 1) * M), f n := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.succ_mul]
        have hdisj : Disjoint (Finset.range (K * M)) (Finset.Ico (K * M) (K * M + M)) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          have := Finset.mem_range.mp hn1
          have := (Finset.mem_Ico.mp hn2).1
          omega
        have hunion : Finset.range (K * M + M) = Finset.range (K * M) ∪ Finset.Ico (K * M) (K * M + M) := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.sum_union hdisj]
    dsimp only [Function.comp_def, id_eq]
    rw [hpart]
    refine (Finset.sum_le_sum fun j _ => hblock_bd j).trans ?_
    exact hsum_rhs.sum_le_tsum (Finset.range K) (fun j _ => by positivity)
  have hrhs_eq :
      (∑' j : ℕ, 20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N) =
        20 * S_exp * N * LVal N := by
    have heq : (fun j : ℕ => 20 * ((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ)) * N * LVal N) =
        fun j : ℕ => (20 * N * LVal N) * (((j : ℝ) + 1) ^ 2 * Real.exp (-2 * (j : ℝ))) := by
      funext j; ring
    rw [heq, tsum_mul_left]
    dsimp [S_exp]; ring
  calc
    (∑' n : ℕ, f n) ≤ 20 * S_exp * N * LVal N := hrhs_eq ▸ htsum_eq
    _ ≤ (20 * S_exp + 1) * N * LVal N := by nlinarith [mul_nonneg hN0.le (zero_le_one.trans hL_ge1)]

private lemma b4_minFac_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) : (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have := Nat.one_lt_pow hk.ne' hp.one_lt; omega
  have hmf_p : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p := hmf_p.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hmf_p.ne_one

private lemma b4_psi_sub_theta_le (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ (∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)) ∧
    (∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Real.sqrt x * Real.log x := by
  let N := Nat.floor x
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  let nonPrime := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n)
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ n ∈ nonPrime, ArithmeticFunction.vonMangoldt n := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n)
    have hpr : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [hpr] at hsum
    linarith
  rw [hsplit]
  refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  let S := nonPrime.filter (fun n => IsPrimePow n)
  have hS_eq : ∑ n ∈ nonPrime, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hmem hnot
    have : ¬ IsPrimePow n := fun h => hnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this
  rw [hS_eq]
  have hmap : ∀ n ∈ S, n.minFac ∈ (Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime := by
    intro n hn
    obtain ⟨hnNP, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnIcc, hnotP⟩ := Finset.mem_filter.mp hnNP
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp_prime : Nat.Prime p := Nat.prime_iff.mpr hp
    have hmf : (p ^ k).minFac = p := b4_minFac_pow hp_prime hk
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hnotP; exact hnotP hp_prime
    have hp2_le : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos hk2
    have hpk_le : p ^ k ≤ N := (Finset.mem_Icc.mp hnIcc).2
    have hp_le_sq : p ≤ Nat.floor (Real.sqrt x) := by
      apply Nat.le_floor
      have h1 : (p : ℝ) ^ 2 ≤ x := by
        have h2 : (p ^ 2 : ℕ) ≤ N := hp2_le.trans hpk_le
        have h3 : ((p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
        push_cast at h3; linarith
      rw [Real.le_sqrt (Nat.cast_nonneg p) (by linarith)]
      exact h1
    rw [hmf]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le_sq⟩, hp_prime⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber : ∀ p ∈ (Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime,
      (∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n) ≤ Real.log x := by
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    let K := Nat.log p N
    have hsub_fib : S.filter (fun n => n.minFac = p) ⊆ (Finset.Icc 2 K).image (fun k => p ^ k) := by
      intro n hn
      obtain ⟨hnS, hmf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnNP, hpp⟩ := Finset.mem_filter.mp hnS
      obtain ⟨hnIcc, hnotP⟩ := Finset.mem_filter.mp hnNP
      obtain ⟨q, k, hq, hk, rfl⟩ := hpp
      have hq_prime : Nat.Prime q := Nat.prime_iff.mpr hq
      have hqp : q = p := by
        rw [b4_minFac_pow hq_prime hk] at hmf; exact hmf
      rw [hqp] at hnIcc hnotP
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hnotP; exact hnotP hp_prime
      have hpk_le : p ^ k ≤ N := (Finset.mem_Icc.mp hnIcc).2
      have hk_le : k ≤ K := Nat.le_log_of_pow_le hp_prime.one_lt hpk_le
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩, congrArg (· ^ k) hqp.symm⟩
    have hcard_le : (S.filter (fun n => n.minFac = p)).card ≤ K := by
      have h1 := Finset.card_le_card hsub_fib
      have h2 := Finset.card_image_le (f := fun k => p ^ k) (s := Finset.Icc 2 K)
      have h3 : (Finset.Icc 2 K).card ≤ K := by simp
      omega
    have hK_log : (K : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
      by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero, zero_mul]; exact Real.log_nonneg (by linarith)
      have hNpos : 0 < N := by
        have : 2 ≤ N := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ x by norm_num; linarith)
        omega
      have hpK : p ^ K ≤ N := Nat.pow_log_le_self p hNpos.ne'
      have hpKR : ((p : ℝ) ^ K) ≤ x := by
        have h1 : ((p ^ K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpK
        push_cast at h1; linarith
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) K) hpKR
      rwa [Real.log_pow] at h1
    calc
      (∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            obtain ⟨hnS, hmf⟩ := Finset.mem_filter.mp hn
            obtain ⟨_, hpp⟩ := Finset.mem_filter.mp hnS
            rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp, hmf]
      _ = ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogp_pos.le
      _ ≤ Real.log x := hK_log
  calc
    (∑ p ∈ (Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime,
        ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime, Real.log x :=
          Finset.sum_le_sum hfiber
    _ = (((Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime).card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt x * Real.log x := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          have h1 : ((Finset.Icc 1 (Nat.floor (Real.sqrt x))).filter Nat.Prime).card ≤
              Nat.floor (Real.sqrt x) := by
            have := Finset.card_filter_le (Finset.Icc 1 (Nat.floor (Real.sqrt x))) Nat.Prime
            simpa using this
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg x))

private lemma b4_mertens_prod_upper :
    ∃ CM : ℝ, 1 ≤ CM ∧ ∀ X : ℕ,
      (∏ p ∈ GoldbachDensity.primesThrough X, (1 + 1 / ((p : ℝ) - 1))) ≤
        CM * (1 + Real.log (max 2 (X : ℝ))) := by
  have hPsi := Conjectures.Goldbach.RhSchoenfeldPsi (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))
  have htheta_err : ∀ t : ℝ, 74 ≤ t →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
        Real.sqrt t * (Real.log t) ^ 2 := by
    intro t ht
    have h1 := hPsi t (by linarith)
    obtain ⟨hdiff_nn, hdiff_le⟩ := b4_psi_sub_theta_le t (by linarith)
    have hlog_ge2 : (2 : ℝ) ≤ Real.log t := by
      have he2 : Real.exp 2 < 74 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      rw [← Real.log_exp 2]
      exact (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have htri :
        |(∑ p ∈ (Finset.Icc 1 (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
          |(∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n) - t| +
          |(∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n) -
            (∑ p ∈ (Finset.Icc 1 (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ))| := by
      have heq :
          (∑ p ∈ (Finset.Icc 1 (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ)) - t =
            ((∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n) - t) -
            ((∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n) -
              (∑ p ∈ (Finset.Icc 1 (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ))) := by ring
      rw [heq]
      exact abs_sub _ _
    rw [abs_of_nonneg hdiff_nn] at htri
    have hfrac : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ (1 / 2) * (Real.sqrt t * (Real.log t) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sq_nonneg (Real.log t))]
    have hhalf : Real.sqrt t * Real.log t ≤ (1 / 2) * (Real.sqrt t * (Real.log t) ^ 2) := by
      nlinarith [Real.sqrt_nonneg t, hlog_ge2]
    linarith
  have hrecip : ∀ X : ℕ,
      (∑ p ∈ GoldbachDensity.primesThrough X, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (1 + Real.log (max 2 (X : ℝ))) + 100 := by
    intro X
    have hsmall : ∀ K : ℕ, K ≤ 74 →
        (∑ p ∈ GoldbachDensity.primesThrough K, (1 : ℝ) / (p : ℝ)) ≤ 74 := by
      intro K hK
      calc
        (∑ p ∈ GoldbachDensity.primesThrough K, (1 : ℝ) / (p : ℝ))
            ≤ ∑ _p ∈ GoldbachDensity.primesThrough K, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              exact div_le_one_of_le₀ (by linarith) (by linarith)
        _ = ((GoldbachDensity.primesThrough K).card : ℝ) := by simp
        _ ≤ (K : ℝ) := by
              have hsub : GoldbachDensity.primesThrough K ⊆ Finset.Icc 1 K := by
                intro p hp
                obtain ⟨hr, hP⟩ := Finset.mem_filter.mp hp
                exact Finset.mem_Icc.mpr ⟨hP.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
              have hc := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 K).card ≤ K)
              exact_mod_cast hc
        _ ≤ 74 := by exact_mod_cast hK
    by_cases hX74 : X ≤ 74
    · have hlog_nn : 0 ≤ Real.log (1 + Real.log (max 2 (X : ℝ))) := by
        apply Real.log_nonneg
        have : 0 ≤ Real.log (max 2 (X : ℝ)) := Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (X : ℝ)])
        linarith
      linarith [hsmall X hX74]
    · push Not at hX74
      have hX_ge : (74 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX74.le
      let E (t : ℝ) : ℝ := Real.sqrt t * (Real.log t) ^ 2
      have hE_cont : ContinuousOn E (Set.Icc (74 : ℝ) (X : ℝ)) := by
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (Real.continuous_sqrt.continuousAt.mul
          ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt
      have hMert := Conjectures.Goldbach.MertensAbelBridge (74 : ℝ) (X : ℝ) E
        (by norm_num) hX_ge hE_cont (fun t ht => htheta_err t ht.1)
      rw [Nat.floor_ofNat, Nat.floor_natCast] at hMert
      have hMert_hi := (abs_le.mp hMert).2
      have hE_end : ∀ t : ℝ, 74 ≤ t → E t / (t * Real.log t) ≤ 1 := by
        intro t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
        have hlog_le_sq : Real.log t ≤ Real.sqrt t := by
          by_cases ht256 : 256 ≤ t
          · have hlogt : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
              have := Real.log_le_rpow_div (by linarith : 0 ≤ t) (show (0 : ℝ) < 1 / 4 by norm_num)
              linarith
            have ht14 : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = Real.sqrt t := by
              rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
            have ht14_4 : (4 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by
              have h1 : (256 : ℝ) ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) ht256 (by norm_num)
              have h2 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
                rw [show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 4,
                  ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            nlinarith [ht14, Real.rpow_nonneg (show 0 ≤ t by linarith) (1 / 4 : ℝ)]
          · push Not at ht256
            have hl : Real.log t ≤ 6 := by
              have h1 : Real.log t ≤ Real.log (2 ^ 8) := Real.log_le_log (by linarith) (by linarith)
              rw [Real.log_pow] at h1
              have := Real.log_two_lt_d9
              push_cast at h1; linarith
            have hs : (8 : ℝ) ≤ Real.sqrt t := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
              exact Real.sqrt_le_sqrt (by linarith)
            linarith
        dsimp [E]
        rw [div_le_one (by positivity)]
        calc
          Real.sqrt t * (Real.log t) ^ 2 = (Real.sqrt t * Real.log t) * Real.log t := by ring
          _ ≤ (Real.sqrt t * Real.sqrt t) * Real.log t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_sq (Real.sqrt_nonneg t)) hlt.le
          _ = t * Real.log t := by rw [hsq]
      have hInt_bd :
          (∫ t in (74 : ℝ)..(X : ℝ), E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ 20 := by
        have hdom : ∀ t ∈ Set.Icc (74 : ℝ) (X : ℝ),
            E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ 5 * t ^ (-(5 / 4 : ℝ)) := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hlt : 1 ≤ Real.log t := by
            have he : Real.exp 1 < 74 := by linarith [Real.exp_one_lt_d9]
            rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) (by linarith [ht.1])).le
          have hlogt : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
            have := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 4 by norm_num)
            linarith
          have h1t : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [ht.1]) (by norm_num)
          have hpow1 : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]; norm_num
          have hpow2 : t ^ (-(3 / 2 : ℝ)) * t ^ (1 / 4 : ℝ) = t ^ (-(5 / 4 : ℝ)) := by
            rw [← Real.rpow_add ht0]; norm_num
          dsimp [E]
          have hcancel : Real.sqrt t * (Real.log t) ^ 2 * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
              (Real.sqrt t / t ^ 2) * (Real.log t + 1) := by
            have hlt_ne : Real.log t ≠ 0 := by linarith
            field_simp [hlt_ne, ht0.ne']
          rw [hcancel, hpow1]
          calc
            t ^ (-(3 / 2 : ℝ)) * (Real.log t + 1)
                ≤ t ^ (-(3 / 2 : ℝ)) * (5 * t ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht0.le _)
            _ = 5 * (t ^ (-(3 / 2 : ℝ)) * t ^ (1 / 4 : ℝ)) := by ring
            _ = 5 * t ^ (-(5 / 4 : ℝ)) := by rw [hpow2]
        have hintL : IntervalIntegrable
            (fun t => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) volume (74 : ℝ) (X : ℝ) := by
          apply ContinuousOn.intervalIntegrable_of_Icc hX_ge
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
          have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlt0)
          exact ((hE_cont t ht).mul ((Real.continuousAt_log ht0).add continuousAt_const).continuousWithinAt).div
            (((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt) hden
        have hintR : IntervalIntegrable (fun t : ℝ => 5 * t ^ (-(5 / 4 : ℝ))) volume (74 : ℝ) (X : ℝ) := by
          apply ContinuousOn.intervalIntegrable_of_Icc hX_ge
          intro t ht
          exact (continuousAt_const.mul
            (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1])))).continuousWithinAt
        refine (intervalIntegral.integral_mono_on hX_ge hintL hintR hdom).trans ?_
        have hderiv : ∀ t ∈ Set.uIcc (74 : ℝ) (X : ℝ),
            HasDerivAt (fun s : ℝ => -20 * s ^ (-(1 / 4 : ℝ))) (5 * t ^ (-(5 / 4 : ℝ))) t := by
          intro t ht
          rw [Set.uIcc_of_le hX_ge] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl ht0)).const_mul (-20 : ℝ)
          convert h1 using 1
          norm_num; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintR]
        have h74_le1 : (74 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        have hX_nn : 0 ≤ (X : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
        nlinarith
      have hsplit_sum :
          (∑ p ∈ GoldbachDensity.primesThrough X, (1 : ℝ) / (p : ℝ)) =
            (∑ p ∈ GoldbachDensity.primesThrough 74, (1 : ℝ) / (p : ℝ)) +
            (∑ p ∈ (Finset.Ioc 74 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
        have hdisj : Disjoint (GoldbachDensity.primesThrough 74) ((Finset.Ioc 74 X).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        have hunion : GoldbachDensity.primesThrough X =
            GoldbachDensity.primesThrough 74 ∪ (Finset.Ioc 74 X).filter Nat.Prime := by
          ext p
          simp only [GoldbachDensity.primesThrough, Finset.mem_union, Finset.mem_filter,
            Finset.mem_range, Finset.mem_Ioc]
          constructor
          · rintro ⟨hlt, hP⟩
            by_cases h : p ≤ 74
            · left; exact ⟨by omega, hP⟩
            · right; exact ⟨⟨by omega, by omega⟩, hP⟩
          · rintro (⟨h1, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
            · exact ⟨by omega, hP⟩
            · exact ⟨by omega, hP⟩
        rw [hunion, Finset.sum_union hdisj]
      have hloglog74_nn : 0 ≤ Real.log (Real.log 74) := by
        apply Real.log_nonneg
        have he : Real.exp 1 < 74 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]
        exact (Real.log_lt_log (Real.exp_pos 1) he).le
      have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ Real.log (1 + Real.log (max 2 (X : ℝ))) := by
        have hmax : max 2 (X : ℝ) = (X : ℝ) := max_eq_right (by linarith)
        rw [hmax]
        exact Real.log_le_log (Real.log_pos (by linarith)) (by linarith)
      rw [hsplit_sum]
      linarith [hsmall 74 le_rfl, hMert_hi, hE_end X hX_ge, hE_end 74 le_rfl, hInt_bd, hloglog74_nn, hloglog_le]
  refine ⟨Real.exp 101, Real.one_le_exp (by norm_num), ?_⟩
  intro X
  have h1 : (∏ p ∈ GoldbachDensity.primesThrough X, (1 + 1 / ((p : ℝ) - 1))) ≤
      Real.exp (∑ p ∈ GoldbachDensity.primesThrough X, 1 / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)
    intro p _
    linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hdiff :
      (∑ p ∈ GoldbachDensity.primesThrough X, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) ≤ 1 := by
    have hsub : GoldbachDensity.primesThrough X ⊆ Finset.Icc 2 (max 2 X) := by
      intro p hp
      obtain ⟨hr, hP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hP.two_le, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (le_max_right 2 X)⟩
    have hnn : ∀ k ∈ Finset.Icc 2 (max 2 X), 0 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn k hk).trans ?_
    have htel : ∀ m : ℕ, 2 ≤ m →
        (∑ k ∈ Finset.Icc 2 m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) = 1 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
        push_cast; ring
    rw [htel (max 2 X) (le_max_left 2 X)]
    have : 0 ≤ 1 / ((max 2 X : ℕ) : ℝ) := by positivity
    linarith
  have hsum_le :
      (∑ p ∈ GoldbachDensity.primesThrough X, 1 / ((p : ℝ) - 1)) ≤
        Real.log (1 + Real.log (max 2 (X : ℝ))) + 101 := by
    have hsum_split :
        (∑ p ∈ GoldbachDensity.primesThrough X, 1 / ((p : ℝ) - 1)) =
          (∑ p ∈ GoldbachDensity.primesThrough X, (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ GoldbachDensity.primesThrough X, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    linarith [hsum_split, hrecip X, hdiff]
  have hpos_log : 0 < 1 + Real.log (max 2 (X : ℝ)) := by
    have : 0 ≤ Real.log (max 2 (X : ℝ)) := Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (X : ℝ)])
    linarith
  calc
    (∏ p ∈ GoldbachDensity.primesThrough X, (1 + 1 / ((p : ℝ) - 1)))
        ≤ Real.exp (Real.log (1 + Real.log (max 2 (X : ℝ))) + 101) := h1.trans (Real.exp_le_exp.mpr hsum_le)
    _ = Real.exp 101 * (1 + Real.log (max 2 (X : ℝ))) := by
          rw [Real.exp_add, Real.exp_log hpos_log, mul_comm]

private lemma b4_totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hP := hS p (Finset.mem_insert_self _ _)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul, Nat.totient_prime hP, ih hs]
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes hP (hs q hq)).mpr (fun e => hp (e ▸ hq))

theorem JModel_l2_bound :
    ∃ CJ : ℝ, 0 < CJ ∧ ∀ N : ℝ, 9 ≤ N →
      (∫ x : AddCircle (1 : ℝ), ‖JModel N x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ CJ * N * LVal N := by
  obtain ⟨CM, hCM, hMert⟩ := b4_mertens_prod_upper
  refine ⟨Real.pi * CM * 2, by positivity, ?_⟩
  intro N hN
  have hN0 : 0 < N := by linarith
  have hP0 : 0 ≤ PArc N := (PArc_pos hN).le
  have hsmall := two_PArc_QArc_lt hN
  unfold JModel
  rw [GoldbachDensityCircle.arcModel_energy N (PArc N) (QArc N) (GoldbachDensity.majorProfile N)
    (GoldbachDensity.majorProfile_continuous hN0) hN0 hP0 hsmall,
    GoldbachDensityCircle.sum_arcIndices]
  have hq_term : ∀ q ∈ Finset.Icc 1 (QArc N),
      (∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ t : ℝ in -(GoldbachDensityCircle.arcWidth N (PArc N) q)..
          GoldbachDensityCircle.arcWidth N (PArc N) q,
          ‖GoldbachDensity.majorProfile N q t‖ ^ 2) ≤
      if Squarefree q then Real.pi * N / (q.totient : ℝ) else 0 := by
    intro q hq
    have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hφ_pos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [Nat.coprime_comm]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    split_ifs with hsq
    · have hw_nn : 0 ≤ GoldbachDensityCircle.arcWidth N (PArc N) q := by
        unfold GoldbachDensityCircle.arcWidth; positivity
      have hint := GoldbachDensity.majorProfile_interval_energy hN0 hq_pos hw_nn
      calc
        (q.totient : ℝ) * (∫ t : ℝ in -(GoldbachDensityCircle.arcWidth N (PArc N) q)..
            GoldbachDensityCircle.arcWidth N (PArc N) q, ‖GoldbachDensity.majorProfile N q t‖ ^ 2)
            ≤ (q.totient : ℝ) * (Real.pi * N / (q.totient : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hint hφ_pos.le
        _ = Real.pi * N / (q.totient : ℝ) := by field_simp
    · have hzero : ∀ t : ℝ, GoldbachDensity.majorProfile N q t = 0 := by
        intro t
        simp [GoldbachDensity.majorProfile, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp [hzero]
  have hsq_sum : (∑ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree, (1 : ℝ) / (q.totient : ℝ)) ≤
      ∏ p ∈ GoldbachDensity.primesThrough (QArc N), (1 + 1 / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    let f : ℕ → Finset ℕ := Nat.primeFactors
    have hinj : Set.InjOn f ((Finset.Icc 1 (QArc N)).filter Squarefree : Set ℕ) := by
      intro x hx y hy hxy
      have hsqx := (Finset.mem_filter.mp hx).2
      have hsqy := (Finset.mem_filter.mp hy).2
      rw [← Nat.prod_primeFactors_of_squarefree hsqx, ← Nat.prod_primeFactors_of_squarefree hsqy]
      dsimp [f] at hxy; rw [hxy]
    have hsub : ((Finset.Icc 1 (QArc N)).filter Squarefree).image f ⊆
        (GoldbachDensity.primesThrough (QArc N)).powerset := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
      have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      rw [Finset.mem_powerset]
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_of_mem_primeFactors hp).trans hqle)), (Nat.mem_primeFactors.mp hp).1⟩
    have hval : ∀ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree,
        (1 : ℝ) / (q.totient : ℝ) = ∏ p ∈ f q, (1 / ((p : ℝ) - 1)) := by
      intro q hq
      have hsq := (Finset.mem_filter.mp hq).2
      have hφ : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
        have hprod := Nat.prod_primeFactors_of_squarefree hsq
        conv_lhs => rw [← hprod]
        exact b4_totient_prod_primes q.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      rw [hφ, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    calc
      (∑ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree, (1 : ℝ) / (q.totient : ℝ))
          = ∑ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree, ∏ p ∈ f q, (1 / ((p : ℝ) - 1)) :=
            Finset.sum_congr rfl hval
      _ = ∑ s ∈ ((Finset.Icc 1 (QArc N)).filter Squarefree).image f, ∏ p ∈ s, (1 / ((p : ℝ) - 1)) :=
            (Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, (1 / ((p : ℝ) - 1)))
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ s ∈ (GoldbachDensity.primesThrough (QArc N)).powerset, ∏ p ∈ s, (1 / ((p : ℝ) - 1)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro s hs _
            apply Finset.prod_nonneg
            intro p hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).2.two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
  have hQ_le_3N : max 2 (QArc N : ℝ) ≤ 3 * N := by
    have hQ_le : (QArc N : ℝ) ≤ Real.sqrt N / 3 := Nat.floor_le (by positivity)
    have hsq_le : Real.sqrt N ≤ N := by
      have : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
      nlinarith [Real.sqrt_nonneg N]
    exact max_le (by linarith) (by linarith)
  have hL_ge1 : 1 ≤ LVal N := by
    unfold LVal
    have h1 : Real.exp 1 < 27 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) (by linarith)).le
  have hlog_Q : 1 + Real.log (max 2 (QArc N : ℝ)) ≤ 2 * LVal N := by
    have h1 : Real.log (max 2 (QArc N : ℝ)) ≤ LVal N :=
      Real.log_le_log (by positivity) hQ_le_3N
    linarith
  calc
    (∑ q ∈ Finset.Icc 1 (QArc N),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ t : ℝ in -(GoldbachDensityCircle.arcWidth N (PArc N) q)..
            GoldbachDensityCircle.arcWidth N (PArc N) q,
            ‖GoldbachDensity.majorProfile N q t‖ ^ 2)
        ≤ ∑ q ∈ Finset.Icc 1 (QArc N), (if Squarefree q then Real.pi * N / (q.totient : ℝ) else 0) :=
          Finset.sum_le_sum hq_term
    _ = ∑ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree, (Real.pi * N) * ((1 : ℝ) / (q.totient : ℝ)) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr rfl; intro q _; ring
    _ = (Real.pi * N) * ∑ q ∈ (Finset.Icc 1 (QArc N)).filter Squarefree, (1 : ℝ) / (q.totient : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.pi * N) * (CM * (1 + Real.log (max 2 (QArc N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hsq_sum.trans (hMert (QArc N))) (by positivity)
    _ ≤ (Real.pi * N) * (CM * (2 * LVal N)) := by gcongr
    _ = (Real.pi * CM * 2) * N * LVal N := by ring

theorem JModel_memLp {N : ℝ} (hN : 9 ≤ N) :
    MeasureTheory.MemLp (JModel N) 2 AddCircle.haarAddCircle :=
  GoldbachDensityCircle.arcModel_memLp N (PArc N) (QArc N) (GoldbachDensity.majorProfile N)
    (GoldbachDensity.majorProfile_continuous (by linarith)) 2

theorem totient_ratio_loglog :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (N : ℝ) (v : ℕ), 9 ≤ N → 1 ≤ v → (v : ℝ) ≤ N →
      (v : ℝ) / (v.totient : ℝ) ≤ C1 * HVal N := by
  obtain ⟨CM, hCM, hMert⟩ := b4_mertens_prod_upper
  refine ⟨CM * Real.exp (2 / Real.log 2) + 1, by
    have : 1 ≤ CM * Real.exp (2 / Real.log 2) :=
      one_le_mul_of_one_le_of_one_le hCM (Real.one_le_exp (by positivity))
    linarith, ?_⟩
  intro N v hN hv1 hvN
  have hL_ge2 : (2 : ℝ) ≤ LVal N := by
    unfold LVal
    have he2 : Real.exp 2 < 27 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le
  have hH_ge1 : 1 ≤ HVal N := by
    unfold HVal
    have : 0 ≤ Real.log (LVal N) := Real.log_nonneg (by linarith)
    linarith
  by_cases hv_one : v = 1
  · subst hv_one
    norm_num
    have h1 : 1 ≤ CM * Real.exp (2 / Real.log 2) + 1 := by
      have : 1 ≤ CM * Real.exp (2 / Real.log 2) :=
        one_le_mul_of_one_le_of_one_le hCM (Real.one_le_exp (by positivity))
      linarith
    nlinarith
  have hv2 : 2 ≤ v := by omega
  have hv_pos : 0 < v := by omega
  have hprod_eq : (v : ℝ) / (v.totient : ℝ) =
      ∏ p ∈ v.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have hφ_pos : 0 < (v.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv_pos
    have hp (p : ℕ) (h : p ∈ v.primeFactors) : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
    have hD : (∏ p ∈ v.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
      (Finset.prod_pos fun p h => by linarith [hp p h]).ne'
    have hh : (v.totient : ℝ) * (∏ p ∈ v.primeFactors, (p : ℝ)) =
        (v : ℝ) * (∏ p ∈ v.primeFactors, ((p : ℝ) - 1)) := by
      have ho := congrArg (fun a : ℕ => (a : ℝ)) (Nat.totient_mul_prod_primeFactors v)
      push_cast at ho
      convert ho using 2
      apply Finset.prod_congr rfl
      intro p h
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_le]; simp
    have hstep : (v : ℝ) / (v.totient : ℝ) = ∏ p ∈ v.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.prod_div_distrib]; field_simp; linarith only [hh]
    rw [hstep]
    apply Finset.prod_congr rfl
    intro p h
    have hd : (p : ℝ) - 1 ≠ 0 := by linarith [hp p h]
    field_simp [hd]; ring
  let y : ℝ := max 2 (Real.log (3 * (v : ℝ)))
  have hy_ge2 : 2 ≤ y := le_max_left _ _
  have hy_leL : y ≤ LVal N := by
    apply max_le hL_ge2
    exact Real.log_le_log (by positivity) (by linarith)
  let Slo : Finset ℕ := v.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let Shi : Finset ℕ := v.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)
  have hsplit_prod :
      (∏ p ∈ v.primeFactors, (1 + 1 / ((p : ℝ) - 1))) =
        (∏ p ∈ Slo, (1 + 1 / ((p : ℝ) - 1))) * (∏ p ∈ Shi, (1 + 1 / ((p : ℝ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not v.primeFactors (fun p : ℕ => (p : ℝ) ≤ y)
      (fun p : ℕ => 1 + 1 / ((p : ℝ) - 1))).symm
  have hlo_bd : (∏ p ∈ Slo, (1 + 1 / ((p : ℝ) - 1))) ≤ CM * HVal N := by
    have hsub : Slo ⊆ GoldbachDensity.primesThrough (Nat.floor y) := by
      intro p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
        (Nat.mem_primeFactors.mp hpf).1⟩
    have h1 : (∏ p ∈ Slo, (1 + 1 / ((p : ℝ) - 1))) ≤
        ∏ p ∈ GoldbachDensity.primesThrough (Nat.floor y), (1 + 1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_sdiff hsub]
      apply le_mul_of_one_le_left
      · apply Finset.prod_nonneg
        intro p hp
        have hp_prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · calc
          (1 : ℝ) = ∏ _x ∈ GoldbachDensity.primesThrough (Nat.floor y) \ Slo, (1 : ℝ) :=
            Finset.prod_const_one.symm
          _ ≤ ∏ p ∈ GoldbachDensity.primesThrough (Nat.floor y) \ Slo, (1 + 1 / ((p : ℝ) - 1)) := by
            apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            intro p hp
            have hp_prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
            linarith
    have hfl_le : max 2 ((Nat.floor y : ℕ) : ℝ) ≤ LVal N :=
      max_le hL_ge2 ((Nat.floor_le (by linarith)).trans hy_leL)
    have hlog_le : 1 + Real.log (max 2 ((Nat.floor y : ℕ) : ℝ)) ≤ HVal N := by
      unfold HVal
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < max 2 ((Nat.floor y : ℕ) : ℝ)) hfl_le]
    calc
      (∏ p ∈ Slo, (1 + 1 / ((p : ℝ) - 1)))
          ≤ ∏ p ∈ GoldbachDensity.primesThrough (Nat.floor y), (1 + 1 / ((p : ℝ) - 1)) := h1
      _ ≤ CM * (1 + Real.log (max 2 ((Nat.floor y : ℕ) : ℝ))) := hMert (Nat.floor y)
      _ ≤ CM * HVal N := mul_le_mul_of_nonneg_left hlog_le (by linarith)
  have hhi_bd : (∏ p ∈ Shi, (1 + 1 / ((p : ℝ) - 1))) ≤ Real.exp (2 / Real.log 2) := by
    have hcard_bd : (Shi.card : ℝ) / y ≤ 1 / Real.log 2 := by
      have hpow_le : y ^ Shi.card ≤ (v : ℝ) := by
        have h1 : y ^ Shi.card ≤ ∏ p ∈ Shi, (p : ℝ) := by
          rw [← Finset.prod_const]
          apply Finset.prod_le_prod₀ (fun _ _ => by linarith)
          intro p hp
          have hgt : y < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          exact hgt.le
        have hdvd : (∏ p ∈ Shi, p) ∣ v :=
          (Finset.prod_dvd_prod_of_subset Shi v.primeFactors id (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd v)
        have h2 : (∏ p ∈ Shi, (p : ℝ)) ≤ (v : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd hv_pos hdvd
        exact h1.trans h2
      have hlog := Real.log_le_log (pow_pos (by linarith) _) hpow_le
      rw [Real.log_pow] at hlog
      have hlogv_le : Real.log (v : ℝ) ≤ y :=
        (Real.log_le_log (by positivity) (by linarith : (v : ℝ) ≤ 3 * (v : ℝ))).trans (le_max_right _ _)
      have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy_ge2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_le_div_iff₀ (by linarith) hlog2_pos]
      have hmul : (Shi.card : ℝ) * Real.log 2 ≤ (Shi.card : ℝ) * Real.log y :=
        mul_le_mul_of_nonneg_left hlogy_ge (Nat.cast_nonneg _)
      linarith
    have hprod_exp : (∏ p ∈ Shi, (1 + 1 / ((p : ℝ) - 1))) ≤ Real.exp (∑ p ∈ Shi, 2 / y) := by
      rw [Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity)
      intro p hp
      have hgt : y < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hterm : 1 / ((p : ℝ) - 1) ≤ 2 / y := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hexp := Real.add_one_le_exp (2 / y)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hprod_exp
    refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
    have heq : (Shi.card : ℝ) * (2 / y) = 2 * ((Shi.card : ℝ) / y) := by ring
    rw [heq]
    have := mul_le_mul_of_nonneg_left hcard_bd (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (1 / Real.log 2) = 2 / Real.log 2 by ring]
  rw [hprod_eq, hsplit_prod]
  have h1 : (∏ p ∈ Slo, (1 + 1 / ((p : ℝ) - 1))) * (∏ p ∈ Shi, (1 + 1 / ((p : ℝ) - 1))) ≤
      (CM * HVal N) * Real.exp (2 / Real.log 2) := by
    apply mul_le_mul hlo_bd hhi_bd
    · exact Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
    · positivity
  nlinarith [hH_ge1]

theorem ramanujan_reduce_lowest (q a : ℕ) (hq : 0 < q) :
    let v := q / Nat.gcd a q
    ramanujanSum q a / (q.totient : ℂ) = ((ArithmeticFunction.moebius v : ℤ) : ℂ) / (v.totient : ℂ) := by
  dsimp only
  let g := Nat.gcd a q
  let v := q / g
  let a' := a / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have hv_mul : v * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right a q)
  have ha_mul : a' * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)) hg_pos
  have hcop : a'.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdv : v ∣ q := ⟨g, hv_mul.symm⟩
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hphase_eq : ∀ c : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * I * (a : ℂ) * (c : ℂ) / (q : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * (c : ℂ) / (v : ℂ)) := by
    intro c
    congr 1
    have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hqC : (q : ℂ) = (v : ℂ) * (g : ℂ) := by exact_mod_cast hv_mul.symm
    have haC : (a : ℂ) = (a' : ℂ) * (g : ℂ) := by exact_mod_cast ha_mul.symm
    rw [hqC, haC]
    field_simp [hg0, hv0]
  have hphase_mod : ∀ c : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * (c : ℂ) / (v : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((c % v : ℕ) : ℂ) / (v : ℂ)) := by
    intro c
    have hdiv := Nat.div_add_mod c v
    have hC : (c : ℂ) = (v : ℂ) * ((c / v : ℕ) : ℂ) + ((c % v : ℕ) : ℂ) := by
      exact_mod_cast hdiv.symm
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have harg :
        2 * (Real.pi : ℂ) * I * (a' : ℂ) * (c : ℂ) / (v : ℂ) =
          2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((c % v : ℕ) : ℂ) / (v : ℂ) +
          ((a' * (c / v) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      rw [hC]; push_cast; field_simp [hv0]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  let f : (ZMod q)ˣ →* (ZMod v)ˣ := ZMod.unitsMap hdv
  have hf_surj : Function.Surjective f := ZMod.unitsMap_surjective hdv
  have hsum_units : ∀ (m : ℕ) [NeZero m] (φ : ℕ → ℂ),
      (∑ c ∈ (Finset.range m).filter (fun c => Nat.Coprime c m), φ c) =
        ∑ u : (ZMod m)ˣ, φ (u : ZMod m).val := by
    intro m _ φ
    symm
    apply Finset.sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m).val)
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        (ZMod.isUnit_iff_coprime _ _).mp (by simp)⟩
    · intro u _ w _ h
      apply Units.ext
      simpa using congrArg (fun n : ℕ => (n : ZMod m)) h
    · intro c hc
      obtain ⟨hcr, hcop_c⟩ := Finset.mem_filter.mp hc
      exact ⟨ZMod.unitOfCoprime c hcop_c, Finset.mem_univ _,
        by simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hcr)]⟩
    · intro u _; rfl
  have hval_mod (u : (ZMod q)ˣ) : (f u : ZMod v).val = (u : ZMod q).val % v := by
    have hcast : (f u : ZMod v) = ((u : ZMod q).val : ZMod v) := by
      change ZMod.castHom hdv (ZMod v) (u : ZMod q) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod q)]
      rw [map_natCast]
    rw [hcast, ZMod.val_natCast]
  have hram_q : ramanujanSum q a =
      ∑ u : (ZMod q)ˣ, Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((f u : ZMod v).val : ℂ) / (v : ℂ)) := by
    unfold ramanujanSum
    rw [hsum_units q]
    apply Finset.sum_congr rfl
    intro u _
    rw [hphase_eq, hphase_mod, hval_mod]
  have hfiber_card (w : (ZMod v)ˣ) :
      (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w)).card =
        (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = 1)).card := by
    obtain ⟨u0, hu0⟩ := hf_surj w
    apply Finset.card_bij (fun u _ => u0⁻¹ * u)
    · intro u hu
      have hfu : f u = w := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hu0, hfu, inv_mul_cancel]⟩
    · intro u1 _ u2 _ h
      exact mul_left_cancel h
    · intro k hk
      have hfk : f k = 1 := (Finset.mem_filter.mp hk).2
      exact ⟨u0 * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hu0, hfk, mul_one]⟩,
        by simp⟩
  let Kcard : ℕ := (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = 1)).card
  have htot_mul : q.totient = v.totient * Kcard := by
    have h1 : Fintype.card (ZMod q)ˣ = ∑ w : (ZMod v)ˣ, (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w)).card := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod q)ˣ))
        (t := (Finset.univ : Finset (ZMod v)ˣ)) (f := f) (fun _ _ => Finset.mem_univ _)
      simpa [Finset.card_univ] using this
    simp_rw [hfiber_card] at h1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient] at h1
    exact h1
  have hsum_v :
      (∑ w : (ZMod v)ˣ, Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((w : ZMod v).val : ℂ) / (v : ℂ))) =
        ((ArithmeticFunction.moebius v : ℤ) : ℂ) := by
    rw [← hsum_units v (fun c => Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * (c : ℂ) / (v : ℂ)))]
    have hR := congrArg (starRingEnd ℂ) (GoldbachDensity.coprime_ramanujan_eq_moebius hv_pos hcop)
    simp only [map_sum, map_intCast] at hR
    rw [← hR]
    apply Finset.sum_congr rfl
    intro c _
    rw [GoldbachDensity.rationalPhase, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  have hram_factor : ramanujanSum q a = (Kcard : ℂ) * ((ArithmeticFunction.moebius v : ℤ) : ℂ) := by
    rw [hram_q, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod v)ˣ))
      (g := f) (fun _ _ => Finset.mem_univ _)]
    have hterm : ∀ w : (ZMod v)ˣ,
        (∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
          Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((f u : ZMod v).val : ℂ) / (v : ℂ))) =
        (Kcard : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((w : ZMod v).val : ℂ) / (v : ℂ)) := by
      intro w
      have hcongr :
          (∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
            Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((f u : ZMod v).val : ℂ) / (v : ℂ))) =
          ∑ _u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
            Complex.exp (2 * (Real.pi : ℂ) * I * (a' : ℂ) * ((w : ZMod v).val : ℂ) / (v : ℂ)) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card]
    simp_rw [hterm]
    rw [← Finset.mul_sum, hsum_v]
  have hφq_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφv_ne : (v.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hv_pos).ne'
  have htotC : (q.totient : ℂ) = (v.totient : ℂ) * (Kcard : ℂ) := by exact_mod_cast htot_mul
  have hK_ne : (Kcard : ℂ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htotC; exact hφq_ne htotC
  change ramanujanSum q a / (q.totient : ℂ) = ((ArithmeticFunction.moebius v : ℤ) : ℂ) / (v.totient : ℂ)
  rw [hram_factor, htotC]
  field_simp [hK_ne, hφv_ne]

theorem SSing_gt_one (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (1 : ℝ) < SSing n := by
  have _ := hn
  have _ := heven
  have htf_pos : ∀ p : ℕ, 0 < twinFactor p := by
    intro p
    unfold twinFactor
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · exact zero_lt_one
  have hlog_sum : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
    have hnat : Summable (fun k : ℕ => (2 : ℝ) / ((k : ℝ) ^ 2)) := by
      have := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2
      refine this.congr fun k => by ring
    have hshift : Summable (fun p : ℕ => (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      simpa using hnat
    refine Summable.of_norm_bounded (g := fun p : ℕ => (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hshift ?_
    intro p
    rw [Real.norm_eq_abs]
    unfold twinFactor
    split_ifs with h
    · have hp3 : 3 ≤ p := h.2
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      let u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hu0 : 0 < u := by dsimp [u]; positivity
      have hu_half : u ≤ 1 / 2 := by
        dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hlog_nonpos : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hlog_lb : -2 * u ≤ Real.log (1 - u) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
        have h2 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
          have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show 1 - u ≠ 0 by linarith]; ring
          rw [this, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      rw [abs_of_nonpos hlog_nonpos]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hcast]
      have : 2 * u = 2 / ((p : ℝ) - 1) ^ 2 := by dsimp [u]; ring
      linarith
    · simp; positivity
  have hHasProd : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := by
    rw [HasProd]
    have h1 := (Real.continuous_exp.tendsto _).comp hlog_sum.hasSum
    refine h1.congr fun s => ?_
    dsimp only [Function.comp_def]
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    exact Real.exp_log (htf_pos p)
  have hC2_tend : Tendsto (fun M : ℕ => ∏ p ∈ Finset.range M, twinFactor p) atTop (𝓝 C2Const) := by
    rw [C2Const, hHasProd.tprod_eq]
    exact hHasProd.tendsto_prod_nat
  have hC2_ge : (75 / 128 : ℝ) ≤ C2Const := by
    apply ge_of_tendsto hC2_tend
    filter_upwards [eventually_ge_atTop 8] with M hM
    let S := (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p)
    have hprod_eq : (∏ p ∈ Finset.range M, twinFactor p) =
        ∏ p ∈ S, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [Finset.prod_filter]
      rfl
    rw [hprod_eq]
    apply Conjectures.Goldbach.FiniteSingularProductLower S (fun p hp => (Finset.mem_filter.mp hp).2)
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by omega⟩
  have hfactor_ge1 : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hterm : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
        (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [one_le_div (by linarith)]
      linarith
    clear hn heven hC2_ge hC2_tend hHasProd hlog_sum htf_pos
    generalize n.primeFactors.filter (fun p => 2 < p) = S at hterm ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hterm a (Finset.mem_insert_self _ _))
        (ih fun p hp => hterm p (Finset.mem_insert_of_mem hp))
  unfold SSing
  nlinarith

end KCDevMult
