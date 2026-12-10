import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass

/-!
# GRH PNT on intervals, twin-prime constant helpers, and linear-sieve tail bounds

Provides:
1. `theta_grh_err`: `|θ(X) - X| ≤ C_θ * √X * (log(2X))²` from `GrhProgressionError` + `ExplicitPsiSubTheta`.
2. `prime_count_Ioc_asymptotic`: uniform PNT asymptotic on `q ∈ ((u₀ + 2)/e, (x + 2)/e]` with `q > zHi`
   for every `e ∈ E_all x g n`.
3. `C2_pos`, `Sa_neg2_eq`, `rho_ge_one`, `rho_le_pow`, `rho_le_of_all_gt`.
4. `pi2b_good_sep_le_pi2b`, `pi2b_le_pi2`, and `pi2_sub_good_sep_le`:
   bounds `pi2 j x - pi2b_good_sep x g j ≤ (4 * badMassR (j - 1) + ε / 2) * H2 j x`
   using `KcOmegaTwoLinearSieve` and `CellMass` tail/bad-profile sums.
-/

noncomputable section

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve

open KcShiftP71 Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
  Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass

/-! ### 1. Twin-prime constant `C2`, singular series `Sa (-2)`, and `H2` -/

def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def H2 (j x : ℕ) : ℝ :=
  2 * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ (j - 1) /
    (((Nat.factorial (j - 1)) : ℝ) * (Real.log (x : ℝ)) ^ 2)

def rho (e : ℕ) : ℝ :=
  ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

open Classical in
def pi2 (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j)).card

open Classical in
def pi2b (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j)).card

open Classical in
def pi2b_good_sep (x : ℕ) (g : ℝ) (j : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (p : ℝ) ∧
    ∃ e ∈ E_good_sep (x : ℝ) g (j - 1),
      ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q)).card

private def twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private def logTwin (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) else 0

private lemma twinF_pos (p : ℕ) : 0 < twinF p := by
  unfold twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · norm_num

private lemma exp_logTwin (p : ℕ) : Real.exp (logTwin p) = twinF p := by
  unfold logTwin twinF
  split_ifs with h
  · have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have := twinF_pos p; unfold twinF at this; simp only [h] at this; exact this
    exact Real.exp_log hpos
  · exact Real.exp_zero

private lemma summable_logTwin : Summable logTwin := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  unfold logTwin
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hu_pos : 0 < u := div_pos one_pos (sq_pos_of_pos hp1_pos)
    have hu_le : u ≤ 1 / 4 := by
      dsimp [u]; rw [div_le_div_iff₀ (sq_pos_of_pos hp1_pos) (by norm_num)]; nlinarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
    have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]; nlinarith
    have h2u_le : 2 * u ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      dsimp [u]; rw [mul_one_div, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hp1_pos) (sq_pos_of_pos hp_pos)]
      nlinarith
    linarith
  · simp only [norm_zero]; positivity

theorem C2_pos : 0 < C2 := by
  have hsum := summable_logTwin.hasSum
  have hprod : HasProd twinF (Real.exp (∑' p, logTwin p)) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hsum
    have heq : (fun s : Finset ℕ => Real.exp (∑ p ∈ s, logTwin p)) =
        (fun s : Finset ℕ => ∏ p ∈ s, twinF p) := by
      funext s; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun p _ => exp_logTwin p
    rw [Function.comp_def, heq] at hcomp
    exact hcomp
  have hC2eq : C2 = Real.exp (∑' p, logTwin p) := hprod.tprod_eq
  rw [hC2eq]; exact Real.exp_pos _

lemma H2_pos {j x : ℕ} (hx : 16 ≤ x) : 0 < H2 j x := by
  unfold H2
  have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL : 1 < Real.log (x : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hx0]; linarith [Real.exp_one_lt_d9]
  have hL2 : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hL
  have hC2 := C2_pos
  have hfac : (0 : ℝ) < (Nat.factorial (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma Sa_neg2_eq (e : ℕ) : KcShiftP71.Sa (-2 : ℤ) e = 2 * C2 * rho e := by
  unfold KcShiftP71.Sa KcShiftP71.Ser C2 rho
  have h2 : ((-2 : ℤ).natAbs).primeFactors = {2} := by
    change (2 : ℕ).primeFactors = {2}; exact Nat.prime_two.primeFactors
  rw [h2, Finset.prod_singleton]
  simp only [lt_self_iff_false, ↓reduceIte, mul_one]
  congr 1
  rw [Finset.prod_filter]

lemma rho_ge_one (e : ℕ) : 1 ≤ rho e := by
  unfold rho
  calc (1 : ℝ) = ∏ _p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by rw [Finset.prod_const_one]
    _ ≤ ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        rw [one_le_div (by linarith)]; linarith

lemma rho_le_pow (e : ℕ) : rho e ≤ (2 : ℝ) ^ e.primeFactors.card := by
  unfold rho
  calc ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ e.primeFactors.filter (fun p => 2 < p), (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          exact div_nonneg (by linarith) (by linarith)
        · have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          rw [div_le_iff₀ (by linarith)]; linarith
    _ = (2 : ℝ) ^ (e.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
    _ ≤ (2 : ℝ) ^ e.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)

lemma rho_le_of_all_gt {e : ℕ} {M : ℝ} (hM : 4 ≤ M)
    (he : ∀ p ∈ e.primeFactors, M < (p : ℝ)) :
    rho e ≤ (1 + 2 / M) ^ e.primeFactors.card := by
  unfold rho
  have h1M : 1 ≤ 1 + 2 / M := by linarith [show 0 ≤ 2 / M by positivity]
  calc ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ e.primeFactors.filter (fun p => 2 < p), (1 + 2 / M) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hpM : M < (p : ℝ) := he p (Finset.mem_filter.mp hp).1
          exact div_nonneg (by linarith) (by linarith)
        · have hpM : M < (p : ℝ) := he p (Finset.mem_filter.mp hp).1
          have hpm2 : 0 < (p : ℝ) - 2 := by linarith
          have hM0 : 0 < M := by linarith
          have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by field_simp; ring
          rw [h1]
          have h2 : M / 2 ≤ (p : ℝ) - 2 := by linarith
          have h3 : 1 / ((p : ℝ) - 2) ≤ 2 / M := by
            rw [div_le_div_iff₀ hpm2 hM0]; linarith
          linarith
    _ = (1 + 2 / M) ^ (e.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
    _ ≤ (1 + 2 / M) ^ e.primeFactors.card :=
        pow_le_pow_right₀ h1M (Finset.card_filter_le _ _)

/-! ### 2. GRH Chebyshev `θ` error bound and uniform PNT on intervals -/

theorem theta_grh_err :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ X : ℝ, 2 ≤ X →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor X)).filter Nat.Prime, Real.log (p : ℝ)) - X| ≤
        C_θ * Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
  obtain ⟨C₁, hC₁, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C₁ + 10, by linarith, fun X hX => ?_⟩
  set N := Nat.floor X
  have hN2 : 2 ≤ N := Nat.le_floor hX
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hpsi_grh := hgrh 1 1 N Nat.one_pos (Nat.coprime_one_left 1) hN2
  have hsum_eq : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => k % 1 = 1 % 1),
      ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k := by
    have hfilt : (Finset.range (N + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (N + 1) := by
      ext k; simp [Nat.mod_one]
    rw [hfilt]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hsum_eq, Nat.totient_one, Nat.cast_one, div_one] at hpsi_grh
  have hpsitheta := Conjectures.Goldbach.ExplicitPsiSubTheta X hX
  dsimp only at hpsitheta
  have h2X_ge4 : (4 : ℝ) ≤ 2 * X := by linarith
  have hlog2X_ge1 : (1 : ℝ) ≤ Real.log (2 * X) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hX13_le_sqrt : X ^ (1 / 3 : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlogX_le : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hNX
  have hlogN_le : Real.log (2 * ((1 : ℕ) : ℝ) * (N : ℝ)) ≤ Real.log (2 * X) := by
    rw [Nat.cast_one, mul_one]; exact Real.log_le_log (by positivity) (by linarith)
  have hlogN_nn : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ) * (N : ℝ)) := by
    rw [Nat.cast_one, mul_one]
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    exact Real.log_nonneg (by linarith)
  have hgrh_X : |(∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k) - (N : ℝ)| ≤
      C₁ * Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
    refine hpsi_grh.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN_le hC₁.le)
      (pow_le_pow_left₀ hlogN_nn hlogN_le 2) (sq_nonneg _) (by positivity)
  have hdiff_le : |(∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k) -
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ))| ≤
      4 * Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
    rw [abs_of_nonneg hpsitheta.1]
    have h1 : Real.log 4 * Real.sqrt X ≤ 2 * Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (2 * X)) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg X]
    have h2 : 2 * X ^ (1 / 3 : ℝ) * Real.log X ≤ 2 * Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
      have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hprod : X ^ (1 / 3 : ℝ) * Real.log X ≤ Real.sqrt X * Real.log (2 * X) :=
        mul_le_mul hX13_le_sqrt hlogX_le hlogX_nn (Real.sqrt_nonneg X)
      have hsq : Real.log (2 * X) ≤ (Real.log (2 * X)) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg X]
    linarith [hpsitheta.2]
  have hN_X : |(N : ℝ) - X| ≤ Real.sqrt X * (Real.log (2 * X)) ^ 2 := by
    rw [abs_le]
    have h1 : 1 ≤ Real.sqrt X * (Real.log (2 * X)) ^ 2 := by nlinarith
    constructor <;> linarith
  have htri1 := abs_le.mp hgrh_X
  have htri2 := abs_le.mp hdiff_le
  have htri3 := abs_le.mp hN_X
  rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg X, sq_nonneg (Real.log (2 * X))]

private lemma prime_count_Ioc_bounds {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    let θ := fun Y : ℝ => ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime, Real.log (p : ℝ)
    let cnt := ((Finset.Icc 1 (Nat.floor B)).filter (fun q => Nat.Prime q ∧ A < (q : ℝ) ∧ (q : ℝ) ≤ B)).card
    (θ B - θ A) / Real.log B ≤ (cnt : ℝ) ∧ (cnt : ℝ) ≤ (θ B - θ A) / Real.log A := by
  intro θ cnt
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set S_A := (Finset.Icc 1 (Nat.floor A)).filter Nat.Prime
  set S_B := (Finset.Icc 1 (Nat.floor B)).filter Nat.Prime
  set S_AB := (Finset.Icc 1 (Nat.floor B)).filter (fun q => Nat.Prime q ∧ A < (q : ℝ) ∧ (q : ℝ) ≤ B)
  have hsub : S_A ⊆ S_B := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
      (Finset.mem_Icc.mp hIcc).2.trans (Nat.floor_mono hAB)⟩, hpr⟩
  have hsdiff : S_B \ S_A = S_AB := by
    ext p; simp only [S_A, S_B, S_AB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp1, hpB⟩, hpr⟩, hnot⟩
      have hpB_r : (p : ℝ) ≤ B := le_trans (by exact_mod_cast hpB) (Nat.floor_le hB0.le)
      have hpA_gt : A < (p : ℝ) := by
        by_contra hle; push_neg at hle
        exact hnot ⟨⟨hp1, Nat.le_floor hle⟩, hpr⟩
      exact ⟨⟨hp1, hpB⟩, hpr, hpA_gt, hpB_r⟩
    · rintro ⟨⟨hp1, hpB⟩, hpr, hpA_gt, _⟩
      refine ⟨⟨⟨hp1, hpB⟩, hpr⟩, fun h => ?_⟩
      have hpA_le : (p : ℝ) ≤ A := le_trans (by exact_mod_cast h.1.2) (Nat.floor_le hA0.le)
      linarith
  have hθ_diff : θ B - θ A = ∑ p ∈ S_AB, Real.log (p : ℝ) := by
    dsimp [θ]
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hθ_diff]
  constructor
  · rw [div_le_iff₀ hlogB]
    calc ∑ p ∈ S_AB, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S_AB, Real.log B := Finset.sum_le_sum fun p hp =>
          Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos) (Finset.mem_filter.mp hp).2.2.2
      _ = (cnt : ℝ) * Real.log B := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [le_div_iff₀ hlogA]
    calc (cnt : ℝ) * Real.log A = ∑ _p ∈ S_AB, Real.log A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S_AB, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
          Real.log_le_log hA0 (Finset.mem_filter.mp hp).2.2.1.le

set_option maxHeartbeats 600000 in
/-- Uniform PNT asymptotic for the Type I inner prime count over `q` for every `e ∈ E_all x g n`. -/
theorem prime_count_Ioc_asymptotic {n : ℕ} {g δ : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      GoodCutoff x g ∧
      ∀ e ∈ E_all x g n,
        let u₀ := x / (Real.log x) ^ 2
        |(∑ q ∈ KcShiftP71.rng x (-2 : ℤ),
            if (Nat.Prime q ∧ u₀ ≤ (e : ℝ) * (q : ℝ) + (-2 : ℤ) ∧
                (e : ℝ) * (q : ℝ) + (-2 : ℤ) ≤ x)
            then (if zHi x g < (q : ℝ) then (1 : ℝ) else 0) else 0) -
          x / ((e : ℝ) * Real.log x)| ≤ δ * x / ((e : ℝ) * Real.log x) := by
  classical
  obtain ⟨X₁, hX₁3, hgc⟩ := eventually_goodCutoff hg0 hg
  obtain ⟨C_θ, hCθ, hθerr⟩ := theta_grh_err
  set η : ℝ := min (1 / 10) (δ / 20)
  have hη0 : 0 < η := by positivity
  have hη10 : η ≤ 1 / 10 := min_le_left _ _
  have hηδ : η ≤ δ / 20 := min_le_right _ _
  -- Eventually in `L = log x`:
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      (n : ℝ) * L ^ (1 - 2 * g) + 2 * Real.log L + 2 ≤ η * L ∧
      L ^ (1 - 2 * g) ≤ L / 4 ∧
      (1 : ℝ) / L ^ 2 ≤ η / 4 ∧
      Real.log 2 ≤ η * L ∧
      2 * C_θ * (4 * L) ^ 2 ≤ (η / 4) * Real.exp (L / 4) ∧
      8 * L ≤ η * Real.exp (L / 2) := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 : ∀ᶠ L : ℝ in atTop, (n : ℝ) * L ^ (1 - 2 * g) + 2 * Real.log L + 2 ≤ η * L := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (3 * (n : ℝ) / η)
      have h2 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
        exact Real.log_le_rpow_div (by linarith) (by norm_num)
      have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (12 / η)
      have h4 := eventually_ge_atTop (6 / η)
      filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (1 : ℝ)] with L a1 a2 a3 a4 hL1
      have hL0 : 0 < L := by linarith
      have hA : (n : ℝ) * L ^ (1 - 2 * g) ≤ (η / 3) * L := by
        have hm := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ η / 3)
        have hEq : (η / 3) * (3 * (n : ℝ) / η) = (n : ℝ) := by field_simp
        rw [hEq] at hm
        calc (n : ℝ) * L ^ (1 - 2 * g) ≤ ((η / 3) * L ^ (2 * g)) * L ^ (1 - 2 * g) :=
              mul_le_mul_of_nonneg_right hm (by positivity)
          _ = (η / 3) * (L ^ (2 * g) * L ^ (1 - 2 * g)) := by ring
          _ = (η / 3) * L := by rw [← Real.rpow_add hL0]; norm_num
      have hB : 2 * Real.log L ≤ (η / 3) * L := by
        have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL0]; norm_num
        have hm := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ η / 3)
        have hEq : (η / 3) * (12 / η) = 4 := by field_simp [hη0.ne']; ring
        rw [hEq] at hm
        calc 2 * Real.log L ≤ 4 * L ^ (1 / 2 : ℝ) := by linarith
          _ ≤ ((η / 3) * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = (η / 3) * L := by rw [mul_assoc, hsq]
      have hC : (2 : ℝ) ≤ (η / 3) * L := by
        have hm := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ η / 3)
        have hEq : (η / 3) * (6 / η) = 2 := by field_simp [hη0.ne']; ring
        linarith
      linarith
    have e3 : ∀ᶠ L : ℝ in atTop, L ^ (1 - 2 * g) ≤ L / 4 := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (4 : ℝ)
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have h2 : 4 * L ^ (1 - 2 * g) ≤ L := by
        calc 4 * L ^ (1 - 2 * g) ≤ L ^ (2 * g) * L ^ (1 - 2 * g) :=
              mul_le_mul_of_nonneg_right hL (by positivity)
          _ = L := by rw [← Real.rpow_add hL0]; norm_num
      linarith
    have e4 : ∀ᶠ L : ℝ in atTop, (1 : ℝ) / L ^ 2 ≤ η / 4 := by
      filter_upwards [eventually_ge_atTop (max (4 / η) 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLη : 4 / η ≤ L := (le_max_left _ _).trans hL
      have hsq : L ≤ L ^ 2 := by nlinarith
      have h1 : 4 / η ≤ L ^ 2 := hLη.trans hsq
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hη0).mp h1
      linarith
    have e5 := eventually_ge_atTop (Real.log 2 / η) |>.mono fun L hL => by
      have h1 := (div_le_iff₀ hη0).mp hL; rw [mul_comm] at h1; exact h1
    have e6 : ∀ᶠ L : ℝ in atTop, 2 * C_θ * (4 * L) ^ 2 ≤ (η / 4) * Real.exp (L / 4) := by
      set K : ℝ := 2 * C_θ * 16 * 64 * 6 / (η / 4)
      filter_upwards [eventually_ge_atTop (max K 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLK : K ≤ L := (le_max_left _ _).trans hL
      have hexp := Real.pow_div_factorial_le_exp (L / 4) (by linarith) 3
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac3] at hexp
      have hKL : 2 * C_θ * 16 * 64 * 6 ≤ (η / 4) * L := by
        have := mul_le_mul_of_nonneg_left hLK (by positivity : 0 ≤ η / 4)
        have hEq : (η / 4) * K = 2 * C_θ * 16 * 64 * 6 := by dsimp [K]; field_simp
        linarith
      have hL3 : (2 * C_θ * 16 * 64 * 6) * L ^ 2 ≤ (η / 4) * L ^ 3 := by
        have := mul_le_mul_of_nonneg_right hKL (sq_nonneg L)
        linarith
      have hdiv := div_le_div_of_nonneg_right hL3 (by norm_num : (0 : ℝ) ≤ 64 * 6)
      have heq1 : (2 * C_θ * 16 * 64 * 6) * L ^ 2 / (64 * 6) = 2 * C_θ * (4 * L) ^ 2 := by ring
      have heq2 : (η / 4) * L ^ 3 / (64 * 6) = (η / 4) * ((L / 4) ^ 3 / 6) := by ring
      rw [heq1, heq2] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have e7 : ∀ᶠ L : ℝ in atTop, 8 * L ≤ η * Real.exp (L / 2) := by
      set K : ℝ := 64 / η
      filter_upwards [eventually_ge_atTop (max K 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLK : K ≤ L := (le_max_left _ _).trans hL
      have hexp := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 2
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [hfac2] at hexp
      have hKL : 64 ≤ η * L := by
        have := mul_le_mul_of_nonneg_left hLK hη0.le
        have hEq : η * K = 64 := by dsimp [K]; field_simp
        linarith
      have h1 : 8 * L ≤ η * ((L / 2) ^ 2 / 2) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hη0.le)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with L a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev_L
  set X₀ := max X₁ (Real.exp (max L₀ 20))
  refine ⟨X₀, le_trans hX₁3 (le_max_left _ _), fun x hx => ?_⟩
  have hc : GoodCutoff x g := hgc x ((le_max_left _ _).trans hx)
  refine ⟨hc, fun e he => ?_⟩
  set L := Real.log x
  have hx0 : 0 < x := by linarith [hc.hx]
  have hL_ge : max L₀ 20 ≤ L := (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)
  obtain ⟨_, he_log, hzHi4, hinvL2, hlog2_η, hθ_big, h1_big⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL20 : 20 ≤ L := (le_max_right _ _).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hx_ge_e20 : Real.exp 20 ≤ x := by
    have := Real.exp_le_exp.mpr hL20; rwa [Real.exp_log hx0] at this
  have hx_ge100 : 100 ≤ x := by
    have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      have : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 20
    norm_num at h1; linarith
  obtain ⟨heIcc, hsq, hcard, hsub⟩ := Finset.mem_filter.mp he
  have he1 : 1 ≤ e := (Finset.mem_Icc.mp heIcc).1
  have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_le_exp : (e : ℝ) ≤ Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := by
    calc (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          push_cast; rfl
      _ ≤ ∏ _p ∈ e.primeFactors, zHi x g :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2)
      _ = (zHi x g) ^ n := by rw [Finset.prod_const, hcard]
      _ ≤ (Real.exp (L ^ (1 - 2 * g))) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hc.hzHi_le_exp n
      _ = Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := (Real.exp_nat_mul _ _).symm
  have hlog_e_le : Real.log (e : ℝ) ≤ (n : ℝ) * L ^ (1 - 2 * g) := by
    have := Real.log_le_log hepos he_le_exp; rwa [Real.log_exp] at this
  set u₀ := x / L ^ 2
  set A := (u₀ + 2) / (e : ℝ)
  set B := (x + 2) / (e : ℝ)
  have hxe_ge : Real.exp (L / 2) ≤ x / (e : ℝ) := by
    have hlog_xe : L / 2 ≤ Real.log (x / (e : ℝ)) := by
      rw [Real.log_div hx0.ne' hepos.ne']
      have h1 : (n : ℝ) * L ^ (1 - 2 * g) ≤ η * L := by
        have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        linarith
      have h2 : η * L ≤ L / 2 := by nlinarith
      linarith
    have := Real.exp_le_exp.mpr hlog_xe
    rwa [Real.exp_log (by positivity)] at this
  have hA_gt_zHi : zHi x g < A := by
    have hlogA : (1 - η) * L ≤ Real.log A := by
      have h1 : u₀ / (e : ℝ) ≤ A := div_le_div_of_nonneg_right (by linarith) hepos.le
      have h2 := Real.log_le_log (by positivity) h1
      have h3 : Real.log (u₀ / (e : ℝ)) = L - 2 * Real.log L - Real.log (e : ℝ) := by
        dsimp [u₀]
        rw [Real.log_div (by positivity) hepos.ne', Real.log_div hx0.ne' (by positivity),
          Real.log_pow]; push_cast; ring
      rw [h3] at h2
      linarith
    have hlog_zHi : Real.log (zHi x g) ≤ L / 4 := by
      have hpos_zHi : 0 < zHi x g := by unfold zHi; exact Real.exp_pos _
      have h1 := Real.log_le_log hpos_zHi hc.hzHi_le_exp
      rw [Real.log_exp] at h1; linarith
    have hηL : η * L ≤ L / 4 := by nlinarith
    have hlt : Real.log (zHi x g) < Real.log A := by linarith
    exact (Real.log_lt_log_iff (by unfold zHi; exact Real.exp_pos _) (by positivity)).mp hlt
  have hA_ge2 : 2 ≤ A := by
    have h1 : 3 < zMin x := hc.hzMin_gt_three
    have h2 : zMin x ≤ zHi x g := by
      unfold zMin zHi blkLam; apply Real.exp_le_exp.mpr
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (lastM L g) := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (Real.log L)]
    linarith
  have hAB : A ≤ B := div_le_div_of_nonneg_right (by
    have : u₀ ≤ x := by
      dsimp [u₀]; rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    linarith) hepos.le
  -- Relate the `rng` sum to the `Ioc` prime count `cnt` (differing by at most 1 at `q = A`).
  set S_rng := (KcShiftP71.rng x (-2 : ℤ)).filter (fun q =>
    Nat.Prime q ∧ u₀ ≤ (e : ℝ) * (q : ℝ) + (-2 : ℤ) ∧ (e : ℝ) * (q : ℝ) + (-2 : ℤ) ≤ x)
  set S_Ioc := (Finset.Icc 1 (Nat.floor B)).filter (fun q =>
    Nat.Prime q ∧ A < (q : ℝ) ∧ (q : ℝ) ≤ B)
  have hsum_eq_card : (∑ q ∈ KcShiftP71.rng x (-2 : ℤ),
      if (Nat.Prime q ∧ u₀ ≤ (e : ℝ) * (q : ℝ) + (-2 : ℤ) ∧
          (e : ℝ) * (q : ℝ) + (-2 : ℤ) ≤ x)
      then (if zHi x g < (q : ℝ) then (1 : ℝ) else 0) else 0) = (S_rng.card : ℝ) := by
    rw [← Finset.sum_filter]
    have hterm : ∀ q ∈ S_rng, (if zHi x g < (q : ℝ) then (1 : ℝ) else 0) = 1 := by
      intro q hq
      have hlo := (Finset.mem_filter.mp hq).2.2.1
      have hqA : A ≤ (q : ℝ) := by
        dsimp [A]; rw [div_le_iff₀ hepos]; push_cast at hlo; linarith
      rw [if_pos (lt_of_lt_of_le hA_gt_zHi hqA)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hIoc_sub_rng : S_Ioc ⊆ S_rng := by
    intro q hq
    obtain ⟨hqIcc, hqpr, hqA, hqB⟩ := Finset.mem_filter.mp hq
    have hq_le_x2 : (q : ℝ) ≤ x + 2 := by
      have he1r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have : B ≤ x + 2 := div_le_self (by linarith) he1r
      linarith
    have hqrng : q ∈ KcShiftP71.rng x (-2 : ℤ) := by
      unfold KcShiftP71.rng
      rw [Finset.mem_range]
      have hnat : ((-2 : ℤ).natAbs : ℝ) = 2 := by norm_num
      have hfl : q ≤ Nat.floor (x + ((-2 : ℤ).natAbs : ℝ)) := by
        rw [hnat]; exact Nat.le_floor hq_le_x2
      omega
    have h1 : u₀ ≤ (e : ℝ) * (q : ℝ) + (-2 : ℤ) := by
      have := (div_lt_iff₀ hepos).mp hqA; push_cast; linarith
    have h2 : (e : ℝ) * (q : ℝ) + (-2 : ℤ) ≤ x := by
      have := (le_div_iff₀ hepos).mp hqB; push_cast; linarith
    exact Finset.mem_filter.mpr ⟨hqrng, hqpr, h1, h2⟩
  have hrng_sub_Ioc : S_rng ⊆ insert (Nat.floor A) S_Ioc := by
    intro q hq
    obtain ⟨_, hqpr, hlo, hhi⟩ := Finset.mem_filter.mp hq
    have hqA : A ≤ (q : ℝ) := by dsimp [A]; rw [div_le_iff₀ hepos]; push_cast at hlo; linarith
    have hqB : (q : ℝ) ≤ B := by dsimp [B]; rw [le_div_iff₀ hepos]; push_cast at hhi; linarith
    by_cases hgt : A < (q : ℝ)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨
        Finset.mem_Icc.mpr ⟨hqpr.one_le, Nat.le_floor hqB⟩, hqpr, hgt, hqB⟩)
    · have hEq : (q : ℝ) = A := by linarith
      exact Finset.mem_insert_self _ _ |> fun h => by
        have : q = Nat.floor A := by rw [← hEq, Nat.floor_natCast]
        rwa [this]
  have hcard_lo : (S_Ioc.card : ℝ) ≤ (S_rng.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hIoc_sub_rng)
  have hcard_hi : (S_rng.card : ℝ) ≤ (S_Ioc.card : ℝ) + 1 := by
    have h1 : S_rng.card ≤ S_Ioc.card + 1 :=
      (Finset.card_le_card hrng_sub_Ioc).trans (Finset.card_insert_le _ _)
    exact_mod_cast h1
  -- Apply `prime_count_Ioc_bounds` and `theta_grh_err`.
  have hbounds := prime_count_Ioc_bounds hA_ge2 hAB
  have hθA := hθerr A hA_ge2
  have hθB := hθerr B (hA_ge2.trans hAB)
  have hB_le_2x : B ≤ 2 * x := by
    have he1r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    calc B = (x + 2) / (e : ℝ) := rfl
      _ ≤ x + 2 := div_le_self (by linarith) he1r
      _ ≤ 2 * x := by linarith
  have hB_le_2xe : B ≤ 2 * (x / (e : ℝ)) := by
    dsimp [B]; rw [show 2 * (x / (e : ℝ)) = (2 * x) / (e : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hx_ge100]) hepos.le
  have hlog2B : Real.log (2 * B) ≤ 4 * L := by
    have h1 : 2 * B ≤ 4 * x := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    linarith
  have hlog2A_le : Real.log (2 * A) ≤ 4 * L :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog2B
  have hlog2A_nn : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hlog2B_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hsqrtB_le : Real.sqrt B ≤ 2 * (x / (e : ℝ)) / Real.exp (L / 4) := by
    have h1 : Real.exp (L / 4) ≤ Real.sqrt (x / (e : ℝ)) := by
      have hsq : (Real.exp (L / 4)) ^ 2 = Real.exp (L / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h2 : Real.sqrt B ≤ 2 * Real.sqrt (x / (e : ℝ)) := by
      calc Real.sqrt B ≤ Real.sqrt (2 * (x / (e : ℝ))) := Real.sqrt_le_sqrt hB_le_2xe
        _ = Real.sqrt 2 * Real.sqrt (x / (e : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (x / (e : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (Real.exp_pos _)]
    calc Real.sqrt B * Real.exp (L / 4)
        ≤ (2 * Real.sqrt (x / (e : ℝ))) * Real.sqrt (x / (e : ℝ)) :=
          mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
      _ = 2 * (x / (e : ℝ)) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hθ_err_tot :
      C_θ * Real.sqrt B * (Real.log (2 * B)) ^ 2 + C_θ * Real.sqrt A * (Real.log (2 * A)) ^ 2 ≤
        (η / 2) * (x / (e : ℝ)) := by
    have hA_le_B : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
    calc C_θ * Real.sqrt B * (Real.log (2 * B)) ^ 2 + C_θ * Real.sqrt A * (Real.log (2 * A)) ^ 2
        ≤ C_θ * Real.sqrt B * (4 * L) ^ 2 + C_θ * Real.sqrt B * (4 * L) ^ 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2B_nn hlog2B 2) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hA_le_B hCθ.le)
              (pow_le_pow_left₀ hlog2A_nn hlog2A_le 2) (sq_nonneg _) (by positivity)
      _ = (2 * C_θ * (4 * L) ^ 2) * Real.sqrt B := by ring
      _ ≤ ((η / 4) * Real.exp (L / 4)) * (2 * (x / (e : ℝ)) / Real.exp (L / 4)) :=
          mul_le_mul hθ_big hsqrtB_le (Real.sqrt_nonneg _) (by positivity)
      _ = (η / 2) * (x / (e : ℝ)) := by field_simp; ring
  have hBA_eq : B - A = (1 - 1 / L ^ 2) * (x / (e : ℝ)) := by
    dsimp [A, B, u₀]; field_simp; ring
  have hθ_lo : (1 - η) * (x / (e : ℝ)) ≤
      (∑ p ∈ (Finset.Icc 1 (Nat.floor B)).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 (Nat.floor A)).filter Nat.Prime, Real.log (p : ℝ)) := by
    have h1 := (abs_le.mp hθB).1
    have h2 := (abs_le.mp hθA).2
    have hxe0 : 0 ≤ x / (e : ℝ) := by positivity
    have h3 : (1 - η / 4) * (x / (e : ℝ)) ≤ B - A := by
      rw [hBA_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) hxe0
    nlinarith
  have hθ_hi :
      (∑ p ∈ (Finset.Icc 1 (Nat.floor B)).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 (Nat.floor A)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (1 + η) * (x / (e : ℝ)) := by
    have h1 := (abs_le.mp hθB).2
    have h2 := (abs_le.mp hθA).1
    have h3 : B - A ≤ x / (e : ℝ) := by
      rw [hBA_eq]
      have hnn : 0 ≤ 1 / L ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / L ^ 2 ≤ 1 by linarith) (show 0 ≤ x / (e : ℝ) by positivity)
      linarith
    linarith
  have hlogA_lo : (1 - η) * L ≤ Real.log A := by
    have h1 : u₀ / (e : ℝ) ≤ A := div_le_div_of_nonneg_right (by linarith) hepos.le
    have h2 := Real.log_le_log (by positivity) h1
    have h3 : Real.log (u₀ / (e : ℝ)) = L - 2 * Real.log L - Real.log (e : ℝ) := by
      dsimp [u₀]
      rw [Real.log_div (by positivity) hepos.ne', Real.log_div hx0.ne' (by positivity),
        Real.log_pow]; push_cast; ring
    rw [h3] at h2
    linarith
  have hlogB_hi : Real.log B ≤ (1 + η) * L := by
    have h1 : Real.log B ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hB_le_2x
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have h1_le_err : (1 : ℝ) ≤ η * (x / ((e : ℝ) * L)) := by
    have h1 : 8 * L ≤ η * (x / (e : ℝ)) := h1_big.trans (mul_le_mul_of_nonneg_left hxe_ge hη0.le)
    rw [← div_div, ← mul_div_assoc, le_div_iff₀ hLpos]
    linarith only [h1, hLpos]
  dsimp only
  rw [hsum_eq_card, abs_le]
  have hM_nn : 0 ≤ x / ((e : ℝ) * L) := by positivity
  have h1mη_pos : 0 < 1 - η := by linarith only [hη10]
  constructor
  · have hlo1 : ((1 - η) * (x / (e : ℝ))) / ((1 + η) * L) ≤ (S_Ioc.card : ℝ) := by
      calc ((1 - η) * (x / (e : ℝ))) / ((1 + η) * L)
          ≤ ((1 - η) * (x / (e : ℝ))) / Real.log B :=
            div_le_div_of_nonneg_left (mul_nonneg h1mη_pos.le (by positivity)) hlogB_pos hlogB_hi
        _ ≤ _ := div_le_div_of_nonneg_right hθ_lo hlogB_pos.le
        _ ≤ (S_Ioc.card : ℝ) := hbounds.1
    have hfrac : 1 - 2 * η ≤ (1 - η) / (1 + η) := by
      rw [le_div_iff₀ (by linarith only [hη0])]; nlinarith only [hη0, hη10]
    have hrew : ((1 - η) * (x / (e : ℝ))) / ((1 + η) * L) = ((1 - η) / (1 + η)) * (x / ((e : ℝ) * L)) := by
      field_simp
    have h2 : (1 - 2 * η) * (x / ((e : ℝ) * L)) ≤ (S_rng.card : ℝ) := by
      rw [hrew] at hlo1
      exact (mul_le_mul_of_nonneg_right hfrac hM_nn).trans (hlo1.trans hcard_lo)
    have h3 : -(δ * x / ((e : ℝ) * L)) = (-δ) * (x / ((e : ℝ) * L)) := by ring
    change -(δ * x / ((e : ℝ) * L)) ≤ (S_rng.card : ℝ) - x / ((e : ℝ) * L)
    rw [h3]
    have h4 : (1 - δ) * (x / ((e : ℝ) * L)) ≤ (1 - 2 * η) * (x / ((e : ℝ) * L)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hηδ, hη0]) hM_nn
    linarith only [h2, h4]
  · have hhi1 : (S_Ioc.card : ℝ) ≤ ((1 + η) * (x / (e : ℝ))) / ((1 - η) * L) := by
      calc (S_Ioc.card : ℝ) ≤ _ := hbounds.2
        _ ≤ ((1 + η) * (x / (e : ℝ))) / Real.log A := div_le_div_of_nonneg_right hθ_hi hlogA_pos.le
        _ ≤ ((1 + η) * (x / (e : ℝ))) / ((1 - η) * L) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos h1mη_pos hLpos) hlogA_lo
    have hfrac : (1 + η) / (1 - η) ≤ 1 + 3 * η := by
      rw [div_le_iff₀ h1mη_pos]; nlinarith only [hη0, hη10]
    have hrew : ((1 + η) * (x / (e : ℝ))) / ((1 - η) * L) = ((1 + η) / (1 - η)) * (x / ((e : ℝ) * L)) := by
      field_simp
    have h2 : (S_rng.card : ℝ) ≤ (1 + 4 * η) * (x / ((e : ℝ) * L)) := by
      rw [hrew] at hhi1
      have h3 := hhi1.trans (mul_le_mul_of_nonneg_right hfrac hM_nn)
      linarith only [hcard_hi, h3, h1_le_err]
    have h3 : δ * x / ((e : ℝ) * L) = δ * (x / ((e : ℝ) * L)) := by ring
    change (S_rng.card : ℝ) - x / ((e : ℝ) * L) ≤ δ * x / ((e : ℝ) * L)
    rw [h3]
    have h4 : (1 + 4 * η) * (x / ((e : ℝ) * L)) ≤ (1 + δ) * (x / ((e : ℝ) * L)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hηδ, hη0]) hM_nn
    linarith only [h2, h4]

/-! ### 3. Inclusion inequalities and linear-sieve upper bound on all tails + `E_bad` -/

lemma cardFactors_eq_card_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ArithmeticFunction.cardFactors (∏ p ∈ S, p) = S.card := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert q S hq ih =>
      intro hS
      have hq_pr := hS q (Finset.mem_insert_self q S)
      have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hprod_ne : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos fun p hp => (hS' p hp).pos).ne'
      rw [Finset.prod_insert hq, ArithmeticFunction.cardFactors_mul hq_pr.ne_zero hprod_ne,
        ArithmeticFunction.cardFactors_apply_prime hq_pr, ih hS', Finset.card_insert_of_notMem hq]
      omega
  exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

theorem pi2b_le_pi2 (j x : ℕ) : pi2b j x ≤ pi2 j x := by
  unfold pi2b pi2
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hrng, hpr, hsq, hcard⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hrng, hpr, (cardFactors_eq_card_primeFactors_of_squarefree hsq).trans hcard⟩

theorem pi2b_good_sep_le_pi2b {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g) {j : ℕ} (hj : 1 ≤ j) :
    pi2b_good_sep x g j ≤ pi2b j x := by
  classical
  unfold pi2b_good_sep pi2b
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter] at hp ⊢
  obtain ⟨hrng, hpr, _, e, he, q, hqpr, hqgt, hp2⟩ := hp
  obtain ⟨heAll, _, _⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hsqe, hcarde, hsube⟩ := Finset.mem_filter.mp heAll
  have hq_not_e : ¬ (q ∣ e) := by
    intro hd
    have hmem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hqpr, hd, hsqe.ne_zero⟩
    have hle := ((allCellPrimes_mem_iff hc).mp (hsube hmem)).2.2
    linarith
  have hcop : Nat.Coprime e q := (hqpr.coprime_iff_not_dvd.mpr hq_not_e).symm
  have hsq : Squarefree (p + 2) := by
    rw [hp2]; exact (Nat.squarefree_mul hcop).mpr ⟨hsqe, hqpr.squarefree⟩
  have hpf : (p + 2).primeFactors = insert q e.primeFactors := by
    rw [hp2, Nat.primeFactors_mul hsqe.ne_zero hqpr.ne_zero, hqpr.primeFactors]
    ext r; simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_comm]
  have hq_notmem : q ∉ e.primeFactors := fun h => hq_not_e (Nat.dvd_of_mem_primeFactors h)
  have hcard : (p + 2).primeFactors.card = j := by
    rw [hpf, Finset.card_insert_of_notMem hq_notmem, hcarde]; omega
  exact ⟨hrng, hpr, hsq, hcard⟩

/-- Reciprocal sum over all `m`-prime-factor (with multiplicity) integers `e ≤ x`:
`∑_{e ∈ [1, ⌊x⌋], Ω(e) = m} 1/e ≤ (∑_{p ≤ x, prime} 1/p)^m`. -/
private lemma sum_inv_cardFactors_le (x : ℝ) (m : ℕ) :
    ∑ e ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun e => ArithmeticFunction.cardFactors e = m),
      (1 : ℝ) / (e : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ m := by
  classical
  set P := (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime
  set S : ℕ → Finset ℕ := fun k => (Finset.Icc 1 (Nat.floor x)).filter (fun e => ArithmeticFunction.cardFactors e = k)
  induction m with
  | zero =>
    have hS0 : S 0 ⊆ {1} := by
      intro e he
      obtain ⟨hIcc, hcf⟩ := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
      have : e = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpos : 0 < ArithmeticFunction.cardFactors e := by
          obtain ⟨k, rfl⟩ := hpd
          have hk0 : k ≠ 0 := by intro hk; subst hk; simp at he1
          rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hk0, ArithmeticFunction.cardFactors_apply_prime hp]
          omega
        omega
      exact Finset.mem_singleton.mpr this
    calc ∑ e ∈ S 0, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ ({1} : Finset ℕ), (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS0 fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = _ := by simp
  | succ k ih =>
    -- Every `e ∈ S (k + 1)` writes as `p * e'` with `p ∈ P` and `e' ∈ S k`.
    have hsub : S (k + 1) ⊆ (P ×ˢ S k).image (fun u : ℕ × ℕ => u.1 * u.2) := by
      intro e he
      obtain ⟨hIcc, hcf⟩ := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
      have he_ne1 : e ≠ 1 := by intro h; subst h; simp at hcf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd he_ne1
      obtain ⟨e', heq⟩ := hpd
      have he'0 : e' ≠ 0 := by intro h; rw [h, mul_zero] at heq; omega
      have hp_le : p ≤ Nat.floor x := (Nat.le_of_dvd (by omega) ⟨e', heq⟩).trans (Finset.mem_Icc.mp hIcc).2
      have he'_le : e' ≤ Nat.floor x :=
        (Nat.le_of_dvd (by omega) ⟨p, by rw [mul_comm]; exact heq⟩).trans (Finset.mem_Icc.mp hIcc).2
      have hcf' : ArithmeticFunction.cardFactors e' = k := by
        rw [heq, ArithmeticFunction.cardFactors_mul hp.ne_zero he'0,
          ArithmeticFunction.cardFactors_apply_prime hp] at hcf
        omega
      exact Finset.mem_image.mpr ⟨(p, e'), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, he'_le⟩, hcf'⟩⟩, heq.symm⟩
    calc ∑ e ∈ S (k + 1), (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ (P ×ˢ S k).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ u ∈ P ×ˢ S k, (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ) := by
          have h1 := Finset.sum_fiberwise_of_maps_to (s := P ×ˢ S k)
            (t := (P ×ˢ S k).image (fun u : ℕ × ℕ => u.1 * u.2))
            (g := fun u : ℕ × ℕ => u.1 * u.2)
            (fun u hu => Finset.mem_image_of_mem _ hu)
            (fun u => (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ))
          rw [← h1]
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨u₀, hu₀, hu₀e⟩ := Finset.mem_image.mp he
          have hmem : u₀ ∈ (P ×ˢ S k).filter (fun u : ℕ × ℕ => u.1 * u.2 = e) :=
            Finset.mem_filter.mpr ⟨hu₀, hu₀e⟩
          have hle := Finset.single_le_sum (f := fun u : ℕ × ℕ => (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ))
            (fun _ _ => by positivity) hmem
          simpa [hu₀e] using hle
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ e' ∈ S k, (1 : ℝ) / (e' : ℝ)) := by
          rw [Finset.sum_product]
          have hrew : ∀ p e' : ℕ, (1 : ℝ) / ((p * e' : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (e' : ℝ)) := by
            intro p e'; push_cast; ring
          simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (k + 1) := (pow_succ' _ _).symm

private lemma prime_sq_inv_sum_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 (max N 2) := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hIcc).2.trans (le_max_left _ _)⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc 2 (max N 2), ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have h1 : (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) = (1 : ℝ) / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hk1_pos.ne', hk_pos.ne']; ring
        rw [h1, div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos hk1_pos hk_pos)]
        nlinarith
    _ ≤ 1 := by
        have htele : ∀ M : ℕ, 2 ≤ M →
            ∑ k ∈ Finset.Icc 2 M, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) = 1 - 1 / (M : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            push_cast; ring
        rw [htele (max N 2) (le_max_right _ _)]
        have : 0 ≤ (1 : ℝ) / ((max N 2 : ℕ) : ℝ) := by positivity
        linarith

private lemma prime_inv_sum_le_mertens :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ x : ℝ, 3 ≤ x →
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log x) + C_p := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
  have hfilt : (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime =
      (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hfilt]
  have hm := hC x (by linarith)
  linarith [(abs_le.mp hm).2, le_abs_self C]

private lemma sieve_neg2 {ε_s : ℝ} (hεs : 0 < ε_s) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ e : ℕ, 1 ≤ e → Odd e →
      (((Finset.range (Nat.floor X + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (4 + ε_s) * (2 * C2) * rho e * X / (Real.log X) ^ 2 := by
  obtain ⟨X₁, hX₁⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve ε_s hεs
  refine ⟨max X₁ 2, le_max_right _ _, fun X hX e he1 hodd => ?_⟩
  have hcop : Nat.Coprime e ((-2 : ℤ).natAbs) := by
    change Nat.Coprime e 2
    exact Nat.coprime_two_right.mpr hodd
  have heven : Even ((-2 : ℤ) * (e : ℤ)) := ⟨-(e : ℤ), by ring⟩
  have h1 := hX₁ X ((le_max_left _ _).trans hX) e (-2 : ℤ) 1 he1 (by decide) hcop heven (Or.inl rfl)
  have hSstar : 2 * C2 * ∏ p ∈ ((-2 : ℤ).natAbs).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) = 2 * C2 := by
    have h2 : ((-2 : ℤ).natAbs).primeFactors = {2} := by
      change (2 : ℕ).primeFactors = {2}; exact Nat.prime_two.primeFactors
    rw [h2]
    have hemp : ({2} : Finset ℕ).filter (fun p => 2 < p) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; omega
    rw [hemp, Finset.prod_empty, mul_one]
  dsimp only at h1
  have hcard_eq : ((Finset.range (Nat.floor X + 1)).filter
      (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + 1 * (e : ℤ) * (q : ℤ))))).card =
      ((Finset.range (Nat.floor X + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card := by
    congr 1; ext q; simp only [Finset.mem_filter, one_mul]
  rw [hcard_eq] at h1
  change _ ≤ (4 + ε_s) * (2 * C2 * ∏ p ∈ ((-2 : ℤ).natAbs).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)) * rho e * X / (Real.log X) ^ 2 at h1
  rwa [hSstar] at h1

open Classical in
private lemma card_primes_of_E_le {X₀ ε_s X_min R_max : ℝ} (hX₀2 : 2 ≤ X₀) (hXmin : X₀ ≤ X_min)
    (hεs : 0 < ε_s) (hR0 : 0 ≤ R_max)
    (hsieve : ∀ X : ℝ, X₀ ≤ X → ∀ e : ℕ, 1 ≤ e → Odd e →
      (((Finset.range (Nat.floor X + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (4 + ε_s) * (2 * C2) * rho e * X / (Real.log X) ^ 2)
    (x : ℕ) (E : Finset ℕ)
    (hE : ∀ e ∈ E, 1 ≤ e ∧ Odd e ∧ X_min ≤ ((x : ℝ) + 2) / (e : ℝ) ∧ rho e ≤ R_max) :
    (((Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ ∃ e ∈ E, ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card : ℝ) ≤
      ((4 + ε_s) * (2 * C2) * R_max * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) *
        ∑ e ∈ E, (1 : ℝ) / (e : ℝ) := by
  classical
  have hXmin2 : 2 ≤ X_min := hX₀2.trans hXmin
  have hlog_min_pos : 0 < Real.log X_min := Real.log_pos (by linarith)
  have hC2 := C2_pos
  have hsub : (Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ ∃ e ∈ E, ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q) ⊆
      E.biUnion fun e => (Finset.range (x + 1)).filter (fun p =>
        Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q) := by
    intro p hp
    obtain ⟨hrng, hpr, e, he, q, hqpr, hp2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hrng, hpr, q, hqpr, hp2⟩⟩
  have hcard_nat : ((Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ ∃ e ∈ E, ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card ≤
      ∑ e ∈ E, ((Finset.range (x + 1)).filter (fun p =>
        Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hper_e : ∀ e ∈ E,
      (((Finset.range (x + 1)).filter (fun p =>
        Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card : ℝ) ≤
      ((4 + ε_s) * (2 * C2) * R_max * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * ((1 : ℝ) / (e : ℝ)) := by
    intro e he
    obtain ⟨he1, hodd, hXge, hrho⟩ := hE e he
    set X : ℝ := ((x : ℝ) + 2) / (e : ℝ)
    have hXge₀ : X₀ ≤ X := hXmin.trans hXge
    have hs := hsieve X hXge₀ e he1 hodd
    have hcard_e : ((Finset.range (x + 1)).filter (fun p =>
        Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card ≤
        ((Finset.range (Nat.floor X + 1)).filter
          (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p + 2) / e) ?_ ?_
      · intro p hp
        obtain ⟨hrng, hpr, q, hqpr, hp2⟩ := Finset.mem_filter.mp hp
        have hq_eq : (p + 2) / e = q := by rw [hp2, Nat.mul_div_cancel_left q (by omega)]
        change (p + 2) / e ∈ _
        rw [hq_eq]
        have hq_le_X : (q : ℝ) ≤ X := by
          dsimp [X]; rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
          have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)
          have : ((e * q : ℕ) : ℝ) ≤ (x : ℝ) + 2 := by rw [← hp2]; exact_mod_cast (by omega : p + 2 ≤ x + 2)
          push_cast at this; linarith
        have htoNat : Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ)) = p := by
          have h1 : (-2 : ℤ) + (e : ℤ) * (q : ℤ) = (p : ℤ) := by
            have : (p : ℤ) + 2 = (e : ℤ) * (q : ℤ) := by exact_mod_cast hp2
            linarith
          rw [h1]; exact Int.toNat_natCast p
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hq_le_X)),
          hqpr, htoNat ▸ hpr⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨_, _, q₁, _, h1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, _, q₂, _, h2⟩ := Finset.mem_filter.mp hp₂
        have hq₁ : (p₁ + 2) / e = q₁ := by rw [h1, Nat.mul_div_cancel_left q₁ (by omega)]
        have hq₂ : (p₂ + 2) / e = q₂ := by rw [h2, Nat.mul_div_cancel_left q₂ (by omega)]
        dsimp only at heq
        rw [hq₁, hq₂] at heq; subst heq; omega
    have hlog_le : Real.log X_min ≤ Real.log X := Real.log_le_log (by linarith) hXge
    have hlog_sq : (Real.log X_min) ^ 2 ≤ (Real.log X) ^ 2 :=
      pow_le_pow_left₀ hlog_min_pos.le hlog_le 2
    have hXnn : 0 ≤ X := by dsimp [X]; positivity
    have hrho0 : 0 ≤ rho e := le_trans zero_le_one (rho_ge_one e)
    calc (((Finset.range (x + 1)).filter (fun p =>
            Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card : ℝ)
        ≤ (4 + ε_s) * (2 * C2) * rho e * X / (Real.log X) ^ 2 := (Nat.cast_le.mpr hcard_e).trans hs
      _ ≤ (4 + ε_s) * (2 * C2) * R_max * X / (Real.log X_min) ^ 2 := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hlog_sq
          have h1 := mul_le_mul_of_nonneg_left hrho (show 0 ≤ (4 + ε_s) * (2 * C2) by positivity)
          exact mul_le_mul_of_nonneg_right h1 hXnn
      _ = ((4 + ε_s) * (2 * C2) * R_max * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * ((1 : ℝ) / (e : ℝ)) := by
          dsimp [X]; ring
  calc (((Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ ∃ e ∈ E, ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card : ℝ)
      ≤ ∑ e ∈ E, (((Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ e ∈ E, ((4 + ε_s) * (2 * C2) * R_max * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * ((1 : ℝ) / (e : ℝ)) :=
        Finset.sum_le_sum hper_e
    _ = ((4 + ε_s) * (2 * C2) * R_max * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * ∑ e ∈ E, (1 : ℝ) / (e : ℝ) := by
        rw [← Finset.mul_sum]

private lemma le_pow_cardFactors_of_primeFactors_le (n M : ℕ) (hn : 1 ≤ n)
    (hM : ∀ r ∈ n.primeFactors, r ≤ M) :
    n ≤ M ^ ArithmeticFunction.cardFactors n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨m, rfl⟩ := hpd
      have hm1 : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        subst this; simp at hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hpM : p ≤ M := hM p (Nat.mem_primeFactors.mpr ⟨hp, ⟨m, rfl⟩, by omega⟩)
      have hmM : ∀ r ∈ m.primeFactors, r ≤ M := fun r hr =>
        hM r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
          (Nat.dvd_of_mem_primeFactors hr).trans ⟨p, mul_comm p m⟩, by omega⟩)
      have ihm := ih m hmlt hm1 hmM
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul hpM ihm

private lemma sum_inv_image_mul_le (A B : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) (hB : ∀ b ∈ B, 1 ≤ b) :
    ∑ e ∈ (A ×ˢ B).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := by
  classical
  calc ∑ e ∈ (A ×ˢ B).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ)
      ≤ ∑ u ∈ A ×ˢ B, (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ) := by
        have h1 := Finset.sum_fiberwise_of_maps_to (s := A ×ˢ B)
          (t := (A ×ˢ B).image (fun u : ℕ × ℕ => u.1 * u.2))
          (g := fun u : ℕ × ℕ => u.1 * u.2) (fun u hu => Finset.mem_image_of_mem _ hu)
          (fun u => (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ))
        rw [← h1]
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨u₀, hu₀, hu₀e⟩ := Finset.mem_image.mp he
        have hmem : u₀ ∈ (A ×ˢ B).filter (fun u : ℕ × ℕ => u.1 * u.2 = e) :=
          Finset.mem_filter.mpr ⟨hu₀, hu₀e⟩
        have hle := Finset.single_le_sum (f := fun u : ℕ × ℕ => (1 : ℝ) / ((u.1 * u.2 : ℕ) : ℝ))
          (fun _ _ => by positivity) hmem
        simpa [hu₀e] using hle
    _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ a b : ℕ, (1 : ℝ) / ((a * b : ℕ) : ℝ) = ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
          intro a b; push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]

set_option maxHeartbeats 1600000 in
/-- Master upper bound on all tails plus `E_bad`:
`pi2 j x - pi2b_good_sep x g j ≤ (4 * badMassR (j - 1) + ε / 2) * H2 j x`
for `j ≥ 60`, `ε > 0`, and `g = min (ε / (10000 * j^3)) (1 / 2000000)`. -/
theorem pi2_sub_good_sep_le {j : ℕ} (hj : 60 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    let g : ℝ := min (ε / (10000 * (j : ℝ) ^ 3)) (1 / 2000000)
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      GoodCutoff (x : ℝ) g ∧
      ((pi2 j x : ℝ) - (pi2b_good_sep x g j : ℝ)) ≤
        (4 * badMassR (j - 1) + ε / 2) * H2 j x := by
  classical
  intro g
  set n : ℕ := j - 1
  have hn59 : 59 ≤ n := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hg_le : g ≤ 1 / 2000000 := min_le_right _ _
  have hg_eps : g ≤ ε / (10000 * (j : ℝ) ^ 3) := min_le_left _ _
  have hC2 := C2_pos
  have hfac_n_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  -- Choose small `η > 0` for Bucket 6 (`E_bad`) so `(4 + η)*(1 + η)^2/(1 - η)^2 * (badMass + η) ≤ 4*badMass + ε/4`.
  set η : ℝ := min (1 / 100) (ε / 400)
  have hη0 : 0 < η := by positivity
  have hη100 : η ≤ 1 / 100 := min_le_left _ _
  have hηε : η ≤ ε / 400 := min_le_right _ _
  -- Collect required thresholds.
  obtain ⟨X_s1, hXs1_2, hsieve1⟩ := sieve_neg2 (ε_s := 1) one_pos
  obtain ⟨X_sη, hXsη_2, hsieveη⟩ := sieve_neg2 (ε_s := η) hη0
  obtain ⟨X_bad, hXbad3, hbad_sum⟩ := sum_inv_E_bad_le (n := n) (g := g) (δ := η) hg0 hg_le hη0
  obtain ⟨C_coll, hCcoll, hcoll_sum⟩ := sum_inv_E_coll_le
  obtain ⟨C_hi, hChi, hhi_sum⟩ := tail_hi_inv_sum
  obtain ⟨C_lo, hClo, hlo_sum⟩ := tail_lo_inv_sum
  obtain ⟨C_p, hCp, hp_sum⟩ := prime_inv_sum_le_mertens
  -- Helper: `(L₂ + C)^m / L₂^n → 0` for `m < n`, and `log L₂ * (L₂ + C)^(n - 1) / L₂^n → 0`.
  set C_max : ℝ := max (max C_p C_coll) (max C_hi C_lo) + 1
  have hCmax_pos : 0 < C_max := by positivity
  have hCp_le : C_p ≤ C_max := by linarith [le_max_left C_p C_coll, le_max_left (max C_p C_coll) (max C_hi C_lo)]
  have hCc_le : C_coll ≤ C_max := by linarith [le_max_right C_p C_coll, le_max_left (max C_p C_coll) (max C_hi C_lo)]
  have hChi_le : C_hi ≤ C_max := by linarith [le_max_left C_hi C_lo, le_max_right (max C_p C_coll) (max C_hi C_lo)]
  have hClo_le : C_lo ≤ C_max := by linarith [le_max_right C_hi C_lo, le_max_right (max C_p C_coll) (max C_hi C_lo)]
  -- Big constant covering buckets 2, 3, 5.
  set K_tail : ℝ := 100 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * C_max * (Nat.factorial n : ℝ) + 1
  have hKtail_pos : 0 < K_tail := by positivity
  -- Eventually in `L = log x`:
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      (4 : ℝ) * (j : ℝ) * Real.log (max X_s1 X_sη) ≤ L ∧
      (4 : ℝ) * (j : ℝ) * L ^ (1 - 2 * g) ≤ L ∧
      (n : ℝ) * L ^ (1 - 2 * g) ≤ η * L ∧
      4 * Real.log L ≤ L ∧
      C_max ≤ Real.log L ∧
      (8 : ℝ) * (n : ℝ) / η + 4 ≤ Real.exp ((Real.log L) ^ 2) ∧
      (Nat.factorial n : ℝ) / C2 ≤ (ε / 20) * (Real.log L) ^ n ∧
      K_tail * (2 * Real.log (Real.log L) + C_max) ≤ (ε / 20) * Real.log L ∧
      160 * (j : ℝ) ^ 3 * C_max ≤ (ε / 100) * Real.log L ∧
      (1 + C_max / Real.log L) ^ (n - 1) ≤ 2 := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 := eventually_ge_atTop (4 * (j : ℝ) * Real.log (max X_s1 X_sη))
    have e3 : ∀ᶠ L : ℝ in atTop, 4 * (j : ℝ) * L ^ (1 - 2 * g) ≤ L := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (4 * (j : ℝ))
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      calc 4 * (j : ℝ) * L ^ (1 - 2 * g) ≤ L ^ (2 * g) * L ^ (1 - 2 * g) :=
            mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L := by rw [← Real.rpow_add hL0]; norm_num
    have e4 : ∀ᶠ L : ℝ in atTop, (n : ℝ) * L ^ (1 - 2 * g) ≤ η * L := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop ((n : ℝ) / η)
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have hm := mul_le_mul_of_nonneg_left hL hη0.le
      rw [mul_div_cancel₀ _ hη0.ne'] at hm
      calc (n : ℝ) * L ^ (1 - 2 * g) ≤ (η * L ^ (2 * g)) * L ^ (1 - 2 * g) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
        _ = η * (L ^ (2 * g) * L ^ (1 - 2 * g)) := by ring
        _ = η * L := by rw [← Real.rpow_add hL0]; norm_num
    have e5 : ∀ᶠ L : ℝ in atTop, 4 * Real.log L ≤ L := by
      have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
        exact Real.log_le_rpow_div (by linarith) (by norm_num)
      have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (8 : ℝ)
      filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L a1 a2 hL1
      have hL0 : 0 < L := by linarith
      have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL0]; norm_num
      have : 8 * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right a2 (by positivity)
      linarith
    have e6 := Real.tendsto_log_atTop.eventually_ge_atTop C_max
    have e7 : ∀ᶠ L : ℝ in atTop, 8 * (n : ℝ) / η + 4 ≤ Real.exp ((Real.log L) ^ 2) := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max (8 * (n : ℝ) / η + 4) 1)] with L hL
      have h1 : 1 ≤ Real.log L := (le_max_right _ _).trans hL
      have h2 : 8 * (n : ℝ) / η + 4 ≤ Real.log L := (le_max_left _ _).trans hL
      have h3 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp ((Real.log L) ^ 2)]
    have e8 : ∀ᶠ L : ℝ in atTop, (Nat.factorial n : ℝ) / C2 ≤ (ε / 20) * (Real.log L) ^ n := by
      have hA : ∀ᶠ L₂ : ℝ in atTop, (Nat.factorial n : ℝ) / C2 ≤ (ε / 20) * L₂ ^ n := by
        filter_upwards [eventually_ge_atTop (max ((Nat.factorial n : ℝ) / C2 / (ε / 20)) 1)] with L₂ hL₂
        have h1 : 1 ≤ L₂ := (le_max_right _ _).trans hL₂
        have h2 : (Nat.factorial n : ℝ) / C2 / (ε / 20) ≤ L₂ := (le_max_left _ _).trans hL₂
        have h3 : L₂ ≤ L₂ ^ n := by
          calc L₂ = L₂ ^ 1 := (pow_one L₂).symm
            _ ≤ L₂ ^ n := pow_le_pow_right₀ h1 (by omega)
        have h4 := (div_le_iff₀ (show 0 < ε / 20 by positivity)).mp (h2.trans h3)
        linarith
      exact Real.tendsto_log_atTop.eventually hA
    have e9 : ∀ᶠ L : ℝ in atTop, K_tail * (2 * Real.log (Real.log L) + C_max) ≤ (ε / 20) * Real.log L := by
      have hA : ∀ᶠ L₂ : ℝ in atTop, K_tail * (2 * Real.log L₂ + C_max) ≤ (ε / 20) * L₂ := by
        have h1 : ∀ᶠ L₂ : ℝ in atTop, Real.log L₂ ≤ L₂ ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with L₂ hL₂
          exact Real.log_le_rpow_div (by linarith) (by norm_num)
        have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
          (K_tail * (4 + C_max) / (ε / 20))
        filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L₂ a1 a2 hL₂1
        have hL₂0 : 0 < L₂ := by linarith
        have hsq : L₂ ^ (1 / 2 : ℝ) * L₂ ^ (1 / 2 : ℝ) = L₂ := by rw [← Real.rpow_add hL₂0]; norm_num
        have hpow1 : 1 ≤ L₂ ^ (1 / 2 : ℝ) := Real.one_le_rpow hL₂1 (by norm_num)
        have hm := (div_le_iff₀ (show 0 < ε / 20 by positivity)).mp a2
        have h3 : K_tail * (4 + C_max) * L₂ ^ (1 / 2 : ℝ) ≤ (ε / 20) * L₂ := by
          calc K_tail * (4 + C_max) * L₂ ^ (1 / 2 : ℝ)
              ≤ (L₂ ^ (1 / 2 : ℝ) * (ε / 20)) * L₂ ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hm (by positivity)
            _ = (ε / 20) * (L₂ ^ (1 / 2 : ℝ) * L₂ ^ (1 / 2 : ℝ)) := by ring
            _ = (ε / 20) * L₂ := by rw [hsq]
        have h4 : 2 * Real.log L₂ + C_max ≤ (4 + C_max) * L₂ ^ (1 / 2 : ℝ) := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left h4 hKtail_pos.le
        linarith
      exact Real.tendsto_log_atTop.eventually hA
    have e10 : ∀ᶠ L : ℝ in atTop, 160 * (j : ℝ) ^ 3 * C_max ≤ (ε / 100) * Real.log L :=
      Real.tendsto_log_atTop.eventually_ge_atTop (160 * (j : ℝ) ^ 3 * C_max / (ε / 100)) |>.mono
        fun L hL => by have := (div_le_iff₀ (show 0 < ε / 100 by positivity)).mp hL; linarith
    have e11 : ∀ᶠ L : ℝ in atTop, (1 + C_max / Real.log L) ^ (n - 1) ≤ 2 := by
      -- Since `(1 + y)^(n-1) ≤ 1 + 3^(n-1) * y ≤ 2` when `y ≤ 1 / 3^(n-1)`.
      set M : ℝ := C_max * (3 : ℝ) ^ (n - 1)
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max M 1)] with L hL
      have hL₂1 : 1 ≤ Real.log L := (le_max_right _ _).trans hL
      have hL₂M : M ≤ Real.log L := (le_max_left _ _).trans hL
      have hy0 : 0 ≤ C_max / Real.log L := by positivity
      have hy_le : (3 : ℝ) ^ (n - 1) * (C_max / Real.log L) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by linarith)]; dsimp [M] at hL₂M; linarith
      have hy1 : C_max / Real.log L ≤ 1 := by
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        nlinarith
      -- Direct induction `(1 + y)^m ≤ 1 + 3^m * y` for `0 ≤ y ≤ 1`.
      have hind : ∀ m : ℕ, (1 + C_max / Real.log L) ^ m ≤ 1 + (3 : ℝ) ^ m * (C_max / Real.log L) := by
        intro m
        induction m with
        | zero => simp [hy0]
        | succ k ih =>
          have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          calc (1 + C_max / Real.log L) ^ (k + 1)
              = (1 + C_max / Real.log L) ^ k * (1 + C_max / Real.log L) := pow_succ _ _
            _ ≤ (1 + (3 : ℝ) ^ k * (C_max / Real.log L)) * (1 + C_max / Real.log L) :=
                mul_le_mul_of_nonneg_right ih (by linarith)
            _ = 1 + ((3 : ℝ) ^ k + 1 + (3 : ℝ) ^ k * (C_max / Real.log L)) * (C_max / Real.log L) := by ring
            _ ≤ 1 + ((3 : ℝ) ^ k + (3 : ℝ) ^ k + (3 : ℝ) ^ k) * (C_max / Real.log L) := by
                have : (3 : ℝ) ^ k * (C_max / Real.log L) ≤ (3 : ℝ) ^ k := by nlinarith
                nlinarith
            _ = 1 + (3 : ℝ) ^ (k + 1) * (C_max / Real.log L) := by rw [pow_succ]; ring
      linarith [hind (n - 1)]
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] with L a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev_L
  set X_req : ℝ := max (max X_bad (Real.exp (max L₀ 20))) (max (1000 / η) 100)
  refine ⟨Nat.ceil X_req, fun x hx => ?_⟩
  have hx_real : X_req ≤ (x : ℝ) := (Nat.le_ceil X_req).trans (by exact_mod_cast hx)
  have hx_bad : X_bad ≤ (x : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hx_real)
  have hx_exp : Real.exp (max L₀ 20) ≤ (x : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hx_real)
  have hx_100 : (100 : ℝ) ≤ (x : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hx_real)
  have hx_η : 1000 / η ≤ (x : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hx_real)
  obtain ⟨hc, hbad_x⟩ := hbad_sum (x : ℝ) hx_bad
  refine ⟨hc, ?_⟩
  set L := Real.log (x : ℝ)
  set L₂ := Real.log L
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL_ge : max L₀ 20 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hx_exp
  obtain ⟨_, hX_s_L, hzHi_L, hbad_L, h4L2_L, hCmax_L₂, hzMin_big, hB1_L, hB235_L, hB4_L, hB4_pow⟩ :=
    hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL20 : 20 ≤ L := (le_max_right _ _).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL₂_10 : 10 ≤ L₂ := hc.hL2
  have hL₂_pos : 0 < L₂ := by linarith
  have hH2_pos : 0 < H2 j x := H2_pos (by exact_mod_cast (by linarith : (16 : ℝ) ≤ (x : ℝ)))
  have hH2_eq : H2 j x = (2 * C2 * (x : ℝ) / L ^ 2) * (L₂ ^ n / (Nat.factorial n : ℝ)) := by
    unfold H2; ring
  have hx2_le : (x : ℝ) + 2 ≤ (1 + η) * (x : ℝ) := by
    have : 2 ≤ η * (x : ℝ) := by
      have := (div_le_iff₀ hη0).mp hx_η; linarith
    linarith
  have hx2_le2 : (x : ℝ) + 2 ≤ 2 * (x : ℝ) := by linarith
  -- Define `X_min = x^(1 / (2 * j))` and verify `max X_s1 X_sη ≤ X_min` and `zHi x g < X_min`.
  set X_min : ℝ := (x : ℝ) ^ (1 / (2 * (j : ℝ)))
  have hlog_Xmin : Real.log X_min = L / (2 * (j : ℝ)) := by
    dsimp [X_min]; rw [Real.log_rpow hx0]; ring
  have hXmin_ge_s : max X_s1 X_sη ≤ X_min := by
    have hmax_pos : 0 < max X_s1 X_sη := lt_of_lt_of_le (by norm_num) (hXs1_2.trans (le_max_left _ _))
    have h1 : Real.log (max X_s1 X_sη) ≤ Real.log X_min := by
      rw [hlog_Xmin, le_div_iff₀ (by positivity)]; linarith
    exact (Real.log_le_log_iff hmax_pos (Real.rpow_pos_of_pos hx0 _)).mp h1
  have hXmin_gt_zHi : zHi (x : ℝ) g < X_min := by
    have hzHi_pos : 0 < zHi (x : ℝ) g := by unfold zHi; exact Real.exp_pos _
    have h1 : Real.log (zHi (x : ℝ) g) ≤ L ^ (1 - 2 * g) := by
      have := Real.log_le_log hzHi_pos hc.hzHi_le_exp; rwa [Real.log_exp] at this
    have h2 : L ^ (1 - 2 * g) < L / (2 * (j : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hpos : 0 < L ^ (1 - 2 * g) := Real.rpow_pos_of_pos hLpos _
      linarith
    have h3 : Real.log (zHi (x : ℝ) g) < Real.log X_min := by rw [hlog_Xmin]; linarith
    exact (Real.log_lt_log_iff hzHi_pos (Real.rpow_pos_of_pos hx0 _)).mp h3
  -- Bound `rho e ≤ 1 + η` whenever all primes of `e` exceed `zMin x` and `e.primeFactors.card ≤ n`.
  have hrho_all_gt : ∀ e : ℕ, e.primeFactors.card ≤ n →
      (∀ p ∈ e.primeFactors, zMin (x : ℝ) < (p : ℝ)) → rho e ≤ 1 + η := by
    intro e hcard hgt
    have hzMin_pos : 0 < zMin (x : ℝ) := by unfold zMin; exact Real.exp_pos _
    have hz4 : 4 ≤ zMin (x : ℝ) := by
      unfold zMin; linarith [hzMin_big, show (0 : ℝ) ≤ 8 * (n : ℝ) / η by positivity]
    have h1 := rho_le_of_all_gt hz4 hgt
    have h2 : (1 + 2 / zMin (x : ℝ)) ^ e.primeFactors.card ≤ (1 + 2 / zMin (x : ℝ)) ^ n :=
      pow_le_pow_right₀ (by linarith [show 0 ≤ 2 / zMin (x : ℝ) by positivity]) hcard
    have h3 : (1 + 2 / zMin (x : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * (2 / zMin (x : ℝ))) := by
      calc (1 + 2 / zMin (x : ℝ)) ^ n ≤ (Real.exp (2 / zMin (x : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / zMin (x : ℝ))]) n
        _ = Real.exp ((n : ℝ) * (2 / zMin (x : ℝ))) := (Real.exp_nat_mul _ _).symm
    have harg : (n : ℝ) * (2 / zMin (x : ℝ)) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hzMin_pos]
      have hA : 8 * (n : ℝ) / η ≤ zMin (x : ℝ) := by unfold zMin; linarith
      have hB := (div_le_iff₀ hη0).mp hA
      linarith
    have hexp_le : Real.exp ((n : ℝ) * (2 / zMin (x : ℝ))) ≤ 1 + η := by
      have hpos : (n : ℝ) * (2 / zMin (x : ℝ)) ≤ 1 / 2 := by linarith
      -- Use `exp t ≤ 1 + 2 * t` for `0 ≤ t ≤ 1/2` (from `1 - t ≤ exp(-t)` -> `exp t ≤ 1/(1-t) ≤ 1 + 2t`).
      set t := (n : ℝ) * (2 / zMin (x : ℝ))
      have ht0 : 0 ≤ t := by positivity
      have h1mt : 0 < 1 - t := by linarith
      have hinv : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hexp_inv : Real.exp t ≤ (1 - t)⁻¹ := by
        rw [Real.exp_neg] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos t).le
        rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
        have hdiv : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ h1mt).mpr (by linarith)
        simpa [one_div] using hdiv
      have hfrac : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        rw [inv_le_iff_one_le_mul₀' h1mt]; nlinarith only [ht0, hpos]
      linarith
    exact h1.trans (h2.trans (h3.trans hexp_le))
  -- Define the 5 odd-cofactor sets `E_nonsqf`, `E_lo`, `E_hi`, `E_coll_odd`, `E_bad_odd`.
  set E_nonsqf : Finset ℕ := (Finset.Icc 1 x).filter (fun e : ℕ =>
    Odd e ∧ ArithmeticFunction.cardFactors e = n ∧ ¬ Squarefree e ∧ X_min ≤ ((x : ℝ) + 2) / (e : ℝ))
  set E_lo : Finset ℕ := (Finset.Icc 1 x).filter (fun e : ℕ =>
    Odd e ∧ Squarefree e ∧ e.primeFactors.card = n ∧
    (∃ r ∈ e.primeFactors, (r : ℝ) ≤ zMin (x : ℝ)) ∧ X_min ≤ ((x : ℝ) + 2) / (e : ℝ))
  set E_hi : Finset ℕ := (Finset.Icc 1 x).filter (fun e : ℕ =>
    Odd e ∧ Squarefree e ∧ e.primeFactors.card = n ∧
    (∀ r ∈ e.primeFactors, zMin (x : ℝ) < (r : ℝ)) ∧
    (∃ r ∈ e.primeFactors, zHi (x : ℝ) g < (r : ℝ)) ∧ X_min ≤ ((x : ℝ) + 2) / (e : ℝ))
  set E_coll_odd : Finset ℕ := (E_coll (x : ℝ) g n).filter (fun e : ℕ => Odd e ∧ X_min ≤ ((x : ℝ) + 2) / (e : ℝ))
  set E_bad_odd : Finset ℕ := (E_bad (x : ℝ) g n).filter Odd
  -- Define the corresponding prime buckets in `range (x + 1)`.
  set P_pi2 : Finset ℕ := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j)
  set P_gs : Finset ℕ := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ (x : ℝ) / L ^ 2 ≤ (p : ℝ) ∧
    ∃ e ∈ E_good_sep (x : ℝ) g n,
      ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q)
  set P_small : Finset ℕ := (Finset.range (x + 1)).filter (fun p : ℕ => p = 2 ∨ (p : ℝ) < (x : ℝ) / L ^ 2)
  let P_of : Finset ℕ → Finset ℕ := fun E => (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ∃ e ∈ E, ∃ q : ℕ, Nat.Prime q ∧ p + 2 = e * q)
  -- Key inclusion: `P_pi2 \ P_gs ⊆ P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi ∪ P_of E_coll_odd ∪ P_of E_bad_odd`.
  have hcover : P_pi2 \ P_gs ⊆
      P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi ∪ P_of E_coll_odd ∪ P_of E_bad_odd := by
    intro p hp
    obtain ⟨hpi2, hnotgs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hrng, hpr, hcf⟩ := Finset.mem_filter.mp hpi2
    by_cases hsm : p = 2 ∨ (p : ℝ) < (x : ℝ) / L ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrng, hsm⟩)))))
    · push_neg at hsm
      obtain ⟨hp_ne2, hp_ge⟩ := hsm
      have hodd_p : Odd p := hpr.odd_of_ne_two hp_ne2
      have hodd_p2 : Odd (p + 2) := by obtain ⟨k, rfl⟩ := hodd_p; exact ⟨k + 1, by ring⟩
      have hp2_ne1 : p + 2 ≠ 1 := by omega
      have hpf_ne : (p + 2).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      set q := (p + 2).primeFactors.max' hpf_ne
      have hq_mem : q ∈ (p + 2).primeFactors := Finset.max'_mem _ hpf_ne
      have hqpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
      have hqdvd : q ∣ p + 2 := Nat.dvd_of_mem_primeFactors hq_mem
      set e := (p + 2) / q
      have hp2_eq : p + 2 = e * q := (Nat.div_mul_cancel hqdvd).symm
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp2_eq; omega
      have hodd_e : Odd e := hodd_p2.of_dvd_nat ⟨q, hp2_eq⟩
      have he_le_x : e ≤ x := by
        have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)
        have hq2 : 2 ≤ q := hqpr.two_le
        have h2e : 2 * e ≤ p + 2 := by
          calc 2 * e ≤ q * e := Nat.mul_le_mul_right e hq2
            _ = p + 2 := by rw [mul_comm, hp2_eq]
        have hx2 : 2 ≤ x := Nat.cast_le.mp (by linarith only [hx_100] : (2 : ℝ) ≤ (x : ℝ))
        omega
      have he_cf : ArithmeticFunction.cardFactors e = n := by
        have := congrArg ArithmeticFunction.cardFactors hp2_eq
        rw [hcf, ArithmeticFunction.cardFactors_mul (by omega) hqpr.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hqpr] at this
        omega
      have hp2_le_qj : p + 2 ≤ q ^ j := by
        have hle := le_pow_cardFactors_of_primeFactors_le (p + 2) q (by omega)
          (fun r hr => Finset.le_max' _ r hr)
        rwa [hcf] at hle
      have hq_ge_Xmin : X_min ≤ (q : ℝ) := by
        -- `x^(1/2) ≤ x / L^2 ≤ p + 2 ≤ q^j`, so `x^(1/(2*j)) ≤ q`.
        have hx2_le_p2 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) + 2 := by
          have h1 : L ^ 2 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
            have hlog1 : ((2 : ℕ) : ℝ) * Real.log L ≤ L / 2 := by norm_num; linarith
            have h2 := Real.exp_le_exp.mpr hlog1
            rw [Real.exp_nat_mul, Real.exp_log hLpos] at h2
            rw [Real.rpow_def_of_pos hx0]
            have : L * (1 / 2 : ℝ) = L / 2 := by ring
            rwa [this]
          have h2 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / L ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have hsq : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
              rw [← Real.rpow_add hx0]; norm_num
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)).le
            linarith only [hmul, hsq]
          linarith
        have hqj_ge : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ j := by
          have : ((p + 2 : ℕ) : ℝ) ≤ ((q ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hp2_le_qj
          push_cast at this; linarith
        have hXmin_pow : X_min ^ j = (x : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp [X_min]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          congr 1; field_simp
        have hpow_le : X_min ^ j ≤ (q : ℝ) ^ j := by rw [hXmin_pow]; exact hqj_ge
        by_contra hlt; push_neg at hlt
        have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg q) (by omega : j ≠ 0)
        linarith
      have hX_e_ge : X_min ≤ ((x : ℝ) + 2) / (e : ℝ) := by
        have hpx : (p : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng))
        have hq_eq : (q : ℝ) = ((p : ℝ) + 2) / (e : ℝ) := by
          rw [eq_div_iff (Nat.cast_pos.mpr (by omega)).ne']
          have : ((p + 2 : ℕ) : ℝ) = ((e * q : ℕ) : ℝ) := by rw [hp2_eq]
          push_cast at this; linarith
        calc X_min ≤ (q : ℝ) := hq_ge_Xmin
          _ = ((p : ℝ) + 2) / (e : ℝ) := hq_eq
          _ ≤ ((x : ℝ) + 2) / (e : ℝ) := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg e)
      have hq_gt_zHi : zHi (x : ℝ) g < (q : ℝ) := lt_of_lt_of_le hXmin_gt_zHi hq_ge_Xmin
      by_cases hsqe : Squarefree e
      · have hcard_e : e.primeFactors.card = n := by
          rw [← cardFactors_eq_card_primeFactors_of_squarefree hsqe, he_cf]
        by_cases hlo : ∃ r ∈ e.primeFactors, (r : ℝ) ≤ zMin (x : ℝ)
        · -- Bucket 3 (`E_lo`)
          have he_mem : e ∈ E_lo := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le_x⟩,
            hodd_e, hsqe, hcard_e, hlo, hX_e_ge⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrng, hpr, e, he_mem, q, hqpr, hp2_eq⟩))))
        · push_neg at hlo
          by_cases hhi : ∃ r ∈ e.primeFactors, zHi (x : ℝ) g < (r : ℝ)
          · -- Bucket 4 (`E_hi`)
            have he_mem : e ∈ E_hi := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le_x⟩,
              hodd_e, hsqe, hcard_e, hlo, hhi, hX_e_ge⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hrng, hpr, e, he_mem, q, hqpr, hp2_eq⟩)))
          · push_neg at hhi
            -- Hence `e ∈ E_all (x : ℝ) g n`.
            have he_sub : e.primeFactors ⊆ allCellPrimes (x : ℝ) g := fun r hr =>
              (allCellPrimes_mem_iff hc).mpr ⟨Nat.prime_of_mem_primeFactors hr, hlo r hr, hhi r hr⟩
            have he_all : e ∈ E_all (x : ℝ) g n := Finset.mem_filter.mpr ⟨
              Finset.mem_Icc.mpr ⟨he1, by rw [Nat.floor_natCast]; exact he_le_x⟩,
              hsqe, hcard_e, he_sub⟩
            by_cases hgv : isGoodVec (profOf (x : ℝ) g e)
            · -- Must have `¬ IsSep`, else `p ∈ P_gs`!
              have hnotSep : ¬ IsSep (x : ℝ) g e := by
                intro hsep
                exact hnotgs (Finset.mem_filter.mpr ⟨hrng, hpr, hp_ge, e,
                  Finset.mem_filter.mpr ⟨he_all, hgv, hsep⟩, q, hqpr, hq_gt_zHi, hp2_eq⟩)
              have he_mem : e ∈ E_coll_odd := Finset.mem_filter.mpr ⟨
                Finset.mem_filter.mpr ⟨he_all, hnotSep⟩, hodd_e, hX_e_ge⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hrng, hpr, e, he_mem, q, hqpr, hp2_eq⟩))
            · -- Bucket 6 (`E_bad_odd`)
              have he_mem : e ∈ E_bad_odd := Finset.mem_filter.mpr ⟨
                Finset.mem_filter.mpr ⟨he_all, hgv⟩, hodd_e⟩
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hrng, hpr, e, he_mem, q, hqpr, hp2_eq⟩)
      · -- Bucket 2 (`E_nonsqf`)
        have he_mem : e ∈ E_nonsqf := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le_x⟩,
          hodd_e, he_cf, hsqe, hX_e_ge⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hrng, hpr, e, he_mem, q, hqpr, hp2_eq⟩)))))
  -- Bound each of the 6 buckets cleanly!
  -- Bucket 1: `P_small`
  have hB1 : (P_small.card : ℝ) ≤ (ε / 20) * H2 j x := by
    have hsub : P_small ⊆ insert 2 (Finset.range (Nat.floor ((x : ℝ) / L ^ 2) + 1)) := by
      intro p hp
      obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp hp
      · subst h1; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr
          (Nat.lt_succ_iff.mpr (Nat.le_floor h2.le)))
    have hcard : P_small.card ≤ Nat.floor ((x : ℝ) / L ^ 2) + 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_range]))
    have hle1 : (P_small.card : ℝ) ≤ (x : ℝ) / L ^ 2 + 2 := by
      have hfl : (Nat.floor ((x : ℝ) / L ^ 2) : ℝ) ≤ (x : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
      have hc : (P_small.card : ℝ) ≤ (Nat.floor ((x : ℝ) / L ^ 2) : ℝ) + 2 := by exact_mod_cast hcard
      linarith
    have h2_le : (2 : ℝ) ≤ (x : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * L ^ 2 ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hlog1 : ((2 : ℕ) : ℝ) * Real.log L ≤ L / 2 := by norm_num; linarith
        have h2 := Real.exp_le_exp.mpr hlog1
        rw [Real.exp_nat_mul, Real.exp_log hLpos] at h2
        rw [Real.rpow_def_of_pos hx0]
        have : L * (1 / 2 : ℝ) = L / 2 := by ring
        rw [this]; linarith
      have h2 : 2 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
        have hsq : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        have hge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
        nlinarith only [hsq, hge2, Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
      linarith
    have hle2 : (P_small.card : ℝ) ≤ 2 * ((x : ℝ) / L ^ 2) := by linarith
    have hfac_mul : (Nat.factorial n : ℝ) ≤ (ε / 20) * C2 * L₂ ^ n := by
      have := (div_le_iff₀ hC2).mp hB1_L; linarith
    have hmul : 2 * ((x : ℝ) / L ^ 2) * (Nat.factorial n : ℝ) ≤
        (ε / 20) * (2 * C2 * (x : ℝ) / L ^ 2 * L₂ ^ n) := by
      have h1 := mul_le_mul_of_nonneg_left hfac_mul (show 0 ≤ 2 * ((x : ℝ) / L ^ 2) by positivity)
      exact h1.trans (le_of_eq (by ring))
    have hdiv := div_le_div_of_nonneg_right hmul hfac_n_pos.le
    have hlhs : 2 * ((x : ℝ) / L ^ 2) * (Nat.factorial n : ℝ) / (Nat.factorial n : ℝ) =
        2 * ((x : ℝ) / L ^ 2) := by field_simp
    rw [hlhs] at hdiv
    have hrhs : (ε / 20) * (2 * C2 * (x : ℝ) / L ^ 2 * L₂ ^ n) / (Nat.factorial n : ℝ) =
        (ε / 20) * H2 j x := by rw [hH2_eq]; ring
    linarith
  -- Shared helpers for Buckets 2, 3, 4, 5.
  have hP_sum_le : ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * L₂ := by
    have h1 := hp_sum (x : ℝ) (by linarith)
    rw [Nat.floor_natCast] at h1
    linarith
  have hL₂_pow_split : L₂ ^ (n - 1) * L₂ = L₂ ^ n := by rw [← pow_succ]; congr 1; omega
  have hlogL₂_nn : 0 ≤ Real.log L₂ := Real.log_nonneg (by linarith)
  have htail_conv : ∀ (S_inv : ℝ), 0 ≤ S_inv →
      40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * S_inv * (Nat.factorial n : ℝ) ≤ (ε / 20) * L₂ ^ n →
      ((4 + 1 : ℝ) * (2 * C2) * (2 : ℝ) ^ n * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * S_inv ≤
        (ε / 20) * H2 j x := by
    intro S_inv hS0 hbd
    have hpre : (4 + 1 : ℝ) * (2 * C2) * (2 : ℝ) ^ n * ((x : ℝ) + 2) / (Real.log X_min) ^ 2 ≤
        40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 * C2 * (x : ℝ) / L ^ 2) := by
      rw [hlog_Xmin]
      have heq : (4 + 1 : ℝ) * (2 * C2) * (2 : ℝ) ^ n * ((x : ℝ) + 2) / (L / (2 * (j : ℝ))) ^ 2 =
          20 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 * C2 * ((x : ℝ) + 2) / L ^ 2) := by field_simp; ring
      rw [heq]
      have h1 : 2 * C2 * ((x : ℝ) + 2) / L ^ 2 ≤ 2 * (2 * C2 * (x : ℝ) / L ^ 2) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le2 (by positivity : 0 ≤ 2 * C2))
          (sq_nonneg L)
        exact hA.trans (le_of_eq (by ring))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n by positivity)
      linarith
    calc ((4 + 1 : ℝ) * (2 * C2) * (2 : ℝ) ^ n * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) * S_inv
        ≤ (40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 * C2 * (x : ℝ) / L ^ 2)) * S_inv :=
          mul_le_mul_of_nonneg_right hpre hS0
      _ = (2 * C2 * (x : ℝ) / L ^ 2) * ((40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * S_inv * (Nat.factorial n : ℝ)) /
            (Nat.factorial n : ℝ)) := by field_simp
      _ ≤ (2 * C2 * (x : ℝ) / L ^ 2) * (((ε / 20) * L₂ ^ n) / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbd hfac_n_pos.le) (by positivity)
      _ = (ε / 20) * H2 j x := by rw [hH2_eq]; ring
  -- Bucket 2: `P_of E_nonsqf`
  have hB2 : ((P_of E_nonsqf).card : ℝ) ≤ (ε / 20) * H2 j x := by
    have hs := card_primes_of_E_le (R_max := (2 : ℝ) ^ n) hXs1_2 ((le_max_left _ _).trans hXmin_ge_s) one_pos (by positivity)
      hsieve1 x E_nonsqf (fun e he => by
        obtain ⟨hIcc, hodd, hcf, _, hXe⟩ := Finset.mem_filter.mp he
        have hpf_le : e.primeFactors.card ≤ n := by
          rw [← hcf]
          -- `e.primeFactors.card ≤ cardFactors e`
          have haux : ∀ m : ℕ, 1 ≤ m → m.primeFactors.card ≤ ArithmeticFunction.cardFactors m := by
            intro m hm
            induction m using Nat.strong_induction_on with
            | ind k ih =>
              by_cases hk1 : k = 1
              · subst hk1; simp
              · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
                have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
                have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
                rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors,
                  ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
                  ArithmeticFunction.cardFactors_apply_prime hp]
                have hcu : ({p} ∪ q.primeFactors).card ≤ 1 + q.primeFactors.card :=
                  (Finset.card_union_le _ _).trans (by simp)
                have ihq := ih q hqlt hq1
                omega
          exact haux e (Finset.mem_Icc.mp hIcc).1
        exact ⟨(Finset.mem_Icc.mp hIcc).1, hodd, hXe,
          (rho_le_pow e).trans (pow_le_pow_right₀ (by norm_num) hpf_le)⟩)
    refine hs.trans (htail_conv _ (Finset.sum_nonneg fun _ _ => by positivity) ?_)
    -- Show `∑ e ∈ E_nonsqf, 1/e ≤ (2 * L₂) ^ (n - 2)`.
    set P_sq := ((Finset.Icc 1 x).filter Nat.Prime).image (fun r => r * r)
    set E_rem := (Finset.Icc 1 x).filter (fun e' => ArithmeticFunction.cardFactors e' = n - 2)
    have hsub : E_nonsqf ⊆ (P_sq ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2) := by
      intro e he
      obtain ⟨hIcc, _, hcf, hnsq, _⟩ := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push_neg at hnsq
      obtain ⟨r, hrpr, hrdvd⟩ := hnsq
      obtain ⟨e', heq⟩ := hrdvd
      have he'1 : 1 ≤ e' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heq; omega
      have hr_le : r ≤ x := (Nat.le_of_dvd (by omega) ⟨r * e', by rw [heq]; ring⟩).trans (Finset.mem_Icc.mp hIcc).2
      have he'_le : e' ≤ x := (Nat.le_of_dvd (by omega) ⟨r * r, by rw [mul_comm, heq]⟩).trans (Finset.mem_Icc.mp hIcc).2
      have hcf' : ArithmeticFunction.cardFactors e' = n - 2 := by
        have := congrArg ArithmeticFunction.cardFactors heq
        rw [hcf, ArithmeticFunction.cardFactors_mul (mul_ne_zero hrpr.ne_zero hrpr.ne_zero) (by omega),
          ArithmeticFunction.cardFactors_mul hrpr.ne_zero hrpr.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hrpr] at this
        omega
      exact Finset.mem_image.mpr ⟨(r * r, e'), Finset.mem_product.mpr ⟨
        Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpr.one_le, hr_le⟩, hrpr⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he'1, he'_le⟩, hcf'⟩⟩, heq.symm⟩
    have hPsq_le : ∑ a ∈ P_sq, (1 : ℝ) / (a : ℝ) ≤ 1 := by
      calc ∑ a ∈ P_sq, (1 : ℝ) / (a : ℝ)
          ≤ ∑ r ∈ (Finset.Icc 1 x).filter Nat.Prime, (1 : ℝ) / (r : ℝ) ^ 2 := by
            rw [Finset.sum_image (fun r₁ _ r₂ _ h => by nlinarith only [h])]
            refine Finset.sum_le_sum fun r _ => le_of_eq ?_
            push_cast; ring
        _ ≤ 1 := prime_sq_inv_sum_le x
    have hErem_le : ∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ) ≤ (2 * L₂) ^ (n - 2) := by
      have h1 := sum_inv_cardFactors_le (x : ℝ) (n - 2)
      rw [Nat.floor_natCast] at h1
      exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP_sum_le _)
    have hsum_le : ∑ e ∈ E_nonsqf, (1 : ℝ) / (e : ℝ) ≤ (2 * L₂) ^ (n - 2) := by
      calc ∑ e ∈ E_nonsqf, (1 : ℝ) / (e : ℝ)
          ≤ ∑ e ∈ (P_sq ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (∑ a ∈ P_sq, (1 : ℝ) / (a : ℝ)) * (∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ)) :=
            sum_inv_image_mul_le _ _ (fun a ha => by
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
              have h1 := (Finset.mem_filter.mp hr).2.one_le; nlinarith only [h1])
              (fun e' he' => (Finset.mem_Icc.mp (Finset.mem_filter.mp he').1).1)
        _ ≤ 1 * (2 * L₂) ^ (n - 2) :=
            mul_le_mul hPsq_le hErem_le (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
        _ = (2 * L₂) ^ (n - 2) := one_mul _
    have hpow_le : (2 * L₂) ^ (n - 2) ≤ (2 : ℝ) ^ n * L₂ ^ (n - 1) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
    have hK_le : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤
        K_tail * (2 * Real.log L₂ + C_max) := by
      have h1 : 1 ≤ C_max := by dsimp [C_max]; linarith [le_max_left C_p C_coll, le_max_left (max C_p C_coll) (max C_hi C_lo), hCp]
      have h2 : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤ K_tail := by
        dsimp [K_tail]
        have : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤
            100 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * C_max * (Nat.factorial n : ℝ) := by
          have hp0 : 0 ≤ (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) := by positivity
          nlinarith only [h1, hp0]
        linarith only [this]
      have h3 : 1 ≤ 2 * Real.log L₂ + C_max := by linarith only [h1, hlogL₂_nn]
      nlinarith only [h2, h3, hKtail_pos]
    calc 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (∑ e ∈ E_nonsqf, (1 : ℝ) / (e : ℝ)) * (Nat.factorial n : ℝ)
        ≤ 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * L₂ ^ (n - 1)) * (Nat.factorial n : ℝ) := by
          have := hsum_le.trans hpow_le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
      _ = (40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ)) * L₂ ^ (n - 1) := by ring
      _ ≤ (K_tail * (2 * Real.log L₂ + C_max)) * L₂ ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ ≤ ((ε / 20) * L₂) * L₂ ^ (n - 1) := mul_le_mul_of_nonneg_right hB235_L (by positivity)
      _ = (ε / 20) * (L₂ ^ (n - 1) * L₂) := by ring
      _ = (ε / 20) * L₂ ^ n := by rw [hL₂_pow_split]
  -- Bucket 3: `P_of E_lo`
  have hB3 : ((P_of E_lo).card : ℝ) ≤ (ε / 20) * H2 j x := by
    have hs := card_primes_of_E_le (R_max := (2 : ℝ) ^ n) hXs1_2 ((le_max_left _ _).trans hXmin_ge_s) one_pos (by positivity)
      hsieve1 x E_lo (fun e he => by
        obtain ⟨hIcc, hodd, _, hcard, _, hXe⟩ := Finset.mem_filter.mp he
        exact ⟨(Finset.mem_Icc.mp hIcc).1, hodd, hXe, hcard ▸ rho_le_pow e⟩)
    refine hs.trans (htail_conv _ (Finset.sum_nonneg fun _ _ => by positivity) ?_)
    set P_lo := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ zMin (x : ℝ))
    set E_rem := (Finset.Icc 1 x).filter (fun e' => ArithmeticFunction.cardFactors e' = n - 1)
    have hsub : E_lo ⊆ (P_lo ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2) := by
      intro e he
      obtain ⟨hIcc, _, hsq, hcard, ⟨r, hr, hrle⟩, _⟩ := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
      have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
      have hrdvd : r ∣ e := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨e', heq⟩ := hrdvd
      have he'1 : 1 ≤ e' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heq; omega
      have hr_le : r ≤ x := (Nat.le_of_dvd (by omega) ⟨e', heq⟩).trans (Finset.mem_Icc.mp hIcc).2
      have he'_le : e' ≤ x := (Nat.le_of_dvd (by omega) ⟨r, by rw [mul_comm, heq]⟩).trans (Finset.mem_Icc.mp hIcc).2
      have hcf_e : ArithmeticFunction.cardFactors e = n :=
        (cardFactors_eq_card_primeFactors_of_squarefree hsq).trans hcard
      have hcf' : ArithmeticFunction.cardFactors e' = n - 1 := by
        have := congrArg ArithmeticFunction.cardFactors heq
        rw [hcf_e, ArithmeticFunction.cardFactors_mul hrpr.ne_zero (by omega),
          ArithmeticFunction.cardFactors_apply_prime hrpr] at this
        omega
      exact Finset.mem_image.mpr ⟨(r, e'), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpr.one_le, hr_le⟩, hrpr, hrle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he'1, he'_le⟩, hcf'⟩⟩, heq.symm⟩
    have hPlo_le : ∑ r ∈ P_lo, (1 : ℝ) / (r : ℝ) ≤ 2 * Real.log L₂ + C_max := by
      have h1 := hlo_sum (x : ℝ) g hc
      rw [Nat.floor_natCast] at h1
      linarith
    have hErem_le : ∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ) ≤ (2 * L₂) ^ (n - 1) := by
      have h1 := sum_inv_cardFactors_le (x : ℝ) (n - 1)
      rw [Nat.floor_natCast] at h1
      exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP_sum_le _)
    have hsum_le : ∑ e ∈ E_lo, (1 : ℝ) / (e : ℝ) ≤ (2 * Real.log L₂ + C_max) * (2 : ℝ) ^ n * L₂ ^ (n - 1) := by
      calc ∑ e ∈ E_lo, (1 : ℝ) / (e : ℝ)
          ≤ ∑ e ∈ (P_lo ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (∑ r ∈ P_lo, (1 : ℝ) / (r : ℝ)) * (∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ)) :=
            sum_inv_image_mul_le _ _ (fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
              (fun e' he' => (Finset.mem_Icc.mp (Finset.mem_filter.mp he').1).1)
        _ ≤ (2 * Real.log L₂ + C_max) * (2 * L₂) ^ (n - 1) :=
            mul_le_mul hPlo_le hErem_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (2 * Real.log L₂ + C_max) * ((2 : ℝ) ^ (n - 1) * L₂ ^ (n - 1)) := by rw [mul_pow]
        _ ≤ (2 * Real.log L₂ + C_max) * ((2 : ℝ) ^ n * L₂ ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) (by positivity)
        _ = (2 * Real.log L₂ + C_max) * (2 : ℝ) ^ n * L₂ ^ (n - 1) := by ring
    have hK_le : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≤ K_tail := by
      have h1 : 1 ≤ C_max := by dsimp [C_max]; linarith [le_max_left C_p C_coll, le_max_left (max C_p C_coll) (max C_hi C_lo), hCp]
      dsimp [K_tail]
      have hp0 : 0 ≤ (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) := by positivity
      nlinarith only [h1, hp0]
    calc 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (∑ e ∈ E_lo, (1 : ℝ) / (e : ℝ)) * (Nat.factorial n : ℝ)
        ≤ 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * ((2 * Real.log L₂ + C_max) * (2 : ℝ) ^ n * L₂ ^ (n - 1)) *
            (Nat.factorial n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = (40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
            (2 * Real.log L₂ + C_max) * L₂ ^ (n - 1) := by ring
      _ ≤ K_tail * (2 * Real.log L₂ + C_max) * L₂ ^ (n - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (by positivity)) (by positivity)
      _ ≤ ((ε / 20) * L₂) * L₂ ^ (n - 1) := mul_le_mul_of_nonneg_right hB235_L (by positivity)
      _ = (ε / 20) * (L₂ ^ (n - 1) * L₂) := by ring
      _ = (ε / 20) * L₂ ^ n := by rw [hL₂_pow_split]
  -- Bucket 4: `P_of E_hi` (sharp `rho e ≤ 2` and `powersetCard` `(n-1)!` denominator!)
  have hB4 : ((P_of E_hi).card : ℝ) ≤ (ε / 20) * H2 j x := by
    have hs := card_primes_of_E_le hXs1_2 ((le_max_left _ _).trans hXmin_ge_s) one_pos (by norm_num : (0 : ℝ) ≤ 2)
      hsieve1 x E_hi (fun e he => by
        obtain ⟨hIcc, hodd, _, hcard, hgt, _, hXe⟩ := Finset.mem_filter.mp he
        exact ⟨(Finset.mem_Icc.mp hIcc).1, hodd, hXe,
          (hrho_all_gt e (by omega) hgt).trans (by linarith)⟩)
    set P_hi := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ zHi (x : ℝ) g < (p : ℝ))
    set P_all := (Finset.Icc 1 x).filter Nat.Prime
    set E_rem := (P_all.powersetCard (n - 1)).image (fun T => ∏ u ∈ T, u)
    have hsub : E_hi ⊆ (P_hi ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2) := by
      intro e he
      obtain ⟨hIcc, _, hsq, hcard, _, ⟨r, hr, hrgt⟩, _⟩ := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
      have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
      have hr_le : r ≤ x := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans (Finset.mem_Icc.mp hIcc).2
      set T := e.primeFactors.erase r
      have hT_sub : T ⊆ P_all := by
        intro u hu
        have hue : u ∈ e.primeFactors := Finset.mem_of_mem_erase hu
        have hupr : Nat.Prime u := Nat.prime_of_mem_primeFactors hue
        have hu_le : u ≤ x := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hue)).trans (Finset.mem_Icc.mp hIcc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hupr.one_le, hu_le⟩, hupr⟩
      have hT_card : T.card = n - 1 := by rw [Finset.card_erase_of_mem hr, hcard]
      have heq : r * (∏ u ∈ T, u) = e := by
        rw [Finset.mul_prod_erase e.primeFactors (fun u => u) hr]
        exact Nat.prod_primeFactors_of_squarefree hsq
      exact Finset.mem_image.mpr ⟨(r, ∏ u ∈ T, u), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpr.one_le, hr_le⟩, hrpr, hrgt⟩,
        Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩, rfl⟩⟩, heq⟩
    have hPhi_le : ∑ r ∈ P_hi, (1 : ℝ) / (r : ℝ) ≤ 2 * g * L₂ + C_max := by
      have h1 := hhi_sum (x : ℝ) g hg0 hg_le hc
      rw [Nat.floor_natCast] at h1
      linarith
    have hErem_le : ∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ) ≤ 2 * L₂ ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) := by
      have h1 : ∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ) ≤
          ∑ T ∈ P_all.powersetCard (n - 1), ∏ u ∈ T, (1 : ℝ) / (u : ℝ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := P_all.powersetCard (n - 1))
          (t := E_rem) (g := fun T => ∏ u ∈ T, u) (fun T hT => Finset.mem_image_of_mem _ hT)
          (fun T => (1 : ℝ) / ((∏ u ∈ T, u : ℕ) : ℝ))
        have hrew : ∀ T ∈ P_all.powersetCard (n - 1),
            (1 : ℝ) / ((∏ u ∈ T, u : ℕ) : ℝ) = ∏ u ∈ T, (1 : ℝ) / (u : ℝ) := by
          intro T _
          rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun _ _ => (one_div _).symm
        rw [← Finset.sum_congr rfl hrew, ← hfib]
        refine Finset.sum_le_sum fun e' he' => ?_
        obtain ⟨T₀, hT₀, hT₀e⟩ := Finset.mem_image.mp he'
        have hmem : T₀ ∈ (P_all.powersetCard (n - 1)).filter (fun T => (∏ u ∈ T, u) = e') :=
          Finset.mem_filter.mpr ⟨hT₀, hT₀e⟩
        have hle := Finset.single_le_sum (f := fun T => (1 : ℝ) / ((∏ u ∈ T, u : ℕ) : ℝ))
          (fun _ _ => by positivity) hmem
        simpa [hT₀e] using hle
      have hPall_le : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ≤ L₂ + C_max := by
        have h2 := hp_sum (x : ℝ) (by linarith)
        rw [Nat.floor_natCast] at h2; linarith
      have hpow_bd : (L₂ + C_max) ^ (n - 1) ≤ 2 * L₂ ^ (n - 1) := by
        have hrew : L₂ + C_max = (1 + C_max / L₂) * L₂ := by field_simp
        rw [hrew, mul_pow]
        exact mul_le_mul_of_nonneg_right hB4_pow (by positivity)
      calc ∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ)
          ≤ ∑ T ∈ P_all.powersetCard (n - 1), ∏ u ∈ T, (1 : ℝ) / (u : ℝ) := h1
        _ ≤ (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) :=
            sum_powersetCard_inv_le _ _
        _ ≤ (L₂ + C_max) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPall_le _) (by positivity)
        _ ≤ 2 * L₂ ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) :=
            div_le_div_of_nonneg_right hpow_bd (by positivity)
    have hsum_hi : ∑ e ∈ E_hi, (1 : ℝ) / (e : ℝ) ≤
        (2 * g * L₂ + C_max) * (2 * L₂ ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) := by
      calc ∑ e ∈ E_hi, (1 : ℝ) / (e : ℝ)
          ≤ ∑ e ∈ (P_hi ×ˢ E_rem).image (fun u : ℕ × ℕ => u.1 * u.2), (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (∑ r ∈ P_hi, (1 : ℝ) / (r : ℝ)) * (∑ e' ∈ E_rem, (1 : ℝ) / (e' : ℝ)) :=
            sum_inv_image_mul_le _ _ (fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
              (fun e' he' => by
                obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he'
                exact Finset.one_le_prod fun u hu => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hu)).2.one_le)
        _ ≤ (2 * g * L₂ + C_max) * (2 * L₂ ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) :=
            mul_le_mul hPhi_le hErem_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hpre : (4 + 1 : ℝ) * (2 * C2) * 2 * ((x : ℝ) + 2) / (Real.log X_min) ^ 2 ≤
        80 * (j : ℝ) ^ 2 * (2 * C2 * (x : ℝ) / L ^ 2) := by
      rw [hlog_Xmin]
      have heq : (4 + 1 : ℝ) * (2 * C2) * 2 * ((x : ℝ) + 2) / (L / (2 * (j : ℝ))) ^ 2 =
          40 * (j : ℝ) ^ 2 * (2 * C2 * ((x : ℝ) + 2) / L ^ 2) := by field_simp; ring
      rw [heq]
      have h1 : 2 * C2 * ((x : ℝ) + 2) / L ^ 2 ≤ 2 * (2 * C2 * (x : ℝ) / L ^ 2) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le2 (by positivity : 0 ≤ 2 * C2))
          (sq_nonneg L)
        exact hA.trans (le_of_eq (by ring))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 40 * (j : ℝ) ^ 2 by positivity)
      linarith
    have hfac_rel : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      have hnat : Nat.factorial n = n * Nat.factorial (n - 1) := by
        cases hne : n with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast hnat
    have hn_le_j : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : n ≤ j)
    have hcoeff : 80 * (j : ℝ) ^ 2 * (2 * g * L₂ + C_max) * (2 * (n : ℝ)) ≤ (ε / 20) * L₂ := by
      have hterm1 : 320 * (j : ℝ) ^ 3 * g ≤ 32 * (ε / 1000) := by
        have h1 := (le_div_iff₀ (show 0 < 10000 * (j : ℝ) ^ 3 by positivity)).mp hg_eps
        linarith only [h1]
      have h1 : 80 * (j : ℝ) ^ 2 * (2 * g * L₂) * (2 * (n : ℝ)) ≤ 320 * (j : ℝ) ^ 3 * g * L₂ := by
        have hp : 0 ≤ 320 * (j : ℝ) ^ 2 * g * L₂ := by positivity
        nlinarith only [hn_le_j, hp]
      have h2 : 80 * (j : ℝ) ^ 2 * C_max * (2 * (n : ℝ)) ≤ 160 * (j : ℝ) ^ 3 * C_max := by
        have hp : 0 ≤ 160 * (j : ℝ) ^ 2 * C_max := by positivity
        nlinarith only [hn_le_j, hp]
      have h3 : 320 * (j : ℝ) ^ 3 * g * L₂ ≤ (32 * (ε / 1000)) * L₂ :=
        mul_le_mul_of_nonneg_right hterm1 hL₂_pos.le
      have hB4_L' : 160 * (j : ℝ) ^ 3 * C_max ≤ (ε / 100) * L₂ := hB4_L
      have hexp : 80 * (j : ℝ) ^ 2 * (2 * g * L₂ + C_max) * (2 * (n : ℝ)) =
          80 * (j : ℝ) ^ 2 * (2 * g * L₂) * (2 * (n : ℝ)) +
          80 * (j : ℝ) ^ 2 * C_max * (2 * (n : ℝ)) := by ring
      have hεL₂ : 0 < ε * L₂ := mul_pos hε hL₂_pos
      linarith only [hexp, h1, h2, h3, hB4_L', hεL₂]
    calc ((P_of E_hi).card : ℝ)
        ≤ ((4 + 1 : ℝ) * (2 * C2) * 2 * ((x : ℝ) + 2) / (Real.log X_min) ^ 2) *
            ∑ e ∈ E_hi, (1 : ℝ) / (e : ℝ) := hs
      _ ≤ (80 * (j : ℝ) ^ 2 * (2 * C2 * (x : ℝ) / L ^ 2)) *
            ((2 * g * L₂ + C_max) * (2 * L₂ ^ (n - 1) / (Nat.factorial (n - 1) : ℝ))) :=
          mul_le_mul hpre hsum_hi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 * C2 * (x : ℝ) / L ^ 2) *
            ((80 * (j : ℝ) ^ 2 * (2 * g * L₂ + C_max) * (2 * (n : ℝ))) * L₂ ^ (n - 1) /
              (Nat.factorial n : ℝ)) := by
          rw [hfac_rel]; field_simp
      _ ≤ (2 * C2 * (x : ℝ) / L ^ 2) * (((ε / 20) * L₂) * L₂ ^ (n - 1) / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hfac_n_pos.le) (by positivity)
      _ = (ε / 20) * H2 j x := by
          rw [hH2_eq, show (ε / 20) * L₂ * L₂ ^ (n - 1) = (ε / 20) * (L₂ ^ (n - 1) * L₂) by ring,
            hL₂_pow_split]; ring
  -- Bucket 5: `P_of E_coll_odd`
  have hB5 : ((P_of E_coll_odd).card : ℝ) ≤ (ε / 20) * H2 j x := by
    have hs := card_primes_of_E_le (R_max := (2 : ℝ) ^ n) hXs1_2 ((le_max_left _ _).trans hXmin_ge_s) one_pos (by positivity)
      hsieve1 x E_coll_odd (fun e he => by
        obtain ⟨heC, hodd, hXe⟩ := Finset.mem_filter.mp he
        obtain ⟨heAll, _⟩ := Finset.mem_filter.mp heC
        obtain ⟨hIcc, _, hcard, _⟩ := Finset.mem_filter.mp heAll
        exact ⟨(Finset.mem_Icc.mp hIcc).1, hodd, hXe, hcard ▸ rho_le_pow e⟩)
    refine hs.trans (htail_conv _ (Finset.sum_nonneg fun _ _ => by positivity) ?_)
    have hsum_le : ∑ e ∈ E_coll_odd, (1 : ℝ) / (e : ℝ) ≤ C_max * (2 : ℝ) ^ n * L₂ ^ (n - 1) := by
      have h1 : ∑ e ∈ E_coll_odd, (1 : ℝ) / (e : ℝ) ≤ ∑ e ∈ E_coll (x : ℝ) g n, (1 : ℝ) / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h2 := hcoll_sum (x : ℝ) g hg0 hg_le hc n (by omega)
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have h3 : C_coll * (L₂ + C_coll) ^ (n - 1) / (Nat.factorial (n - 2) : ℝ) ≤
          C_max * (2 * L₂) ^ (n - 1) := by
        calc _ ≤ C_coll * (L₂ + C_coll) ^ (n - 1) := div_le_self (by positivity) hfac1
          _ ≤ C_max * (2 * L₂) ^ (n - 1) := mul_le_mul hCc_le
              (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) hCmax_pos.le
      calc ∑ e ∈ E_coll_odd, (1 : ℝ) / (e : ℝ)
          ≤ C_max * (2 * L₂) ^ (n - 1) := h1.trans (h2.trans h3)
        _ = C_max * ((2 : ℝ) ^ (n - 1) * L₂ ^ (n - 1)) := by rw [mul_pow]
        _ ≤ C_max * ((2 : ℝ) ^ n * L₂ ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) hCmax_pos.le
        _ = C_max * (2 : ℝ) ^ n * L₂ ^ (n - 1) := by ring
    have hK_le : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (C_max * (2 : ℝ) ^ n) * (Nat.factorial n : ℝ) ≤
        K_tail * (2 * Real.log L₂ + C_max) := by
      have h1 : 1 ≤ C_max := by dsimp [C_max]; linarith [le_max_left C_p C_coll, le_max_left (max C_p C_coll) (max C_hi C_lo), hCp]
      have h2 : 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (C_max * (2 : ℝ) ^ n) * (Nat.factorial n : ℝ) ≤ K_tail := by
        dsimp [K_tail]
        have hp0 : 0 ≤ (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * C_max * (Nat.factorial n : ℝ) := by positivity
        linarith only [hp0]
      have h3 : 1 ≤ 2 * Real.log L₂ + C_max := by linarith only [h1, hlogL₂_nn]
      nlinarith only [h2, h3, hKtail_pos]
    calc 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (∑ e ∈ E_coll_odd, (1 : ℝ) / (e : ℝ)) * (Nat.factorial n : ℝ)
        ≤ 40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (C_max * (2 : ℝ) ^ n * L₂ ^ (n - 1)) * (Nat.factorial n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = (40 * (j : ℝ) ^ 2 * (2 : ℝ) ^ n * (C_max * (2 : ℝ) ^ n) * (Nat.factorial n : ℝ)) * L₂ ^ (n - 1) := by ring
      _ ≤ (K_tail * (2 * Real.log L₂ + C_max)) * L₂ ^ (n - 1) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ ≤ ((ε / 20) * L₂) * L₂ ^ (n - 1) := mul_le_mul_of_nonneg_right hB235_L (by positivity)
      _ = (ε / 20) * (L₂ ^ (n - 1) * L₂) := by ring
      _ = (ε / 20) * L₂ ^ n := by rw [hL₂_pow_split]
  -- Bucket 6: `P_of E_bad_odd`
  have hB6 : ((P_of E_bad_odd).card : ℝ) ≤ (4 * badMassR n + ε / 4) * H2 j x := by
    set X_bm : ℝ := Real.exp ((1 - η) * L)
    have hlog_Xbm : Real.log X_bm = (1 - η) * L := Real.log_exp _
    have hXbm_ge : X_sη ≤ X_bm := by
      have h1 : X_min ≤ X_bm := by
        dsimp [X_min, X_bm]
        rw [Real.rpow_def_of_pos hx0]
        apply Real.exp_le_exp.mpr
        have hj60 : (60 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hfrac : 1 / (2 * (j : ℝ)) ≤ 1 - η := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hj60, hη100]
        have h2 := mul_le_mul_of_nonneg_left hfrac hLpos.le
        linarith only [h2]
      exact ((le_max_right _ _).trans hXmin_ge_s).trans h1
    have hs := card_primes_of_E_le hXsη_2 hXbm_ge hη0 (by positivity : 0 ≤ 1 + η)
      hsieveη x E_bad_odd (fun e he => by
        obtain ⟨heB, hodd⟩ := Finset.mem_filter.mp he
        obtain ⟨heAll, _⟩ := Finset.mem_filter.mp heB
        obtain ⟨hIcc, hsq, hcard, hsub⟩ := Finset.mem_filter.mp heAll
        have he_le : (e : ℝ) ≤ Real.exp (η * L) := by
          calc (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
                conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
                exact Nat.cast_prod _ _
            _ ≤ ∏ _p ∈ e.primeFactors, zHi (x : ℝ) g := Finset.prod_le_prod₀ (fun _ _ => by positivity)
                  (fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2)
            _ = (zHi (x : ℝ) g) ^ n := by rw [Finset.prod_const, hcard]
            _ ≤ (Real.exp (L ^ (1 - 2 * g))) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hc.hzHi_le_exp n
            _ = Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp (η * L) := Real.exp_le_exp.mpr hbad_L
        have hXe : X_bm ≤ ((x : ℝ) + 2) / (e : ℝ) := by
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp hIcc).1
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < e))]
          calc X_bm * (e : ℝ) ≤ Real.exp ((1 - η) * L) * Real.exp (η * L) :=
                mul_le_mul_of_nonneg_left he_le (Real.exp_pos _).le
            _ = Real.exp ((1 - η) * L + η * L) := (Real.exp_add _ _).symm
            _ = Real.exp L := by congr 1; ring
            _ = (x : ℝ) := Real.exp_log hx0
            _ ≤ (x : ℝ) + 2 := by linarith
        have hgt : ∀ p ∈ e.primeFactors, zMin (x : ℝ) < (p : ℝ) :=
          fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.1
        exact ⟨(Finset.mem_Icc.mp hIcc).1, hodd, hXe, hrho_all_gt e (by omega) hgt⟩)
    have hsum_bad : ∑ e ∈ E_bad_odd, (1 : ℝ) / (e : ℝ) ≤ (badMassR n + η) * L₂ ^ n / (Nat.factorial n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hbad_x
    have hbm_le1 : badMassR n ≤ 1 := by
      have hg0' : 0 ≤ goodMassR n := by
        unfold goodMassR goodMassQ; push_cast
        refine Finset.sum_nonneg fun v _ => ?_
        unfold multWeightQ; push_cast
        refine mul_nonneg (div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun i _ => pow_nonneg (by fin_cases i <;> unfold wQ wN <;> norm_num) _)
      linarith only [hg0', goodMassR_add_badMassR n]
    have hcoeff : ((4 + η) * (1 + η) ^ 2 / (1 - η) ^ 2) * (badMassR n + η) ≤ 4 * badMassR n + ε / 4 := by
      have hη2 : η ^ 2 ≤ η / 100 := by nlinarith only [hη0, hη100]
      have hη3 : η ^ 3 ≤ η / 100 := by nlinarith only [hη0, hη100, hη2]
      have hnum : (4 + η) * (1 + η) ^ 2 ≤ 4 + 10 * η := by nlinarith only [hη0, hη100, hη2, hη3]
      have hden : 0 < (1 - η) ^ 2 := by nlinarith only [hη100]
      have hfrac : (4 + η) * (1 + η) ^ 2 / (1 - η) ^ 2 ≤ 4 + 20 * η := by
        rw [div_le_iff₀ hden]; nlinarith only [hη0, hη100, hnum]
      have hprod : ((4 + η) * (1 + η) ^ 2 / (1 - η) ^ 2) * (badMassR n + η) ≤
          (4 + 20 * η) * (badMassR n + η) :=
        mul_le_mul_of_nonneg_right hfrac (by linarith only [badMassR_nonneg n, hη0])
      nlinarith only [hprod, badMassR_nonneg n, hbm_le1, hη0, hη100, hηε]
    calc ((P_of E_bad_odd).card : ℝ)
        ≤ ((4 + η) * (2 * C2) * (1 + η) * ((x : ℝ) + 2) / (Real.log X_bm) ^ 2) *
            ∑ e ∈ E_bad_odd, (1 : ℝ) / (e : ℝ) := hs
      _ ≤ ((4 + η) * (2 * C2) * (1 + η) * ((1 + η) * (x : ℝ)) / ((1 - η) * L) ^ 2) *
            ((badMassR n + η) * L₂ ^ n / (Nat.factorial n : ℝ)) := by
          rw [hlog_Xbm]
          refine mul_le_mul ?_ hsum_bad (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le (by positivity)) (by positivity)
      _ = (((4 + η) * (1 + η) ^ 2 / (1 - η) ^ 2) * (badMassR n + η)) * H2 j x := by
          rw [hH2_eq]; field_simp
      _ ≤ (4 * badMassR n + ε / 4) * H2 j x := mul_le_mul_of_nonneg_right hcoeff hH2_pos.le
  -- Combine `P_pi2 \ P_gs` cardinality with all 6 buckets!
  have hdiff_sub : (P_pi2.card : ℝ) - (P_gs.card : ℝ) ≤ ((P_pi2 \ P_gs).card : ℝ) := by
    have hnat : P_pi2.card ≤ (P_pi2 \ P_gs).card + P_gs.card := by
      have hsub : P_pi2 ⊆ (P_pi2 \ P_gs) ∪ P_gs := by
        intro p hp; by_cases h : p ∈ P_gs
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal : (P_pi2.card : ℝ) ≤ ((P_pi2 \ P_gs).card : ℝ) + (P_gs.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hcover_card : ((P_pi2 \ P_gs).card : ℝ) ≤
      (P_small.card : ℝ) + ((P_of E_nonsqf).card : ℝ) + ((P_of E_lo).card : ℝ) +
      ((P_of E_hi).card : ℝ) + ((P_of E_coll_odd).card : ℝ) + ((P_of E_bad_odd).card : ℝ) := by
    have hnat : (P_pi2 \ P_gs).card ≤
        P_small.card + (P_of E_nonsqf).card + (P_of E_lo).card +
        (P_of E_hi).card + (P_of E_coll_odd).card + (P_of E_bad_odd).card := by
      calc (P_pi2 \ P_gs).card
          ≤ (P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi ∪ P_of E_coll_odd ∪ P_of E_bad_odd).card :=
            Finset.card_le_card hcover
        _ ≤ (P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi ∪ P_of E_coll_odd).card + (P_of E_bad_odd).card :=
            Finset.card_union_le _ _
        _ ≤ (P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi).card + (P_of E_coll_odd).card + (P_of E_bad_odd).card := by
            have := Finset.card_union_le (P_small ∪ P_of E_nonsqf ∪ P_of E_lo ∪ P_of E_hi) (P_of E_coll_odd); omega
        _ ≤ (P_small ∪ P_of E_nonsqf ∪ P_of E_lo).card + (P_of E_hi).card + (P_of E_coll_odd).card + (P_of E_bad_odd).card := by
            have := Finset.card_union_le (P_small ∪ P_of E_nonsqf ∪ P_of E_lo) (P_of E_hi); omega
        _ ≤ (P_small ∪ P_of E_nonsqf).card + (P_of E_lo).card + (P_of E_hi).card + (P_of E_coll_odd).card + (P_of E_bad_odd).card := by
            have := Finset.card_union_le (P_small ∪ P_of E_nonsqf) (P_of E_lo); omega
        _ ≤ P_small.card + (P_of E_nonsqf).card + (P_of E_lo).card + (P_of E_hi).card + (P_of E_coll_odd).card + (P_of E_bad_odd).card := by
            have := Finset.card_union_le P_small (P_of E_nonsqf); omega
    exact_mod_cast hnat
  have hPpi2_eq : P_pi2.card = pi2 j x := by
    unfold pi2; congr 1
  have hPgs_eq : P_gs.card = pi2b_good_sep x g j := by
    unfold pi2b_good_sep; congr 1; ext p; simp only [P_gs, Finset.mem_filter, L, n]
  rw [← hPpi2_eq, ← hPgs_eq]
  linarith only [hdiff_sub, hcover_card, hB1, hB2, hB3, hB4, hB5, hB6]

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve
