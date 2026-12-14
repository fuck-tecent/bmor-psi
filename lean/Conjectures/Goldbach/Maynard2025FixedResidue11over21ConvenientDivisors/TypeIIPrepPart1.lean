import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.GrhBridge
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Separation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SiegelWalfiszGrh
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BrunTypeI
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeII





















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section




def z2Param (x ε : ℝ) : ℝ :=
  x ^ ((3 : ℝ) / 7 + 3 * internalEps ε)


def z3Param (x ε : ℝ) : ℝ :=
  x ^ ((4 : ℝ) / 7 - 3 * internalEps ε)



private lemma abel_sum_Icc_eq {ι : Type*} [Fintype ι] {L U : ℕ} (hLU : L ≤ U)
    (c : ℕ → ℝ) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L U, (c n : ℂ) * g n) =
      (c U : ℂ) * (∑ n ∈ Finset.Icc L U, g n) +
      ∑ v ∈ Finset.Ico L U, ((c v - c (v + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc L v, g n) := by
  induction U, hLU using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  | succ k hLk ih =>
    have hSplit1 : Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotIn : k + 1 ∉ Finset.Icc L k := by simp
    have hSplit2 : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hNotIn2 : k ∉ Finset.Ico L k := by simp
    rw [hSplit1, Finset.sum_insert hNotIn, Finset.sum_insert hNotIn, ih, hSplit2, Finset.sum_insert hNotIn2]
    push_cast; ring




lemma abel_sum_decreasing_norm_le {ι : Type*} (S : Finset ι) {L U : ℕ} {B : ℝ}
    {c : ℕ → ℝ} {g : ι → ℕ → ℂ}
    (_hB : 0 ≤ B)
    (hcNn : ∀ n ∈ Finset.Icc L U, 0 ≤ c n)
    (hcDec : ∀ v ∈ Finset.Icc L (U - 1), c (v + 1) ≤ c v)
    (hPref : ∀ v ∈ Finset.Icc L U, (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) ≤ B) :
    (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖) ≤
      (if L ≤ U then c L else 0) * B := by
  by_cases hLU : L ≤ U
  · simp only [hLU, ↓reduceIte]
    have hcDec' : ∀ v ∈ Finset.Ico L U, c (v + 1) ≤ c v := fun v hv =>
      hcDec v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, by have := (Finset.mem_Ico.mp hv).2; omega⟩)
    have hPt : ∀ q ∈ S,
        ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖ ≤
        c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
        ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * ‖∑ n ∈ Finset.Icc L v, g q n‖ := by
      intro q _
      rw [abel_sum_Icc_eq (ι := Unit) hLU c (g q)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hcDec' v hv))]
    have hTel : c U + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) = c L := by
      clear hcNn hcDec hcDec' hPref hPt
      induction U, hLU using Nat.le_induction with
      | base => rw [Finset.Ico_self, Finset.sum_empty, add_zero]
      | succ k hLk ih =>
        have hSp : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
          ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hNot : k ∉ Finset.Ico L k := by simp
        rw [hSp, Finset.sum_insert hNot]; linarith
    calc
      (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖)
          ≤ ∑ q ∈ S, (c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
              ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * ‖∑ n ∈ Finset.Icc L v, g q n‖) :=
        Finset.sum_le_sum hPt
      _ = c U * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, g q n‖) +
          ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ c U * B + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * B := add_le_add (mul_le_mul_of_nonneg_left (hPref U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))

          (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)))
          (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (hPref v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, (Finset.mem_Ico.mp hv).2.le⟩))
            (sub_nonneg.mpr (hcDec' v hv)))
      _ = (c U + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1))) * B := by rw [← Finset.sum_mul, add_mul]
      _ = c L * B := by rw [hTel]
  · simp only [hLU, ↓reduceIte, zero_mul]
    rw [Finset.Icc_eq_empty hLU]; simp




lemma abel_sum_increasing_norm_le {ι : Type*} (S : Finset ι) {L U : ℕ} {B : ℝ}
    {c : ℕ → ℝ} {g : ι → ℕ → ℂ}
    (hB : 0 ≤ B)
    (hcNn : ∀ n ∈ Finset.Icc L U, 0 ≤ c n)
    (hcInc : ∀ v ∈ Finset.Icc L (U - 1), c v ≤ c (v + 1))
    (hPref : ∀ v ∈ Finset.Icc L U, (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) ≤ B) :
    (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖) ≤
      (if L ≤ U then 2 * c U else 0) * B := by
  by_cases hLU : L ≤ U
  · simp only [hLU, ↓reduceIte]
    have hcInc' : ∀ v ∈ Finset.Ico L U, c v ≤ c (v + 1) := fun v hv =>
      hcInc v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, by have := (Finset.mem_Ico.mp hv).2; omega⟩)
    have hPt : ∀ q ∈ S,
        ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖ ≤
        c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
        ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * ‖∑ n ∈ Finset.Icc L v, g q n‖ := by
      intro q _
      rw [abel_sum_Icc_eq (ι := Unit) hLU c (g q)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hcInc' v hv))]
    have hTel : c U + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) ≤ 2 * c U := by
      have hEq : ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) = c U - c L := by
        clear hcNn hcInc hcInc' hPref hPt
        induction U, hLU using Nat.le_induction with
        | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
        | succ k hLk ih =>
          have hSp : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
            ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hNot : k ∉ Finset.Ico L k := by simp
          rw [hSp, Finset.sum_insert hNot]; linarith
      linarith [hcNn L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)]
    calc
      (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖)
          ≤ ∑ q ∈ S, (c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
              ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * ‖∑ n ∈ Finset.Icc L v, g q n‖) :=
        Finset.sum_le_sum hPt
      _ = c U * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, g q n‖) +
          ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ c U * B + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * B := add_le_add (mul_le_mul_of_nonneg_left (hPref U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))

          (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)))
          (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (hPref v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, (Finset.mem_Ico.mp hv).2.le⟩))
            (sub_nonneg.mpr (hcInc' v hv)))
      _ = (c U + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v)) * B := by rw [← Finset.sum_mul, add_mul]
      _ ≤ (2 * c U) * B := mul_le_mul_of_nonneg_right hTel hB
  · simp only [hLU, ↓reduceIte, zero_mul]
    rw [Finset.Icc_eq_empty hLU]; simp



lemma card_nonprime_prime_powers_Icc_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
      Nat.sqrt N * (Nat.log 2 N + 1) := by
  let S := (Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hSub : S ⊆ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hNotPr, hLamNe⟩ := Finset.mem_filter.mp hn
    have hnLe : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hPP : IsPrimePow n := by
      by_contra hNotPP
      exact hLamNe (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hNotPP)
    obtain ⟨p, k, hpPr, hkPos, rfl⟩ := hPP
    have hpNat : p.Prime := Nat.prime_iff.mpr hpPr
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hNotPr; exact hNotPr hpNat
    have hpSq : p * p ≤ N := (show p * p ≤ p ^ k by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hpNat.pos hk2).trans hnLe
    have hpSqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hpSq
    have hkLog : k ≤ Nat.log 2 N + 2 := by
      have h2k : 2 ^ k ≤ N := (Nat.pow_le_pow_left hpNat.two_le k).trans hnLe
      have hN1 : 1 ≤ N := by
        have := (Finset.mem_Icc.mp hnI).1; omega
      have h1 : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2k
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpNat.pos, hpSqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hkLog⟩⟩, rfl⟩
  calc
    S.card ≤ (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).image (fun pk => pk.1 ^ pk.2)).card :=
      Finset.card_le_card hSub
    _ ≤ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1) := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show Nat.sqrt N + 1 - 1 = Nat.sqrt N by omega,
        show Nat.log 2 N + 2 + 1 - 2 = Nat.log 2 N + 1 by omega]




theorem siegelWalfiszSubinterval_vonMangoldt_rough
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then
            ((ArithmeticFunction.vonMangoldt n / Real.log (2 * x) : ℝ) : ℂ) else 0) := by
  obtain ⟨C_p, hCpPos, hPrimeSW⟩ := siegelWalfiszSubinterval_prime hGRH hε

  have hThresh : ∀ A : ℝ, ∃ N₀ : ℝ, 3 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → 12 * Real.sqrt N * (Real.log (2 * N) + 2) ≤ N / (Real.log N) ^ (max A 1) := by
    intro A
    let E : ℝ := max A 1 + 2
    have ho := (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 / 60 by positivity)
    have hEv : ∀ᶠ N : ℝ in atTop,
        12 * Real.sqrt N * (Real.log (2 * N) + 2) ≤ N / (Real.log N) ^ (max A 1) := by
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with N hN hN16
      have hlogPos : 0 < Real.log N := Real.log_pos (by linarith)
      have hlogGe2 : 2 ≤ Real.log N := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hN16
        have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
        linarith [Real.log_two_gt_d9]
      have hLog2N : Real.log (2 * N) + 2 ≤ 5 * Real.log N := by
        have h1 : Real.log (2 * N) ≤ 2 * Real.log N :=
          (Real.log_le_log (by linarith) (by nlinarith only [hN16] : 2 * N ≤ N ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
        linarith only [h1, hlogGe2]
      have hBound : (Real.log N) ^ E ≤ (1 / 60) * N ^ ((1 : ℝ) / 2) := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le E),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ N) _)] using hN
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
      have hProd : (Real.log (2 * N) + 2) * (Real.log N) ^ (max A 1) ≤ 5 * (Real.log N) ^ E := by
        have hPow : Real.log N * (Real.log N) ^ (max A 1) ≤ (Real.log N) ^ E := by
          calc
            Real.log N * (Real.log N) ^ (max A 1)
                = (Real.log N) ^ (1 : ℝ) * (Real.log N) ^ (max A 1) := by rw [Real.rpow_one]
            _ = (Real.log N) ^ (1 + max A 1) := (Real.rpow_add hlogPos _ _).symm
            _ ≤ (Real.log N) ^ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [E]; linarith)
        calc
          (Real.log (2 * N) + 2) * (Real.log N) ^ (max A 1)
              ≤ (5 * Real.log N) * (Real.log N) ^ (max A 1) :=
            mul_le_mul_of_nonneg_right hLog2N (by positivity)
          _ = 5 * (Real.log N * (Real.log N) ^ (max A 1)) := by ring
          _ ≤ 5 * (Real.log N) ^ E := mul_le_mul_of_nonneg_left hPow (by norm_num)
      calc
        12 * Real.sqrt N * (Real.log (2 * N) + 2) * (Real.log N) ^ (max A 1)
            = 12 * Real.sqrt N * ((Real.log (2 * N) + 2) * (Real.log N) ^ (max A 1)) := by ring
        _ ≤ 12 * Real.sqrt N * (5 * (Real.log N) ^ E) := mul_le_mul_of_nonneg_left hProd (by positivity)
        _ = 60 * Real.sqrt N * (Real.log N) ^ E := by ring
        _ ≤ 60 * Real.sqrt N * ((1 / 60) * N ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hBound (by positivity)
        _ = Real.sqrt N * Real.sqrt N := by rw [← Real.sqrt_eq_rpow]; ring
        _ = N := Real.mul_self_sqrt (by linarith)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEv
    exact ⟨max 3 N₁, le_max_left _ _, fun N hN => hN₁ N ((le_max_right _ _).trans hN)⟩
  obtain ⟨N₀, hN₀3, hN₀Spec⟩ : ∃ N₀ : ℝ → ℝ, (∀ A, 3 ≤ N₀ A) ∧
      ∀ A N, N₀ A ≤ N → 12 * Real.sqrt N * (Real.log (2 * N) + 2) ≤ N / (Real.log N) ^ (max A 1) :=
    ⟨fun A => (hThresh A).choose, fun A => (hThresh A).choose_spec.1, fun A => (hThresh A).choose_spec.2⟩
  let C_SW : ℝ → ℝ := fun A => 4 * C_p A + max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1)
  have hCSWpos : ∀ A, 0 < C_SW A := fun A => by
    have h1 := hCpPos A
    have h2 : (1 : ℝ) ≤ max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) := le_max_left _ _
    dsimp [C_SW]; linarith
  refine ⟨C_SW, hCSWpos, ?_⟩
  intro x N hx16 hN3 hNxEps hN2x A hA1 L' U' hL' hU' d q hd1 hq1 b hcop
  have hlog2xPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlog4xLe : Real.log (4 * x) ≤ 2 * Real.log (2 * x) :=
    (Real.log_le_log (by linarith) (by nlinarith only [hx16] : 4 * x ≤ (2 * x) ^ 2)).trans_eq
      (by rw [Real.log_pow]; ring)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hmaxA : max A 1 = A := max_eq_left hA1.le

  let S_all := (Finset.Icc L' U').filter (fun n => Nat.Coprime n d)
  let S_pr := S_all.filter Nat.Prime
  let S_pp := S_all.filter (fun n => ¬ n.Prime)
  let f : ℕ → ℂ := fun n =>
    (if IsRoughGt (z0Param x) n then ((ArithmeticFunction.vonMangoldt n / Real.log (2 * x) : ℝ) : ℂ) else 0) *
      apWeightC b q n
  have hSplitSum : (∑ n ∈ S_all, f n) = (∑ n ∈ S_pr, f n) + (∑ n ∈ S_pp, f n) :=
    (Finset.sum_filter_add_sum_filter_not S_all Nat.Prime f).symm

  have hPrBound : ‖∑ n ∈ S_pr, f n‖ ≤ 4 * C_p A * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by
    have hEqPr : (∑ n ∈ S_pr, f n) =
        ∑ n ∈ Finset.Icc L' U', ((Real.log (n : ℝ) / Real.log (2 * x) : ℝ) : ℂ) *
          (if Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ) then apWeightC b q n else 0) := by
      dsimp [S_pr, S_all]
      rw [Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn3 : 3 ≤ n := by have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3; have := (Finset.mem_Icc.mp hn).1; omega
      by_cases hcp : Nat.Coprime n d ∧ n.Prime
      · have hRoughIff : IsRoughGt (z0Param x) n ↔ z0Param x < (n : ℝ) := by
          constructor
          · intro h; exact h n hcp.2 dvd_rfl
          · intro h r hr hrd; rw [(Nat.prime_dvd_prime_iff_eq hr hcp.2).mp hrd]; exact h
        dsimp [f]
        by_cases hgt : z0Param x < (n : ℝ)
        · have hr : IsRoughGt (z0Param x) n := hRoughIff.mpr hgt
          have hAll3 : Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ) := ⟨hcp.1, hcp.2, hgt⟩
          simp only [eq_true hcp, eq_true hr, eq_true hAll3, ↓reduceIte,
            ArithmeticFunction.vonMangoldt_apply_prime hcp.2]
        · have hr : ¬ IsRoughGt (z0Param x) n := fun h => hgt (hRoughIff.mp h)
          have hNotAll3 : ¬ (Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ)) := fun h => hgt h.2.2
          simp only [eq_true hcp, eq_false hr, eq_false hNotAll3, ↓reduceIte, zero_mul, mul_zero]
      · simp only [hcp, ↓reduceIte]
        have hNot : ¬ (Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ)) := fun h => hcp ⟨h.1, h.2.1⟩
        simp only [hNot, ↓reduceIte, mul_zero]
    rw [hEqPr]
    have hSWp := hPrimeSW x N hx16 hN3 hNxEps hN2x
    let B_pr : ℝ := C_p A * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A
    have hBprNn : 0 ≤ B_pr := div_nonneg (mul_nonneg (mul_nonneg (hCpPos A).le (by linarith)) (by positivity))
      (Real.rpow_nonneg hlogNpos.le A)
    have hAbel := abel_sum_increasing_norm_le ({()} : Finset Unit) (L := L') (U := U') (B := B_pr)
      (c := fun n => Real.log (n : ℝ) / Real.log (2 * x))
      (g := fun _ n => if Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ) then apWeightC b q n else 0)
      hBprNn
      (fun n hn => by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3; have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega)
        exact div_nonneg (Real.log_nonneg hn1) hlog2xPos.le)
      (fun v hv => by
        have hv1 : (1 : ℝ) ≤ (v : ℝ) := by
          have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3; have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 1 ≤ v by omega)
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by push_cast; linarith)) hlog2xPos.le)
      (fun v hv => by
        rw [Finset.sum_singleton]
        have hEqV :
            (∑ n ∈ Finset.Icc L' v, if Nat.Coprime n d ∧ n.Prime ∧ z0Param x < (n : ℝ) then apWeightC b q n else 0) =
            ∑ n ∈ (Finset.Icc L' v).filter (fun n => Nat.Coprime n d),
              (if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0) * apWeightC b q n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h1 : Nat.Coprime n d <;> by_cases h2 : n.Prime ∧ z0Param x < (n : ℝ) <;>
            simp [h1, h2]
        rw [hEqV]
        exact hSWp A hA1 L' v hL' ((Finset.mem_Icc.mp hv).2.trans hU') d q hd1 hq1 b hcop)
    rw [Finset.sum_singleton] at hAbel
    refine hAbel.trans ?_
    by_cases hLU : L' ≤ U'
    · simp only [hLU, ↓reduceIte]
      have hU4x : (U' : ℝ) ≤ 4 * x := ((Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith))).trans (by linarith)
      have hUpos : (0 : ℝ) < (U' : ℝ) := by
        have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3; exact_mod_cast (show 0 < U' by omega)
      have hcU : Real.log (U' : ℝ) / Real.log (2 * x) ≤ 2 := by
        rw [div_le_iff₀ hlog2xPos]
        exact (Real.log_le_log hUpos hU4x).trans hlog4xLe
      calc
        2 * (Real.log (U' : ℝ) / Real.log (2 * x)) * B_pr ≤ (2 * 2) * B_pr :=
          mul_le_mul_of_nonneg_right (by linarith) hBprNn
        _ = 4 * C_p A * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by dsimp [B_pr]; ring
    · simp only [hLU, ↓reduceIte, zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hCpPos A).le) (by linarith)) (by positivity))
        (Real.rpow_nonneg hlogNpos.le A)

  have hPpBound : ‖∑ n ∈ S_pp, f n‖ ≤
      max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by
    have hAp2 : ∀ n, ‖apWeightC b q n‖ ≤ 2 := fun n => by
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h1 := norm_apWeightC_le b q n
      have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hFbd : ∀ n ∈ S_pp, ‖f n‖ ≤ if ArithmeticFunction.vonMangoldt n ≠ 0 then (4 : ℝ) else 0 := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hn4x : (n : ℝ) ≤ 4 * x :=
        ((Nat.cast_le.mpr (hnI.2.trans hU')).trans (Nat.floor_le (by linarith))).trans (by linarith)
      by_cases hLam : ArithmeticFunction.vonMangoldt n ≠ 0
      · simp only [eq_true hLam, ↓reduceIte]
        dsimp [f]; rw [norm_mul]
        have h1 : ‖if IsRoughGt (z0Param x) n then
              ((ArithmeticFunction.vonMangoldt n / Real.log (2 * x) : ℝ) : ℂ) else 0‖ ≤ 2 := by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog2xPos.le),
              div_le_iff₀ hlog2xPos]
            have hle1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            have hnPos : (0 : ℝ) < (n : ℝ) := by
              have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3; exact_mod_cast (show 0 < n by omega)
            exact hle1.trans ((Real.log_le_log hnPos hn4x).trans hlog4xLe)
          · simp
        calc _ ≤ 2 * 2 := mul_le_mul h1 (hAp2 n) (norm_nonneg _) (by norm_num)
          _ = 4 := by norm_num
      · push Not at hLam
        simp only [eq_false (not_not.mpr hLam), ↓reduceIte]
        dsimp [f]; simp [hLam]
    have hDivPowGe1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) :=
      Real.one_le_rpow hdiv1 (by norm_num)
    by_cases hNbig : N₀ A ≤ N
    · let M := ⌊2 * N⌋₊
      have hSubPP : S_pp.filter (fun n : ℕ => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
          (Finset.Icc 1 M).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) := by
        intro n hn
        obtain ⟨hnPP, hLam⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnAll, hNotPr⟩ := Finset.mem_filter.mp hnPP
        obtain ⟨hnI, _⟩ := Finset.mem_filter.mp hnAll
        have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, (Finset.mem_Icc.mp hnI).2.trans hU'⟩,
          hNotPr, hLam⟩
      have hCardPP : ((S_pp.filter (fun n : ℕ => ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
          3 * Real.sqrt N * (Real.log (2 * N) + 2) := by
        have h1 : ((S_pp.filter (fun n : ℕ => ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
            (Nat.sqrt M : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hSubPP).trans (card_nonprime_prime_powers_Icc_le M)
        have hMle : (M : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
        have hSqrtM : (Nat.sqrt M : ℝ) ≤ (3 / 2) * Real.sqrt N := by
          have hsq : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le M)
          have h2le : Real.sqrt (2 * N) ≤ (3 / 2) * Real.sqrt N := by
            rw [Real.sqrt_mul (by norm_num)]
            have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg N)
          exact hsq.trans ((Real.sqrt_le_sqrt hMle).trans h2le)
        have hLogM : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * N) + 2) := by
          by_cases hM0 : M = 0
          · simp [hM0]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)]
          · have h2pow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hM0
            have hL1 := Real.log_le_log (by positivity) (h2pow.trans hMle)
            rw [Real.log_pow] at hL1
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hle : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (2 * N) := by
              nlinarith only [hL1, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
            push_cast; linarith only [hle]
        calc
          ((S_pp.filter (fun n : ℕ => ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ)
              ≤ (Nat.sqrt M : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := h1
          _ ≤ ((3 / 2) * Real.sqrt N) * (2 * (Real.log (2 * N) + 2)) :=
            mul_le_mul hSqrtM hLogM (Nat.cast_nonneg _) (by positivity)
          _ = 3 * Real.sqrt N * (Real.log (2 * N) + 2) := by ring
      have hNormPP : ‖∑ n ∈ S_pp, f n‖ ≤ 12 * Real.sqrt N * (Real.log (2 * N) + 2) := by
        calc
          ‖∑ n ∈ S_pp, f n‖ ≤ ∑ n ∈ S_pp, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ S_pp, (if ArithmeticFunction.vonMangoldt n ≠ 0 then (4 : ℝ) else 0) :=
            Finset.sum_le_sum hFbd
          _ = ((S_pp.filter (fun n : ℕ => ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) * 4 := by
            rw [← Finset.sum_filter]; simp
          _ ≤ (3 * Real.sqrt N * (Real.log (2 * N) + 2)) * 4 :=
            mul_le_mul_of_nonneg_right hCardPP (by norm_num)
          _ = 12 * Real.sqrt N * (Real.log (2 * N) + 2) := by ring
      have hSpec := hN₀Spec A N hNbig
      rw [hmaxA] at hSpec
      calc
        ‖∑ n ∈ S_pp, f n‖ ≤ N / (Real.log N) ^ A := hNormPP.trans hSpec
        _ = 1 * N * 1 / (Real.log N) ^ A := by ring
        _ ≤ max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hDivPowGe1 zero_le_one
              (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith)))
            (Real.rpow_nonneg hlogNpos.le A)
    · have hNlt : N < N₀ A := lt_of_not_ge hNbig
      have hSubIcc : S_pp ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hfl : 3 ≤ ⌊N⌋₊ := Nat.le_floor hN3
        exact Finset.mem_Icc.mpr ⟨by omega, hnI.2.trans hU'⟩
      have hCardLe : (S_pp.card : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSubIcc).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
      have hTriv : ‖∑ n ∈ S_pp, f n‖ ≤ 8 * N := by
        calc
          ‖∑ n ∈ S_pp, f n‖ ≤ ∑ n ∈ S_pp, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ S_pp, (4 : ℝ) := Finset.sum_le_sum fun n hn =>
            (hFbd n hn).trans (by split_ifs <;> norm_num)
          _ = (S_pp.card : ℝ) * 4 := by simp
          _ ≤ (2 * N) * 4 := mul_le_mul_of_nonneg_right hCardLe (by norm_num)
          _ = 8 * N := by ring
      have hLogPow : (Real.log N) ^ A ≤ (Real.log (N₀ A)) ^ A :=
        Real.rpow_le_rpow hlogNpos.le (Real.log_le_log (by linarith) hNlt.le) (by linarith)
      have hMaxGe : 8 * (Real.log (N₀ A)) ^ A ≤ max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) := by
        rw [hmaxA]; linarith [le_max_right (1 : ℝ) (8 * (Real.log (N₀ A)) ^ A + 1)]
      refine hTriv.trans ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogNpos A)]
      calc
        8 * N * (Real.log N) ^ A ≤ 8 * N * (Real.log (N₀ A)) ^ A :=
          mul_le_mul_of_nonneg_left hLogPow (by linarith)
        _ = (8 * (Real.log (N₀ A)) ^ A) * N * 1 := by ring
        _ ≤ max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hMaxGe (by linarith)) hDivPowGe1 zero_le_one
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith))
  calc
    ‖∑ n ∈ S_all, f n‖ = ‖(∑ n ∈ S_pr, f n) + (∑ n ∈ S_pp, f n)‖ := by rw [hSplitSum]
    _ ≤ ‖∑ n ∈ S_pr, f n‖ + ‖∑ n ∈ S_pp, f n‖ := norm_add_le _ _
    _ ≤ 4 * C_p A * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A +
        max 1 (8 * (Real.log (N₀ A)) ^ (max A 1) + 1) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := add_le_add hPrBound hPpBound

    _ = C_SW A * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by dsimp [C_SW]; ring





lemma isRoughGt_mul_iff {z : ℝ} {a b : ℕ} :
    IsRoughGt z (a * b) ↔ IsRoughGt z a ∧ IsRoughGt z b := by
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (hpa.trans (dvd_mul_right a b)),
           fun p hp hpb => h p hp (hpb.trans (dvd_mul_left b a))⟩
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases hp.dvd_mul.mp hpab with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb



theorem rough_vaughan_identity (z : ℝ) (U V n : ℕ) (hVn : V < n) :
    (if IsRoughGt z n then ArithmeticFunction.vonMangoldt n else 0) =
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
        (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
          (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) -
      (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
          (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) +
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
            (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega

  let μU : ArithmeticFunction ℝ := moebiusTrunc U
  let μGt : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ) - μU
  let ΛV : ArithmeticFunction ℝ := ⟨fun k => if k ≤ V then ArithmeticFunction.vonMangoldt k else 0, by simp⟩
  let ΛGt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt - ΛV
  have hRing : ΛGt =
      μU * ArithmeticFunction.log - μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    have h1 : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
      rw [mul_comm]; exact ArithmeticFunction.coe_zeta_mul_coe_moebius
    have h2 : ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
      ArithmeticFunction.vonMangoldt_mul_zeta
    calc
      ΛGt = 1 * ΛGt := (one_mul _).symm
      _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * ΛGt := by rw [h1]
      _ = (μU + μGt) * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by dsimp [μGt]; ring
      _ = μU * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
            μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
            μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by dsimp [ΛGt]; ring
      _ = _ := by rw [h2]
  have hAtN := congrArg (fun f : ArithmeticFunction ℝ => f n) hRing
  have hLHS : ΛGt n = ArithmeticFunction.vonMangoldt n := by
    change ArithmeticFunction.vonMangoldt n - (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) = _
    have : ¬ n ≤ V := by omega
    simp only [this, ↓reduceIte, sub_zero]

  have hAntidiag : ∀ (f g : ArithmeticFunction ℝ),
      (f * g) n = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), f d * g (n / d) := by
    intro f g
    rw [ArithmeticFunction.mul_apply]
    have hMap : n.divisorsAntidiagonal = ((Finset.Icc 1 n).filter (fun d => d ∣ n)).image (fun d => (d, n / d)) := by
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hab, _⟩
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
        have haLe : a ≤ n := Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩
        exact ⟨a, ⟨⟨ha1, haLe⟩, ⟨b, hab.symm⟩⟩, Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
      · rintro ⟨d, ⟨⟨hd1, _⟩, hdn⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Nat.mul_div_cancel' hdn, hn0⟩
    rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
  have hT1 : (μU * ArithmeticFunction.log) n =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [hAntidiag]
    have hEq : (∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), μU d * ArithmeticFunction.log (n / d)) =
        ∑ d ∈ (Finset.Icc 1 (min n U)).filter (fun d => d ∣ n),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
      have hSub1 : (Finset.Icc 1 (min n U)).filter (fun d => d ∣ n) ⊆ (Finset.Icc 1 n).filter (fun d => d ∣ n) := fun d hd => by
        obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans (min_le_left _ _)⟩, hdn⟩
      rw [← Finset.sum_subset hSub1 (fun d hd hdNot => by
        obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
        have hdGt : ¬ d ≤ U := fun h => hdNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_min (Finset.mem_Icc.mp hI).2 h⟩, hdn⟩)
        simp only [μU, moebiusTrunc, ArithmeticFunction.coe_mk, hdGt, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2.trans (min_le_right _ _)
      simp only [μU, moebiusTrunc, ArithmeticFunction.coe_mk, hdU, ↓reduceIte, ArithmeticFunction.log_apply]
    rw [hEq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, Nat.le_of_dvd (by omega) h4, h3⟩, h4⟩
  have hT2 : (μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d)) := by
    rw [hAntidiag]
    have hZeta : ∀ r ∈ (Finset.Icc 1 n).filter (fun r => r ∣ n),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / r)) = 1 := fun r hr => by
      have hrn := (Finset.mem_filter.mp hr).2
      have hpos : n / r ≠ 0 := fun h0 => by have := Nat.mul_div_cancel' hrn; rw [h0, mul_zero] at this; omega
      simp [ArithmeticFunction.zeta_apply, hpos]
    have hInner : ∀ r : ℕ, 1 ≤ r →
        (μU * ΛV) r =
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d) := by
      intro r hr1
      rw [ArithmeticFunction.mul_apply]
      have hMap : r.divisorsAntidiagonal = ((Finset.Icc 1 r).filter (fun d => d ∣ r)).image (fun d => (d, r / d)) := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hab, _⟩
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
          exact ⟨a, ⟨⟨ha1, Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩⟩, ⟨b, hab.symm⟩⟩,
            Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
        · rintro ⟨d, ⟨⟨hd1, _⟩, hdr⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨Nat.mul_div_cancel' hdr, by omega⟩
      rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hSub2 : (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V) ⊆ (Finset.Icc 1 r).filter (fun d => d ∣ r) := fun d hd => by
        obtain ⟨hI, hdr, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_of_dvd (by omega) hdr⟩, hdr⟩
      rw [← Finset.sum_subset hSub2 (fun d hd hdNot => by
        obtain ⟨hI, hdr⟩ := Finset.mem_filter.mp hd
        by_cases hBoth : d ≤ U ∧ r / d ≤ V
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hBoth.1⟩, hdr, hBoth.2⟩) hdNot
        · simp only [μU, moebiusTrunc, ΛV, ArithmeticFunction.coe_mk]
          by_cases hdU : d ≤ U
          · have hNotV : ¬ r / d ≤ V := fun h => hBoth ⟨hdU, h⟩
            simp only [hdU, hNotV, ↓reduceIte, mul_zero]
          · simp only [hdU, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hI, _, hrdV⟩ := Finset.mem_filter.mp hd
      simp only [μU, moebiusTrunc, ΛV, ArithmeticFunction.coe_mk, (Finset.mem_Icc.mp hI).2, hrdV, ↓reduceIte]
    have hVanish : ∀ r : ℕ, 1 ≤ r → U * V < r → (μU * ΛV) r = 0 := fun r hr1 hGt => by
      rw [hInner r hr1]
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      obtain ⟨hI, hdr, hrdV⟩ := Finset.mem_filter.mp hd
      have h1 : d * (r / d) ≤ U * V := Nat.mul_le_mul (Finset.mem_Icc.mp hI).2 hrdV
      rw [Nat.mul_div_cancel' hdr] at h1; omega
    have hSub : (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n) ⊆ (Finset.Icc 1 n).filter (fun r => r ∣ n) := fun r hr => by
      obtain ⟨hI, hrn⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_of_dvd (by omega) hrn⟩, hrn⟩
    rw [← Finset.sum_subset hSub (fun r hr hrNot => by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hrGt : U * V < r := by
        by_contra hle; push Not at hle
        exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hle⟩, (Finset.mem_filter.mp hr).2⟩)
      rw [hVanish r hr1 hrGt, zero_mul])]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hZeta r (hSub hr), mul_one, hInner r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1]
  have hT3 : (μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [mul_assoc, hAntidiag]
    have hμGt : ∀ d : ℕ, μGt d = if U < d then (ArithmeticFunction.moebius d : ℝ) else 0 := fun d => by
      change (ArithmeticFunction.moebius d : ℝ) - (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      by_cases h : d ≤ U
      · have hnot : ¬ U < d := by omega
        simp only [h, hnot, ↓reduceIte, sub_self]
      · have hgt : U < d := by omega
        simp only [h, hgt, ↓reduceIte, sub_zero]
    have hΛGt : ∀ k : ℕ, ΛGt k = if V < k then ArithmeticFunction.vonMangoldt k else 0 := fun k => by
      change ArithmeticFunction.vonMangoldt k - (if k ≤ V then ArithmeticFunction.vonMangoldt k else 0) = _
      by_cases h : k ≤ V
      · have hnot : ¬ V < k := by omega
        simp only [h, hnot, ↓reduceIte, sub_self]
      · have hgt : V < k := by omega
        simp only [h, hgt, ↓reduceIte, sub_zero]
    have hInner : ∀ m : ℕ, 1 ≤ m →
        (ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m =
        ∑ k ∈ (Finset.Icc (V + 1) m).filter (fun k => k ∣ m), ArithmeticFunction.vonMangoldt k := by
      intro m hm1
      rw [ArithmeticFunction.mul_apply]
      have hMap : m.divisorsAntidiagonal = ((Finset.Icc 1 m).filter (fun k => k ∣ m)).image (fun k => (k, m / k)) := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hab, _⟩
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
          exact ⟨a, ⟨⟨ha1, Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩⟩, ⟨b, hab.symm⟩⟩,
            Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
        · rintro ⟨k, ⟨⟨hk1, _⟩, hkm⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨Nat.mul_div_cancel' hkm, by omega⟩
      rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hSub3 : (Finset.Icc (V + 1) m).filter (fun k => k ∣ m) ⊆ (Finset.Icc 1 m).filter (fun k => k ∣ m) := fun k hk => by
        obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hkm⟩
      rw [← Finset.sum_subset hSub3 (fun k hk hkNot => by
        obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
        have hkNotGt : ¬ V < k := fun h => hkNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩, hkm⟩)
        rw [hΛGt k]; simp only [hkNotGt, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
      have hmk0 : m / k ≠ 0 := fun h0 => by have := Nat.mul_div_cancel' hkm; rw [h0, mul_zero] at this; omega
      have hkGt : V < k := by have := (Finset.mem_Icc.mp hI).1; omega
      rw [hΛGt k]; simp [hkGt, ArithmeticFunction.zeta_apply, hmk0]
    have hSub : (Finset.Icc (U + 1) n).filter (fun d => d ∣ n) ⊆ (Finset.Icc 1 n).filter (fun d => d ∣ n) := fun d hd => by
      obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hdn⟩
    rw [← Finset.sum_subset hSub (fun d hd hdNot => by
      obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
      have hdNotGt : ¬ U < d := fun h => hdNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩, hdn⟩)
      rw [hμGt d]; simp only [hdNotGt, ↓reduceIte, zero_mul])]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
    have hdGt : U < d := by have := (Finset.mem_Icc.mp hI).1; omega
    have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 => by have := Nat.mul_div_cancel' hdn; rw [h0, mul_zero] at this; omega
    rw [hμGt d]; simp only [hdGt, ↓reduceIte, hInner (n / d) hnd1, Finset.mul_sum]
  have hBase : ArithmeticFunction.vonMangoldt n =
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d)) +
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k) := by
    have hEval : ΛGt n =
        (μU * ArithmeticFunction.log) n - (μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
        (μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := hAtN
    rwa [hLHS, hT1, hT2, hT3] at hEval

  by_cases hRn : IsRoughGt z n
  · simp only [hRn, ↓reduceIte]
    have hDvdR : ∀ m : ℕ, m ∣ n → IsRoughGt z m := fun m hmn p hp hpm => hRn p hp (hpm.trans hmn)
    have hR1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) =
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d hd => by
        have hdn := (Finset.mem_filter.mp hd).2
        simp only [hDvdR d hdn, hDvdR (n / d) (Nat.div_dvd_of_dvd hdn), ↓reduceIte]
    have hR2 : (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
            (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) =
        ∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d) :=
      Finset.sum_congr rfl fun r hr => by
        have hrn := (Finset.mem_filter.mp hr).2
        simp only [hDvdR (n / r) (Nat.div_dvd_of_dvd hrn), ↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr := (Finset.mem_filter.mp hd).2.1
        simp only [hDvdR d (hdr.trans hrn), hDvdR (r / d) ((Nat.div_dvd_of_dvd hdr).trans hrn), ↓reduceIte]
    have hR3 : (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
              (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) =
        ∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k :=
      Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun k hk => by
        have hdn := (Finset.mem_filter.mp hd).2
        have hknd := (Finset.mem_filter.mp hk).2
        have hndDvd : n / d ∣ n := Nat.div_dvd_of_dvd hdn
        simp only [hDvdR d hdn, hDvdR k (hknd.trans hndDvd),
          hDvdR ((n / d) / k) ((Nat.div_dvd_of_dvd hknd).trans hndDvd), ↓reduceIte, mul_one]
    rw [hR1, hR2, hR3]; exact hBase
  · simp only [hRn, ↓reduceIte]
    have hZ1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hdn := (Finset.mem_filter.mp hd).2
        by_cases h1 : IsRoughGt z d
        · have h2 : ¬ IsRoughGt z (n / d) := fun h =>
            hRn (Nat.mul_div_cancel' hdn ▸ isRoughGt_mul_iff.mpr ⟨h1, h⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    have hZ2 : (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
            (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hrn := (Finset.mem_filter.mp hr).2
        by_cases hnr : IsRoughGt z (n / r)
        · have hNotR : ¬ IsRoughGt z r := fun h =>
            hRn (Nat.mul_div_cancel' hrn ▸ isRoughGt_mul_iff.mpr ⟨h, hnr⟩)
          have hIn0 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
              (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
                (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) = 0 :=
            Finset.sum_eq_zero fun d hd => by
              have hdr := (Finset.mem_filter.mp hd).2.1
              by_cases h1 : IsRoughGt z d
              · have h2 : ¬ IsRoughGt z (r / d) := fun h =>
                  hNotR (Nat.mul_div_cancel' hdr ▸ isRoughGt_mul_iff.mpr ⟨h1, h⟩)
                simp only [h1, h2, ↓reduceIte, mul_zero]
              · simp only [h1, ↓reduceIte, zero_mul]
          rw [hIn0, zero_mul]
        · simp only [hnr, ↓reduceIte, mul_zero]
    have hZ3 : (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
              (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => by
        have hdn := (Finset.mem_filter.mp hd).2
        have hknd := (Finset.mem_filter.mp hk).2
        by_cases h1 : IsRoughGt z d
        · by_cases h2 : IsRoughGt z k
          · have h3 : ¬ IsRoughGt z ((n / d) / k) := fun h => by
              have hnd : IsRoughGt z (n / d) := Nat.mul_div_cancel' hknd ▸ isRoughGt_mul_iff.mpr ⟨h2, h⟩
              exact hRn (Nat.mul_div_cancel' hdn ▸ isRoughGt_mul_iff.mpr ⟨h1, hnd⟩)
            simp only [h1, h2, h3, ↓reduceIte, mul_zero]
          · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
        · simp only [h1, ↓reduceIte, zero_mul]
    rw [hZ1, hZ2, hZ3]; ring




private lemma card_three_tuple_fiber_le {I₁ I₂ I₃ : Finset ℕ} {r : ℕ} (hr1 : 1 ≤ r) :
    (((I₁ ×ˢ I₂) ×ˢ I₃).filter (fun t => t.1.1 * t.1.2 * t.2 = r)).card ≤ r.divisors.card ^ 2 := by
  let S := ((I₁ ×ˢ I₂) ×ˢ I₃).filter (fun t => t.1.1 * t.1.2 * t.2 = r)
  let φ : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun t => (t.1.1, t.1.2)
  have hInj : Set.InjOn φ (S : Set _) := by
    rintro ⟨⟨k₁, m₁⟩, ℓ₁⟩ h1 ⟨⟨k₂, m₂⟩, ℓ₂⟩ h2 heq
    dsimp only [φ] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hp1 : k₁ * m₁ * ℓ₁ = r := (Finset.mem_filter.mp h1).2
    have hp2 : k₁ * m₁ * ℓ₂ = r := (Finset.mem_filter.mp h2).2
    have hpos : 0 < k₁ * m₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp1; omega
    have hℓ : ℓ₁ = ℓ₂ := Nat.eq_of_mul_eq_mul_left hpos (hp1.trans hp2.symm)
    subst hℓ; rfl
  have hSub : S.image φ ⊆ r.divisors ×ˢ r.divisors := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hp : t.1.1 * t.1.2 * t.2 = r := (Finset.mem_filter.mp ht).2
    have hr0 : r ≠ 0 := by omega
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨t.1.2 * t.2, by rw [← hp]; ring⟩, hr0⟩,
       Nat.mem_divisors.mpr ⟨⟨t.1.1 * t.2, by rw [← hp]; ring⟩, hr0⟩⟩
  calc
    S.card = (S.image φ).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (r.divisors ×ˢ r.divisors).card := Finset.card_le_card hSub
    _ = r.divisors.card ^ 2 := by rw [Finset.card_product, sq]



private lemma lemmaTripleSmooth_bad_body_le
    {a : ℤ} {A c₂ C_phi x Q M_a logFac : ℝ} {k₀ B_e X badCard : ℕ}
    (_hA : 0 < A) (hc2pos : 0 < c₂) (hCphiPos : 0 < C_phi)
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q) (hQleX : Q ≤ x)
    (hX3 : 3 ≤ X) (hXleR : (X : ℝ) ≤ 8 * c₂ * x)
    (hMaDef : M_a = max (8 * c₂ + (a.natAbs : ℝ) + 1) 1)
    (hLogFacDef : logFac = Real.log (2 * M_a) + 3)
    (hBe : B_e = 2 ^ (8 * k₀ + 4) + 2 ^ 4 + 10)
    (hZpow : (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) ≤ z0Param x)
    (hBadCard : (badCard : ℝ) ≤ 16 * c₂ * x / z0Param x)
    (hPhi : ∀ Q' : ℝ, 1 ≤ Q' →
      (∑ q ∈ dyadicIoc Q', ((q.divisors.card : ℝ) ^ 0) / (Nat.totient q : ℝ)) ≤
        C_phi * (Real.log (max Q' 3)) ^ (2 ^ 0 + 1)) :
    Real.sqrt (badCard : ℝ) *
      (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (2 * k₀) + 2 * 2)))) *
       Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
         ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1))))) +
       (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) *
         Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (2 * k₀) + 2)))) ≤
    (Real.sqrt (16 * c₂) *
      (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
       C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))))) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hMa1 : 1 ≤ M_a := hMaDef ▸ le_max_right _ _
  have hlogFacPos : 0 < logFac := by
    have : 0 ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    rw [hLogFacDef]; linarith only [this]
  let Y : ℕ := X + a.natAbs + 1
  have hY1 : 1 ≤ Y := by dsimp [Y]; omega
  have hYle : (Y : ℝ) ≤ M_a * x := by
    dsimp [Y]; push_cast
    have h1 : 8 * c₂ + (a.natAbs : ℝ) + 1 ≤ M_a := hMaDef ▸ le_max_left _ _
    have h2 : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) * x := by
      have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by positivity
      nlinarith only [hnn, hx16]
    nlinarith only [hXleR, h1, h2, hxPos]
  have hLogX : Real.log (X : ℝ) + 1 ≤ logFac * Real.log x := by
    have h8le : 8 * c₂ ≤ M_a := by
      have h1 : 8 * c₂ + (a.natAbs : ℝ) + 1 ≤ M_a := hMaDef ▸ le_max_left _ _
      linarith only [h1, Nat.cast_nonneg (α := ℝ) a.natAbs]
    have h1 : (X : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hXleR, h8le, hMa1, hxPos]
    have h2 : Real.log (X : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
      rw [← Real.log_mul (by positivity) hxPos.ne']
      exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) h1
    have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    rw [hLogFacDef]; nlinarith only [h2, h3, hlogGe2]
  have hLogXnn : 0 ≤ Real.log (X : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)); linarith
  have hLogY : Real.log (Y : ℝ) + 1 ≤ logFac * Real.log x := by
    have h1 : (Y : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hYle, hMa1, hxPos]
    have h2 : Real.log (Y : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
      rw [← Real.log_mul (by positivity) hxPos.ne']
      exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h1
    have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    rw [hLogFacDef]; nlinarith only [h2, h3, hlogGe2]
  have hLogYnn : 0 ≤ Real.log (Y : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1); linarith
  have hDivX : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
      (8 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := fun k => by
    calc
      _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k (by omega)
      _ ≤ (8 * c₂ * x) * (logFac * Real.log x) ^ (2 ^ k) :=
        mul_le_mul hXleR (pow_le_pow_left₀ hLogXnn hLogX _) (by positivity) (by positivity)
      _ = (8 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := by rw [mul_pow]; ring
  have hDivShift4 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1)))) ≤
      (2 * M_a * logFac ^ (2 ^ 4)) * x * (Real.log x) ^ (2 ^ 4) := by
    rw [show 4 * (0 + 1) = 4 by norm_num]
    let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    have hSplitS := (Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => a < (n : ℤ))
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)).symm
    have hSide : ∀ T : Finset ℕ, T ⊆ S →
        Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
        (∑ n ∈ T, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ≤
        ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 4) := by
      intro T hTsub hInj
      have hImg : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
        intro m hm
        obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hTsub hnT)
        exact Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hnI).2; dsimp [Y]; omega⟩
      rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 4))
        (fun u hu v hv h => hInj hu hv h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 4)
    have hP' := hSide (S.filter (fun n : ℕ => a < (n : ℤ))) (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
      dsimp only at heq; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    have hN' := hSide (S.filter (fun n : ℕ => ¬ a < (n : ℤ))) (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
      dsimp only at heq
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
    have h2to1 : (∑ n ∈ S, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ≤
        2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 4) := by linarith only [hSplitS, hP', hN']
    calc
      _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 4)) :=
        h2to1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 4 hY1) (by norm_num))
      _ ≤ 2 * ((M_a * x) * (logFac * Real.log x) ^ (2 ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY _) (by positivity) (by positivity)) (by norm_num)
      _ = (2 * M_a * logFac ^ (2 ^ 4)) * x * (Real.log x) ^ (2 ^ 4) := by rw [mul_pow]; ring
  have hRtPow : ∀ d : ℕ, Real.sqrt ((Real.log x) ^ d) ≤ (Real.log x) ^ d := fun d =>
    Real.sqrt_le_iff.mpr ⟨by positivity, by have h : (1 : ℝ) ≤ (Real.log x) ^ d := one_le_pow₀ (by linarith only [hlogGe2]); nlinarith only [h]⟩
  have hF1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (2 * k₀) + 2 * 2)))) ≤
      Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) * Real.sqrt (Real.sqrt x) *
        (Real.log x) ^ (2 ^ (8 * k₀ + 4)) := by
    rw [show 4 * (2 * k₀) + 2 * 2 = 8 * k₀ + 4 by omega]
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivX (8 * k₀ + 4)))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
  have hF2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1))))) ≤
      Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ 4) := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDivShift4)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
  have hF12 :
      Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (2 * k₀) + 2 * 2)))) *
      Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1))))) ≤
      (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) * Real.sqrt x * (Real.log x) ^ B_e := by
    have hPowB : (Real.log x) ^ (2 ^ (8 * k₀ + 4)) * (Real.log x) ^ (2 ^ 4) ≤ (Real.log x) ^ B_e := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlogGe2]) (by omega)
    calc
      _ ≤ (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ (8 * k₀ + 4))) *
          (Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ 4)) :=
        mul_le_mul hF1 hF2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) *
          (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
          ((Real.log x) ^ (2 ^ (8 * k₀ + 4)) * (Real.log x) ^ (2 ^ 4)) := by ring
      _ = (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) * Real.sqrt x *
          ((Real.log x) ^ (2 ^ (8 * k₀ + 4)) * (Real.log x) ^ (2 ^ 4)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
  have hF3 :
      (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (2 * k₀) + 2))) ≤
      (C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt x * (Real.log x) ^ B_e := by
    have hPhiQ : (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ C_phi * 4 * (Real.log x) ^ 2 := by
      have h1 := hPhi Q hQ1; simp only [pow_zero] at h1
      have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
        have hle : max Q 3 ≤ x := max_le hQleX (show (3 : ℝ) ≤ x by linarith only [hx16])
        have := Real.log_le_log (by positivity) hle; linarith only [this, hlogPos]
      have hPow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [le_max_right Q (3 : ℝ)])) hLogMax 2
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hPow
      exact h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hPow hCphiPos.le)
    have hRt3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (2 * k₀) + 2))) ≤
        Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))) * Real.sqrt x * (Real.log x) ^ (2 ^ (4 * k₀ + 2)) := by
      rw [show 2 * (2 * k₀) + 2 = 4 * k₀ + 2 by omega]
      have h1 := Real.sqrt_le_sqrt (hDivX (4 * k₀ + 2))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hRtPow _) (by positivity))
    have hPowB : (Real.log x) ^ 2 * (Real.log x) ^ (2 ^ (4 * k₀ + 2)) ≤ (Real.log x) ^ B_e := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by linarith only [hlogGe2]) ?_
      have hlt : 2 ^ (4 * k₀ + 2) ≤ 2 ^ (8 * k₀ + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc
      _ ≤ (C_phi * 4 * (Real.log x) ^ 2) *
          (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))) * Real.sqrt x * (Real.log x) ^ (2 ^ (4 * k₀ + 2))) :=
        mul_le_mul hPhiQ hRt3 (Real.sqrt_nonneg _) (by positivity)
      _ = (C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt x *
          ((Real.log x) ^ 2 * (Real.log x) ^ (2 ^ (4 * k₀ + 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
  have hRtBad : Real.sqrt (badCard : ℝ) ≤
      Real.sqrt (16 * c₂) * Real.sqrt x / (Real.log x) ^ (A + (B_e : ℝ) + 2) := by
    have h1 : (badCard : ℝ) ≤ 16 * c₂ * x / (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) :=
      hBadCard.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hZpow)
    have h2 := Real.sqrt_le_sqrt h1
    have hEq : Real.sqrt (16 * c₂ * x / (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2))) =
        Real.sqrt (16 * c₂) * Real.sqrt x / (Real.log x) ^ (A + (B_e : ℝ) + 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((Real.log x) ^ _), ← Real.rpow_mul hlogPos.le,
        show (2 * (A + (B_e : ℝ) + 2)) * ((1 : ℝ) / 2) = A + (B_e : ℝ) + 2 by ring]
    rwa [hEq] at h2
  have hLogRat : (Real.log x) ^ B_e / (Real.log x) ^ (A + (B_e : ℝ) + 2) ≤ 1 / (Real.log x) ^ A := by
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
      ← Real.rpow_natCast (Real.log x) B_e, ← Real.rpow_add hlogPos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith only [])
  have hSumF := add_le_add hF12 hF3
  have hLhsNn : 0 ≤
      Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (2 * k₀) + 2 * 2)))) *
      Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1))))) +
      (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (2 * k₀) + 2))) := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

      (mul_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  have hRhsNn : 0 ≤ Real.sqrt (16 * c₂) * Real.sqrt x / (Real.log x) ^ (A + (B_e : ℝ) + 2) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlogPos.le _)
  have hCbodyNn : 0 ≤ Real.sqrt (16 * c₂) *
      (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
       C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) := by positivity
  calc
    _ ≤ (Real.sqrt (16 * c₂) * Real.sqrt x / (Real.log x) ^ (A + (B_e : ℝ) + 2)) *
        (((Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) +
          C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt x * (Real.log x) ^ B_e) := by
      refine mul_le_mul hRtBad ?_ hLhsNn hRhsNn
      linarith only [hSumF, show
        (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
         Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) * Real.sqrt x * (Real.log x) ^ B_e +
        (C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt x * (Real.log x) ^ B_e =
        ((Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
          Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4)))) +
         C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt x * (Real.log x) ^ B_e by ring]
    _ = (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
           C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))))) *
        (Real.sqrt x * Real.sqrt x) * ((Real.log x) ^ B_e / (Real.log x) ^ (A + (B_e : ℝ) + 2)) := by ring
    _ = (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
           C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))))) *
        x * ((Real.log x) ^ B_e / (Real.log x) ^ (A + (B_e : ℝ) + 2)) := by rw [Real.mul_self_sqrt hxPos.le]
    _ ≤ (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
           C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))))) *
        x * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hLogRat (mul_nonneg hCbodyNn hxPos.le)
    _ = _ := by ring





theorem lemmaTripleSmooth_gt_of_ge
    (hSmooth : LemmaTripleSmoothHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hε1000 : ε ≤ (1 : ℝ) / 1000) (hA : 0 < A) (hB0 : 0 ≤ B₀)
    (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q K L M : ℝ), 16 ≤ x → 1 ≤ Q → Q ≤ x ^ ((3 : ℝ) / 4) →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        Q * x ^ ε < K * L →
        K ^ 3 * Q < L * x ^ (1 - ε) →
        K * Q ^ 2 < L * x ^ (1 - ε) →
        ∀ (η β : ℕ → ℂ), DivisorBounded B₀ η → DivisorBounded B₀ β →
        ∀ (L₁ L₂ : ℕ), ⌊L⌋₊ < L₁ → L₂ ≤ ⌊2 * L⌋₊ →
          ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η k * β m * apWeightC a q (k * m * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C_sm, hCsmPos, hSm⟩ := hSmooth a ha ε A B₀ c₁ c₂ hε hε1000 hA hB0 hc1 hc12
  obtain ⟨C_phi, hCphiPos, hPhi⟩ := sum_dyadicIoc_tau_pow_div_totient_le 0
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨B_e, hBe⟩ : ∃ B_e : ℕ, B_e = 2 ^ (8 * k₀ + 4) + 2 ^ 4 + 10 := ⟨_, rfl⟩
  let M_a : ℝ := max (8 * c₂ + (a.natAbs : ℝ) + 1) 1
  let logFac : ℝ := Real.log (2 * M_a) + 3
  have hMa1 : 1 ≤ M_a := le_max_right _ _

  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) ≤ z0Param x ∧
      (Real.log x) ^ (A + 4) ≤ x ^ ((1 : ℝ) / 4) ∧
      3 ≤ 8 * c₂ * x ∧ 2 ≤ z0Param x := by
    have hz := z0Param_eventually_ge_log_rpow (2 * (A + (B_e : ℝ) + 2) + 1)
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hz, ho, eventually_ge_atTop (max 16 (3 / (8 * c₂) + 1))] with x hzx hox hxB
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hxB
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hZ1 : (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) ≤ z0Param x := by
      have h1 : (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) ≤ (Real.log (2 * x)) ^ (2 * (A + (B_e : ℝ) + 2) + 1) :=
        (Real.rpow_le_rpow hlogPos.le (Real.log_le_log (by linarith) (by linarith)) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.log_le_log (by linarith : 0 < x) (show x ≤ 2 * x by linarith)]) (by linarith))
      exact h1.trans hzx
    have h2 : 3 ≤ 8 * c₂ * x := by
      have hle : 3 / (8 * c₂) + 1 ≤ x := (le_max_right _ _).trans hxB
      have heq : 8 * c₂ * (3 / (8 * c₂)) = 3 := by field_simp [(show 0 < c₂ by linarith).ne']
      nlinarith only [hle, heq, hc1, hc12]
    have hZ2 : 2 ≤ z0Param x := by
      have h1 : Real.log x ≤ (Real.log x) ^ (2 * (A + (B_e : ℝ) + 2)) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2] : (1 : ℝ) ≤ Real.log x)
            (show (1 : ℝ) ≤ 2 * (A + (B_e : ℝ) + 2) by linarith only [hA, Nat.cast_nonneg (α := ℝ) B_e])
      exact (hlogGe2.trans h1).trans hZ1
    refine ⟨hZ1, ?_, h2, hZ2⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hox
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let C_head : ℝ := 2 * ((a.natAbs + 1 : ℝ) ^ (2 * k₀ + 2))
  let C_body : ℝ :=
    Real.sqrt (16 * c₂) *
      (Real.sqrt (Real.sqrt (8 * c₂ * logFac ^ (2 ^ (8 * k₀ + 4)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 4))) +
       C_phi * 4 * Real.sqrt (8 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2))))
  have hlogFacPos : 0 < logFac := by
    have : 0 ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    dsimp [logFac]; linarith only [this]
  have hX0pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (le_max_left 16 x₁)
  have hCheadNn : 0 ≤ C_head := by dsimp [C_head]; positivity
  have hCbodyNn : 0 ≤ C_body := by dsimp [C_body]; positivity
  let C_big : ℝ := C_sm + C_head + C_body + 1
  let C_small : ℝ :=
    32 * c₂ * X₀ * ((8 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; linarith only [hCsmPos, hCheadNn, hCbodyNn]) (le_max_left _ _), ?_⟩
  intro x Q K L M hx16 hQ1 hQ34 hKLMlo hKLMhi hKe hLe hMe hQKL hK3 hKQ2 η β hDivη hDivβ L₁ L₂ hL1 hL2
  have hxPos : 0 < x := by linarith
  have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hSmBd := hSm x Q K L M hx16 hQ1 hKLMlo hKLMhi hKe hLe hMe hQKL hK3 hKQ2 η β hDivη hDivβ L₁ L₂ (le_of_lt hL1) hL2

  by_cases hPrimeZ : ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : ℝ) = z0Param x
  · obtain ⟨p₀, hp0Pr, hp0Eq⟩ := hPrimeZ
    by_cases hxBig : X₀ ≤ x
    · obtain ⟨hZpow, hLog14, h8cx3, _⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)

      let All := (dyadicIoc K ×ˢ dyadicIoc M) ×ˢ Finset.Icc L₁ L₂
      let Bad := All.filter (fun t => IsRoughGe (z0Param x) t.2 ∧ ¬ IsRoughGt (z0Param x) t.2)
      let prod3 : (ℕ × ℕ) × ℕ → ℕ := fun t => t.1.1 * t.1.2 * t.2
      let coeff3 : (ℕ × ℕ) × ℕ → ℂ := fun t => η t.1.1 * β t.1.2
      have hDiffEq : ∀ q : ℕ,
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η k * β m * apWeightC a q (k * m * ℓ)) =
          tripleSmoothDisc a q x K M L₁ L₂ η β - ∑ t ∈ Bad, coeff3 t * apWeightC a q (prod3 t) := by
        intro q
        have hSub : (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)) ⊆ (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)) :=
          fun ℓ hℓ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1,
            fun p hp hpℓ => ((Finset.mem_filter.mp hℓ).2 p hp hpℓ).le⟩
        have hSdiff : (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)) \ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)) =
            (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGe (z0Param x) ℓ ∧ ¬ IsRoughGt (z0Param x) ℓ) := by
          ext ℓ; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
        have hIn : ∀ k m : ℕ,
            (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), η k * β m * apWeightC a q (k * m * ℓ)) =
            (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)), η k * β m * apWeightC a q (k * m * ℓ)) -
            (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGe (z0Param x) ℓ ∧ ¬ IsRoughGt (z0Param x) ℓ),
              η k * β m * apWeightC a q (k * m * ℓ)) := fun k m => by
          have h := Finset.sum_sdiff hSub (f := fun ℓ => η k * β m * apWeightC a q (k * m * ℓ))
          rw [hSdiff] at h; exact eq_sub_of_add_eq' h
        simp_rw [hIn, Finset.sum_sub_distrib]
        congr 1
        dsimp [Bad, All, coeff3, prod3]
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter]
      have hTri :
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η k * β m * apWeightC a q (k * m * ℓ)‖) ≤
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖) +
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖∑ t ∈ Bad, coeff3 t * apWeightC a q (prod3 t)‖) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [hDiffEq q]; exact norm_sub_le _ _

      have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hKe
      have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLe
      have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMe
      let X : ℕ := ⌊8 * c₂ * x⌋₊
      have hX3 : 3 ≤ X := Nat.le_floor h8cx3
      have hXleR : (X : ℝ) ≤ 8 * c₂ * x := Nat.floor_le (by positivity)
      have hProdMem : ∀ t ∈ All, 1 ≤ prod3 t ∧ prod3 t ≤ X := by
        intro t ht
        obtain ⟨hkm, hℓ⟩ := Finset.mem_product.mp ht
        obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
        have hk1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hm1 : 1 ≤ t.1.2 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hℓ1 : 1 ≤ t.2 := by have := (Finset.mem_Icc.mp hℓ).1; omega
        refine ⟨Nat.mul_pos (Nat.mul_pos hk1 hm1) hℓ1, Nat.le_floor ?_⟩
        dsimp [prod3]; push_cast
        have hkLe : (t.1.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith))
        have hmLe : (t.1.2 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))
        have hℓLe : (t.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hℓ).2.trans hL2)).trans (Nat.floor_le (by linarith))
        have h1 := mul_le_mul (mul_le_mul hkLe hmLe (Nat.cast_nonneg _) (by linarith)) hℓLe (Nat.cast_nonneg _) (by positivity)
        linarith only [h1, hKLMhi, show (2 * K) * (2 * M) * (2 * L) = 8 * (K * L * M) by ring]
      have hCoeffBd : ∀ t ∈ All, ‖coeff3 t‖ ≤ ((prod3 t).divisors.card : ℝ) ^ (2 * k₀) := by
        intro t ht
        have hpr1 : 1 ≤ prod3 t := (hProdMem t ht).1
        have hpr0 : prod3 t ≠ 0 := by omega
        obtain ⟨hkm, _⟩ := Finset.mem_product.mp ht
        obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
        have hk1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hm1 : 1 ≤ t.1.2 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hFac : ∀ {u : ℕ} {f : ℕ → ℂ}, u ∣ prod3 t → 1 ≤ u → DivisorBounded B₀ f →
            ‖f u‖ ≤ ((prod3 t).divisors.card : ℝ) ^ k₀ := fun {u f} hud hu1 hf => by
          have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
          have hsub : (u.divisors.card : ℝ) ≤ ((prod3 t).divisors.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 hud))
          calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
            _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
            _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
            _ ≤ ((prod3 t).divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hsub k₀
        dsimp [coeff3]; rw [norm_mul]
        have h1 := hFac ⟨t.1.2 * t.2, by dsimp [prod3]; ring⟩ hk1 hDivη
        have h2 := hFac ⟨t.1.1 * t.2, by dsimp [prod3]; ring⟩ hm1 hDivβ
        calc _ ≤ ((prod3 t).divisors.card : ℝ) ^ k₀ * ((prod3 t).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ((prod3 t).divisors.card : ℝ) ^ (2 * k₀) := by rw [← pow_add, ← two_mul]
      have hBadCard : (Bad.card : ℝ) ≤ 16 * c₂ * x / z0Param x := by
        have hSub : Bad ⊆ (dyadicIoc K ×ˢ dyadicIoc M) ×ˢ ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)) := by
          intro t ht
          obtain ⟨htAll, hGe, hNotGt⟩ := Finset.mem_filter.mp ht
          obtain ⟨hkm, hℓ⟩ := Finset.mem_product.mp htAll
          have hℓ1 : 1 ≤ t.2 := by have := (Finset.mem_Icc.mp hℓ).1; omega
          have hp0Dvd : p₀ ∣ t.2 := by
            simp only [IsRoughGt] at hNotGt; push Not at hNotGt
            obtain ⟨r, hrPr, hrDvd, hrLe⟩ := hNotGt
            have hrGe : z0Param x ≤ (r : ℝ) := hGe r hrPr hrDvd
            have hEqR : r = p₀ := by exact_mod_cast (le_antisymm hrLe hrGe).trans hp0Eq.symm
            exact hEqR ▸ hrDvd
          exact Finset.mem_product.mpr ⟨hkm, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, (Finset.mem_Icc.mp hℓ).2.trans hL2⟩, hp0Dvd⟩⟩
        have hMultCard : (((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)).card : ℝ) ≤ 2 * L / z0Param x := by
          have hMap : ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)).image (fun ℓ => ℓ / p₀) ⊆
              Finset.Icc 1 (⌊2 * L⌋₊ / p₀) := by
            intro u hu
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨hℓI, hdvd⟩ := Finset.mem_filter.mp hℓ
            refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := Nat.mul_div_cancel' hdvd; rw [h0, mul_zero] at this; have := (Finset.mem_Icc.mp hℓI).1; omega,
              Nat.div_le_div_right (Finset.mem_Icc.mp hℓI).2⟩
          have hInj : Set.InjOn (fun ℓ => ℓ / p₀) (((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)) : Set ℕ) := by
            intro u₁ h1 u₂ h2 heq; dsimp only at heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
          have hc : ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)).card ≤ ⌊2 * L⌋₊ / p₀ := by
            calc _ = (((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)).image (fun ℓ => ℓ / p₀)).card :=
                  (Finset.card_image_of_injOn hInj).symm
              _ ≤ (Finset.Icc 1 (⌊2 * L⌋₊ / p₀)).card := Finset.card_le_card hMap
              _ = ⌊2 * L⌋₊ / p₀ := by simp [Nat.card_Icc]
          rw [← hp0Eq, le_div_iff₀ (by exact_mod_cast hp0Pr.pos)]
          calc
            _ ≤ ((⌊2 * L⌋₊ / p₀ : ℕ) : ℝ) * (p₀ : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
            _ ≤ (⌊2 * L⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊2 * L⌋₊ p₀
            _ ≤ 2 * L := Nat.floor_le (by linarith)
        have hCardIoc : ∀ {R : ℝ}, 0 ≤ R → ((dyadicIoc R).card : ℝ) ≤ 2 * R := fun {R} hR => by
          have hSub' : dyadicIoc R ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun u hu => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          exact (Nat.cast_le.mpr ((Finset.card_le_card hSub').trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
        calc
          (Bad.card : ℝ) ≤ (((dyadicIoc K ×ˢ dyadicIoc M) ×ˢ ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ))).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hSub)
          _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) * (((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun ℓ => p₀ ∣ ℓ)).card : ℝ) := by
            simp [Finset.card_product]
          _ ≤ (2 * K) * (2 * M) * (2 * L / z0Param x) :=
            mul_le_mul (mul_le_mul (hCardIoc hKpos.le) (hCardIoc hMpos.le) (Nat.cast_nonneg _) (by linarith))
              hMultCard (Nat.cast_nonneg _) (by positivity)
          _ = 8 * (K * L * M) / z0Param x := by ring
          _ ≤ 16 * c₂ * x / z0Param x := by
            refine div_le_div_of_nonneg_right ?_ (by rw [← hp0Eq]; positivity)
            nlinarith only [hKLMhi, hc1, hc12, hxPos]

      have hSS := smallSets_tuple_apC_le 0 (2 * k₀) 2 a X hX3 Q All Bad (Finset.filter_subset _ _)
        prod3 hProdMem coeff3 hCoeffBd (fun r hr => card_three_tuple_fiber_le (Finset.mem_Icc.mp hr).1)
      simp only [pow_zero, one_mul] at hSS
      have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
      have hHead : (if 1 ≤ a ∧ a.natAbs ≤ X then
            ((a.natAbs.divisors.card : ℝ) ^ (2 * k₀ + 2)) * (∑ _q ∈ dyadicIoc Q, (1 : ℝ)) else 0) ≤
          C_head * x / (Real.log x) ^ A := by
        split_ifs
        · have hTauA : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs + 1 : ℝ) := by
            by_cases ha0 : a.natAbs = 0
            · simp [ha0]
            · have hSub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun d hd =>
                Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
                  have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
                  Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.mem_divisors.mp hd).1⟩
              exact_mod_cast ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])).trans (Nat.le_succ _)
          have hSumQ : (∑ _q ∈ dyadicIoc Q, (1 : ℝ)) ≤ 2 * Q := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
              obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
            exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
          have hQlog : Q ≤ x / (Real.log x) ^ A := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
            calc
              Q * (Real.log x) ^ A ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 4) :=
                mul_le_mul hQ34 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity) (by positivity)
              _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
              _ = x := by rw [← Real.rpow_add hxPos]; norm_num
          calc
            _ ≤ ((a.natAbs + 1 : ℝ) ^ (2 * k₀ + 2)) * (2 * Q) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauA _) hSumQ (by positivity) (by positivity)
            _ = C_head * Q := by dsimp [C_head]; ring
            _ ≤ C_head * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hQlog (by dsimp [C_head]; positivity)
            _ = C_head * x / (Real.log x) ^ A := by ring
        · dsimp [C_head]; positivity
      have hBody :
          Real.sqrt (Bad.card : ℝ) *
            (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (2 * k₀) + 2 * 2)))) *
             Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
               ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (0 + 1))))) +
             (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) *
               Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (2 * k₀) + 2)))) ≤
          C_body * x / (Real.log x) ^ A :=
        lemmaTripleSmooth_bad_body_le hA hc2pos hCphiPos hx16 hQ1 hQleX hX3 hXleR rfl rfl hBe hZpow hBadCard hPhi
      have hBadTot : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖∑ t ∈ Bad, coeff3 t * apWeightC a q (prod3 t)‖) ≤
          (C_head + C_body) * x / (Real.log x) ^ A := by
        linarith only [hSS, hHead, hBody, show
          C_head * x / (Real.log x) ^ A + C_body * x / (Real.log x) ^ A =
          (C_head + C_body) * x / (Real.log x) ^ A by ring]
      calc
        _ ≤ C_sm * x / (Real.log x) ^ A + (C_head + C_body) * x / (Real.log x) ^ A :=
          hTri.trans (add_le_add hSmBd hBadTot)
        _ = (C_sm + C_head + C_body) * x / (Real.log x) ^ A := by ring
        _ ≤ C_big * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_big]; linarith only []) hxPos.le) (by positivity)
        _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
    ·
      have hxLt : x < X₀ := lt_of_not_ge hxBig
      have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
      have hCardQ : (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
        have hSub : (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        have h1 : (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
          (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hQ1]))
        linarith only [h1, hQleX, hxLt]
      have hK1 : (1 : ℝ) ≤ K := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hKe
      have hL1R : (1 : ℝ) ≤ L := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hLe
      have hM1 : (1 : ℝ) ≤ M := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hMe
      have hc2x : c₂ * x ≤ c₂ * X₀ := mul_le_mul_of_nonneg_left hxLt.le hc2pos.le
      have hc2X0pos : 0 < c₂ * X₀ := mul_pos hc2pos hX0pos
      have h2K : 2 * K ≤ 8 * c₂ * X₀ := by
        have h1 : K ≤ K * L := by nlinarith only [hK1, hL1R]
        have h2 : K ≤ K * L * M := by nlinarith only [h1, hK1, hM1]
        linarith only [h2, hKLMhi, hc2x, hc2X0pos]
      have h2M : 2 * M ≤ 8 * c₂ * X₀ := by
        have h1 : (1 : ℝ) ≤ K * L := by nlinarith only [hK1, hL1R]
        have h2 : M ≤ K * L * M := by nlinarith only [h1, hM1]
        linarith only [h2, hKLMhi, hc2x, hc2X0pos]
      have hFacBd : ∀ {f : ℕ → ℂ} {u : ℕ}, DivisorBounded B₀ f → 1 ≤ u → (u : ℝ) ≤ 8 * c₂ * X₀ →
          ‖f u‖ ≤ (8 * c₂ * X₀ + 1) ^ k₀ := fun {f u} hf hu1 huLe => by
        have hSub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have hTau : (u.divisors.card : ℝ) ≤ 8 * c₂ * X₀ + 1 :=
          ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (u.divisors.card : ℝ) ≤ (u : ℝ))).trans
            (by linarith only [huLe])
        have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
        calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
          _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
          _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
          _ ≤ (8 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀
      have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η k * β m * apWeightC a q (k * m * ℓ)‖ ≤
          16 * c₂ * x * ((8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
        intro q hq
        have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
        have hAp2 : ∀ r, ‖apWeightC a q r‖ ≤ 2 := fun r => by
          have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
          have h1 := norm_apWeightC_le a q r
          have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
          have h3 : (if (q : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          linarith only [h1, h2, h3]
        have hCardIoc : ∀ {R : ℝ}, 0 ≤ R → ((dyadicIoc R).card : ℝ) ≤ 2 * R := fun {R} hR => by
          have hSub' : dyadicIoc R ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun u hu => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          exact (Nat.cast_le.mpr ((Finset.card_le_card hSub').trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hR]))
        have hCardL : (((Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))).card : ℝ) ≤ 2 * L := by
          have hSub' : (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)) ⊆ Finset.Icc 1 ⌊2 * L⌋₊ := fun ℓ hℓ => by
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1; exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hL2⟩
          exact (Nat.cast_le.mpr ((Finset.card_le_card hSub').trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hL1R]))
        calc
          _ ≤ ∑ _k ∈ dyadicIoc K, ∑ _m ∈ dyadicIoc M,
                ∑ _ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)))
            rw [norm_mul, norm_mul]
            have h1 := hFacBd hDivη (by have := (Finset.mem_Ioc.mp hk).1; omega)
              (((Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith only [hK1]))).trans h2K)
            have h2 := hFacBd hDivβ (by have := (Finset.mem_Ioc.mp hm).1; omega)
              (((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M)
            calc _ ≤ ((8 * c₂ * X₀ + 1) ^ k₀ * (8 * c₂ * X₀ + 1) ^ k₀) * 2 :=
                  mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (hAp2 _) (norm_nonneg _) (by positivity)
              _ = 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by rw [mul_comm _ 2, ← pow_add, ← two_mul]
          _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) *
              (((Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))).card : ℝ) * (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
            simp [mul_assoc]
          _ ≤ (2 * K) * (2 * M) * (2 * L) * (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul (hCardIoc (by linarith only [hK1])) (hCardIoc (by linarith only [hM1])) (Nat.cast_nonneg _) (by linarith only [hK1]))
                hCardL (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = 16 * (K * L * M) * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
          _ ≤ 16 * c₂ * x * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by
            have hnn : 0 ≤ (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by positivity
            nlinarith only [hKLMhi, hnn]
      have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
        Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
      have hSumLe := (Finset.sum_le_sum hEachQ).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCardQ (by positivity))
      refine hSumLe.trans ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
      have hCsmLe : 32 * c₂ * X₀ * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
        have : C_small ≤ max C_big C_small := le_max_right _ _
        dsimp [C_small] at this; linarith only [this]
      calc
        (2 * X₀) * (16 * c₂ * x * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log x) ^ A
            = 32 * c₂ * X₀ * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * x * (Real.log x) ^ A := by ring
        _ ≤ 32 * c₂ * X₀ * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * x * (Real.log X₀) ^ A :=
          mul_le_mul_of_nonneg_left hLogPow (by positivity)
        _ = (32 * c₂ * X₀ * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * (Real.log X₀) ^ A) * x := by ring
        _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le
  ·
    have hIff : ∀ ℓ : ℕ, IsRoughGt (z0Param x) ℓ ↔ IsRoughGe (z0Param x) ℓ := fun ℓ => by
      constructor
      · intro h p hp hpℓ; exact (h p hp hpℓ).le
      · intro h p hp hpℓ
        exact lt_of_le_of_ne (h p hp hpℓ) (fun heq => hPrimeZ ⟨p, hp, heq.symm⟩)
    have hEqDisc : ∀ q : ℕ,
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
          ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), η k * β m * apWeightC a q (k * m * ℓ)) =
        tripleSmoothDisc a q x K M L₁ L₂ η β := fun q => by
      dsimp [tripleSmoothDisc]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ℓ; simp only [Finset.mem_filter, hIff]
    simp_rw [hEqDisc]
    exact hSmBd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((show C_sm ≤ C_big by dsimp [C_big]; linarith only [hCheadNn, hCbodyNn]).trans (le_max_left _ _)) hxPos.le)
      (by positivity))






end
end Conjectures.Goldbach.Maynard11over21
