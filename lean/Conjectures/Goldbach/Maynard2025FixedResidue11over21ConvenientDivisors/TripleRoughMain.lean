import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughDispersion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISimple
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFI















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughMain

open Finset
open scoped BigOperators Classical
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFI

noncomputable section



private lemma log_ge_two_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  have h1 : (2 : ℝ) ≤ Real.log 16 := by
    rw [h16, Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  exact h1.trans (Real.log_le_log (by norm_num) hx)

private lemma log_rpow_le_rpow_of_large {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ P ≤ x ^ δ := by
  let γ : ℝ := δ / (2 * P)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let B : ℝ := max 1 (1 / γ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let X : ℝ := max 16 (B ^ (1 / γ))
  refine ⟨X, le_max_left _ _, fun x hxX => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hxX
  have hxpos : 0 < x := by linarith only [hx16]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hBx : 1 / γ ≤ x ^ γ := by
    have h1 : B ^ (1 / γ) ≤ x := (le_max_right 16 _).trans hxX
    have h2 : (B ^ (1 / γ)) ^ γ ≤ x ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [← Real.rpow_mul hBpos.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
    exact (le_max_right 1 (1 / γ)).trans h2
  have hlog_le_xγ : Real.log x ≤ (1 / γ) * x ^ γ := by
    have hexp := Real.add_one_le_exp (γ * Real.log x)
    have hrew : Real.exp (γ * Real.log x) = x ^ γ := by
      rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hrew] at hexp
    have hmul : γ * Real.log x ≤ x ^ γ := by linarith only [hexp]
    calc Real.log x = (1 / γ) * (γ * Real.log x) := by field_simp [hγ.ne']
      _ ≤ (1 / γ) * x ^ γ := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hlog_le_x2γ : Real.log x ≤ x ^ (δ / P) := by
    have h2γ : γ + γ = δ / P := by dsimp only [γ]; field_simp [hP.ne']; ring
    calc Real.log x ≤ (1 / γ) * x ^ γ := hlog_le_xγ
      _ ≤ x ^ γ * x ^ γ := mul_le_mul_of_nonneg_right hBx (by positivity)
      _ = x ^ (γ + γ) := (Real.rpow_add hxpos γ γ).symm
      _ = x ^ (δ / P) := by rw [h2γ]
  calc (Real.log x) ^ P ≤ (x ^ (δ / P)) ^ P :=
        Real.rpow_le_rpow hlog_pos.le hlog_le_x2γ hP.le
    _ = x ^ ((δ / P) * P) := (Real.rpow_mul hxpos.le (δ / P) P).symm
    _ = x ^ δ := by rw [div_mul_cancel₀ δ hP.ne']

private lemma card_divisors_le_self {n : ℕ} (hn : 1 ≤ n) : (Nat.divisors n).card ≤ n := by
  have hsub : Nat.divisors n ⊆ Finset.Icc 1 n := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)

private lemma norm_apWeightC_le_two (a : ℤ) {q n : ℕ} (hq : 1 ≤ q) :
    ‖apWeightC a q n‖ ≤ 2 := by
  rw [apWeightC, Complex.norm_real, Real.norm_eq_abs, apWeightR]
  have h1 : |(if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hφ : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h2 : |(if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)| ≤ 1 := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hφ (by positivity)
    · norm_num
  exact (abs_sub _ _).trans (by linarith only [h1, h2])

private lemma card_dyadicIoc_le {N : ℝ} (hN : 0 ≤ N) : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
  have h1 : (dyadicIoc N).card ≤ ⌊2 * N⌋₊ := by
    unfold dyadicIoc
    rw [Nat.card_Ioc]
    omega
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hN]))

private lemma mem_dyadicIoc_bounds {N : ℝ} {n : ℕ} (hN : 1 ≤ N) (hn : n ∈ dyadicIoc N) :
    1 ≤ n ∧ (n : ℝ) ≤ 2 * N := by
  unfold dyadicIoc at hn
  rw [Finset.mem_Ioc] at hn
  have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  refine ⟨by omega, ?_⟩
  exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith only [hN]))

private lemma trilinearDisc_trivial_bound
    (a : ℤ) {B₀ K L M R : ℝ} (hB₀ : 0 ≤ B₀)
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hM1 : 1 ≤ M)
    (hKR : K ≤ R) (hLR : L ≤ R) (hMR : M ≤ R)
    {q : ℕ} (hq : 1 ≤ q)
    {η lam β : ℕ → ℂ}
    (hη : DivisorBounded B₀ η) (hlam : DivisorBounded B₀ lam) (hβ : DivisorBounded B₀ β) :
    ‖trilinearDisc a q K L M η lam β‖ ≤
      2 * (2 * R) ^ 3 * ((2 * R) ^ B₀) ^ 3 := by
  have hR1 : 1 ≤ R := hK1.trans hKR
  have h2R_nn : 0 ≤ 2 * R := by linarith only [hR1]
  have hterm : ∀ k ∈ dyadicIoc K, ∀ ℓ ∈ dyadicIoc L, ∀ m ∈ dyadicIoc M,
      ‖η k * lam ℓ * β m * apWeightC a q (k * ℓ * m)‖ ≤ 2 * ((2 * R) ^ B₀) ^ 3 := by
    intro k hk ℓ hℓ m hm
    obtain ⟨hk1, hk2⟩ := mem_dyadicIoc_bounds hK1 hk
    obtain ⟨hℓ1, hℓ2⟩ := mem_dyadicIoc_bounds hL1 hℓ
    obtain ⟨hm1, hm2⟩ := mem_dyadicIoc_bounds hM1 hm
    have hηk : ‖η k‖ ≤ (2 * R) ^ B₀ := by
      have hd : ((Nat.divisors k).card : ℝ) ≤ 2 * R :=
        (Nat.cast_le.mpr (card_divisors_le_self hk1)).trans (hk2.trans (by linarith only [hKR]))
      exact (hη k hk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hd hB₀)
    have hlamℓ : ‖lam ℓ‖ ≤ (2 * R) ^ B₀ := by
      have hd : ((Nat.divisors ℓ).card : ℝ) ≤ 2 * R :=
        (Nat.cast_le.mpr (card_divisors_le_self hℓ1)).trans (hℓ2.trans (by linarith only [hLR]))
      exact (hlam ℓ hℓ1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hd hB₀)
    have hβm : ‖β m‖ ≤ (2 * R) ^ B₀ := by
      have hd : ((Nat.divisors m).card : ℝ) ≤ 2 * R :=
        (Nat.cast_le.mpr (card_divisors_le_self hm1)).trans (hm2.trans (by linarith only [hMR]))
      exact (hβ m hm1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hd hB₀)
    have hap : ‖apWeightC a q (k * ℓ * m)‖ ≤ 2 := norm_apWeightC_le_two a hq
    rw [norm_mul, norm_mul, norm_mul]
    have h12 := mul_le_mul hηk hlamℓ (norm_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hβm (norm_nonneg _) (by positivity)
    have h1234 := mul_le_mul h123 hap (norm_nonneg _) (by positivity)
    exact h1234.trans_eq (by ring)
  unfold trilinearDisc
  have h1 : ‖∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M,
      η k * lam ℓ * β m * apWeightC a q (k * ℓ * m)‖ ≤
      ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M,
        (2 * ((2 * R) ^ B₀) ^ 3) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    exact hterm k hk ℓ hℓ m hm
  have hsum_eq : (∑ _k ∈ dyadicIoc K, ∑ _ℓ ∈ dyadicIoc L, ∑ _m ∈ dyadicIoc M,
      (2 * ((2 * R) ^ B₀) ^ 3)) =
      ((dyadicIoc K).card : ℝ) * ((dyadicIoc L).card : ℝ) * ((dyadicIoc M).card : ℝ) *
        (2 * ((2 * R) ^ B₀) ^ 3) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcK : ((dyadicIoc K).card : ℝ) ≤ 2 * R := (card_dyadicIoc_le (by linarith only [hK1])).trans (by linarith only [hKR])
  have hcL : ((dyadicIoc L).card : ℝ) ≤ 2 * R := (card_dyadicIoc_le (by linarith only [hL1])).trans (by linarith only [hLR])
  have hcM : ((dyadicIoc M).card : ℝ) ≤ 2 * R := (card_dyadicIoc_le (by linarith only [hM1])).trans (by linarith only [hMR])
  have hprod : ((dyadicIoc K).card : ℝ) * ((dyadicIoc L).card : ℝ) * ((dyadicIoc M).card : ℝ) ≤ (2 * R) ^ 3 := by
    have hKL := mul_le_mul hcK hcL (Nat.cast_nonneg _) h2R_nn
    have hKLM := mul_le_mul hKL hcM (Nat.cast_nonneg _) (mul_nonneg h2R_nn h2R_nn)
    exact hKLM.trans_eq (by ring)
  calc ‖∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M,
        η k * lam ℓ * β m * apWeightC a q (k * ℓ * m)‖
      ≤ ((dyadicIoc K).card : ℝ) * ((dyadicIoc L).card : ℝ) * ((dyadicIoc M).card : ℝ) *
          (2 * ((2 * R) ^ B₀) ^ 3) := h1.trans_eq hsum_eq
    _ ≤ (2 * R) ^ 3 * (2 * ((2 * R) ^ B₀) ^ 3) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 2 * (2 * R) ^ 3 * ((2 * R) ^ B₀) ^ 3 := by ring






theorem lemmaTripleCombined : Conjectures.Goldbach.Maynard11over21.LemmaTripleCombinedHyp := by
  intro a ha ε A B₀ c₁ c₂ C_SW hε hε_le hA hB₀ hc₁ hc₁₂
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let kB : ℕ := ⌈B₀⌉₊
  obtain ⟨C_disp, C_log, C_Δ, hCdisp, hClog, hCΔ, hdisp⟩ :=
    triple_dispersion_E a ε A B₀ c₁ c₂ C_SW hε hA hB₀ hc₁ hc₁₂
  obtain ⟨C_E1, hCE1, hbfi1⟩ :=
    triple_bfi_simple a ha ε (2 * B₀ + 1) c₁ c₂ hε hε_le (by linarith only [hB₀]) hc₁ hc₁₂
  obtain ⟨X₀_e2, C_E2, hX0e2_ge, hCE2, hbfi2⟩ :=
    triple_bfi_e2 a ha ε B₀ c₁ c₂ hε hε_le hB₀ hc₁ hc₁₂
  let C_D : ℝ := max 2 C_Δ
  have hCD2 : 2 ≤ C_D := le_max_left _ _
  have hCD_Δ : C_Δ ≤ C_D := le_max_right _ _
  let P_all : ℝ := max C_log (max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ))) + 3
  have hPall_pos : 0 < P_all := by
    have : 0 ≤ max C_log (max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ))) :=
      le_trans hClog.le (le_max_left _ _)
    dsimp only [P_all]; linarith only [this]
  obtain ⟨X_log, hXlog_ge, hlog_bd⟩ :=
    log_rpow_le_rpow_of_large hPall_pos (show 0 < ε / 200 by positivity)
  let X₀ : ℝ := max X₀_e2 X_log
  have hX0_ge16 : 16 ≤ X₀ := hX0e2_ge.trans (le_max_left _ _)
  have hlogX0_ge2 : 2 ≤ Real.log X₀ := log_ge_two_of_ge_sixteen hX0_ge16
  have hlogX0_pos : 0 < Real.log X₀ := by linarith only [hlogX0_ge2]
  let R₀ : ℝ := max 1 (c₂ * X₀)
  have hR0_ge1 : 1 ≤ R₀ := le_max_left _ _
  let C_large : ℝ := C_disp * (1 + Real.sqrt (C_E1 + C_E2) * c₂)
  let C_small : ℝ :=
    ((2 * X₀) * (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) * (Real.log X₀) ^ A) / 16
  let C_main : ℝ := max C_large C_small
  have hClarge_pos : 0 < C_large := by
    have hsq : 0 ≤ Real.sqrt (C_E1 + C_E2) * c₂ := by positivity
    dsimp only [C_large]; exact mul_pos hCdisp (by linarith only [hsq])
  have hCmain_pos : 0 < C_main := lt_of_lt_of_le hClarge_pos (le_max_left _ _)
  refine ⟨C_main, hCmain_pos, ?_⟩
  intro x Q K L M hx16 hKLM_lo hKLM_hi hK hL hM hQ_lo hQ_hi hQKL hLK hbranch
    η lam β hη hlam hβ hη_r hlam_r hη_sw
  have hx1 : 1 < x := by linarith only [hx16]
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_ge2 : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx16
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hx1.le (by linarith only [hε_le])).trans hQ_lo
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  have hQ_le_x : Q ≤ x :=
    hQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans_eq (Real.rpow_one x))
  by_cases hxX0 : X₀ ≤ x
  ·
    have hx_e2 : X₀_e2 ≤ x := (le_max_left _ _).trans hxX0
    have hx_log : X_log ≤ x := (le_max_right _ _).trans hxX0
    have hlog_master : (Real.log x) ^ P_all ≤ x ^ (ε / 200) := hlog_bd x hx_log
    have hKL_35 : K * L ≤ x ^ ((3 : ℝ) / 5 + ε) := by
      rcases hbranch with ⟨h1, _⟩ | ⟨_, _, h3, _⟩
      · exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε]))
      · exact h3
    have hK_37 : K ≤ x ^ ((3 : ℝ) / 7 + ε) := by
      rcases hbranch with ⟨h1, h2⟩ | ⟨_, h2, _, _⟩
      · have h34 : (K * L) ^ ((3 : ℝ) / 4) ≤ x ^ (((4 : ℝ) / 7 - ε) * ((3 : ℝ) / 4)) := by
          calc (K * L) ^ ((3 : ℝ) / 4)
              ≤ (x ^ ((4 : ℝ) / 7 - ε)) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) h1 (by norm_num)
            _ = x ^ (((4 : ℝ) / 7 - ε) * ((3 : ℝ) / 4)) :=
                (Real.rpow_mul hxpos.le _ _).symm
        exact (h2.trans h34).trans
          (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε]))
      · exact h2

    let E : ℝ := max 1 (K ^ 2 * L / x ^ (1 - ε / 2))
    let Δ : ℝ := K * L / (Real.log x) ^ C_D
    let H : ℕ := ⌊(Q / M) * x ^ (ε / 100)⌋₊
    have hE1 : 1 ≤ E := le_max_left _ _
    have hE_le_x : E ≤ x := by
      refine max_le (by linarith only [hx16]) ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hxpos (1 - ε / 2))]
      have hK_le_KL : K ≤ K * L := le_mul_of_one_le_right hKpos.le hL1
      have hK2L : K ^ 2 * L ≤ (x ^ ((3 : ℝ) / 5 + ε)) ^ 2 := by
        calc K ^ 2 * L = K * (K * L) := by ring
          _ ≤ (K * L) * (K * L) := mul_le_mul_of_nonneg_right hK_le_KL (by positivity)
          _ = (K * L) ^ 2 := (sq (K * L)).symm
          _ ≤ (x ^ ((3 : ℝ) / 5 + ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hKL_35 2
      have hsq_eq : (x ^ ((3 : ℝ) / 5 + ε)) ^ 2 = x ^ (2 * ((3 : ℝ) / 5 + ε)) := by
        rw [← Real.rpow_natCast (x ^ ((3 : ℝ) / 5 + ε)) 2, ← Real.rpow_mul hxpos.le]
        congr 1; push_cast; ring
      have hrhs_eq : x * x ^ (1 - ε / 2) = x ^ (2 - ε / 2) := by
        calc x * x ^ (1 - ε / 2) = x ^ (1 : ℝ) * x ^ (1 - ε / 2) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + (1 - ε / 2)) := (Real.rpow_add hxpos 1 (1 - ε / 2)).symm
          _ = x ^ (2 - ε / 2) := by congr 1; ring
      rw [hsq_eq] at hK2L
      rw [hrhs_eq]
      exact hK2L.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le]))
    have h6QE : 6 * Q * E ≤ K * L / (Real.log x) ^ C_log := by
      have hQE : Q * E ≤ K * L / x ^ ε := by
        have h1 : Q * 1 ≤ K * L / x ^ ε := by
          rw [mul_one, le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)]
          exact hQKL
        have h2 : Q * (K ^ 2 * L / x ^ (1 - ε / 2)) ≤ K * L / x ^ ε := by
          have hQK : Q * K ≤ x ^ (1 - 3 * ε / 2) := by
            calc Q * K ≤ x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 7 + ε) :=
                  mul_le_mul hQ_hi hK_37 hKpos.le (by positivity)
              _ = x ^ ((11 : ℝ) / 21 + ((3 : ℝ) / 7 + ε)) :=
                  (Real.rpow_add hxpos ((11 : ℝ) / 21) ((3 : ℝ) / 7 + ε)).symm
              _ ≤ x ^ (1 - 3 * ε / 2) :=
                  Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])
          have hdiv : Q * K / x ^ (1 - ε / 2) ≤ 1 / x ^ ε := by
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos (1 - ε / 2)) (Real.rpow_pos_of_pos hxpos ε),
              one_mul]
            calc Q * K * x ^ ε ≤ x ^ (1 - 3 * ε / 2) * x ^ ε :=
                  mul_le_mul_of_nonneg_right hQK (by positivity)
              _ = x ^ ((1 - 3 * ε / 2) + ε) :=
                  (Real.rpow_add hxpos (1 - 3 * ε / 2) ε).symm
              _ = x ^ (1 - ε / 2) := by congr 1; ring
          calc Q * (K ^ 2 * L / x ^ (1 - ε / 2))
              = (Q * K / x ^ (1 - ε / 2)) * (K * L) := by ring
            _ ≤ (1 / x ^ ε) * (K * L) := mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = K * L / x ^ ε := by ring
        dsimp only [E]
        rcases le_total 1 (K ^ 2 * L / x ^ (1 - ε / 2)) with hm | hm
        · rw [max_eq_right hm]; exact h2
        · rw [max_eq_left hm]; exact h1
      have h6log : 6 * (Real.log x) ^ C_log ≤ x ^ ε := by
        have h6 : (6 : ℝ) ≤ (Real.log x) ^ (3 : ℝ) := by
          have h23 : (6 : ℝ) ≤ 2 ^ (3 : ℕ) := by norm_num
          have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.log x) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hlogx_ge2 3
          exact (h23.trans hpow).trans_eq (by rw [← Real.rpow_natCast]; norm_num)
        have hClog_le : C_log + 3 ≤ P_all := by
          dsimp only [P_all]; linarith only [le_max_left C_log (max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ)))]
        calc 6 * (Real.log x) ^ C_log
            ≤ (Real.log x) ^ (3 : ℝ) * (Real.log x) ^ C_log :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = (Real.log x) ^ (3 + C_log) := (Real.rpow_add hlogx_pos 3 C_log).symm
          _ ≤ (Real.log x) ^ P_all :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) (by linarith only [hClog_le])
          _ ≤ x ^ (ε / 200) := hlog_master
          _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])
      have hinv : 6 / x ^ ε ≤ 1 / (Real.log x) ^ C_log := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε) (Real.rpow_pos_of_pos hlogx_pos C_log), one_mul]
        exact h6log
      calc 6 * Q * E = 6 * (Q * E) := by ring
        _ ≤ 6 * (K * L / x ^ ε) := mul_le_mul_of_nonneg_left hQE (by norm_num)
        _ = (6 / x ^ ε) * (K * L) := by ring
        _ ≤ (1 / (Real.log x) ^ C_log) * (K * L) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = K * L / (Real.log x) ^ C_log := by ring
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
    have hΔ_CΔ : Δ ≤ K * L / (Real.log x) ^ C_Δ := by
      dsimp only [Δ]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos C_Δ)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hCD_Δ)
    have hΔ_hi : Δ ≤ K * L / 2 := by
      dsimp only [Δ]
      have h2le : (2 : ℝ) ≤ (Real.log x) ^ C_D := by
        have h1 : (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hlogx_ge2
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) (by linarith only [hCD2]))
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2le
    have hΔ_lo : K * L / x ^ (ε / 100) ≤ Δ := by
      dsimp only [Δ]
      have hCD_le : C_D ≤ P_all := by
        have h1 : C_D ≤ max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ)) := le_max_left _ _
        have h2 : max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ)) ≤ max C_log (max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ))) :=
          le_max_right _ _
        dsimp only [P_all]; linarith only [h1, h2]
      have hlgD : (Real.log x) ^ C_D ≤ x ^ (ε / 100) := by
        calc (Real.log x) ^ C_D ≤ (Real.log x) ^ P_all :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hCD_le
          _ ≤ x ^ (ε / 200) := hlog_master
          _ ≤ x ^ (ε / 100) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos C_D) hlgD
    have hH_hi : (H : ℝ) ≤ (Q / M) * x ^ (ε / 100) := Nat.floor_le (by positivity)
    have hH_lo : (Q / M) * x ^ (ε / 100) - 1 ≤ (H : ℝ) := (Nat.sub_one_lt_floor _).le

    have hdisp_app := hdisp x Q E K L M Δ H H hx16 hKLM_lo hKLM_hi hK hL hM
      hQ1 hQ_le_x hE1 hE_le_x h6QE hΔ_nn hΔ_CΔ hH_lo hH_lo
      η lam β hη hlam hβ hη_r hlam_r hη_sw
    have hconv_db : DivisorBounded (2 * B₀ + 1) (convSeq K L η lam) :=
      convSeq_divisorBounded hK1 hL1 (by linarith only [hB₀]) hη hlam
    have hE1_app := hbfi1 x Q E K L M H hx16 hKLM_lo hKLM_hi hK hL hM
      hQ1 hQ_hi hQKL hKL_35 hE1 hE_le_x hH_hi (convSeq K L η lam) hconv_db
    have hE2_app := hbfi2 x Q E K L M Δ H η lam hx_e2 hKLM_lo hKLM_hi hK hL hM
      hQ_lo hQ_hi hQKL hLK hbranch rfl hΔ_lo hΔ_hi hH_lo hH_hi hη hlam
    have hE1_e10 : ‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ ≤
        C_E1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
      refine hE1_app.trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])) hQpos.le)
    have hrad : Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
        ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖) ≤
        (C_E1 + C_E2) * (K * L * x ^ (-(ε / 20))) ^ 2 := by
      have hsum : ‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
          ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖ ≤
          (C_E1 + C_E2) * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
        have heq : C_E1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) + C_E2 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) =
            (C_E1 + C_E2) * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by ring
        linarith only [hE1_e10, hE2_app, heq]
      have hmul := mul_le_mul_of_nonneg_left hsum hQpos.le
      refine hmul.trans_eq ?_
      have hsq : (x ^ (-(ε / 20))) ^ 2 = (x ^ (ε / 10))⁻¹ := by
        rw [← Real.rpow_natCast (x ^ (-(ε / 20))) 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_neg hxpos.le]
        congr 1; push_cast; ring
      rw [mul_pow (K * L) (x ^ (-(ε / 20))) 2, hsq]
      field_simp [hQpos.ne', (Real.rpow_pos_of_pos hxpos (ε / 10)).ne']
    have hsqrt_le : Real.sqrt (Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
        ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖)) ≤
        Real.sqrt (C_E1 + C_E2) * (K * L * x ^ (-(ε / 20))) := by
      calc Real.sqrt _ ≤ Real.sqrt ((C_E1 + C_E2) * (K * L * x ^ (-(ε / 20))) ^ 2) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt (C_E1 + C_E2) * Real.sqrt ((K * L * x ^ (-(ε / 20))) ^ 2) :=
            Real.sqrt_mul (by linarith only [hCE1, hCE2]) _
        _ = Real.sqrt (C_E1 + C_E2) * (K * L * x ^ (-(ε / 20))) := by
            rw [Real.sqrt_sq (by positivity)]
    have hlog_kill : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * x ^ (-(ε / 20)) ≤ 1 / (Real.log x) ^ A := by
      have hAkb_le : A + ((2 ^ (2 * kB) : ℕ) : ℝ) ≤ P_all := by
        have h1 : A + ((2 ^ (2 * kB) : ℕ) : ℝ) ≤ max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ)) := le_max_right _ _
        have h2 : max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ)) ≤ max C_log (max C_D (A + ((2 ^ (2 * kB) : ℕ) : ℝ))) :=
          le_max_right _ _
        dsimp only [P_all]; linarith only [h1, h2]
      have hprod : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ A ≤ x ^ (ε / 20) := by
        have hcast : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) = (Real.log x) ^ (((2 ^ (2 * kB) : ℕ) : ℝ)) := by
          dsimp only [kB]; rw [Real.rpow_natCast]
        rw [hcast, ← Real.rpow_add hlogx_pos, add_comm]
        calc (Real.log x) ^ (A + ((2 ^ (2 * kB) : ℕ) : ℝ))
            ≤ (Real.log x) ^ P_all :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hAkb_le
          _ ≤ x ^ (ε / 200) := hlog_master
          _ ≤ x ^ (ε / 20) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])
      rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos (ε / 20)) (Real.rpow_pos_of_pos hlogx_pos A), one_mul]
      exact hprod
    have herr_term : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * M *
        Real.sqrt (Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
          ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖)) ≤
        Real.sqrt (C_E1 + C_E2) * c₂ * (x / (Real.log x) ^ A) := by
      calc (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * M *
            Real.sqrt (Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
              ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖))
          ≤ (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * M *
              (Real.sqrt (C_E1 + C_E2) * (K * L * x ^ (-(ε / 20)))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = Real.sqrt (C_E1 + C_E2) * (K * L * M) * ((Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * x ^ (-(ε / 20))) := by ring
        _ ≤ Real.sqrt (C_E1 + C_E2) * (c₂ * x) * (1 / (Real.log x) ^ A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKLM_hi (by positivity)) hlog_kill (by positivity) (by positivity)
        _ = Real.sqrt (C_E1 + C_E2) * c₂ * (x / (Real.log x) ^ A) := by ring
    have htotal : C_disp * (x / (Real.log x) ^ A +
        (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * M *
          Real.sqrt (Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
            ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖))) ≤
        C_large * x / (Real.log x) ^ A := by
      have h1 : x / (Real.log x) ^ A +
          (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * M *
            Real.sqrt (Q * (‖tripleE1 a Q E M K L H (convSeq K L η lam)‖ +
              ‖tripleE2 a Q E M K L Δ H (convSeq K L η lam)‖)) ≤
          (1 + Real.sqrt (C_E1 + C_E2) * c₂) * (x / (Real.log x) ^ A) := by
        linarith only [herr_term]
      calc C_disp * _ ≤ C_disp * ((1 + Real.sqrt (C_E1 + C_E2) * c₂) * (x / (Real.log x) ^ A)) :=
            mul_le_mul_of_nonneg_left h1 hCdisp.le
        _ = C_large * x / (Real.log x) ^ A := by dsimp only [C_large]; ring
    exact (hdisp_app.trans htotal).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_large C_small) hxpos.le) (by positivity))
  ·
    have hx_le_X0 : x ≤ X₀ := (not_le.mp hxX0).le
    have hK_le_R0 : K ≤ R₀ := by
      have h1 : K ≤ K * L * M := by
        calc K = K * 1 * 1 := by ring
          _ ≤ K * L * M := mul_le_mul (mul_le_mul_of_nonneg_left hL1 hKpos.le) hM1 zero_le_one (by positivity)
      exact (h1.trans (hKLM_hi.trans (mul_le_mul_of_nonneg_left hx_le_X0 hc₂.le))).trans (le_max_right 1 _)
    have hL_le_R0 : L ≤ R₀ := by
      have h1 : L ≤ K * L * M := by
        calc L = 1 * L * 1 := by ring
          _ ≤ K * L * M := mul_le_mul (mul_le_mul_of_nonneg_right hK1 hLpos.le) hM1 zero_le_one (by positivity)
      exact (h1.trans (hKLM_hi.trans (mul_le_mul_of_nonneg_left hx_le_X0 hc₂.le))).trans (le_max_right 1 _)
    have hM_le_R0 : M ≤ R₀ := by
      have h1 : M ≤ K * L * M := by
        calc M = 1 * M := by ring
          _ ≤ (K * L) * M := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK1 hL1) hMpos.le
      exact (h1.trans (hKLM_hi.trans (mul_le_mul_of_nonneg_left hx_le_X0 hc₂.le))).trans (le_max_right 1 _)
    have hcardQ : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ ((dyadicIoc Q).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      exact (h1.trans (card_dyadicIoc_le hQpos.le)).trans (by linarith only [hQ_le_x, hx_le_X0])
    have hsum_le : ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖trilinearDisc a q K L M η lam β‖ ≤
        (2 * X₀) * (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) := by
      have hpt : ∀ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖trilinearDisc a q K L M η lam β‖ ≤ 2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3 := by
        intro q hq
        have hq1 : 1 ≤ q := (mem_dyadicIoc_bounds hQ1 (Finset.mem_filter.mp hq).1).1
        exact trilinearDisc_trivial_bound a (by linarith only [hB₀]) hK1 hL1 hM1 hK_le_R0 hL_le_R0 hM_le_R0 hq1 hη hlam hβ
      calc ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
            ‖trilinearDisc a q K L M η lam β‖
          ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) := Finset.sum_le_sum hpt
        _ = (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) *
              (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * X₀) * (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) :=
              mul_le_mul_of_nonneg_right hcardQ (by positivity)
    have hrat : 16 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A := by
      have hlg : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
        Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hx_le_X0) hA.le
      calc 16 / (Real.log X₀) ^ A ≤ 16 / (Real.log x) ^ A :=
            div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hlogx_pos A) hlg
        _ ≤ x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_right hx16 (by positivity)
    have hCsm_nn : 0 ≤ C_small := by dsimp only [C_small]; positivity
    have hfin : (2 * X₀) * (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3) ≤ C_small * x / (Real.log x) ^ A := by
      calc (2 * X₀) * (2 * (2 * R₀) ^ 3 * ((2 * R₀) ^ B₀) ^ 3)
          = C_small * (16 / (Real.log X₀) ^ A) := by
            dsimp only [C_small]
            field_simp [(Real.rpow_pos_of_pos hlogX0_pos A).ne']
        _ ≤ C_small * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hrat hCsm_nn
        _ = C_small * x / (Real.log x) ^ A := by ring
    exact (hsum_le.trans hfin).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_large C_small) hxpos.le) (by positivity))


theorem propTripleRough_proved : Conjectures.Goldbach.Maynard11over21.LemmaTripleCombinedHyp :=
  lemmaTripleCombined

end
end Conjectures.Goldbach.Maynard11over21.TripleRoughMain
