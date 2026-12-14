import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFIReduction













namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0

open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform

noncomputable section


def tripleE2GtRecip (a : ℤ) (Q E M K L Δ : ℝ) (H₂ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
              ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
            α n₁ * star (α n₂) *
              ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂



lemma h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd {m n₁ n₂ : ℕ} (hlt : n₂ < n₁)
    (hdvd : ((m : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) :
    m * ((n₁ - n₂) / m) + n₂ = n₁ := by
  have hdvdN : m ∣ (n₁ - n₂) := by
    have hsub : ((n₁ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) := Int.ofNat_sub hlt.le
    rw [← hsub] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  rw [Nat.mul_div_cancel' hdvdN]
  omega


private lemma card_n2_cong_le {Q E K L Δ : ℝ} {q e n₁ : ℕ}
    (hQ : 1 ≤ Q) (hE : 1 ≤ E) (hKL : 1 ≤ K * L) (hQE : Q * E ≤ K * L)
    (hq_lo : Q / 2 < (q : ℝ)) (he_gt : E < (e : ℝ)) :
    (((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
        Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
        ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁)).card : ℝ) ≤ 9 * (K * L) / (Q * E) := by
  have hqe_pos : 0 < q * e := Nat.mul_pos
    (by exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith))
    (by exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith))
  have hsub : (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
        Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
        ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁) ⊆
      (Finset.Icc 1 ⌊4 * K * L⌋₊).filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))) := by
    intro n₂ hn₂
    obtain ⟨hmem, _, _, hdvd, _, _⟩ := Finset.mem_filter.mp hn₂
    have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by exact_mod_cast hKL)
    have h1 := (Finset.mem_Ioc.mp hmem).1
    have h2 := (Finset.mem_Ioc.mp hmem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, ?_⟩
    obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by linarith⟩
  have hcard1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (card_cong_Icc_le ⌊4 * K * L⌋₊ (q * e) hqe_pos (n₁ : ℤ))
  have hQ0 : 0 < Q := by linarith
  have hE0 : 0 < E := by linarith
  have hKL0 : 0 < K * L := by linarith
  have h4KL0 : 0 ≤ 4 * K * L := by linarith
  have hfl : (⌊4 * K * L⌋₊ : ℝ) ≤ 4 * K * L := Nat.floor_le h4KL0
  have hqe_ge : Q * E / 2 ≤ ((q * e : ℕ) : ℝ) := by
    push_cast
    have := mul_le_mul hq_lo.le he_gt.le (by positivity) (by positivity)
    linarith
  have hdiv : (⌊4 * K * L⌋₊ : ℝ) / ((q * e : ℕ) : ℝ) ≤ 8 * (K * L) / (Q * E) := by
    calc (⌊4 * K * L⌋₊ : ℝ) / ((q * e : ℕ) : ℝ)
        ≤ (4 * K * L) / (Q * E / 2) := div_le_div₀ h4KL0 hfl (by positivity) hqe_ge
      _ = 8 * (K * L) / (Q * E) := by ring
  have h1_le : (1 : ℝ) ≤ (K * L) / (Q * E) := (one_le_div (by positivity)).mpr hQE
  linarith [show 9 * (K * L) / (Q * E) = (K * L) / (Q * E) + 8 * (K * L) / (Q * E) by ring]



theorem tripleE2Gt_sub_recip_le :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ {a : ℤ} {Q E M K L Δ M_α : ℝ} {H₂ : ℕ} {α : ℕ → ℂ},
        1 ≤ Q → 1 ≤ E → 1 ≤ K → 1 ≤ L → Q * E ≤ K * L → 0 < Δ → 1 ≤ H₂ → 0 ≤ M_α →
        (∀ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖α n‖ ≤ M_α) →
        ‖tripleE2Gt a Q E M K L Δ H₂ α - tripleE2GtRecip a Q E M K L Δ H₂ α‖ ≤
          C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 := by
  obtain ⟨C₀, hC₀, hbd0⟩ := SwitchSqrt.bumpHat_decay 0
  refine ⟨3456 * Real.pi * C₀, by positivity, ?_⟩
  intro a Q E M K L Δ M_α H₂ α hQ hE hK hL hQE _hΔ hH₂ hMα hα
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hbh : ∀ ξ : ℝ, ‖SwitchSqrt.bumpHat ξ‖ ≤ C₀ := fun ξ => by
    have := hbd0 ξ; simpa using this
  unfold tripleE2Gt tripleE2GtRecip
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_e : ∀ e ∈ sqfreeDyadic E,
      ‖∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) -
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖ ≤
        (1728 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / (Q ^ 2 * E) := by
    intro e he
    have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_q : ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        ‖((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) -
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖ ≤
          (576 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / (Q ^ 3 * E) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      by_cases hb0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
      · simp [hb0]; positivity
      have hq_lo : Q / 2 < (q : ℝ) := by
        have hlt : (1 / 2 : ℝ) < (q : ℝ) / Q := by
          by_contra hle; exact hb0 (SwitchSqrt.bumpFun_eq_zero_of_le (not_lt.mp hle))
        have := (lt_div_iff₀ hQpos).mp hlt; linarith
      rw [← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (SwitchSqrt.bumpFun_nonneg _) (Nat.cast_nonneg q))]
      have hbf_q : SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q := by
        calc SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ)
            ≤ 1 / (Q / 2) := div_le_div₀ zero_le_one (SwitchSqrt.bumpFun_le_one _) (by positivity) hq_lo.le
          _ = 2 / Q := by ring
      rw [← Finset.sum_sub_distrib]
      refine (mul_le_mul hbf_q (d := (4 * K * L) * (9 * (K * L) / (Q * E)) *
          (M_α ^ 2 * (2 * (H₂ : ℝ)) * C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L)))))
          ?_ (norm_nonneg _) (by positivity)).trans_eq ?_
      · refine (norm_sum_le _ _).trans ?_
        have hper_n1 : ∀ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            ‖∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
              α n₁ * star (α n₂) *
                ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                  SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) -
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
              α n₁ * star (α n₂) *
                ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                  SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                    recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖ ≤
              (9 * (K * L) / (Q * E)) * (M_α ^ 2 * (2 * (H₂ : ℝ)) * C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L)))) := by
          intro n₁ hn₁
          obtain ⟨hn1_mem, hn1_cop⟩ := Finset.mem_filter.mp hn₁
          have hn1_gt : K * L < (n₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hn1_mem).1)
          have hn1_pos : 0 < n₁ := by exact_mod_cast (show (0 : ℝ) < (n₁ : ℝ) by linarith)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hper_n2 : ∀ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
              ‖α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) -
                α n₁ * star (α n₂) *
                  ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖ ≤
                M_α ^ 2 * (2 * (H₂ : ℝ)) * C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L))) := by
            intro n₂ hn₂
            obtain ⟨hn2_mem, _, hcop12, hdvd, _, hlt⟩ := Finset.mem_filter.mp hn₂
            rw [← mul_sub, norm_mul, norm_mul, norm_star]
            have hα12 : ‖α n₁‖ * ‖α n₂‖ ≤ M_α ^ 2 := by
              rw [sq]; exact mul_le_mul (hα n₁ hn1_mem) (hα n₂ hn2_mem) (norm_nonneg _) hMα
            rw [← Finset.sum_sub_distrib]
            refine (mul_le_mul hα12 (d := (2 * (H₂ : ℝ)) * (C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L)))))
              ?_ (norm_nonneg _) (sq_nonneg M_α)).trans_eq (by ring)
            refine (norm_sum_le _ _).trans ?_
            have hper_h : ∀ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) -
                  SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                    recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖ ≤
                  C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L))) := by
              intro h hh
              have hmem := (Finset.mem_erase.mp hh).2
              have hh_abs : |(h : ℝ)| ≤ (H₂ : ℝ) := by
                rw [abs_le]; exact ⟨by exact_mod_cast (Finset.mem_Icc.mp hmem).1, by exact_mod_cast (Finset.mem_Icc.mp hmem).2⟩
              have heq : q * (((n₁ - n₂) / (q * e)) * e) + 1 * n₂ = n₁ := by
                have h1 := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd
                rw [one_mul]; linarith [show q * (((n₁ - n₂) / (q * e)) * e) = (q * e) * ((n₁ - n₂) / (q * e)) by ring]
              have hrec := bezout_reciprocity_phase hq1 hn1_pos (Nat.Coprime.coprime_mul_right_right hn1_cop)
                (by simpa [one_mul] using hcop12) heq a h
              have hrp_eq : recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂ =
                  (letI : NeZero n₁ := ⟨hn1_pos.ne'⟩
                   ZMod.stdAddChar ((((a * h : ℤ) : ZMod n₁) * ((((n₁ - n₂) / (q * e)) * e : ℕ) : ZMod n₁)) *
                     ((1 * n₂ : ℕ) : ZMod n₁)⁻¹)) := by
                unfold recipPhase; simp only [hn1_pos, ↓reduceDIte]
              rw [← mul_sub, hrec, ← hrp_eq,
                show SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (n₁ : ℝ))) *
                    recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂ -
                  recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂ =
                  (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (n₁ : ℝ))) - 1) *
                    recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂ by ring,
                norm_mul, norm_mul]
              have hlin := norm_eC_sub_one_le (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (n₁ : ℝ)))
              have hlin2 : ‖SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (n₁ : ℝ))) - 1‖ ≤
                  4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L)) := by
                refine hlin.trans ?_
                rw [abs_div, abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hq1 : (0 : ℝ) < (q : ℝ)),
                  abs_of_pos (by exact_mod_cast hn1_pos : (0 : ℝ) < (n₁ : ℝ)),
                  show |(a : ℝ)| = (a.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
                have hnum : (a.natAbs : ℝ) * |(h : ℝ)| ≤ (a.natAbs : ℝ) * (H₂ : ℝ) :=
                  mul_le_mul_of_nonneg_left hh_abs (Nat.cast_nonneg _)
                have hden : (Q / 2) * (K * L) ≤ (q : ℝ) * (n₁ : ℝ) :=
                  mul_le_mul hq_lo.le hn1_gt.le (by positivity) (by positivity)
                calc 2 * Real.pi * ((a.natAbs : ℝ) * |(h : ℝ)| / ((q : ℝ) * (n₁ : ℝ)))
                    ≤ 2 * Real.pi * ((a.natAbs : ℝ) * (H₂ : ℝ) / ((Q / 2) * (K * L))) :=
                      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) (by positivity)
                  _ = 4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L)) := by ring
              calc ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ))‖ *
                    (‖SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (n₁ : ℝ))) - 1‖ *
                      ‖recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂‖)
                  ≤ C₀ * ((4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L))) * 1) :=
                    mul_le_mul (hbh _) (mul_le_mul hlin2 (norm_recipPhase_le_one _ _ _ _ _ _ _) (norm_nonneg _) (by positivity))
                      (by positivity) hC₀.le
                _ = C₀ * (4 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * (K * L))) := by ring
            refine (Finset.sum_le_sum hper_h).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_h : (((Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0).card : ℝ) ≤ 2 * (H₂ : ℝ) := by
              have h0 : (0 : ℤ) ∈ Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hc : ((Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0).card = 2 * H₂ := by
                rw [Finset.card_erase_of_mem h0, Int.card_Icc]; omega
              rw [hc]; push_cast; exact le_rfl
            exact mul_le_mul_of_nonneg_right hcard_h (by positivity)
          refine (Finset.sum_le_sum hper_n2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_n2_cong_le hQ hE hKL1 hQE hq_lo he_gt) (by positivity)
        refine (Finset.sum_le_sum hper_n1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_n1 : (((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e))).card : ℝ) ≤
            4 * K * L := by
          have h1 : ((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e))).card ≤ ⌊4 * K * L⌋₊ :=
            (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        exact (mul_le_mul_of_nonneg_right hcard_n1 (by positivity)).trans_eq (by ring)
      · field_simp [hQpos.ne', hEpos.ne', (show 0 < K * L by linarith).ne']; ring
    refine (Finset.sum_le_sum hper_q).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_q : (((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 3 * Q := by
      have h1 : ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊3 * Q⌋₊ :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    calc _ ≤ (3 * Q) * ((576 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / (Q ^ 3 * E)) :=
          mul_le_mul_of_nonneg_right hcard_q (by positivity)
      _ = (1728 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / (Q ^ 2 * E) := by
          field_simp [hQpos.ne', hEpos.ne']; ring
  refine (Finset.sum_le_sum hper_e).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
    have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ :=
      (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  calc _ ≤ (2 * E) * ((1728 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / (Q ^ 2 * E)) :=
        mul_le_mul_of_nonneg_right hcard_e (by positivity)
    _ = (3456 * Real.pi * C₀) * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 := by
        field_simp [hQpos.ne', hEpos.ne']; ring


def tripleE2DyadBlock (a : ℤ) (Q E M K L Δ : ℝ) (s_h : ℤ) (H_cur : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
              ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
            α n₁ * star (α n₂) *
              ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                  SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂


private lemma sum_Icc_eq_dyadPhi_sub_tail {H₂ : ℕ} (hH₂ : 1 ≤ H₂) (F : ℤ → ℂ) :
    let m_H := Nat.log 2 H₂ + 1
    (∑ h ∈ Finset.Icc (1 : ℤ) (H₂ : ℤ), F h) -
      (∑ j ∈ Finset.range (m_H + 1),
        ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
          (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) * F h) =
      -(∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
        (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) * F h) := by
  intro m_H
  have hlt_pow : H₂ < 2 ^ m_H := Nat.lt_pow_succ_log_self one_lt_two H₂
  have hBig : (∑ j ∈ Finset.range (m_H + 1),
        ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
          (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) * F h) =
      ∑ h ∈ Finset.Icc (1 : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
        (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) * F h := by
    have hext : ∀ j ∈ Finset.range (m_H + 1),
        (∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
            (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) * F h) =
          ∑ h ∈ Finset.Icc (1 : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
            (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) * F h := by
      intro j hj
      have hjle : j ≤ m_H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_le : (2 ^ j : ℕ) ≤ 2 ^ m_H := Nat.pow_le_pow_right (by norm_num) hjle
      refine Finset.sum_subset (fun h hh => ?_) (fun h hh hnot => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      · have h1 := (Finset.mem_Icc.mp hh).1
        have hgt : 2 * ((2 ^ j : ℕ) : ℤ) < h := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hle⟩)
        have hdiv : (2 : ℝ) ≤ |(h : ℝ) / ((2 ^ j : ℕ) : ℝ)| := by
          have hp : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          rw [abs_of_pos (div_pos (by exact_mod_cast (show (0 : ℤ) < h by omega)) hp), le_div_iff₀ hp]
          exact_mod_cast hgt.le
        rw [DistributionSwitch.dyadPhi_zero_large hdiv, Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← Finset.sum_mul]
    congr 1
    have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by
      have hge1 : (1 : ℤ) ≤ h := (Finset.mem_Icc.mp hh).1
      rw [abs_of_pos (by exact_mod_cast (show (0 : ℤ) < h by omega))]
      exact_mod_cast hge1
    have hsum := DistributionSwitch.sum_dyadPhi m_H h1
    rw [← Complex.ofReal_sum]
    congr 1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum
  rw [hBig]
  have hsplit : (∑ h ∈ Finset.Icc (1 : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
        (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) * F h) =
      (∑ h ∈ Finset.Icc (1 : ℤ) (H₂ : ℤ), F h) +
      (∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
        (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) * F h) := by
    have hunion : Finset.Icc (1 : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)) =
        Finset.Icc (1 : ℤ) (H₂ : ℤ) ∪ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)) := by
      ext h; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (H₂ : ℤ)) (Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
    refine congrArg (· + ∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
        (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) * F h) ?_
    refine Finset.sum_congr rfl fun h hh => ?_
    have h1 := (Finset.mem_Icc.mp hh).1
    have h2 := (Finset.mem_Icc.mp hh).2
    have hle1 : |(h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)| ≤ 1 := by
      have hp : (0 : ℝ) < ((2 ^ m_H : ℕ) : ℝ) := by positivity
      rw [abs_of_pos (div_pos (by exact_mod_cast (show (0 : ℤ) < h by omega)) hp), div_le_one hp]
      exact_mod_cast (h2.trans (by omega : (H₂ : ℤ) ≤ ((2 ^ m_H : ℕ) : ℤ)))
    rw [DistributionSwitch.freqCutoff_eq_one hle1, Complex.ofReal_one, one_mul]
  rw [hsplit]; ring


private lemma tripleE2GtRecip_sub_dyadic_eq {a : ℤ} {Q E M K L Δ : ℝ} {H₂ : ℕ}
    (hH₂ : 1 ≤ H₂) (α : ℕ → ℂ) :
    let m_H : ℕ := Nat.log 2 H₂ + 1
    tripleE2GtRecip a Q E M K L Δ H₂ α -
      (∑ j ∈ Finset.range (m_H + 1),
        (tripleE2DyadBlock a Q E M K L Δ 1 (2 ^ j) α +
         tripleE2DyadBlock a Q E M K L Δ (-1) (2 ^ j) α)) =
      ∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  (-(∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
                      (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                        (SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                          recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂)) -
                   (∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
                      (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                        (SwitchSqrt.bumpHat (((-(1 : ℤ) * h : ℤ) : ℝ) * M / (q : ℝ)) *
                          recipPhase n₁ (-a) h ((n₁ - n₂) / (q * e)) e 1 n₂))) := by
  intro m_H
  unfold tripleE2GtRecip tripleE2DyadBlock

  have hcomm_j : (∑ j ∈ Finset.range (m_H + 1),
        ((∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                      ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                    α n₁ * star (α n₂) *
                      ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
                        (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) *
                          SwitchSqrt.bumpHat (((1 * h : ℤ) : ℝ) * M / (q : ℝ)) *
                          recipPhase n₁ (1 * a) h ((n₁ - n₂) / (q * e)) e 1 n₂) +
         (∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                      ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                    α n₁ * star (α n₂) *
                      ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
                        (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) *
                          SwitchSqrt.bumpHat (((-1 * h : ℤ) : ℝ) * M / (q : ℝ)) *
                          recipPhase n₁ (-1 * a) h ((n₁ - n₂) / (q * e)) e 1 n₂))) =
      ∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                α n₁ * star (α n₂) *
                  ((∑ j ∈ Finset.range (m_H + 1),
                      ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
                        (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) *
                          (SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                            recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂)) +
                   (∑ j ∈ Finset.range (m_H + 1),
                      ∑ h ∈ DistributionSwitch.positiveFreq (2 ^ j),
                        (DistributionSwitch.dyadPhi ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℂ) *
                          (SwitchSqrt.bumpHat (((-(1 : ℤ) * h : ℤ) : ℝ) * M / (q : ℝ)) *
                            recipPhase n₁ (-a) h ((n₁ - n₂) / (q * e)) e 1 n₂))) := by
    rw [Finset.sum_add_distrib]
    have hcomm1 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ),
        (∑ j ∈ Finset.range (m_H + 1),
          ∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                      ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                    α n₁ * star (α n₂) * F j e q n₁ n₂) =
        ∑ e ∈ sqfreeDyadic E,
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
              ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                    Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                    ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                  α n₁ * star (α n₂) * ∑ j ∈ Finset.range (m_H + 1), F j e q n₁ n₂ := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [hcomm1, hcomm1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← mul_add]; congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by simp [mul_assoc]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by simp [mul_assoc]
  rw [hcomm_j, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [← mul_sub]; congr 1

  have hsplit_h : (∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
          recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂) =
      (∑ h ∈ Finset.Icc (1 : ℤ) (H₂ : ℤ),
        SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
          recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂) +
      (∑ h ∈ Finset.Icc (1 : ℤ) (H₂ : ℤ),
        SwitchSqrt.bumpHat (((-(1 : ℤ) * h : ℤ) : ℝ) * M / (q : ℝ)) *
          recipPhase n₁ (-a) h ((n₁ - n₂) / (q * e)) e 1 n₂) := by
    have hunion : (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0 =
        Finset.Icc (1 : ℤ) (H₂ : ℤ) ∪ Finset.Icc (-(H₂ : ℤ)) (-1) := by
      ext h; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (H₂ : ℤ)) (Finset.Icc (-(H₂ : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega
    rw [hunion, Finset.sum_union hdisj]
    refine congrArg (_ + ·) ?_
    refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
    · intro h hh; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h₁ _ h₂ _ heq; omega
    · intro h hh; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
      exact ⟨-h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg h⟩
    · intro h _
      have hrp_neg : recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂ =
          recipPhase n₁ (-a) (-h) ((n₁ - n₂) / (q * e)) e 1 n₂ := by
        unfold recipPhase; split_ifs with hc
        · have : NeZero n₁ := ⟨hc.ne'⟩
          exact congrArg ZMod.stdAddChar (congrArg (· * _) (congrArg (· * _) (by push_cast; ring)))
        · rfl
      rw [hrp_neg]
      exact congrArg (· * _) (congrArg SwitchSqrt.bumpHat (by push_cast; ring))
  rw [hsplit_h]
  have hs1 := sum_Icc_eq_dyadPhi_sub_tail hH₂ (fun h =>
    SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
      recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂)
  have hs2 := sum_Icc_eq_dyadPhi_sub_tail hH₂ (fun h =>
    SwitchSqrt.bumpHat (((-(1 : ℤ) * h : ℤ) : ℝ) * M / (q : ℝ)) *
      recipPhase n₁ (-a) h ((n₁ - n₂) / (q * e)) e 1 n₂)
  dsimp only at hs1 hs2
  have hsub : ∀ x₁ x₂ y₁ y₂ : ℂ, (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := fun _ _ _ _ => by ring
  rw [hsub, hs1, hs2]; ring


theorem tripleE2GtRecip_dyadic_H_split (N_dec : ℕ) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {a : ℤ} {Q E M K L Δ M_α : ℝ} {H₂ : ℕ} {α : ℕ → ℂ},
        1 ≤ Q → 1 ≤ E → 1 ≤ M → 1 ≤ K → 1 ≤ L → Q * E ≤ K * L → 0 < Δ → 1 ≤ H₂ → 0 ≤ M_α →
        (∀ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖α n‖ ≤ M_α) →
        ‖tripleE2GtRecip a Q E M K L Δ H₂ α -
          (∑ j ∈ Finset.range (Nat.log 2 H₂ + 2),
            (tripleE2DyadBlock a Q E M K L Δ 1 (2 ^ j) α +
             tripleE2DyadBlock a Q E M K L Δ (-1) (2 ^ j) α))‖ ≤
          C_dec * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
            (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
  obtain ⟨C_N, hCN, hbdN⟩ := SwitchSqrt.bumpHat_decay N_dec
  refine ⟨3456 * C_N, by positivity, ?_⟩
  intro a Q E M K L Δ M_α H₂ α hQ hE hM hK hL hQE _hΔ hH₂ hMα hα
  set m_H : ℕ := Nat.log 2 H₂ + 1
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hpow_le : 2 ^ m_H ≤ 2 * H₂ := by
    have h1 := Nat.pow_log_le_self 2 (by omega : H₂ ≠ 0)
    dsimp only [m_H]; rw [pow_succ]; omega
  rw [tripleE2GtRecip_sub_dyadic_eq hH₂ α]

  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1728 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
      (Q * E * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)) fun e he => ?_).trans ?_
  · have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (576 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
        (Q ^ 2 * E * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)) fun q hq => ?_).trans ?_
    · have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hq_le : (q : ℝ) ≤ 3 * Q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans (Nat.floor_le (by positivity))
      by_cases hb0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
      · simp [hb0]; positivity
      have hq_lo : Q / 2 < (q : ℝ) := by
        have hlt : (1 / 2 : ℝ) < (q : ℝ) / Q := by
          by_contra hle; exact hb0 (SwitchSqrt.bumpFun_eq_zero_of_le (not_lt.mp hle))
        have := (lt_div_iff₀ hQpos).mp hlt; linarith
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (SwitchSqrt.bumpFun_nonneg _) (Nat.cast_nonneg q))]
      have hbf_q : SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q := by
        calc SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ)
            ≤ 1 / (Q / 2) := div_le_div₀ zero_le_one (SwitchSqrt.bumpFun_le_one _) (by positivity) hq_lo.le
          _ = 2 / Q := by ring
      have htail_h : ∀ (a' s : ℤ) (n₁ n₂ : ℕ), s.natAbs = 1 →
          ‖∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
              (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                (SwitchSqrt.bumpHat (((s * h : ℤ) : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ a' h ((n₁ - n₂) / (q * e)) e 1 n₂)‖ ≤
            (4 * (H₂ : ℝ)) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
        intro a' s n₁ n₂ hs
        refine (norm_sum_le _ _).trans ?_
        have hper_h : ∀ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
            ‖(DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                (SwitchSqrt.bumpHat (((s * h : ℤ) : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ a' h ((n₁ - n₂) / (q * e)) e 1 n₂)‖ ≤
              C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec := by
          intro h hh
          have hh_gt : (H₂ : ℝ) < (h : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hh).1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hMpos' : 0 < M := by linarith
          have harg : (H₂ : ℝ) * M / (3 * Q) ≤ |((s * h : ℤ) : ℝ) * M / (q : ℝ)| := by
            have hs_abs : |(s : ℝ)| = 1 := by
              rw [show |(s : ℝ)| = (s.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], hs]; simp
            have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
            push_cast
            rw [abs_div, abs_mul, abs_mul, hs_abs, one_mul,
              abs_of_pos hh_pos,
              abs_of_pos hMpos',
              abs_of_pos (by exact_mod_cast hq1 : (0 : ℝ) < (q : ℝ))]
            exact div_le_div₀ (mul_nonneg hh_pos.le hMpos'.le) (mul_le_mul_of_nonneg_right hh_gt.le hMpos'.le)
              (by exact_mod_cast hq1) hq_le
          have hbh_bd : ‖SwitchSqrt.bumpHat (((s * h : ℤ) : ℝ) * M / (q : ℝ))‖ ≤
              C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec :=
            (hbdN _).trans (div_le_div_of_nonneg_left hCN.le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) N_dec))
          calc |DistributionSwitch.freqCutoff _| * (‖SwitchSqrt.bumpHat _‖ * ‖recipPhase _ _ _ _ _ _ _‖)
              ≤ 1 * ((C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) * 1) :=
                mul_le_mul (DistributionSwitch.abs_freqCutoff_le_one _)
                  (mul_le_mul hbh_bd (norm_recipPhase_le_one _ _ _ _ _ _ _) (norm_nonneg _) (by positivity))
                  (by positivity) zero_le_one
            _ = C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec := by ring
        refine (Finset.sum_le_sum hper_h).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_t : ((Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ))).card : ℝ) ≤ 4 * (H₂ : ℝ) := by
          have h1 : (Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ))).card ≤ 4 * H₂ := by
            rw [Int.card_Ioc]; omega
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right hcard_t (by positivity)
      refine (mul_le_mul hbf_q (d := (4 * K * L) * (9 * (K * L) / (Q * E)) *
          (M_α ^ 2 * (8 * (H₂ : ℝ) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)))) ?_ (norm_nonneg _) (by positivity)).trans_eq ?_
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => (9 * (K * L) / (Q * E)) *
            (M_α ^ 2 * (8 * (H₂ : ℝ) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)))) fun n₁ hn₁ => ?_).trans ?_
        · obtain ⟨hn1_mem, _⟩ := Finset.mem_filter.mp hn₁
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum (g := fun _ => M_α ^ 2 *
              (8 * (H₂ : ℝ) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec))) fun n₂ hn₂ => ?_).trans ?_
          · obtain ⟨hn2_mem, _⟩ := Finset.mem_filter.mp hn₂
            rw [norm_mul, norm_mul, norm_star]
            have hα12 : ‖α n₁‖ * ‖α n₂‖ ≤ M_α ^ 2 := by
              rw [sq]; exact mul_le_mul (hα n₁ hn1_mem) (hα n₂ hn2_mem) (norm_nonneg _) hMα
            have ht1 := htail_h a 1 n₁ n₂ rfl
            have ht2 := htail_h (-a) (-1) n₁ n₂ rfl
            simp only [one_mul] at ht1
            set S₁ : ℂ := ∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
              (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                (SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ a h ((n₁ - n₂) / (q * e)) e 1 n₂)
            set S₂ : ℂ := ∑ h ∈ Finset.Ioc (H₂ : ℤ) (2 * ((2 ^ m_H : ℕ) : ℤ)),
              (DistributionSwitch.freqCutoff ((h : ℝ) / ((2 ^ m_H : ℕ) : ℝ)) : ℂ) *
                (SwitchSqrt.bumpHat (((-(1 : ℤ) * h : ℤ) : ℝ) * M / (q : ℝ)) *
                  recipPhase n₁ (-a) h ((n₁ - n₂) / (q * e)) e 1 n₂)
            have hboth : ‖-S₁ - S₂‖ ≤ 8 * (H₂ : ℝ) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
              calc ‖-S₁ - S₂‖ ≤ ‖-S₁‖ + ‖S₂‖ := norm_sub_le _ _
                _ = ‖S₁‖ + ‖S₂‖ := by rw [norm_neg]
                _ ≤ (4 * (H₂ : ℝ)) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) +
                      (4 * (H₂ : ℝ)) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := add_le_add ht1 ht2
                _ = 8 * (H₂ : ℝ) * (C_N / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by ring
            exact mul_le_mul hα12 hboth (norm_nonneg _) (sq_nonneg M_α)
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (card_n2_cong_le hQ hE hKL1 hQE hq_lo he_gt) (by positivity)
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_n1 : (((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e))).card : ℝ) ≤
              4 * K * L := by
            have h1 : ((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e))).card ≤ ⌊4 * K * L⌋₊ :=
              (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
            exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
          exact (mul_le_mul_of_nonneg_right hcard_n1 (by positivity)).trans_eq (by ring)
      · field_simp [hQpos.ne', hEpos.ne', (show (0 : ℝ) < (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec by positivity).ne']; ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_q : (((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 3 * Q := by
        have h1 : ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊3 * Q⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      calc _ ≤ (3 * Q) * ((576 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
                (Q ^ 2 * E * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)) :=
            mul_le_mul_of_nonneg_right hcard_q (by positivity)
        _ = (1728 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
              (Q * E * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
            field_simp [hQpos.ne', hEpos.ne', (show (0 : ℝ) < (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec by positivity).ne']; ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
      have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ :=
        (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    calc _ ≤ (2 * E) * ((1728 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
              (Q * E * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)) :=
          mul_le_mul_of_nonneg_right hcard_e (by positivity)
      _ = (3456 * C_N) * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
            (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
          field_simp [hQpos.ne', hEpos.ne', (show (0 : ℝ) < (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec by positivity).ne']; ring



end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
