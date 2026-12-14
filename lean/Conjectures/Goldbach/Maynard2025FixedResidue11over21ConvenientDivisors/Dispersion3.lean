import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Dispersion3Part2
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
section Dispersion3
private lemma d3_crt_dvd_card_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (n₁ : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (((dyadicIoc N).filter (fun n₂ : ℕ => p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))).card : ℝ) ≤
      2 * N / ((p * q : ℕ) : ℝ) + 1 := by
  have : NeZero q := ⟨by omega⟩
  let r₀ : ℤ := (n₁ : ℤ) * (p : ℤ) * ((((p : ZMod q)⁻¹).val : ℕ) : ℤ)
  have hsub : (dyadicIoc N).filter (fun n₂ : ℕ => p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) ⊆
      (dyadicIoc N).filter (fun n₂ : ℕ => ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - r₀) := by
    intro n₂ hn₂
    obtain ⟨hn2_dy, hpn2, hqn⟩ := Finset.mem_filter.mp hn₂
    refine Finset.mem_filter.mpr ⟨hn2_dy, ?_⟩
    have hp_dvd : (p : ℤ) ∣ (n₂ : ℤ) - r₀ := by
      have h1 : (p : ℤ) ∣ (n₂ : ℤ) := Int.natCast_dvd_natCast.mpr hpn2
      have h2 : (p : ℤ) ∣ r₀ := by
        dsimp only [r₀]; exact dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) (n₁ : ℤ)) _
      exact dvd_sub h1 h2
    have hq_dvd : (q : ℤ) ∣ (n₂ : ℤ) - r₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hqn' : ((n₂ : ZMod q) : ZMod q) = (n₁ : ZMod q) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n₁ : ℤ) - (n₂ : ℤ)) q).mpr hqn
        push_cast at h0; exact (sub_eq_zero.mp h0).symm
      have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
      have hinv : (p : ZMod q) * (p : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
      dsimp only [r₀]; push_cast
      rw [ZMod.natCast_zmod_val, hqn', mul_assoc, hinv, mul_one, sub_self]
    simpa [Nat.cast_mul] using (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hp_dvd hq_dvd
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_ap_dyadicIoc_dvd_le (Nat.mul_pos hp hq) r₀ hN)


private noncomputable def d3MainBadW (B₀ x Q Δ : ℝ) (q r₁ r₂ n₁ n₂ : ℕ) : ℝ :=
  if Q / 2 < (q : ℝ) ∧ Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
     IsRoughGt (z0Param x) r₁ ∧ IsRoughGt (z0Param x) r₂ ∧
     IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ ∧
     (¬ Nat.Coprime r₁ r₂ ∨ ¬ Nat.Coprime r₁ q ∨ ¬ Nat.Coprime r₂ q ∨
      ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨
      |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
  then (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
    (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
    (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
  else 0

private lemma d3MainBadW_nonneg {B₀ x Q Δ : ℝ} (q r₁ r₂ n₁ n₂ : ℕ) :
    0 ≤ d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
  unfold d3MainBadW
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  · exact le_rfl

private lemma d3MainBadW_symm {B₀ x Q Δ : ℝ} (q r₁ r₂ n₁ n₂ : ℕ) :
    d3MainBadW B₀ x Q Δ q r₂ r₁ n₂ n₁ = d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
  unfold d3MainBadW
  have hiff : (Q / 2 < (q : ℝ) ∧ Nat.Coprime n₂ q ∧ Nat.Coprime n₁ q ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧
        IsRoughGt (z0Param x) r₂ ∧ IsRoughGt (z0Param x) r₁ ∧
        IsRoughGt (z0Param x) n₂ ∧ IsRoughGt (z0Param x) n₁ ∧
        (¬ Nat.Coprime r₂ r₁ ∨ ¬ Nat.Coprime r₂ q ∨ ¬ Nat.Coprime r₁ q ∨
         ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ n₁ ∨
         |(n₂ : ℝ) - (n₁ : ℝ)| < Δ)) ↔
      (Q / 2 < (q : ℝ) ∧ Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        IsRoughGt (z0Param x) r₁ ∧ IsRoughGt (z0Param x) r₂ ∧
        IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ ∧
        (¬ Nat.Coprime r₁ r₂ ∨ ¬ Nat.Coprime r₁ q ∨ ¬ Nat.Coprime r₂ q ∨
         ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨
         |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)) := by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, hor⟩
      refine ⟨h1, h3, h2, by simpa [neg_sub] using dvd_neg.mpr h4, h6, h5, h8, h7, ?_⟩
      rcases hor with a | a | a | a | a | a | a
      · exact Or.inl fun h => a h.symm
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun h => a h.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [abs_sub_comm]))))))
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, hor⟩
      refine ⟨h1, h3, h2, by simpa [neg_sub] using dvd_neg.mpr h4, h6, h5, h8, h7, ?_⟩
      rcases hor with a | a | a | a | a | a | a
      · exact Or.inl fun h => a h.symm
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun h => a h.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [abs_sub_comm]))))))
  by_cases hc : Q / 2 < (q : ℝ) ∧ Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
      IsRoughGt (z0Param x) r₁ ∧ IsRoughGt (z0Param x) r₂ ∧
      IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ ∧
      (¬ Nat.Coprime r₁ r₂ ∨ ¬ Nat.Coprime r₁ q ∨ ¬ Nat.Coprime r₂ q ∨
       ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨
       |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]


private lemma dispersion3_main_good_diff_push
    {a : ℤ} {B₀ x Q R M N Δ : ℝ} (hB₀ : 1 ≤ B₀) (hQ : (1 : ℝ) / 2 ≤ Q) (hM : 1 ≤ M)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam)
    (hα_r : RoughSupported (z0Param x) α) :
    ‖h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α‖ ≤
      (2 * M) * ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  have hMbh : ‖(M : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 * M := by
    obtain ⟨c₀, hc0_lo, hc0_hi, hbh⟩ := SwitchSqrt.bumpHat_zero_real
    rw [hbh, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hdiff : h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α =
      -((M : ℂ) * SwitchSqrt.bumpHat 0) *
      ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
               ¬ (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)
            then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
    unfold h5Dispersion3_dispersionS3MainGood h5Dispersion3_dispersionS3MainAll
    rw [neg_mul, ← neg_sub, neg_inj, ← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ hr₁
    have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
    have hr2_rew : (∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂)) =
        ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
               (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)
            then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
      have hfilt_r2 : (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) =
          Rset.filter (fun r₂ : ℕ => Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) := by
        ext r₂; simp only [Rset, Finset.mem_filter]; tauto
      rw [hfilt_r2, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro r₂ hr₂
      have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
      by_cases hrc : Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q
      · rw [ite_eq_left hrc]
        have htot1 := dispersion3_totient_eq_one hq1 hr₁1 hr₂1 hrc.1 hrc.2
        have hcoef_eq : lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ) =
            lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
              ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)) := by
          have h1 : lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
              ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)) =
              (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
              ((((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
                ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) := by ring
          rw [h1, htot1, mul_one]
        rw [hcoef_eq]; congr 1
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.sum_filter]
        by_cases hn1 : Nat.Coprime n₁ (q * r₁)
        · rw [ite_eq_left hn1]
          apply Finset.sum_congr rfl; intro n₂ _
          have hiff : (Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) ↔
              (Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)) := by
            rw [Nat.coprime_mul_iff_right] at hn1 ⊢
            dsimp only [dispersion3Good]; tauto
          by_cases h2 : Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
          · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h))]
        · rw [ite_eq_right hn1]; symm; apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right (fun h => hn1 (Nat.coprime_mul_iff_right.mpr ⟨h.1, h.2.2.2.2.1⟩))]
      · rw [ite_eq_right hrc]; symm
        have hz : (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
               (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)
            then α n₁ * starRingEnd ℂ (α n₂) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro n₁ _
          apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right (fun h => hrc ⟨h.2.2.2.1.1, h.2.2.2.1.2.1⟩)]
        rw [hz, mul_zero]
    rw [hr2_rew, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_sub]; congr 1
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n₁ _
    have hlhs_n2 : (if Nat.Coprime n₁ q then ∑ x ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          α n₁ * starRingEnd ℂ (α x) else 0) =
        ∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))
          then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
      rw [Finset.sum_filter]
      by_cases h1 : Nat.Coprime n₁ q
      · rw [ite_eq_left h1]; apply Finset.sum_congr rfl; intro n₂ _
        by_cases h2 : Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))
        · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
      · rw [ite_eq_right h1]; symm; apply Finset.sum_eq_zero; intro n₂ _
        rw [ite_eq_right (fun h => h1 h.1)]
    rw [hlhs_n2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n₂ _
    by_cases hbase : Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))
    · by_cases hg : dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂
      · rw [ite_eq_left hbase, ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2, hg⟩,
          ite_eq_right (fun h => h.2.2.2 hg), sub_self]
      · rw [ite_eq_left hbase, ite_eq_right (fun h => hg h.2.2.2),
          ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2, hg⟩, sub_zero]
    · rw [ite_eq_right hbase, ite_eq_right (fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩),
        ite_eq_right (fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩), sub_self]
  rw [hdiff, norm_mul, norm_neg]
  have hsum_bd : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
          ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
        ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
             ¬ (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)
          then α n₁ * starRingEnd ℂ (α n₂) else 0‖ ≤
      ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ((‖α n₁‖ ^ 2 + ‖α n₂‖ ^ 2) / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (d3MainBadW_nonneg ..)
    · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
      by_cases hlam0 : lam q r₁ = 0 ∨ lam q r₂ = 0
      · have hz : lam q r₁ * starRingEnd ℂ (lam q r₂) = 0 := by rcases hlam0 with h | h <;> simp [h]
        rw [hz, zero_mul, zero_div, zero_mul, norm_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (d3MainBadW_nonneg ..)
      · push Not at hlam0
        have hr1_r : IsRoughGt (z0Param x) r₁ := hlam_r q r₁ hlam0.1
        have hr2_r : IsRoughGt (z0Param x) r₂ := hlam_r q r₂ hlam0.2
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
          Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        have hcoef : ‖lam q r₁‖ * ‖lam q r₂‖ * ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
              (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ)) ≤
            (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
            (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
          have hlam_bd := h5Dispersion3_d3_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
          have htot := h5Dispersion3_d3_tot_ratio_le hq1 hr₁1 hr₂1
          have hlam_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          calc ‖lam q r₁‖ * ‖lam q r₂‖ * ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
                (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))
              = (‖lam q r₁‖ * ‖lam q r₂‖) * (((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
                  (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))) := by ring
            _ ≤ ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) *
                  (1 / ((q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ))) :=
                mul_le_mul hlam_bd htot (by positivity) hlam_nn
            _ = _ := by ring
        have hcoef_nn : 0 ≤ (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
            (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
          mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        refine (mul_le_mul hcoef (norm_sum_le _ _) (norm_nonneg _) hcoef_nn).trans ?_
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n₁ _
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hcoef_nn).trans ?_
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n₂ _
        by_cases hc : Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            ¬ (dispersion3Good q r₁ r₂ n₁ n₂ Δ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂)
        · rw [ite_eq_left hc]
          by_cases hα0 : α n₁ = 0 ∨ α n₂ = 0
          · have hz : α n₁ * starRingEnd ℂ (α n₂) = 0 := by rcases hα0 with h | h <;> simp [h]
            rw [hz, norm_zero, mul_zero]; exact mul_nonneg (by positivity) (d3MainBadW_nonneg ..)
          · push Not at hα0
            have hn1_r : IsRoughGt (z0Param x) n₁ := hα_r n₁ hα0.1
            have hn2_r : IsRoughGt (z0Param x) n₂ := hα_r n₂ hα0.2
            have hor : ¬ Nat.Coprime r₁ r₂ ∨ ¬ Nat.Coprime r₁ q ∨ ¬ Nat.Coprime r₂ q ∨
                ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ := by
              by_contra hnot; push Not at hnot
              exact hc.2.2.2 ⟨⟨hnot.1, hnot.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2⟩,
                hnot.2.2.2.1, hnot.2.2.2.2.1⟩
            have hw : d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ =
                (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
                (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
              unfold d3MainBadW; exact ite_eq_left ⟨hqlo, hc.1, hc.2.1, hc.2.2.1, hr1_r, hr2_r, hn1_r, hn2_r, hor⟩
            rw [hw, norm_mul, starRingEnd_apply, norm_star, mul_comm]
            have ham : ‖α n₁‖ * ‖α n₂‖ ≤ (‖α n₁‖ ^ 2 + ‖α n₂‖ ^ 2) / 2 := by nlinarith only [sq_nonneg (‖α n₁‖ - ‖α n₂‖)]
            exact mul_le_mul_of_nonneg_right ham hcoef_nn
        · rw [ite_eq_right hc, norm_zero, mul_zero]; exact mul_nonneg (by positivity) (d3MainBadW_nonneg ..)
  have hsymm : (∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ((‖α n₁‖ ^ 2 + ‖α n₂‖ ^ 2) / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) =
      ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
    apply Finset.sum_congr rfl; intro q _
    have hsplit : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          ((‖α n₁‖ ^ 2 + ‖α n₂‖ ^ 2) / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) =
        (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          (‖α n₁‖ ^ 2 / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) +
        (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          (‖α n₂‖ ^ 2 / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₁ _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₂ _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₁ _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₂ _; ring
    have hsw2 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          (‖α n₂‖ ^ 2 / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) =
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          (‖α n₁‖ ^ 2 / 2) * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r₁ _
      apply Finset.sum_congr rfl; intro r₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n₁ _
      apply Finset.sum_congr rfl; intro n₂ _
      rw [d3MainBadW_symm]
    rw [hsplit, hsw2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₂ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₁ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₂ _; ring
  rw [hsymm] at hsum_bd
  exact mul_le_mul hMbh hsum_bd (norm_nonneg _) (by positivity)




private lemma d3_main_bad_n2_count {x Q N Δ : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q)
    (hN : 1 ≤ N) (hΔ : 0 < Δ)
    {q r₂ n₁ : ℕ} (hq1 : 1 ≤ q) (hqlo : Q / 2 < (q : ℝ)) (hn1q : Nat.Coprime n₁ q)
    (hr2_1 : 1 ≤ r₂) (hr2_le : (r₂ : ℝ) ≤ x ^ 2) (hr2_r : IsRoughGt (z0Param x) r₂)
    (hn1_1 : 1 ≤ n₁) (hn1_le : (n₁ : ℝ) ≤ x ^ 2) (hn1_r : IsRoughGt (z0Param x) n₁) :
    (∑ n₂ ∈ dyadicIoc N,
      if Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
         (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
      then (1 : ℝ) else 0) ≤
      64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x := by
  have hQ_pos : 0 < Q := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  let P_r2 := r₂.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ) ∧ Nat.Coprime p q)
  let P_n1 := n₁.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ))
  have hPr2_card : (P_r2.card : ℝ) ≤ 8 * Real.log x := by
    have h1 : (P_r2.card : ℝ) ≤ (r₂.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := primeFactors_card_le_log hr2_1
    have h3 : Real.log (r₂ : ℝ) ≤ 2 * Real.log x := by
      calc Real.log (r₂ : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast hr2_1) hr2_le
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    linarith only [h1, h2, h3, hlogx_gt1]
  have hPn1_card : (P_n1.card : ℝ) ≤ 8 * Real.log x := by
    have h1 : (P_n1.card : ℝ) ≤ (n₁.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := primeFactors_card_le_log hn1_1
    have h3 : Real.log (n₁ : ℝ) ≤ 2 * Real.log x := by
      calc Real.log (n₁ : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast hn1_1) hn1_le
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    linarith only [h1, h2, h3, hlogx_gt1]
  have hpt : ∀ n₂ ∈ dyadicIoc N,
      (if Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
       then (1 : ℝ) else 0) ≤
      (∑ p ∈ P_r2, if p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0) +
      (∑ p ∈ P_n1, if ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0) +
      (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then (1 : ℝ) else 0) := by
    intro n₂ _
    have h1_nn : 0 ≤ ∑ p ∈ P_r2, if p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2_nn : 0 ≤ ∑ p ∈ P_n1, if ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h3_nn : 0 ≤ (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases hc : Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
    · rw [ite_eq_left hc]
      obtain ⟨hn2q, hdiff, hor⟩ := hc
      rcases hor with hnr | hnn | hlt
      · let p := (Nat.gcd n₂ r₂).minFac
        have hp : p.Prime := Nat.minFac_prime hnr
        have hpn2 : p ∣ n₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n₂ r₂)
        have hpr2 : p ∣ r₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n₂ r₂)
        have hp_mem : p ∈ P_r2 := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpr2, by omega⟩, hr2_r p hp hpr2, hn2q.coprime_dvd_left hpn2⟩
        have hsingle : (1 : ℝ) ≤ ∑ p' ∈ P_r2, if p' ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = (if p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0) :=
                (ite_eq_left ⟨hpn2, hdiff⟩).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun p' => if p' ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp_mem
        linarith only [hsingle, h2_nn, h3_nn]
      · let p := (Nat.gcd n₁ n₂).minFac
        have hp : p.Prime := Nat.minFac_prime hnn
        have hpn1 : p ∣ n₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n₁ n₂)
        have hpn2 : p ∣ n₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n₁ n₂)
        have hp_mem : p ∈ P_n1 := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn1, by omega⟩, hn1_r p hp hpn1⟩
        have hpq : Nat.Coprime p q := hn1q.coprime_dvd_left hpn1
        have hp_diff : (p : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr hpn2) (Int.natCast_dvd_natCast.mpr hpn1)
        have hq_diff : (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := by simpa [neg_sub] using dvd_neg.mpr hdiff
        have hpq_diff : ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := by
          simpa [Nat.cast_mul] using (Nat.isCoprime_iff_coprime.mpr hpq).mul_dvd hp_diff hq_diff
        have hsingle : (1 : ℝ) ≤ ∑ p' ∈ P_n1, if ((p' * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = (if ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0) :=
                (ite_eq_left hpq_diff).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun p' => if ((p' * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp_mem
        linarith only [hsingle, h1_nn, h3_nn]
      · rw [ite_eq_left ⟨hdiff, hlt⟩]; linarith only [h1_nn, h2_nn]
    · rw [ite_eq_right hc]; linarith only [h1_nn, h2_nn, h3_nn]
  calc (∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) then (1 : ℝ) else 0)
      ≤ (∑ p ∈ P_r2, (((dyadicIoc N).filter (fun n₂ : ℕ => p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))).card : ℝ)) +
        (∑ p ∈ P_n1, (((dyadicIoc N).filter (fun n₂ : ℕ => ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ))).card : ℝ)) +
        (((dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) := by
        refine (Finset.sum_le_sum hpt).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := dyadicIoc N)]
        congr 1
        · congr 1
          · apply Finset.sum_congr rfl; intro p _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          · apply Finset.sum_congr rfl; intro p _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) +
        (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) + (4 * Δ / Q + 1) := by
        have hS1 : (∑ p ∈ P_r2, (((dyadicIoc N).filter (fun n₂ : ℕ => p ∣ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))).card : ℝ)) ≤
            (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) := by
          calc _ ≤ ∑ _p ∈ P_r2, (4 * N / (Q * z0Param x) + 1) := by
                apply Finset.sum_le_sum; intro p hp
                obtain ⟨hp_pf, hpz, hpq⟩ := Finset.mem_filter.mp hp
                have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
                have hc := d3_crt_dvd_card_le hp_pr.pos hq1 hpq n₁ hN_pos.le
                have hdiv : 2 * N / ((p * q : ℕ) : ℝ) ≤ 4 * N / (Q * z0Param x) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp_pr.pos hq1) (mul_pos hQ_pos hz0_pos)]
                  have hpq_ge : z0Param x * (Q / 2) ≤ ((p * q : ℕ) : ℝ) := by
                    push_cast; exact mul_le_mul hpz.le hqlo.le (by positivity) (by positivity)
                  nlinarith only [hpq_ge, hN_pos]
                linarith only [hc, hdiv]
            _ = (P_r2.card : ℝ) * (4 * N / (Q * z0Param x) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) := mul_le_mul_of_nonneg_right hPr2_card (by positivity)
        have hS2 : (∑ p ∈ P_n1, (((dyadicIoc N).filter (fun n₂ : ℕ => ((p * q : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ))).card : ℝ)) ≤
            (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) := by
          calc _ ≤ ∑ _p ∈ P_n1, (4 * N / (Q * z0Param x) + 1) := by
                apply Finset.sum_le_sum; intro p hp
                obtain ⟨hp_pf, hpz⟩ := Finset.mem_filter.mp hp
                have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
                have hc := card_ap_dyadicIoc_dvd_le (Nat.mul_pos hp_pr.pos hq1) (n₁ : ℤ) hN_pos.le
                have hdiv : 2 * N / ((p * q : ℕ) : ℝ) ≤ 4 * N / (Q * z0Param x) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp_pr.pos hq1) (mul_pos hQ_pos hz0_pos)]
                  have hpq_ge : z0Param x * (Q / 2) ≤ ((p * q : ℕ) : ℝ) := by
                    push_cast; exact mul_le_mul hpz.le hqlo.le (by positivity) (by positivity)
                  nlinarith only [hpq_ge, hN_pos]
                linarith only [hc, hdiv]
            _ = (P_n1.card : ℝ) * (4 * N / (Q * z0Param x) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) := mul_le_mul_of_nonneg_right hPn1_card (by positivity)
        have hS3 : (((dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) ≤
            4 * Δ / Q + 1 := by
          have hc := card_ap_window_le hq1 n₁ (N := N) hΔ
          have hdiv : 2 * Δ / (q : ℝ) ≤ 4 * Δ / Q := by rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]; nlinarith only [hqlo, hΔ]
          linarith only [hc, hdiv]
        linarith only [hS1, hS2, hS3]
    _ ≤ 64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x := by
        have hrew : (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) +
            (8 * Real.log x) * (4 * N / (Q * z0Param x) + 1) + (4 * Δ / Q + 1) =
            64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + (16 * Real.log x + 1) := by ring
        rw [hrew]; linarith only [hlogx_gt1]


private lemma dispersion3_main_good_diff
    {a : ℤ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {kB E_mg : ℕ} (hkB : kB = ⌈B₀⌉₊)
    (hEmg : E_mg = 2 * 2 ^ (2 * kB) + 2 * 2 ^ kB + 6)
    {x Q R M N Δ : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x) (hQN : Q ≤ N)
    (hΔ : 0 < Δ)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam)
    (hα : DivisorBounded B₀ α) (hα_r : RoughSupported (z0Param x) α) :
    ‖h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α‖ ≤
      (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) * (Real.log x) ^ E_mg *
        (1 / z0Param x + Δ / N + Q / N) := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  have hXq1 : 1 ≤ X_q := by omega
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogQ := one_add_log_le_four_log hx hXq1 (by dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)])
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hsum_q : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) := by
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    calc (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ))
        ≤ ∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ) := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by exact_mod_cast Nat.totient_pos.mpr hq1) (by exact_mod_cast Nat.totient_le q)
      _ ≤ ∑ q ∈ Finset.Icc 1 X_q, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      _ ≤ 2 * (1 + Real.log (X_q : ℝ)) ^ (2 ^ ⌈2 * B₀⌉₊ + 1) :=
          sum_divisors_rpow_div_totient_le (B := 2 * B₀) (by linarith) hXq1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith) hlogQ _).trans
            (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil2) 1))) (by norm_num)
  have hsum_r : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ kB + 1) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc _ ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB + 1) := by
          rw [hkB]; exact sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hflR1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _) (by norm_num)
  have hsum_α2 : (∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
    have hsub := dyadicIoc_subset_Icc hN
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    calc (∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ (2 * B₀)) :=
          (Finset.sum_le_sum fun n hn => by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hα n (Finset.mem_Icc.mp (hsub hn)).1) 2
            refine h1.trans_eq ?_
            rw [← Real.rpow_natCast ((n.divisors.card : ℝ) ^ B₀) 2, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B₀]
            push_cast; rfl).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ ⌈2 * B₀⌉₊) :=
          sum_divisors_rpow_le (B := 2 * B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ (2 * kB)) :=
          mul_le_mul (Nat.floor_le (by positivity))
            ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hceil2)))
            (by positivity) (by positivity)
  let S_r : ℝ := ∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)
  let F_bad : ℝ := (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)
  have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hFbad_nn : 0 ≤ F_bad := by positivity
  refine (dispersion3_main_good_diff_push hB₀ hQ hM hlam hlam_r hα_r).trans ?_

  have hper_q : ∀ q ∈ Qset,
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) ≤
      (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) * (∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2) *
        ((20 * N / Q) * S_r * F_bad +
         S_r ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := hqI.1
    have hq_x2 : (q : ℝ) ≤ x ^ 2 := by
      have h1 : (q : ℝ) ≤ (X_q : ℝ) := by exact_mod_cast hqI.2
      have h2 : (X_q : ℝ) ≤ 6 * x := by dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)]
      nlinarith only [h1, h2, hx]
    by_cases hqlo : Q / 2 < (q : ℝ)
    ·
      have hn2_ap : ∀ n₁ : ℕ, (∑ n₂ ∈ dyadicIoc N, if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0) ≤ 5 * N / Q := by
        intro n₁
        have heq : (∑ n₂ ∈ dyadicIoc N, if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0) =
            (((dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ))).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext n₂; simp only [Finset.mem_filter]
          exact and_congr_right fun _ => ⟨fun h => by simpa [neg_sub] using dvd_neg.mpr h, fun h => by simpa [neg_sub] using dvd_neg.mpr h⟩
        rw [heq]
        have hc := card_ap_dyadicIoc_dvd_le hq1 (n₁ : ℤ) hN_pos.le
        have hdiv : 2 * N / (q : ℝ) ≤ 4 * N / Q := by rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]; nlinarith only [hqlo, hN_pos]
        have h1 : (1 : ℝ) ≤ N / Q := (one_le_div hQ_pos).mpr hQN
        have h5 : 4 * N / Q + N / Q = 5 * N / Q := by ring
        linarith only [hc, hdiv, h1, h5]

      have hsw_n1 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) =
          ∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2 *
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₂ ∈ dyadicIoc N, d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := by
        have h1 : ∀ r₁, (∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) =
            ∑ n₁ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, ∑ n₂ ∈ dyadicIoc N,
              ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ _
        rw [Finset.mul_sum]
      rw [hsw_n1]
      have hpull_rhs : (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) * (∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2) *
            ((20 * N / Q) * S_r * F_bad +
             S_r ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) =
          ∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2 *
            ((((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
              ((20 * N / Q) * S_r * F_bad +
               S_r ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x))) := by
        rw [mul_comm (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)), mul_assoc, Finset.sum_mul]
      rw [hpull_rhs]
      apply Finset.sum_le_sum; intro n₁ hn₁
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hn1I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn₁)
      have hn1_x2 : (n₁ : ℝ) ≤ x ^ 2 := by
        have h1 : (n₁ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn1I.2).trans (Nat.floor_le (by positivity))
        nlinarith only [h1, hNx, hx]
      have hq_fac_nn : 0 ≤ ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ) :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

      have hpt_r12 : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
          (∑ n₂ ∈ dyadicIoc N, d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) ≤
          (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
          (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
          (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
          ((5 * N / Q) *
            ((if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
             (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
             (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
             (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0)) +
           (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
        intro r₁ _ r₂ hr₂
        have hr2I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)
        have hr2_x2 : (r₂ : ℝ) ≤ x ^ 2 := by
          have h1 : (r₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr hr2I.2).trans (Nat.floor_le (by positivity))
          nlinarith only [h1, hRx, hx]
        let C_qr : ℝ := (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
          (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
          (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
        have hCqr_nn : 0 ≤ C_qr := mul_nonneg (mul_nonneg hq_fac_nn
          (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
          (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        let I_A : ℝ := (if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
          (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
          (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
          (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0)
        have hIA_nn : 0 ≤ I_A := add_nonneg (add_nonneg (add_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> norm_num)) (by split_ifs <;> norm_num)) (by split_ifs <;> norm_num)
        by_cases hbase_n1 : Nat.Coprime n₁ q ∧ IsRoughGt (z0Param x) r₂ ∧ IsRoughGt (z0Param x) n₁
        · have hn2_sum : (∑ n₂ ∈ dyadicIoc N, d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) ≤
              C_qr * (I_A * (∑ n₂ ∈ dyadicIoc N, if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) then (1 : ℝ) else 0) +
                (∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_le_sum; intro n₂ _
            unfold d3MainBadW
            by_cases hc : Q / 2 < (q : ℝ) ∧ Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                IsRoughGt (z0Param x) r₁ ∧ IsRoughGt (z0Param x) r₂ ∧
                IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ ∧
                (¬ Nat.Coprime r₁ r₂ ∨ ¬ Nat.Coprime r₁ q ∨ ¬ Nat.Coprime r₂ q ∨
                 ¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)
            · rw [ite_eq_left hc]
              change C_qr ≤ C_qr * _
              refine le_mul_of_one_le_right hCqr_nn ?_
              obtain ⟨_, _, hn2q, hdiff, hr1_r, hr2_r, _, _, hor⟩ := hc
              rw [ite_eq_left hdiff, mul_one]
              have hB_nn : 0 ≤ (if Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  (¬ Nat.Coprime n₂ r₂ ∨ ¬ Nat.Coprime n₁ n₂ ∨ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              rcases hor with h1 | h2 | h3 | h4 | h5
              · have : 1 ≤ I_A := by
                  dsimp only [I_A]; rw [ite_eq_left ⟨h1, hr2_r⟩]
                  have a1 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  have a2 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  have a3 : (0 : ℝ) ≤ (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  linarith
                linarith
              · have h2' : ¬ Nat.Coprime q r₁ := fun h => h2 h.symm
                have : 1 ≤ I_A := by
                  dsimp only [I_A]
                  have ht : (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) = 1 :=
                    ite_eq_left ⟨h2', hr1_r⟩
                  rw [ht]
                  have a1 : (0 : ℝ) ≤ (if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  have a2 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  have a3 : (0 : ℝ) ≤ (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  linarith
                linarith
              · have h3' : ¬ Nat.Coprime q r₂ := fun h => h3 h.symm
                have : 1 ≤ I_A := by
                  dsimp only [I_A]
                  have ht : (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) = 1 :=
                    ite_eq_left ⟨h3', hr2_r⟩
                  rw [ht]
                  have a1 : (0 : ℝ) ≤ (if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  have a2 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  have a3 : (0 : ℝ) ≤ (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  linarith
                linarith
              · have : 1 ≤ I_A := by
                  dsimp only [I_A]
                  have ht : (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) = 1 :=
                    ite_eq_left ⟨h4, hr1_r⟩
                  rw [ht]
                  have a1 : (0 : ℝ) ≤ (if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  have a2 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  have a3 : (0 : ℝ) ≤ (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  linarith
                linarith
              · rw [ite_eq_left ⟨hn2q, hdiff, h5⟩]; linarith
            · rw [ite_eq_right hc]
              exact mul_nonneg hCqr_nn (add_nonneg (mul_nonneg hIA_nn (by split_ifs <;> norm_num)) (by split_ifs <;> norm_num))
          refine hn2_sum.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hCqr_nn
          have hA_bd := mul_le_mul_of_nonneg_left (hn2_ap n₁) hIA_nn
          have hB_bd := d3_main_bad_n2_count hx hQ hN hΔ hq1 hqlo hbase_n1.1 hr2I.1 hr2_x2 hbase_n1.2.1 hn1I.1 hn1_x2 hbase_n1.2.2
          linarith only [hA_bd, hB_bd]
        · have hz : (∑ n₂ ∈ dyadicIoc N, d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) = 0 := by
            apply Finset.sum_eq_zero; intro n₂ _
            unfold d3MainBadW; rw [ite_eq_right (fun h => hbase_n1 ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)]
          rw [hz]
          exact mul_nonneg hCqr_nn (add_nonneg (mul_nonneg (by positivity) hIA_nn) (by positivity))
      refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt_r12 r₁ hr₁ r₂ hr₂).trans ?_

      have hfactor_q : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
            (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
            ((5 * N / Q) *
              ((if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0)) +
             (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x))) =
          (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) *
          ((5 * N / Q) *
            ((∑ r₁ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                ∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂),
                  ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
             (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁),
                ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r +
             S_r * (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂),
                ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
             (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
                ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r) +
           S_r ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
        dsimp only [S_r]
        have h1 : (∑ r₁ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            ∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (if ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro r₁ _; rw [Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have h2 : (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁),
            ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (if ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have h3 : (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (if ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.sum_filter, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have h4 : (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
            ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have h5 : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ^ 2 =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
          rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _; rw [Finset.mul_sum]
        rw [h1, h2, h3, h4, h5]
        have hsum4 : ∀ (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℝ),
            (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f₁ r₁ r₂) + (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f₂ r₁ r₂) +
            (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f₃ r₁ r₂) + (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f₄ r₁ r₂) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (f₁ r₁ r₂ + f₂ r₁ r₂ + f₃ r₁ r₂ + f₄ r₁ r₂) := fun f₁ f₂ f₃ f₄ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r₁ _
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        rw [hsum4]
        symm
        rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r₂ _; ring
      rw [hfactor_q]
      refine mul_le_mul_of_nonneg_left ?_ hq_fac_nn
      have hA1 : (∑ r₁ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
            ∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤ S_r * F_bad := by
        calc _ ≤ ∑ r₁ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * F_bad := by
              apply Finset.sum_le_sum; intro r₁ hr₁
              have hr1I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)
              have hr1_x2 : (r₁ : ℝ) ≤ x ^ 2 := by
                have h1 : (r₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr hr1I.2).trans (Nat.floor_le (by positivity))
                nlinarith only [h1, hRx, hx]
              exact mul_le_mul_of_nonneg_left (h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hr1I.1 hr1_x2)
                (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
          _ = S_r * F_bad := (Finset.sum_mul ..).symm
      have hA2 : (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁),
            ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r ≤ S_r * F_bad := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hq1 hq_x2) hSr_nn
      have hA3 : S_r * (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂),
            ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤ S_r * F_bad :=
        mul_le_mul_of_nonneg_left (h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hq1 hq_x2) hSr_nn
      have hA4 : (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
            ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r ≤ S_r * F_bad := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hn1I.1 hn1_x2) hSr_nn
      have hAsum : (5 * N / Q) * ((∑ r₁ ∈ Rset, (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              ∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime r₁ r₂ ∧ IsRoughGt (z0Param x) r₂),
                ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
            (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime q r₁ ∧ IsRoughGt (z0Param x) r₁),
              ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r +
            S_r * (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime q r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
            (∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
              ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) * S_r) ≤ (20 * N / Q) * S_r * F_bad := by
        have h4s : (5 * N / Q) * (4 * (S_r * F_bad)) = (20 * N / Q) * S_r * F_bad := by ring
        rw [← h4s]; exact mul_le_mul_of_nonneg_left (by linarith only [hA1, hA2, hA3, hA4]) (by positivity)
      linarith only [hAsum]
    · have hz : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂) = 0 := by
        apply Finset.sum_eq_zero; intro r₁ _
        apply Finset.sum_eq_zero; intro r₂ _
        apply Finset.sum_eq_zero; intro n₁ _
        apply Finset.sum_eq_zero; intro n₂ _
        unfold d3MainBadW; rw [ite_eq_right (fun h => hqlo h.1), mul_zero]
      rw [hz]
      exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hSr_nn) hFbad_nn)
          (mul_nonneg (sq_nonneg S_r) (by positivity)))
  have hsum_all : (2 * M) * ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ‖α n₁‖ ^ 2 * d3MainBadW B₀ x Q Δ q r₁ r₂ n₁ n₂ ≤
      (2 * M) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * N * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
        ((20 * N / Q) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) * F_bad +
         (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) ^ 2 *
          (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
    have h1 := (Finset.sum_le_sum hper_q).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])
    have h2 : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) * (∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2) *
          ((20 * N / Q) * S_r * F_bad + S_r ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) ≤
        (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * N * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
          ((20 * N / Q) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) * F_bad +
           (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
      refine mul_le_mul (mul_le_mul hsum_q hsum_α2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_r (by positivity)) hFbad_nn)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSr_nn hsum_r 2) (by positivity)))
        (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hSr_nn) hFbad_nn) (mul_nonneg (sq_nonneg S_r) (by positivity)))
        (by positivity)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq (by ring)
  refine hsum_all.trans ?_
  dsimp only [F_bad]
  have hlog_pow : (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
      (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x ≤
      (4 * Real.log x) ^ E_mg := by
    have hl1 : Real.log x ≤ 4 * Real.log x := by linarith
    have h1 := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
      (4 * Real.log x) ^ (2 ^ (2 * kB)) * (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1))
    refine h1.trans ?_
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
    have hexp : 2 ^ (2 * kB) + 1 + 2 ^ (2 * kB) + (2 ^ kB + 1) + (2 ^ kB + 1) + 1 ≤ E_mg := by
      rw [hEmg]; set a₁ := 2 ^ kB; set a₂ := 2 ^ (2 * kB); omega
    exact pow_le_pow_right₀ (by linarith) hexp
  have hlog_pow0 : (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
      (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) ≤ (4 * Real.log x) ^ E_mg := by
    rw [← pow_add, ← pow_add, ← pow_add]
    have hexp : 2 ^ (2 * kB) + 1 + 2 ^ (2 * kB) + (2 ^ kB + 1) + (2 ^ kB + 1) ≤ E_mg := by
      rw [hEmg]; set a₁ := 2 ^ kB; set a₂ := 2 ^ (2 * kB); omega
    exact pow_le_pow_right₀ (by linarith) hexp
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ kB := one_le_pow₀ (by norm_num)
  have hsplit : (2 * M) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * N * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
        ((20 * N / Q) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) *
          ((2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)) +
         (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) ^ 2 *
          (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) =
      ((10240 * (2 : ℝ) ^ kB + 2048) * (M * N ^ 2 / Q) / z0Param x) *
        ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
          (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x) +
      (128 * (M * N ^ 2 / Q) * (Δ / N)) *
        ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
          (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1)) +
      (544 * (M * N ^ 2 / Q) * (Q / N)) *
        ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
          (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x) := by
    rw [show kB + 2 = kB + 1 + 1 by omega, pow_succ, pow_succ]
    field_simp [hQ_pos.ne', hN_pos.ne', hz0_pos.ne']; ring
  rw [hsplit]
  have hb1 : ((10240 * (2 : ℝ) ^ kB + 2048) * (M * N ^ 2 / Q) / z0Param x) *
      ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
        (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x) ≤
      (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) * (Real.log x) ^ E_mg * (1 / z0Param x) := by
    have hc : 10240 * (2 : ℝ) ^ kB + 2048 ≤ 12288 * (2 : ℝ) ^ kB := by linarith
    calc _ ≤ ((12288 * (2 : ℝ) ^ kB) * (M * N ^ 2 / Q) / z0Param x) * (4 * Real.log x) ^ E_mg :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hz0_pos.le)
            hlog_pow (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hb2 : (128 * (M * N ^ 2 / Q) * (Δ / N)) *
      ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
        (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1)) ≤
      (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) * (Real.log x) ^ E_mg * (Δ / N) := by
    have hc : (128 : ℝ) ≤ 12288 * (2 : ℝ) ^ kB := by linarith
    calc _ ≤ ((12288 * (2 : ℝ) ^ kB) * (M * N ^ 2 / Q) * (Δ / N)) * (4 * Real.log x) ^ E_mg :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
            hlog_pow0 (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hb3 : (544 * (M * N ^ 2 / Q) * (Q / N)) *
      ((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
        (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x) ≤
      (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) * (Real.log x) ^ E_mg * (Q / N) := by
    have hc : (544 : ℝ) ≤ 12288 * (2 : ℝ) ^ kB := by linarith
    calc _ ≤ ((12288 * (2 : ℝ) ^ kB) * (M * N ^ 2 / Q) * (Q / N)) * (4 * Real.log x) ^ E_mg :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
            hlog_pow (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  linarith only [hb1, hb2, hb3]


private lemma dispersionS3_sub_good_split (a : ℤ) (Q R M N L Δ : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α =
      (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
            (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                    ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                    ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                    dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) +
      (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
            (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                    ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                    ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                    ¬ dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) := by
  unfold dispersionS3 h5Dispersion3_dispersionS3Good
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q _
  rw [← mul_sub, ← mul_add]
  apply congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r₁ _
  have hr2_good : (∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
        (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M)) =
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M) := by
    have hf : (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) =
        ((dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs)).filter
          (fun r₂ : ℕ => Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) := by
      ext r₂; simp only [Finset.mem_filter]; tauto
    rw [hf, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r₂ _
    by_cases hrc : Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q
    · rw [ite_eq_left hrc]
      apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
      apply Finset.sum_congr rfl; intro n₁ _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n₂; rw [Finset.mem_filter, Finset.mem_filter]; dsimp only [dispersion3Good]; tauto
    · rw [ite_eq_right hrc]; symm
      have hz : (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M)) = 0 := by
        apply Finset.sum_eq_zero; intro n₁ _
        apply Finset.sum_eq_zero; intro n₂ hn₂
        exact absurd ⟨(Finset.mem_filter.mp hn₂).2.2.2.1, (Finset.mem_filter.mp hn₂).2.2.2.2.1⟩ hrc
      rw [hz, mul_zero]
  rw [hr2_good, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r₂ _
  rw [← mul_sub, ← mul_add]
  apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n₁ _
  have hpart_n2 := Finset.sum_filter_add_sum_filter_not
    ((dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))))
    (fun n₂ : ℕ => dispersion3Good q r₁ r₂ n₁ n₂ Δ)
    (fun n₂ => α n₁ * starRingEnd ℂ (α n₂) *
      ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
          ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
          ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
        SwitchSqrt.bumpC ((m : ℝ) / M))
  have hf1 : ((dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))).filter
      (fun n₂ : ℕ => dispersion3Good q r₁ r₂ n₁ n₂ Δ) =
      (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ dispersion3Good q r₁ r₂ n₁ n₂ Δ) := by
    ext n₂; simp only [Finset.mem_filter]; tauto
  have hf2 : ((dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))).filter
      (fun n₂ : ℕ => ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ) =
      (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ) := by
    ext n₂; simp only [Finset.mem_filter]; tauto
  rw [hf1, hf2] at hpart_n2
  have hsub_n2 : (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
        α n₁ * starRingEnd ℂ (α n₂) *
        ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
            ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
            ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
          SwitchSqrt.bumpC ((m : ℝ) / M)) -
      (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
        α n₁ * starRingEnd ℂ (α n₂) *
        ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
            ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
            ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
          SwitchSqrt.bumpC ((m : ℝ) / M)) =
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
        α n₁ * starRingEnd ℂ (α n₂) *
        ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
            ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
            ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
          SwitchSqrt.bumpC ((m : ℝ) / M) := by rw [← hpart_n2, add_sub_cancel_left]
  rw [hsub_n2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n₂ _
  rw [← mul_add]
  apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
  have hpart_m := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a))
    (fun m : ℕ => dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m)
    (fun m => SwitchSqrt.bumpC ((m : ℝ) / M))
  have hm1 : ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a)).filter
      (fun m : ℕ => dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m) =
      (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
        dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m) := by
    ext m; simp only [Finset.mem_filter]; tauto
  have hm2 : ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a)).filter
      (fun m : ℕ => ¬ dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m) =
      (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
        ¬ dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m) := by
    ext m; simp only [Finset.mem_filter]; tauto
  rw [hm1, hm2] at hpart_m
  exact hpart_m.symm




theorem dispersion_sum3
    (a : ℤ) (δ A B₀ C_N : ℝ) (C_SW : ℝ → ℝ)
    (hδ : 0 < δ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hCN : 1 ≤ C_N) :
    ∃ (C_exp : ℕ) (C_d3 : ℝ), 0 < C_d3 ∧
      ∀ (x Q R M N Δ : ℝ),
        16 ≤ x → (10 : ℝ) ≤ x ^ δ →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 16 ≤ N → 1 ≤ M →
        Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
        Real.log x ≤ C_N * Real.log N →
        Q * (Real.log x) ^ C_exp ≤ N →
        0 < Δ → Δ ≤ N / (Real.log x) ^ C_exp →
        2 * (a.natAbs : ℝ) < M * N →
        ∀ (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
          LamDivisorBounded B₀ lam → LamRoughSupported (z0Param x) lam →
          DivisorBounded B₀ α → RoughSupported (z0Param x) α →
          SiegelWalfiszAt B₀ C_SW N α →
          ‖dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
            M * ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖ +
              C_d3 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  obtain ⟨kB, hkB⟩ : ∃ k : ℕ, k = ⌈B₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨kA, hkA⟩ : ∃ k : ℕ, k = ⌈2 * A⌉₊ := ⟨_, rfl⟩
  obtain ⟨E_tr, hEtr⟩ : ∃ E : ℕ, E = 2 ^ (8 * kB) + 2 ^ (4 * (4 * kB + 5)) + 2 := ⟨_, rfl⟩
  obtain ⟨E_p, hEp⟩ : ∃ E : ℕ, E = 2 ^ (2 * kB) + 4 * 2 ^ kB + 4 := ⟨_, rfl⟩
  obtain ⟨E_mb, hEmb⟩ : ∃ E : ℕ, E = 2 ^ (2 * kB) + 4 * 2 ^ kB + 10 := ⟨_, rfl⟩
  obtain ⟨E_mg, hEmg⟩ : ∃ E : ℕ, E = 2 * 2 ^ (2 * kB) + 2 * 2 ^ kB + 6 := ⟨_, rfl⟩
  obtain ⟨K_dec, hKdec⟩ : ∃ K : ℕ, K = ⌈(10 : ℝ) / δ⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨A_bdh, hAbdh⟩ : ∃ Ab : ℝ, Ab = 2 * A + (2 * 2 ^ kB + 2 : ℝ) := ⟨_, rfl⟩
  have hAbdh_pos : 0 < A_bdh := by rw [hAbdh]; positivity
  obtain ⟨C_p, hCp, hpois⟩ := disp_poisson_ap_bump_finset_any_pow K_dec (by omega)
  obtain ⟨C_bdh, C_log, hCbdh, hClog, hbdh⟩ := barban_davenport_halberstam (2 * B₀) A_bdh C_SW (by linarith) hAbdh_pos
  obtain ⟨E_L, hEL⟩ : ∃ E : ℕ, E = E_tr + kA := ⟨_, rfl⟩
  obtain ⟨E_all, hEall⟩ : ∃ E : ℕ, E = max (4 * E_L + 1) (max E_mb E_mg) := ⟨_, rfl⟩
  obtain ⟨C_exp, hCexp⟩ : ∃ C : ℕ, C = max (E_all + kA + 2) (⌈C_log⌉₊ + 4) := ⟨_, rfl⟩
  obtain ⟨A_z0, hAz0⟩ : ∃ Az : ℝ, Az = 2 * A + (E_all : ℝ) + 4 := ⟨_, rfl⟩
  obtain ⟨C_z0, hCz0, hz0_dom⟩ := log_pow_le_z0Param (A := A_z0) (by rw [hAz0]; positivity)
  obtain ⟨A_xp, hAxp⟩ : ∃ Ax : ℝ, Ax = 2 * A + (E_p : ℝ) + 4 := ⟨_, rfl⟩
  obtain ⟨C_xp, hCxp, hxp_dom⟩ := log_pow_le_rpow (A := A_xp) (δ := 1) (by rw [hAxp]; positivity) (by norm_num)
  obtain ⟨C_d3, hCd3⟩ : ∃ C : ℝ, C =
      160 +
      (8 : ℝ) ^ (4 * E_L) * (512 * C_z0 + 168) +
      (80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * C_xp +
      (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (C_z0 + 2) +
      (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2) * C_N ^ A_bdh) +
      (4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * C_z0 := ⟨_, rfl⟩
  have hCd3_pos : 0 < C_d3 := by rw [hCd3]; positivity
  refine ⟨C_exp, C_d3, hCd3_pos, ?_⟩
  intro x Q R M N Δ hx hxd hQ hR hN16 hM hQx hRx hNx hMx hlogN_ge hQN_exp hΔ hΔ_le hMN_a lam α hlam hlam_r hα hα_r hsw
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have h2 : Real.exp 2 < 16 := by
      have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    simpa using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h2 hx)
  have hlogx_gt1 : 1 < Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  have hQN : Q ≤ N := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ C_exp := one_le_pow₀ hlogx_gt1.le
    nlinarith only [hQN_exp, h1, hQ_pos]
  have hlogx_kA : (Real.log x) ^ (2 * A) ≤ (Real.log x) ^ kA := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by rw [hkA]; exact Nat.le_ceil (2 * A))
  have hlog_z0 : ∀ E : ℕ, E ≤ E_all → (Real.log x) ^ E / z0Param x ≤ C_z0 / (Real.log x) ^ (2 * A) := by
    intro E hE
    rw [div_le_div_iff₀ hz0_pos (Real.rpow_pos_of_pos hlogx_pos _)]
    calc (Real.log x) ^ E * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ ((E : ℝ) + 2 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
      _ ≤ (Real.log x) ^ A_z0 := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by
          have : (E : ℝ) ≤ (E_all : ℝ) := by exact_mod_cast hE
          linarith only [hAz0, this])
      _ ≤ C_z0 * z0Param x := hz0_dom x hx
  have hQN_kill : ∀ E : ℕ, E ≤ E_all → (Real.log x) ^ E * (Q / N) ≤ 1 / (Real.log x) ^ (2 * A) := by
    intro E hE
    have h1 : Q / N ≤ 1 / (Real.log x) ^ C_exp := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]; linarith only [hQN_exp]
    have h2 : (Real.log x) ^ E * (Real.log x) ^ (2 * A) ≤ (Real.log x) ^ C_exp := by
      calc (Real.log x) ^ E * (Real.log x) ^ (2 * A)
          ≤ (Real.log x) ^ E * (Real.log x) ^ kA := mul_le_mul_of_nonneg_left hlogx_kA (by positivity)
        _ = (Real.log x) ^ (E + kA) := (pow_add _ E kA).symm
        _ ≤ (Real.log x) ^ C_exp := pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)
    calc (Real.log x) ^ E * (Q / N)
        ≤ (Real.log x) ^ E * (1 / (Real.log x) ^ C_exp) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.log x) ^ E / (Real.log x) ^ C_exp := by ring
      _ ≤ 1 / (Real.log x) ^ (2 * A) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]; exact h2
  have hΔN_kill : ∀ E : ℕ, E ≤ E_all → (Real.log x) ^ E * (Δ / N) ≤ 1 / (Real.log x) ^ (2 * A) := by
    intro E hE
    have h1 : Δ / N ≤ 1 / (Real.log x) ^ C_exp := by
      rw [div_le_div_iff₀ hN_pos (by positivity), one_mul]
      exact (le_div_iff₀ (by positivity)).mp hΔ_le
    have h2 : (Real.log x) ^ E * (Real.log x) ^ (2 * A) ≤ (Real.log x) ^ C_exp := by
      calc (Real.log x) ^ E * (Real.log x) ^ (2 * A)
          ≤ (Real.log x) ^ E * (Real.log x) ^ kA := mul_le_mul_of_nonneg_left hlogx_kA (by positivity)
        _ = (Real.log x) ^ (E + kA) := (pow_add _ E kA).symm
        _ ≤ (Real.log x) ^ C_exp := pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)
    calc (Real.log x) ^ E * (Δ / N)
        ≤ (Real.log x) ^ E * (1 / (Real.log x) ^ C_exp) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.log x) ^ E / (Real.log x) ^ C_exp := by ring
      _ ≤ 1 / (Real.log x) ^ (2 * A) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]; exact h2
  have hXq_bd : ((⌊3 * Q⌋₊ + 1 : ℕ) : ℝ) ≤ N / (Real.log N) ^ C_log := by
    have hlogN_pos : 0 < Real.log N := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN16)
      simp only [Real.log_exp] at this; linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _)]
    have h5Q : ((⌊3 * Q⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Q := by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)]
    have hlogN_le : (Real.log N) ^ C_log ≤ (Real.log x) ^ ⌈C_log⌉₊ := by
      calc (Real.log N) ^ C_log ≤ (Real.log x) ^ C_log :=
            Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log hN_pos hNx) hClog.le
        _ ≤ (Real.log x) ^ (⌈C_log⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (Nat.le_ceil C_log)
        _ = (Real.log x) ^ ⌈C_log⌉₊ := Real.rpow_natCast _ _
    have h5_lt : (5 : ℝ) ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_gt2, sq_nonneg (Real.log x)]
    calc ((⌊3 * Q⌋₊ + 1 : ℕ) : ℝ) * (Real.log N) ^ C_log
        ≤ (5 * Q) * (Real.log x) ^ ⌈C_log⌉₊ := mul_le_mul h5Q hlogN_le (Real.rpow_nonneg hlogN_pos.le _) (by positivity)
      _ ≤ ((Real.log x) ^ 3 * Q) * (Real.log x) ^ ⌈C_log⌉₊ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5_lt hQ_pos.le) (by positivity)
      _ = Q * (Real.log x) ^ (⌈C_log⌉₊ + 3) := by rw [pow_add]; ring
      _ ≤ Q * (Real.log x) ^ C_exp :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)) hQ_pos.le
      _ ≤ N := hQN_exp

  let L : ℝ := (8 * Real.log x) ^ E_L
  have hL_ge1 : 1 ≤ L := one_le_pow₀ (by linarith)
  have hL_pos : 0 < L := by linarith

  have hstep1 : ‖dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α‖ ≤
      (160 + (8 : ℝ) ^ (4 * E_L) * (512 * C_z0 + 168)) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    rw [dispersionS3_sub_good_split a Q R M N L Δ lam α]
    refine (norm_add_le _ _).trans ?_
    have hbad := h5Dispersion3_dispersion3_bad_restrict (a := a) (R := R) hL_ge1 hx hQ hN1 hM hNx hMx hMN_a hΔ hlam_r hα_r
    have htr := h5Dispersion3_dispersion3_trunc_tail (a := a) hB₀ hL_pos hkB hEtr hx hQ hR hN1 hM hQx hNx hMx hQN hMN_a hlam hα Δ
    have htr' : (160 / L) * (M * N ^ 2 / Q) * (8 * Real.log x) ^ E_tr ≤
        160 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
      have hdiv : (8 * Real.log x) ^ E_tr / L ≤ 1 / (Real.log x) ^ (2 * A) := by
        dsimp only [L]
        rw [hEL, pow_add, div_mul_eq_div_div, div_self (by positivity : (8 * Real.log x) ^ E_tr ≠ 0)]
        have h8 : (Real.log x) ^ (2 * A) ≤ (8 * Real.log x) ^ kA :=
          hlogx_kA.trans (pow_le_pow_left₀ hlogx_pos.le (by linarith) kA)
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogx_pos _) h8
      calc (160 / L) * (M * N ^ 2 / Q) * (8 * Real.log x) ^ E_tr
          = 160 * (M * N ^ 2 / Q) * ((8 * Real.log x) ^ E_tr / L) := by ring
        _ ≤ 160 * (M * N ^ 2 / Q) * (1 / (Real.log x) ^ (2 * A)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 160 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by ring
    have hbad' : L ^ 4 * (M * N ^ 2 / Q) * (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N)) ≤
        ((8 : ℝ) ^ (4 * E_L) * (512 * C_z0 + 168)) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
      have hL4 : L ^ 4 = (8 : ℝ) ^ (4 * E_L) * (Real.log x) ^ (4 * E_L) := by
        dsimp only [L]; rw [← pow_mul, mul_pow, mul_comm E_L 4]
      rw [hL4]
      have hz := hlog_z0 (4 * E_L + 1) (by rw [hEall]; omega)
      have hΔk := hΔN_kill (4 * E_L) (by rw [hEall]; omega)
      have hQk := hQN_kill (4 * E_L + 1) (by rw [hEall]; omega)
      have hterm1 : (Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x) ≤ 512 * C_z0 / (Real.log x) ^ (2 * A) := by
        have : (Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x) = 512 * ((Real.log x) ^ (4 * E_L + 1) / z0Param x) := by
          rw [pow_succ]; ring
        rw [this]; exact (mul_le_mul_of_nonneg_left hz (by norm_num)).trans_eq (by ring)
      have hterm2 : (Real.log x) ^ (4 * E_L) * (32 * (Δ / N)) ≤ 32 / (Real.log x) ^ (2 * A) := by
        have : (Real.log x) ^ (4 * E_L) * (32 * (Δ / N)) = 32 * ((Real.log x) ^ (4 * E_L) * (Δ / N)) := by ring
        rw [this]; exact (mul_le_mul_of_nonneg_left hΔk (by norm_num)).trans_eq (by ring)
      have hterm3 : (Real.log x) ^ (4 * E_L) * (136 * Real.log x * (Q / N)) ≤ 136 / (Real.log x) ^ (2 * A) := by
        have : (Real.log x) ^ (4 * E_L) * (136 * Real.log x * (Q / N)) = 136 * ((Real.log x) ^ (4 * E_L + 1) * (Q / N)) := by
          rw [pow_succ]; ring
        rw [this]; exact (mul_le_mul_of_nonneg_left hQk (by norm_num)).trans_eq (by ring)
      have hsum_in : (Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N)) ≤
          (512 * C_z0 + 168) / (Real.log x) ^ (2 * A) := by
        have hl : (Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N)) =
            (Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x) +
            (Real.log x) ^ (4 * E_L) * (32 * (Δ / N)) +
            (Real.log x) ^ (4 * E_L) * (136 * Real.log x * (Q / N)) := by ring
        have hr : (512 * C_z0 + 168) / (Real.log x) ^ (2 * A) =
            512 * C_z0 / (Real.log x) ^ (2 * A) + 32 / (Real.log x) ^ (2 * A) + 136 / (Real.log x) ^ (2 * A) := by ring
        linarith only [hl, hr, hterm1, hterm2, hterm3]
      calc (8 : ℝ) ^ (4 * E_L) * (Real.log x) ^ (4 * E_L) * (M * N ^ 2 / Q) *
              (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N))
          = (8 : ℝ) ^ (4 * E_L) * (M * N ^ 2 / Q) *
              ((Real.log x) ^ (4 * E_L) * (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N))) := by ring
        _ ≤ (8 : ℝ) ^ (4 * E_L) * (M * N ^ 2 / Q) * ((512 * C_z0 + 168) / (Real.log x) ^ (2 * A)) :=
            mul_le_mul_of_nonneg_left hsum_in (by positivity)
        _ = _ := by ring
    exact (add_le_add (hbad.trans hbad') (htr.trans htr')).trans_eq (by ring)
  have hstep2 := h5Dispersion3_dispersion3_poisson_good (a := a) (Δ := Δ) hδ hB₀ hkB hEp hKdec hCp hpois hAxp hCxp hxp_dom
    hx hxd hQ hR hN1 hM hQx hRx hNx hlam hα
  have hstep3 : ‖h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α‖ ≤
      ((12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (C_z0 + 2)) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    have hraw := dispersion3_main_good_diff (a := a) hB₀ hkB hEmg hx hQ hR hN1 hM hQx hRx hNx hQN hΔ hlam hlam_r hα hα_r
    have hz := hlog_z0 E_mg (by rw [hEall]; omega)
    have hΔk := hΔN_kill E_mg (by rw [hEall]; omega)
    have hQk := hQN_kill E_mg (by rw [hEall]; omega)
    have hsum_in : (Real.log x) ^ E_mg * (1 / z0Param x + Δ / N + Q / N) ≤ (C_z0 + 2) / (Real.log x) ^ (2 * A) := by
      have hl : (Real.log x) ^ E_mg * (1 / z0Param x + Δ / N + Q / N) =
          (Real.log x) ^ E_mg / z0Param x + (Real.log x) ^ E_mg * (Δ / N) + (Real.log x) ^ E_mg * (Q / N) := by ring
      have hr : (C_z0 + 2) / (Real.log x) ^ (2 * A) =
          C_z0 / (Real.log x) ^ (2 * A) + 1 / (Real.log x) ^ (2 * A) + 1 / (Real.log x) ^ (2 * A) := by ring
      linarith only [hl, hr, hz, hΔk, hQk]
    calc ‖h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α‖
        ≤ (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) *
            ((Real.log x) ^ E_mg * (1 / z0Param x + Δ / N + Q / N)) := hraw.trans_eq (by ring)
      _ ≤ (12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (M * N ^ 2 / Q) * ((C_z0 + 2) / (Real.log x) ^ (2 * A)) :=
          mul_le_mul_of_nonneg_left hsum_in (by positivity)
      _ = _ := by ring
  have hstep4 := h5Dispersion3_dispersion3_main_bdh (a := a) hB₀ hCN hkB hAbdh hAbdh_pos hCbdh hClog hbdh
    hx hQ hR hN16 hM hRx hNx hlogN_ge hXq_bd hlam hα hsw
  have hstep5 : ‖h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      ((4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    have hraw := h5Dispersion3_dispersion3_smt_all_diff (a := a) hB₀ hkB hEmb hx hQ hR hN1 hM hQx hRx hNx hlam hlam_r hα
    have hz := hlog_z0 E_mb (by rw [hEall]; omega)
    calc ‖h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α‖
        ≤ (4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * (M * N ^ 2 / Q) * ((Real.log x) ^ E_mb / z0Param x) := hraw
      _ ≤ (4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * (M * N ^ 2 / Q) * (C_z0 / (Real.log x) ^ (2 * A)) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring

  have htri : ‖dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      ‖dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α‖ +
      ‖h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
        (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α)‖ +
      ‖h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α‖ +
      ‖h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α‖ +
      ‖h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α‖ +
      M * ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖ := by
    have hsplit : dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α =
        (((dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α) +
          (h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
            (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α))) +
         ((h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α) +
          (h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α))) +
        ((h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α) +
          (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α) := by ring
    rw [hsplit]
    have t1 := norm_add_le
      (((dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α) +
        (h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
          (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α))) +
       ((h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α) +
        (h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α)))
      ((h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α) +
        (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α)
    have t2 := norm_add_le
      ((dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α) +
        (h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
          (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α)))
      ((h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α) +
        (h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α))
    have t3 := norm_add_le
      (dispersionS3 a Q R M N lam α - h5Dispersion3_dispersionS3Good a Q R M N Δ lam α)
      (h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
        (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α))
    have t4 := norm_add_le
      (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α - h5Dispersion3_dispersionS3MainAll a Q R M N lam α)
      (h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α)
    have t5 := norm_add_le
      (h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α)
      ((M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α)
    have t6 : ‖(M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖ =
        M * ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    linarith only [t1, t2, t3, t4, t5, t6]
  have hsum_C : (160 + (8 : ℝ) ^ (4 * E_L) * (512 * C_z0 + 168)) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      ((80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * C_xp) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      ((12288 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mg) * (C_z0 + 2)) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2) * C_N ^ A_bdh) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      ((4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) =
      C_d3 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by rw [hCd3]; ring
  linarith only [htri, hstep1, hstep2, hstep3, hstep4, hstep5, hsum_C]


lemma dispersionSMT_conj (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    starRingEnd ℂ (dispersionSMT a Q R M N lam α) = dispersionSMT a Q R M N lam α := by
  unfold dispersionSMT
  obtain ⟨c₀, _, _, hbh⟩ := SwitchSqrt.bumpHat_zero_real
  rw [hbh, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [map_mul, Complex.conj_ofReal]
  apply congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
  rw [map_sum]
  conv_lhs => arg 2; ext r₁; rw [map_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r₁ _
  apply Finset.sum_congr rfl; intro r₂ _
  rw [map_mul, map_div₀, map_mul, map_mul, map_mul, map_mul, starRingEnd_self_apply,
    Complex.conj_natCast, Complex.conj_natCast, Complex.conj_natCast, Complex.conj_natCast]
  have h1 : starRingEnd ℂ (lam q r₂) * lam q r₁ * (((q * r₂ * r₁).totient : ℕ) : ℂ) /
      ((((q * r₂).totient : ℕ) : ℂ) * (((q * r₁).totient : ℕ) : ℂ) * ((q * r₂ * r₁ : ℕ) : ℂ)) =
      lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
      ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)) := by
    have hmul : q * r₂ * r₁ = q * r₁ * r₂ := by ring
    rw [hmul]; ring
  rw [h1]
  apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
      ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) * z)
  rw [map_sum]
  conv_lhs => arg 2; ext n₁; rw [map_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n₁ _
  apply Finset.sum_congr rfl; intro n₂ _
  rw [map_mul, starRingEnd_self_apply, mul_comm]




theorem general_dispersion
    (a : ℤ) (δ A B₀ C_N : ℝ) (C_SW : ℝ → ℝ)
    (hδ : 0 < δ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hCN : 1 ≤ C_N) :
    ∃ (C_exp : ℕ) (C_disp : ℝ), 0 < C_disp ∧
      ∀ (x Q R M N Δ : ℝ),
        16 ≤ x → (10 : ℝ) ≤ x ^ δ →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 16 ≤ N → 1 ≤ M →
        Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
        Real.log x ≤ C_N * Real.log N →
        Q * (Real.log x) ^ C_exp ≤ N →
        (Real.log x) ^ C_exp ≤ M →
        0 < Δ → Δ ≤ N / (Real.log x) ^ C_exp →
        2 * (a.natAbs : ℝ) < M * N →
        ∀ (lam : ℕ → ℕ → ℂ) (γ β α : ℕ → ℂ),
          LamDivisorBounded B₀ lam → LamRoughSupported (z0Param x) lam →
          DivisorBounded B₀ γ → DivisorBounded B₀ β →
          DivisorBounded B₀ α → RoughSupported (z0Param x) α →
          SiegelWalfiszAt B₀ C_SW N α →
          ‖∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
              ∑ r ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
                lam q r * γ q *
                ∑ m ∈ dyadicIoc M, β m *
                  ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ ≤
            C_disp * M * N / (Real.log x) ^ A +
            C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
              (Real.sqrt ‖dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖ +
               Real.sqrt ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖) := by
  obtain ⟨kB, hkB⟩ : ∃ k : ℕ, k = ⌈B₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = A + ((2 ^ (2 * kB) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hA'_pos : 0 < A' := by rw [hA']; positivity
  obtain ⟨C_d1, C_M1, hCd1, hCM1, hd1⟩ := dispersion_sum1 a A' B₀ hA'_pos hB₀
  obtain ⟨C_d2, hCd2, hd2⟩ := dispersion_sum2 a δ A' B₀ hδ hA'_pos hB₀
  obtain ⟨C_exp3, C_d3, hCd3, hd3⟩ := dispersion_sum3 a δ A' B₀ C_N C_SW hδ hA'_pos hB₀ hCN
  obtain ⟨C_exp, hCexp⟩ : ∃ C : ℕ, C = max C_exp3 (⌈C_M1⌉₊ + 1) := ⟨_, rfl⟩
  let K_tot : ℝ := C_d1 + 2 * C_d2 + C_d3
  have hKtot_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  obtain ⟨C_disp, hCdisp⟩ : ∃ C : ℝ, C = max (4 * (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot)
      (4 * (4 : ℝ) ^ (2 ^ (2 * kB))) := ⟨_, rfl⟩
  have hCdisp_pos : 0 < C_disp := by rw [hCdisp]; positivity
  refine ⟨C_exp, C_disp, hCdisp_pos, ?_⟩
  intro x Q R M N Δ hx hxd hQ hR hN16 hM hQx hRx hNx hMx hlogN_ge hQN_exp hM_exp hΔ hΔ_le hMN_a
    lam γ β α hlam hlam_r hγ hβ hα hα_r hsw
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qdy := (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  let T : ℕ → ℕ → ℂ := fun q m =>
    ∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)

  have hrew_S : (∑ q ∈ Qdy, ∑ r ∈ Rset, lam q r * γ q *
        ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
      ∑ qm ∈ Qdy ×ˢ dyadicIoc M, (γ qm.1 * β qm.2) * T qm.1 qm.2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro q _
    have h1 : (∑ r ∈ Rset, lam q r * γ q *
          ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
        ∑ r ∈ Rset, ∑ m ∈ dyadicIoc M,
          (γ q * β m) * (lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) := by
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    dsimp only [T]; rw [Finset.mul_sum]
  rw [hrew_S]

  have hcs_sq : ‖∑ qm ∈ Qdy ×ˢ dyadicIoc M, (γ qm.1 * β qm.2) * T qm.1 qm.2‖ ^ 2 ≤
      (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖γ qm.1 * β qm.2‖ ^ 2) *
      (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖T qm.1 qm.2‖ ^ 2) := by
    have htri : ‖∑ qm ∈ Qdy ×ˢ dyadicIoc M, (γ qm.1 * β qm.2) * T qm.1 qm.2‖ ≤
        ∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖γ qm.1 * β qm.2‖ * ‖T qm.1 qm.2‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Qdy ×ˢ dyadicIoc M) (fun qm => ‖γ qm.1 * β qm.2‖) (fun qm => ‖T qm.1 qm.2‖))

  have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
    have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
    exact Nat.ceil_le.mpr this
  have hγ2 : (∑ q ∈ Qdy, ‖γ q‖ ^ 2) ≤ 2 * Q * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
    have hfl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlogQ := one_add_log_le_four_log hx hfl1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Q)])
    have hsub : Qdy ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg Q)
    calc (∑ q ∈ Qdy, ‖γ q‖ ^ 2)
        ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ (2 * B₀)) :=
          (Finset.sum_le_sum fun q hq => by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hγ q (Finset.mem_Icc.mp (hsub hq)).1) 2
            refine h1.trans_eq ?_
            rw [← Real.rpow_natCast ((q.divisors.card : ℝ) ^ B₀) 2, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B₀]
            push_cast; rfl).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ ⌈2 * B₀⌉₊) :=
          sum_divisors_rpow_le (B := 2 * B₀) (by linarith) hfl1
      _ ≤ (2 * Q) * (4 * Real.log x) ^ (2 ^ (2 * kB)) :=
          mul_le_mul (Nat.floor_le (by positivity))
            ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hfl1 : (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ)); linarith)
              (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hceil2)))
            (by positivity) (by positivity)
  have hβ2 : (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) ≤ 2 * M * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
    have hfl1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlogM := one_add_log_le_four_log hx hfl1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * M)])
    have hsub := dyadicIoc_subset_Icc hM
    calc (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2)
        ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ (2 * B₀)) :=
          (Finset.sum_le_sum fun m hm => by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hβ m (Finset.mem_Icc.mp (hsub hm)).1) 2
            refine h1.trans_eq ?_
            rw [← Real.rpow_natCast ((m.divisors.card : ℝ) ^ B₀) 2, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B₀]
            push_cast; rfl).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ ⌈2 * B₀⌉₊) :=
          sum_divisors_rpow_le (B := 2 * B₀) (by linarith) hfl1
      _ ≤ (2 * M) * (4 * Real.log x) ^ (2 ^ (2 * kB)) :=
          mul_le_mul (Nat.floor_le (by positivity))
            ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hfl1 : (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ)); linarith)
              (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hceil2)))
            (by positivity) (by positivity)
  have hfac1 : (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖γ qm.1 * β qm.2‖ ^ 2) ≤
      (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) ^ 2 := by
    have hprod : (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖γ qm.1 * β qm.2‖ ^ 2) =
        (∑ q ∈ Qdy, ‖γ q‖ ^ 2) * (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [norm_mul, mul_pow]
    rw [hprod]
    refine (mul_le_mul hγ2 hβ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le, Real.sq_sqrt hM_pos.le]; ring

  have hQsub : Qdy ⊆ Qset := by
    intro q hq
    obtain ⟨hq_dy, hqa⟩ := Finset.mem_filter.mp hq
    have hI := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg Q hq_dy)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, ?_⟩, hqa⟩
    have hle : ⌊2 * Q⌋₊ ≤ ⌊3 * Q⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hMsub : dyadicIoc M ⊆ Finset.Icc 1 X_m := by
    intro m hm
    have hI := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hM hm)
    have hle : ⌊2 * M⌋₊ ≤ ⌊3 * M⌋₊ := Nat.floor_mono (by linarith)
    exact Finset.mem_Icc.mpr ⟨hI.1, by omega⟩
  have hmaj : (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖T qm.1 qm.2‖ ^ 2) ≤
      ∑ q ∈ Qset, SwitchSqrt.bumpFun ((q : ℝ) / Q) *
        ∑ m ∈ Finset.Icc 1 X_m, SwitchSqrt.bumpFun ((m : ℝ) / M) * ‖T q m‖ ^ 2 := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum fun q hq => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ =>
        mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _)))
    have hq_dy := (Finset.mem_filter.mp hq).1
    have hq_lo : 1 ≤ (q : ℝ) / Q := by
      rw [one_le_div hQ_pos]
      have hgt : ⌊Q⌋₊ < q := (Finset.mem_Ioc.mp hq_dy).1
      have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one Q]
    have hq_hi : (q : ℝ) / Q ≤ 2 := by
      rw [div_le_iff₀ hQ_pos]
      exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hq_dy).2).trans (Nat.floor_le (by positivity))
    rw [SwitchSqrt.bumpFun_eq_one hq_lo hq_hi, one_mul]
    refine (Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hMsub fun _ _ _ =>
        mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _))
    have hm_lo : 1 ≤ (m : ℝ) / M := by
      rw [one_le_div hM_pos]
      have hgt : ⌊M⌋₊ < m := (Finset.mem_Ioc.mp hm).1
      have h1 : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one M]
    have hm_hi : (m : ℝ) / M ≤ 2 := by
      rw [div_le_iff₀ hM_pos]
      exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
    rw [SwitchSqrt.bumpFun_eq_one hm_lo hm_hi, one_mul]
  have hexp_bd : (∑ q ∈ Qset, SwitchSqrt.bumpFun ((q : ℝ) / Q) *
        ∑ m ∈ Finset.Icc 1 X_m, SwitchSqrt.bumpFun ((m : ℝ) / M) * ‖T q m‖ ^ 2) ≤
      ‖dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ +
      2 * ‖dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ +
      ‖dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ := by
    have hquad := h5Dispersion3_dispersion_quadratic_expansion a Q R M N lam α
    have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_re] at hre
    have hdiff_id : dispersionS1 a Q R M N lam α - dispersionS2 a Q R M N lam α -
        starRingEnd ℂ (dispersionS2 a Q R M N lam α) + dispersionS3 a Q R M N lam α =
        (dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α) -
        (dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α) -
        starRingEnd ℂ (dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α) +
        (dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α) := by
      rw [map_sub, dispersionSMT_conj]; ring
    rw [hdiff_id] at hre
    rw [hre]
    have hre_neg : ∀ z : ℂ, -z.re ≤ ‖z‖ := fun z => by
      simpa [Complex.neg_re, norm_neg] using Complex.re_le_norm (-z)
    have h1 := Complex.re_le_norm (dispersionS1 a Q R M N lam α - dispersionSMT a Q R M N lam α)
    have h2 := hre_neg (dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α)
    have h3 : -(starRingEnd ℂ (dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α)).re ≤
        ‖dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ := by
      simpa [Complex.conj_re] using h2
    have h4 := Complex.re_le_norm (dispersionS3 a Q R M N lam α - dispersionSMT a Q R M N lam α)
    simp only [Complex.add_re, Complex.sub_re] at h1 h2 h4 ⊢
    linarith only [h1, h2, h3, h4]
  have hM_CM1 : (Real.log x) ^ C_M1 ≤ M := by
    calc (Real.log x) ^ C_M1 ≤ (Real.log x) ^ (⌈C_M1⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (Nat.le_ceil C_M1)
      _ = (Real.log x) ^ ⌈C_M1⌉₊ := Real.rpow_natCast _ _
      _ ≤ (Real.log x) ^ C_exp := pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)
      _ ≤ M := hM_exp
  have hQN_3 : Q * (Real.log x) ^ C_exp3 ≤ N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)) hQ_pos.le).trans hQN_exp
  have hΔ_3 : Δ ≤ N / (Real.log x) ^ C_exp3 :=
    hΔ_le.trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ hlogx_gt1.le (by rw [hCexp]; omega)))
  have hS1 := hd1 x Q R M N hx hQ hR hN1 hM_CM1 hQx hRx hNx lam α hlam hα
  have hS2 := hd2 x Q R M N hx hxd hQ hR hN1 hM hQx hRx hNx hMx hMN_a lam α hlam hlam_r hα
  have hS3 := hd3 x Q R M N Δ hx hxd hQ hR hN16 hM hQx hRx hNx hMx hlogN_ge hQN_3 hΔ hΔ_3 hMN_a lam α hlam hlam_r hα hα_r hsw
  let E1n : ℝ := ‖dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖
  let E2n : ℝ := ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α‖
  have hfac2 : (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖T qm.1 qm.2‖ ^ 2) ≤
      (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A') +
        2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) ^ 2 := by
    have hsum_le : (∑ qm ∈ Qdy ×ˢ dyadicIoc M, ‖T qm.1 qm.2‖ ^ 2) ≤
        K_tot * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A')) + 2 * M * E1n + M * E2n := by
      have hK_rew : K_tot * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A')) =
          C_d1 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A')) +
          2 * (C_d2 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A'))) +
          C_d3 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A')) := by dsimp only [K_tot]; ring
      linarith only [hmaj, hexp_bd, hS1, hS2, hS3, hK_rew]
    refine hsum_le.trans ?_
    have hsq_A : (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A')) ^ 2 =
        K_tot * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A')) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hKtot_pos.le, Real.sq_sqrt hM_pos.le, Real.sq_sqrt hQ_pos.le,
        ← Real.rpow_natCast ((Real.log x) ^ A') 2, ← Real.rpow_mul hlogx_pos.le, mul_comm A']
      push_cast; rfl
    have hsq_E : (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) ^ 2 ≥ 2 * M * E1n + M * E2n := by
      have h1 : (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) ^ 2 =
          4 * M * (E1n + 2 * Real.sqrt E1n * Real.sqrt E2n + E2n) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, add_sq,
          Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
        ring
      have h4 : 4 * M * (E1n + 2 * Real.sqrt E1n * Real.sqrt E2n + E2n) =
          4 * (M * E1n) + 8 * (M * (Real.sqrt E1n * Real.sqrt E2n)) + 4 * (M * E2n) := by ring
      have hnn1 : 0 ≤ M * E1n := mul_nonneg hM_pos.le (norm_nonneg _)
      have hnn2 : 0 ≤ M * E2n := mul_nonneg hM_pos.le (norm_nonneg _)
      have hnn3 : 0 ≤ M * (Real.sqrt E1n * Real.sqrt E2n) := mul_nonneg hM_pos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith only [h1, h4, hnn1, hnn2, hnn3]
    have hcross : 0 ≤ (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A')) *
        (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) := by positivity
    nlinarith only [hsq_A, hsq_E, hcross]

  have hnorm_le : ‖∑ qm ∈ Qdy ×ˢ dyadicIoc M, (γ qm.1 * β qm.2) * T qm.1 qm.2‖ ≤
      (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
      (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A') +
        2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) := by
    have hsq_all : ‖∑ qm ∈ Qdy ×ˢ dyadicIoc M, (γ qm.1 * β qm.2) * T qm.1 qm.2‖ ^ 2 ≤
        ((2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
         (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A') +
          2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n))) ^ 2 := by
      rw [mul_pow]
      exact hcs_sq.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    exact le_of_sq_le_sq hsq_all (by positivity)
  refine hnorm_le.trans ?_
  have hterm1 : (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
      (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A')) ≤
      C_disp * M * N / (Real.log x) ^ A := by
    have hA'_split : (Real.log x) ^ A' = (Real.log x) ^ A * (Real.log x) ^ (2 ^ (2 * kB)) := by
      rw [hA', Real.rpow_add hlogx_pos, Real.rpow_natCast]
    have h4pow : (4 * Real.log x) ^ (2 ^ (2 * kB)) = (4 : ℝ) ^ (2 ^ (2 * kB)) * (Real.log x) ^ (2 ^ (2 * kB)) := mul_pow _ _ _
    have hrew : (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
        (Real.sqrt K_tot * Real.sqrt M * N / (Real.sqrt Q * (Real.log x) ^ A')) =
        (2 * (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot) * M * N / (Real.log x) ^ A := by
      rw [hA'_split, h4pow]
      have hsqQ_ne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
      have hlp_ne : (Real.log x) ^ (2 ^ (2 * kB)) ≠ 0 := by positivity
      have hlA_ne : (Real.log x) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos A).ne'
      field_simp [hsqQ_ne, hlp_ne, hlA_ne]
      rw [Real.sq_sqrt hM_pos.le]
    rw [hrew]
    have hc : 2 * (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot ≤ C_disp := by
      rw [hCdisp]
      have h1 : 2 * (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot ≤ 4 * (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot := by
        have hnn : 0 ≤ (4 : ℝ) ^ (2 ^ (2 * kB)) * Real.sqrt K_tot := by positivity
        linarith only [hnn]
      exact h1.trans (le_max_left _ _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM_pos.le) hN_pos.le)
      (Real.rpow_pos_of_pos hlogx_pos A).le
  have hterm2 : (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
      (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) ≤
      C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.sqrt E1n + Real.sqrt E2n) := by
    have h4pow : (4 * Real.log x) ^ (2 ^ (2 * kB)) = (4 : ℝ) ^ (2 ^ (2 * kB)) * (Real.log x) ^ (2 ^ (2 * kB)) := mul_pow _ _ _
    have hrew : (2 * Real.sqrt Q * Real.sqrt M * (4 * Real.log x) ^ (2 ^ (2 * kB))) *
        (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n)) =
        (4 * (4 : ℝ) ^ (2 ^ (2 * kB))) * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
          (Real.sqrt E1n + Real.sqrt E2n) := by
      rw [h4pow, ← hkB]
      have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_pos.le
      calc (2 * Real.sqrt Q * Real.sqrt M * ((4 : ℝ) ^ (2 ^ (2 * kB)) * (Real.log x) ^ (2 ^ (2 * kB)))) *
              (2 * Real.sqrt M * (Real.sqrt E1n + Real.sqrt E2n))
          = (4 * (4 : ℝ) ^ (2 ^ (2 * kB))) * (Real.sqrt M * Real.sqrt M) * Real.sqrt Q *
              (Real.log x) ^ (2 ^ (2 * kB)) * (Real.sqrt E1n + Real.sqrt E2n) := by ring
        _ = _ := by rw [hsqM]
    rw [hrew]
    have hc : 4 * (4 : ℝ) ^ (2 ^ (2 * kB)) ≤ C_disp := by rw [hCdisp]; exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hM_pos.le) (Real.sqrt_nonneg Q)) (by positivity))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_add]
  exact add_le_add hterm1 hterm2

end Dispersion3

end

end Conjectures.Goldbach.Maynard11over21
