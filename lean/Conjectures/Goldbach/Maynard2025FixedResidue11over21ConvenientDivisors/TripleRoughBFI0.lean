import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFI0Part2
namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform
noncomputable section
theorem tripleE2_reduction_to_reducedOuterSq (N_dec : ℕ) :
    ∃ C_lin C_dec C_sep : ℝ, 0 < C_lin ∧ 0 < C_dec ∧ 0 < C_sep ∧
      ∀ {a : ℤ}, a ≠ 0 →
      ∀ {Q E M K L Δ M_α M_lam B_sq : ℝ} {H₂ : ℕ} {η lam : ℕ → ℂ},
        1 ≤ Q → 1 ≤ E → 1 ≤ M → 1 ≤ K → 1 ≤ L →
        0 < Δ → 12 * Q * E ≤ Δ → Δ ≤ K * L / 2 →
        1 ≤ H₂ → 0 ≤ M_α → 0 ≤ M_lam → 0 ≤ B_sq →
        (∀ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam n‖ ≤ M_α) →
        (∀ ℓ ∈ dyadicIoc L, ‖lam ℓ‖ ≤ M_lam) →
        (∀ (a' : ℤ) (R_cur H_cur : ℕ) (ω : ℝ) (w_rel : ℕ → ℕ → ℕ → ℂ),
          a' ≠ 0 → a'.natAbs ≤ a.natAbs →
          1 ≤ R_cur → Δ / (10 * Q * E) ≤ (R_cur : ℝ) →
          (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) →
          1 ≤ H_cur → H_cur ≤ 2 * H₂ →
          |ω| ≤ 5 * M / Q →
          (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_lam) →
          (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤ B_sq) →
        ‖tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖ ≤
          2 * C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 +
          2 * C_dec * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
            (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) +
          (16000 * C_sep / Q) * ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) *
            ((Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1 : ℕ) : ℝ) *
            (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
            Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
              (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) := by
  obtain ⟨C_lin, hClin, hlin⟩ := tripleE2Gt_sub_recip_le
  obtain ⟨C_dec, hCdec, hdec⟩ := tripleE2GtRecip_dyadic_H_split N_dec
  obtain ⟨C_sep, hCsep, hRbd⟩ := dyadicRBlock_bound
  refine ⟨C_lin, C_dec, C_sep, hClin, hCdec, hCsep, ?_⟩
  intro a ha Q E M K L Δ M_α M_lam B_sq H₂ η lam
    hQ hE hM hK hL hΔ hQE_Δ hΔ_hi hH₂ hMα hMlam hBsq hα hlam hsq_bd
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hMpos : 0 < M := by linarith
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQE_KL : Q * E ≤ K * L := by linarith
  set m_H : ℕ := Nat.log 2 H₂ + 1
  set K_R : ℕ := Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1
  set S_α : ℝ := ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2
  set S_η : ℝ := ∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2
  set B_blk : ℝ := (4000 * C_sep / Q) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
    Real.sqrt (S_α * S_η * B_sq)
  have hBblk_nn : 0 ≤ B_blk := by
    have hlog0 : 0 ≤ Real.log (32 * K * L) := Real.log_nonneg (by linarith)
    dsimp only [B_blk]; positivity

  have hblk_bd : ∀ (s_h : ℤ), s_h.natAbs = 1 → ∀ j ∈ Finset.range (m_H + 1),
      ‖tripleE2DyadBlock a Q E M K L Δ s_h (2 ^ j) (convSeq K L η lam)‖ ≤
        (a.natAbs.divisors.card : ℝ) * (K_R : ℝ) * B_blk := by
    intro s_h hs j hj
    rw [tripleE2DyadBlock_eq_sum_dyadicRBlock ha hQ hE hK hL hΔ hQE_Δ hs (2 ^ j) η lam]
    refine (norm_sum_le _ _).trans ?_
    have hper_g : ∀ g ∈ a.natAbs.divisors,
        ‖(ArithmeticFunction.moebius g : ℂ) *
          ∑ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
            dyadicRBlock ((s_h * a) / (g : ℤ)) g Q E M K L Δ s_h (2 ^ j) (2 ^ k) η lam‖ ≤
          (K_R : ℝ) * B_blk := by
      intro g hg
      have hg_dvd : g ∣ a.natAbs := Nat.dvd_of_mem_divisors hg
      have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha0 hg_dvd)
      have hmu1 : ‖(ArithmeticFunction.moebius g : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree g
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hmu1).trans ((norm_sum_le _ _).trans ?_)
      have hper_k : ∀ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
          ‖dyadicRBlock ((s_h * a) / (g : ℤ)) g Q E M K L Δ s_h (2 ^ j) (2 ^ k) η lam‖ ≤ B_blk := by
        intro k hk
        obtain ⟨hk_ran, hk_lo⟩ := Finset.mem_filter.mp hk
        have hlt_KR : k < K_R := Finset.mem_range.mp hk_ran
        have hR1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hH1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        have hH_le : 2 ^ j ≤ 2 * H₂ := by
          have hjle : j ≤ m_H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : 2 ^ j ≤ 2 ^ m_H := Nat.pow_le_pow_right (by norm_num) hjle
          have h2 : 2 ^ m_H ≤ 2 * H₂ := by
            have := Nat.pow_log_le_self 2 (by omega : H₂ ≠ 0)
            dsimp only [m_H]; rw [pow_succ]; omega
          omega
        have hR_hi : ((2 ^ k : ℕ) : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) := by
          have hk_le : k ≤ Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ := by dsimp only [K_R] at hlt_KR; omega
          have hfl_ge1 : 1 ≤ ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ := by
            refine Nat.le_floor ?_
            have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero ha0)
            push_cast
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have hpow := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
          exact (Nat.cast_le.mpr hpow).trans (Nat.floor_le (by positivity))
        have hR_lo_glob : Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ) := by
          have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
          have h1 : Δ / (10 * Q * E) ≤ (g : ℝ) * Δ / (10 * Q * E) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hΔ.le hg1) (by positivity)
          exact h1.trans hk_lo
        have ha'_ne : (s_h * a) / (g : ℤ) ≠ 0 := by
          intro h0
          have hga : ((s_h * a) / (g : ℤ)) * (g : ℤ) = s_h * a :=
            Int.ediv_mul_cancel (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hg_dvd) s_h)
          rw [h0, zero_mul] at hga
          have hne : s_h * a ≠ 0 := mul_ne_zero (by intro h; rw [h] at hs; simp at hs) ha
          exact hne hga.symm
        have ha'_le : ((s_h * a) / (g : ℤ)).natAbs ≤ a.natAbs := by
          have hga : ((s_h * a) / (g : ℤ)) * (g : ℤ) = s_h * a :=
            Int.ediv_mul_cancel (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hg_dvd) s_h)
          have hna := congrArg Int.natAbs hga
          rw [Int.natAbs_mul, Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast] at hna
          calc ((s_h * a) / (g : ℤ)).natAbs ≤ ((s_h * a) / (g : ℤ)).natAbs * g := Nat.le_mul_of_pos_right _ hg_pos
            _ = a.natAbs := hna
        exact hRbd hg_pos hQ hE hMpos hK hL hΔ hΔ_hi hs hH1 hR1 hk_lo hMlam hBsq hlam
          (fun ω w_rel hω hw => hsq_bd ((s_h * a) / (g : ℤ)) (2 ^ k) (2 ^ j) ω w_rel ha'_ne ha'_le hR1 hR_lo_glob hR_hi hH1 hH_le hω hw)
      refine (Finset.sum_le_sum hper_k).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_k : (((Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ))).card : ℝ) ≤ (K_R : ℝ) := by
        exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))
      exact mul_le_mul_of_nonneg_right hcard_k hBblk_nn
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl

  have hgt_tri : ‖tripleE2Gt a Q E M K L Δ H₂ (convSeq K L η lam)‖ ≤
      C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 +
      C_dec * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 / (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) +
      2 * ((m_H + 1 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) * (K_R : ℝ) * B_blk := by
    set S_dyad : ℂ := ∑ j ∈ Finset.range (m_H + 1),
      (tripleE2DyadBlock a Q E M K L Δ 1 (2 ^ j) (convSeq K L η lam) +
       tripleE2DyadBlock a Q E M K L Δ (-1) (2 ^ j) (convSeq K L η lam))
    have hsplit_eq : tripleE2Gt a Q E M K L Δ H₂ (convSeq K L η lam) =
        (tripleE2Gt a Q E M K L Δ H₂ (convSeq K L η lam) - tripleE2GtRecip a Q E M K L Δ H₂ (convSeq K L η lam)) +
        (tripleE2GtRecip a Q E M K L Δ H₂ (convSeq K L η lam) - S_dyad) + S_dyad := by ring
    have hS_dyad_bd : ‖S_dyad‖ ≤ 2 * ((m_H + 1 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) * (K_R : ℝ) * B_blk := by
      dsimp only [S_dyad]
      refine (norm_sum_le _ _).trans ?_
      have hper_j : ∀ j ∈ Finset.range (m_H + 1),
          ‖tripleE2DyadBlock a Q E M K L Δ 1 (2 ^ j) (convSeq K L η lam) +
           tripleE2DyadBlock a Q E M K L Δ (-1) (2 ^ j) (convSeq K L η lam)‖ ≤
            2 * ((a.natAbs.divisors.card : ℝ) * (K_R : ℝ) * B_blk) := fun j hj =>
        (norm_add_le _ _).trans (by linarith [hblk_bd 1 rfl j hj, hblk_bd (-1) rfl j hj])
      refine (Finset.sum_le_sum hper_j).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
    rw [hsplit_eq]
    calc ‖_‖ ≤ ‖tripleE2Gt a Q E M K L Δ H₂ (convSeq K L η lam) -
            tripleE2GtRecip a Q E M K L Δ H₂ (convSeq K L η lam)‖ +
          ‖tripleE2GtRecip a Q E M K L Δ H₂ (convSeq K L η lam) - S_dyad‖ + ‖S_dyad‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (hlin hQ hE hK hL hQE_KL hΔ hH₂ hMα hα)
            (hdec hQ hE hM hK hL hQE_KL hΔ hH₂ hMα hα)) hS_dyad_bd
  calc ‖tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖
      ≤ 2 * ‖tripleE2Gt a Q E M K L Δ H₂ (convSeq K L η lam)‖ := norm_tripleE2_le_two_gt a Q E M K L hΔ H₂ _
    _ ≤ 2 * (C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 +
          C_dec * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 / (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) +
          2 * ((m_H + 1 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) * (K_R : ℝ) * B_blk) :=
        mul_le_mul_of_nonneg_left hgt_tri (by norm_num)
    _ = _ := by dsimp only [B_blk, m_H, K_R]; ring

end

end Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
