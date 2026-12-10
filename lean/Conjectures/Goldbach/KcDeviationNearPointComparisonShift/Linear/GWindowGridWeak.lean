import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.PrimeGridWeak
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

/- The actual prime log-weight in the window around M.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Erdos12Proof KcNpc

noncomputable section

noncomputable def primeSegment (a b : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ Icc a b, (pw p : ℂ) * eK ((p : ℝ) * α)

private theorem gweak_unitExp_eq_eK (x : ℝ) : Erdos12Proof.unitExp x = eK x := by
  unfold Erdos12Proof.unitExp eK
  congr 1
  push_cast
  ring

theorem prime_segment_gridWeak (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C h0 : ℝ, 0 < C ∧ 2 ≤ h0 ∧ ∀ (M h : ℝ) (a b J : ℕ),
      h0 ≤ h → 0 < M → M ^ ε ≤ h → 10 * h ≤ M → 0 < J → (J : ℝ) ≤ 32 * h →
      M - 2 * h ≤ (a : ℝ) → (b : ℝ) ≤ M + 2 * h →
      GridWeak (range J) (fun j => ‖primeSegment a b (-(j : ℝ) / J)‖)
        (C * h) (1 / 2 - 2 * δ) := by
  classical
  let B0 := 1 + 1 / ε
  have hB0 : 0 ≤ B0 := by unfold B0; positivity
  obtain ⟨N0, hN0, hscale⟩ := linear_prime_scale_eventually B0 hB0
  let A := quadraticLogWeakConstant (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) δ +
    Real.sqrt 32
  refine ⟨4 * A, max 2 (N0 / 4), ?_, le_max_left _ _, ?_⟩
  · unfold A
    have hs : 0 < Real.sqrt (32 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hk := Real.sqrt_nonneg
      ((33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) * quadraticLogLoss δ)
    unfold quadraticLogWeakConstant
    linarith
  intro M h a b J hh hM hMh hhM hJ hJh ha hb
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hh
  have hhp : 0 < h := by linarith
  have hN : N0 ≤ 4 * h := by
    have hx := (le_max_right 2 (N0 / 4)).trans hh
    linarith
  let P := (Icc a b).filter Nat.Prime
  let T : Finset ℤ := naturalIntegerSet P
  let c : ℤ → ℂ := fun n => (Real.log (n : ℝ) : ℂ)
  have hp_bounds : ∀ p ∈ P, M - 2 * h ≤ (p : ℝ) ∧ (p : ℝ) ≤ M + 2 * h := by
    intro p hp
    have hi := mem_Icc.mp (mem_filter.mp hp).1
    exact ⟨ha.trans (Nat.cast_le.mpr hi.1), (Nat.cast_le.mpr hi.2).trans hb⟩
  have hinterval : ∀ n ∈ T, M - 2 * h ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M - 2 * h) + 4 * h := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have hp' := hp_bounds p hp
    simpa only [Function.Embedding.coeFn_mk, Int.cast_natCast,
      show M - 2 * h + 4 * h = M + 2 * h by ring] using hp'
  have hpositive : ∀ n ∈ T, (0 : ℤ) ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    exact Int.natCast_nonneg p
  have hprime : ∀ n ∈ T, n.toNat.Prime := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    simpa only [Function.Embedding.coeFn_mk, Int.toNat_natCast] using (mem_filter.mp hp).2
  have hcoeff : ∀ n ∈ T, ‖c n‖ ≤ B0 * Real.log (4 * h) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have hpprime := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hpprime.pos
    have hp2M : (p : ℝ) ≤ 2 * M := by
      have hb := (hp_bounds p hp).2
      linarith
    have hl := sieve_logM ε M h (p : ℝ) hε hh2 hM hMh
      (zero_lt_one.trans_le hp1) hp2M
    change ‖(Real.log (p : ℝ) : ℂ)‖ ≤ B0 * Real.log (4 * h)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1)]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hhp (by linarith)) hB0)
  have hrepr (j : ℕ) : primeGridFourier T c J j = primeSegment a b (-(j : ℝ) / J) := by
    have hfilter : primeSegment a b (-(j : ℝ) / J) =
        ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * eK ((p : ℝ) * (-(j : ℝ) / J)) := by
      unfold primeSegment
      rw [show P = (Icc a b).filter Nat.Prime by rfl, sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hpr : p.Prime <;> simp [pw, hpr]
    rw [hfilter]
    unfold primeGridFourier finiteFourierSum
    dsimp only [T, naturalIntegerSet, c]
    rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, gweak_unitExp_eq_eK]
    apply sum_congr rfl
    intro p hp
    exact congrArg (fun x : ℝ => (Real.log (p : ℝ) : ℂ) * eK x)
      (mul_comm (-(j : ℝ) / (J : ℝ)) (p : ℝ))
  have hJN : (J : ℝ) ≤ 32 * (4 * h) := by linarith
  have hsc := hscale (4 * h) hN
  have habove : ∀ n ∈ T, linearPrimeCut (4 * h) < (n : ℝ) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have hp' := (hp_bounds p hp).1
    have hDN := hsc.2.1
    change linearPrimeCut (4 * h) < (p : ℝ)
    linarith
  have hw := prime_grid_scale_weak_bound J hJ T c (4 * h) (M - 2 * h) B0 δ
    (by linarith) hsc.1 hJN hB0 hδ hinterval hpositive hprime habove hcoeff
  intro E hES hE
  obtain ⟨i, hi, hi'⟩ := hw E hES hE
  refine ⟨i, hi, ?_⟩
  dsimp only at hi'
  rw [hrepr i] at hi'
  apply hi'.trans
  unfold A
  have hs := mul_nonneg (Real.sqrt_nonneg (32 : ℝ)) hhp.le
  nlinarith only [hs]

private theorem primeSegment_neg_norm (a b : ℕ) (α : ℝ) :
    ‖primeSegment a b (-α)‖ = ‖primeSegment a b α‖ := by
  have he (x : ℝ) : eK (-x) = (starRingEnd ℂ) (eK x) := by
    unfold eK
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hs : primeSegment a b (-α) = (starRingEnd ℂ) (primeSegment a b α) := by
    unfold primeSegment
    rw [map_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℝ) * (-α) = -((p : ℝ) * α) by ring, he, map_mul, Complex.conj_ofReal]
  rw [hs, Complex.norm_conj]

noncomputable def shiftGMinus (M L s : ℕ) : ℝ := if s ≤ 2 * L then pw (M - s) else 0

noncomputable def shiftGPlus (M L s : ℕ) : ℝ := if s ≤ 2 * L then pw (M + s) else 0

private theorem sum_Icc_reflect_complex (M K : ℕ) (hKM : K ≤ M) (F : ℕ → ℂ) :
    ∑ s ∈ Icc 0 K, F s = ∑ p ∈ Icc (M - K) M, F (M - p) := by
  apply sum_bij (fun s _ => M - s)
  · intro s hs
    rw [mem_Icc] at hs ⊢
    omega
  · intro s hs t ht heq
    rw [mem_Icc] at hs ht
    omega
  · intro p hp
    rw [mem_Icc] at hp
    refine ⟨M - p, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    rw [mem_Icc] at hs
    rw [show M - (M - s) = s by omega]

private theorem sum_Icc_translate_complex (M K : ℕ) (F : ℕ → ℂ) :
    ∑ s ∈ Icc 0 K, F s = ∑ p ∈ Icc M (M + K), F (p - M) := by
  apply sum_bij (fun s _ => M + s)
  · intro s hs
    rw [mem_Icc] at hs ⊢
    omega
  · intro s hs t ht heq
    omega
  · intro p hp
    rw [mem_Icc] at hp
    refine ⟨p - M, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    rw [show M + s - M = s by omega]

private theorem dft_supported_Icc (g : ℕ → ℝ) (K J : ℕ) (hKJ : K < J)
    (hsupport : ∀ s : ℕ, K < s → g s = 0) (j : ℕ) :
    dft J g j = ∑ s ∈ Icc 0 K, (g s : ℂ) * eK ((s : ℝ) * j / J) := by
  unfold dft
  symm
  apply sum_subset (fun s hs => mem_range.mpr ((mem_Icc.mp hs).2.trans_lt hKJ))
  intro s hs hnot
  have hKs : K < s := by
    by_contra hn
    exact hnot (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hsupport s hKs, Complex.ofReal_zero, zero_mul]

theorem shiftGMinus_dft (M L J : ℕ) (hLJ : 2 * L < J) (hLM : 2 * L ≤ M) (j : ℕ) :
    dft J (shiftGMinus M L) j = eK ((M : ℝ) * j / J) *
      primeSegment (M - 2 * L) M (-(j : ℝ) / J) := by
  rw [dft_supported_Icc (shiftGMinus M L) (2 * L) J hLJ
    (fun s hs => by simp only [shiftGMinus, if_neg (not_le_of_gt hs)])]
  have hsimp : (∑ s ∈ Icc 0 (2 * L), (shiftGMinus M L s : ℂ) * eK ((s : ℝ) * j / J)) =
      ∑ s ∈ Icc 0 (2 * L), (pw (M - s) : ℂ) * eK ((s : ℝ) * j / J) := by
    apply sum_congr rfl
    intro s hs
    simp only [shiftGMinus, if_pos (mem_Icc.mp hs).2]
  rw [hsimp, sum_Icc_reflect_complex M (2 * L) hLM]
  unfold primeSegment
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have hpM := (mem_Icc.mp hp).2
  rw [show M - (M - p) = p by omega, Nat.cast_sub hpM,
    show ((M : ℝ) - p) * j / J = (M : ℝ) * j / J + (p : ℝ) * (-(j : ℝ) / J) by ring,
    parseval_eK_add]
  ring

theorem shiftGPlus_dft (M L J : ℕ) (hLJ : 2 * L < J) (j : ℕ) :
    dft J (shiftGPlus M L) j = eK (-(M : ℝ) * j / J) *
      primeSegment M (M + 2 * L) ((j : ℝ) / J) := by
  rw [dft_supported_Icc (shiftGPlus M L) (2 * L) J hLJ
    (fun s hs => by simp only [shiftGPlus, if_neg (not_le_of_gt hs)])]
  have hsimp : (∑ s ∈ Icc 0 (2 * L), (shiftGPlus M L s : ℂ) * eK ((s : ℝ) * j / J)) =
      ∑ s ∈ Icc 0 (2 * L), (pw (M + s) : ℂ) * eK ((s : ℝ) * j / J) := by
    apply sum_congr rfl
    intro s hs
    simp only [shiftGPlus, if_pos (mem_Icc.mp hs).2]
  rw [hsimp, sum_Icc_translate_complex M (2 * L)]
  unfold primeSegment
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have hMp := (mem_Icc.mp hp).1
  rw [show M + (p - M) = p by omega, Nat.cast_sub hMp,
    show ((p : ℝ) - M) * j / J = -(M : ℝ) * j / J + (p : ℝ) * ((j : ℝ) / J) by ring,
    parseval_eK_add]
  ring

theorem shifted_G_gridWeak (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C h0 : ℝ, 0 < C ∧ 2 ≤ h0 ∧ ∀ (M : ℕ) (h : ℝ),
      h0 ≤ h → (M : ℝ) ^ ε ≤ h → h ≤ (M : ℝ) / 10 →
      GridWeak (range (16 * (Nat.floor h + 1)))
        (fun j => ‖dft (16 * (Nat.floor h + 1)) (shiftGMinus M (Nat.floor h)) j‖)
        (C * h) (1 / 2 - 2 * δ) ∧
      GridWeak (range (16 * (Nat.floor h + 1)))
        (fun j => ‖dft (16 * (Nat.floor h + 1)) (shiftGPlus M (Nat.floor h)) j‖)
        (C * h) (1 / 2 - 2 * δ) := by
  obtain ⟨C, h0, hC, hh0, hg⟩ := prime_segment_gridWeak ε δ hε hδ
  refine ⟨C, h0, hC, hh0, ?_⟩
  intro M h hh hMh hhM
  let L := Nat.floor h
  let J := 16 * (L + 1)
  have hh2 : 2 ≤ h := hh0.trans hh
  have hhp : 0 < h := by linarith
  have hMR : 10 * h ≤ (M : ℝ) := by
    have hx := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp hhM
    nlinarith only [hx]
  have hM : 0 < (M : ℝ) := by linarith
  have hL : (L : ℝ) ≤ h := Nat.floor_le hhp.le
  have hLM : 2 * L ≤ M := by
    have hi : (2 : ℝ) * L ≤ M := by linarith
    exact_mod_cast hi
  have hJ : 0 < J := by dsimp [J]; omega
  have hLJ : 2 * L < J := by dsimp [J]; omega
  have hJh : (J : ℝ) ≤ 32 * h := by
    dsimp [J]
    push_cast
    linarith
  have hlo : (M : ℝ) - 2 * h ≤ ((M - 2 * L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLM]
    push_cast
    linarith
  have hhi : ((M + 2 * L : ℕ) : ℝ) ≤ (M : ℝ) + 2 * h := by
    push_cast
    linarith
  have hminus := hg M h (M - 2 * L) M J hh hM hMh hMR hJ hJh hlo (by linarith)
  have hplus := hg M h M (M + 2 * L) J hh hM hMh hMR hJ hJh (by linarith) hhi
  have hmnorm (j : ℕ) : ‖dft J (shiftGMinus M L) j‖ =
      ‖primeSegment (M - 2 * L) M (-(j : ℝ) / J)‖ := by
    rw [shiftGMinus_dft M L J hLJ hLM, norm_mul, parseval_norm_eK, one_mul]
  have hpnorm (j : ℕ) : ‖dft J (shiftGPlus M L) j‖ =
      ‖primeSegment M (M + 2 * L) (-(j : ℝ) / J)‖ := by
    rw [shiftGPlus_dft M L J hLJ, norm_mul, parseval_norm_eK, one_mul]
    simpa only [neg_div] using (primeSegment_neg_norm M (M + 2 * L) ((j : ℝ) / J)).symm
  constructor
  · simpa only [hmnorm, J, L] using hminus
  · simpa only [hpnorm, J, L] using hplus

end
end KcNpcShift

