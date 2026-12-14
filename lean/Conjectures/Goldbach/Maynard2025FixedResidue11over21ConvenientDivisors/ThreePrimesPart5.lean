import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart4
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
lemma h5ThreePrimes_buchstab_Icc_expand {z₂ z₁ y : ℝ} {L U : ℕ} (hz : z₂ ≤ z₁) (hy : 1 ≤ y) (hL : 1 ≤ L) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w m) =
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt z₂),
          if d * n ∈ Finset.Icc L U then (buchstabAlpha z₂ z₁ d : ℂ) * w (d * n) else 0) -
      (∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₂ z₁ d : ℂ) * w (d * p * n) else 0) := by
  have hPoint : ∀ m ∈ Finset.Icc L U,
      (if IsRoughGt z₁ m then w m else 0) =
      (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGt z₂ (m / d) then w m else 0)) -
      (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGe (p : ℝ) (m / (d * p)) then w m else 0)) := fun m hm => by
    have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
    have hR := congrArg (fun r : ℝ => (r : ℂ) * w m) (buchstab_truncation hz hy hm1)
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, sub_mul, Finset.sum_mul] at hR
    have hLhs : ((if IsRoughGt z₁ m then (1 : ℝ) else 0 : ℝ) : ℂ) * w m = if IsRoughGt z₁ m then w m else 0 := by
      split_ifs <;> simp
    rw [hLhs] at hR; rw [hR]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc]; congr 1; split_ifs <;> simp
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc]; congr 1; split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl hPoint, Finset.sum_sub_distrib]
  congr 1
  ·
    have hL1 : (∑ m ∈ Finset.Icc L U, ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGt z₂ (m / d) then w m else 0)) =
        ∑ m ∈ Finset.Icc L U, ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          if d ∣ m ∧ IsRoughGt z₂ (m / d) then (buchstabAlpha z₂ z₁ d : ℂ) * w m else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
      have hSub : m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) ⊆ Finset.Icc 1 ⌊y⌋₊ := fun d hd => by
        obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hd
        have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hdDiv).1 |> fun h => fun h0 => by rw [h0, zero_dvd_iff] at h; omega
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hdy⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        by_cases hR : IsRoughGt z₂ (m / d) <;> simp [hdvd, hR]
      · intro d hd hnot
        have hdLeY : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith only [hy]))
        have hndvd : ¬ d ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hdLeY⟩)
        simp [hndvd]
    rw [hL1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    symm
    rw [← Finset.sum_filter (s := (Finset.Icc 1 U).filter (IsRoughGt z₂)), ← Finset.sum_filter (s := Finset.Icc L U)]
    refine Finset.sum_nbij (fun n => d * n) ?_ (fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left (by omega) heq) ?_ ?_
    · intro n hn; obtain ⟨hnR, hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hdn, ⟨n, rfl⟩, by rw [Nat.mul_div_cancel_left n (by omega)]; exact (Finset.mem_filter.mp hnR).2⟩
    · intro m hm; obtain ⟨hmI, hdvd, hR⟩ := Finset.mem_filter.mp hm
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hmI).1
      have hmd1 : 1 ≤ m / d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hdm; omega
      have hmdU : m / d ≤ U := (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hmI).2
      exact ⟨m / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmd1, hmdU⟩, hR⟩, hdm.symm ▸ hmI⟩, hdm⟩
    · intro _ _; rfl
  ·
    have hL2 : (∑ m ∈ Finset.Icc L U,
          ∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
            ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
              (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGe (p : ℝ) (m / (d * p)) then w m else 0)) =
        ∑ m ∈ Finset.Icc L U,
          ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
              if d * p ∣ m ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) (m / (d * p))
              then (buchstabAlpha z₂ z₁ d : ℂ) * w m else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
      have hSubP : m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁) ⊆
          (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)) := fun p hp => by
        obtain ⟨hpf, hz2, hz1⟩ := Finset.mem_filter.mp hp
        have hpPr := Nat.prime_of_mem_primeFactors hpf
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.one_le, Nat.le_floor hz1⟩, hpPr, hz2⟩
      rw [← Finset.sum_subset hSubP]
      · refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpf, _, _⟩ := Finset.mem_filter.mp hp
        have hpPr := Nat.prime_of_mem_primeFactors hpf
        have hpDvd := Nat.dvd_of_mem_primeFactors hpf
        have hmp1 : 1 ≤ m / p := Nat.pos_of_ne_zero fun h0 => by have := Nat.mul_div_cancel' hpDvd; rw [h0, mul_zero] at this; omega
        have hSubD : (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d) ⊆
            Finset.Icc 1 ⌊y⌋₊ := fun d hd => by
          obtain ⟨hdDiv, hdy, _, _⟩ := Finset.mem_filter.mp hd
          have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hdDiv).1 |> fun h => fun h0 => by rw [h0, zero_dvd_iff] at h; omega
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hdy⟩
        rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hdDiv, _, hyLt, hR⟩ := Finset.mem_filter.mp hd
          have hdpDvd : d * p ∣ m := by
            obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hdDiv).1
            exact ⟨k, by have := Nat.mul_div_cancel' hpDvd; rw [hk] at this; linarith only [this, show p * (d * k) = d * p * k by ring]⟩
          by_cases hRn : IsRoughGe (p : ℝ) (m / (d * p)) <;> simp [hdpDvd, hyLt, hR, hRn]
        · intro d hd hnot
          have hdLeY : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith only [hy]))
          split_ifs with hc
          · exfalso
            have hdDvdMp : d ∣ m / p := by
              obtain ⟨k, hk⟩ := hc.1
              refine ⟨k, Nat.eq_of_mul_eq_mul_left hpPr.pos ?_⟩
              rw [Nat.mul_div_cancel' hpDvd, hk]; ring
            exact hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdMp, by omega⟩, hdLeY, hc.2.1, hc.2.2.1⟩)
          · rfl
      · intro p hp hnot; refine Finset.sum_eq_zero fun d _ => ?_
        obtain ⟨hpI, hpPr, hz2⟩ := Finset.mem_filter.mp hp
        have hpLeZ1 : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by
          by_contra hlt; push Not at hlt; rw [Nat.floor_eq_zero.mpr (by linarith only [hlt])] at hpI
          have := (Finset.mem_Icc.mp hpI).1; have := (Finset.mem_Icc.mp hpI).2; omega))
        have hnp : ¬ p ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩, hz2, hpLeZ1⟩)
        have hndp : ¬ d * p ∣ m := fun h => hnp (dvd_trans (dvd_mul_left p d) h)
        simp [hndp]
    rw [hL2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.1.one_le
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpPos : 0 < d * p := Nat.mul_pos hd1 hp1
    symm
    rw [← Finset.sum_filter (s := Finset.Icc 1 U), ← Finset.sum_filter (s := Finset.Icc L U)]
    refine Finset.sum_nbij (fun n => d * p * n) ?_ (fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left hdpPos heq) ?_ ?_
    · intro n hn; obtain ⟨_, hyLt, hRd, hRn, hLU⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hLU, ⟨n, rfl⟩, hyLt, hRd, by rw [Nat.mul_div_cancel_left n hdpPos]; exact hRn⟩
    · intro m hm; obtain ⟨hmI, hdpDvd, hyLt, hRd, hRn⟩ := Finset.mem_filter.mp hm
      have hdm : d * p * (m / (d * p)) = m := Nat.mul_div_cancel' hdpDvd
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hmI).1
      have hmd1 : 1 ≤ m / (d * p) := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hdm; omega
      have hmdU : m / (d * p) ≤ U := (Nat.div_le_self m (d * p)).trans (Finset.mem_Icc.mp hmI).2
      exact ⟨m / (d * p), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmd1, hmdU⟩, hyLt, hRd, hRn, hdm.symm ▸ hmI⟩, hdm⟩
    · intro _ _; rfl



private lemma tripleDivisor_unordered_le
    {a : ℤ} {ε A c₁ c₂ C_td x Q R N₁ N₂ N₃ M : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ} {α : ℕ → ℂ}
    (hN1lo : x ^ ε ≤ N₁) (hN1hi : N₁ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hN2lo : x ^ ε ≤ N₂) (hN2hi : N₂ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hN3lo : x ^ ε ≤ N₃) (hN3hi : N₃ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hProdLo : c₁ * x ≤ N₁ * N₂ * N₃ * M) (hProdHi : N₁ * N₂ * N₃ * M ≤ c₂ * x)
    (hL1 : ⌊N₁⌋₊ ≤ L₁) (hU1 : U₁ ≤ ⌊2 * N₁⌋₊)
    (hL2 : ⌊N₂⌋₊ ≤ L₂) (hU2 : U₂ ≤ ⌊2 * N₂⌋₊)
    (hL3 : ⌊N₃⌋₊ ≤ L₃) (hU3 : U₃ ≤ ⌊2 * N₃⌋₊)
    (hTD : ∀ (N₁' N₂' N₃' : ℝ) (L₁' U₁' L₂' U₂' L₃' U₃' : ℕ),
      x ^ ε ≤ N₃' → N₃' ≤ N₂' → N₂' ≤ N₁' → N₁' ≤ x ^ ((3 : ℝ) / 7 + ε) →
      c₁ * x ≤ N₁' * N₂' * N₃' * M → N₁' * N₂' * N₃' * M ≤ c₂ * x →
      ⌊N₁'⌋₊ ≤ L₁' → U₁' ≤ ⌊2 * N₁'⌋₊ → ⌊N₂'⌋₊ ≤ L₂' → U₂' ≤ ⌊2 * N₂'⌋₊ → ⌊N₃'⌋₊ ≤ L₃' → U₃' ≤ ⌊2 * N₃'⌋₊ →
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ‖tripleDivisorDisc a (q * r) x M (Finset.Icc L₁' U₁') (Finset.Icc L₂' U₂') (Finset.Icc L₃' U₃') α‖ ≤
        C_td * x / (Real.log x) ^ A) :
    ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
        ‖tripleDivisorDisc a (q * r) x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
      C_td * x / (Real.log x) ^ A := by
  have hSwap12 : ∀ (I₁ I₂ I₃ : Finset ℕ) (q : ℕ),
      tripleDivisorDisc a q x M I₁ I₂ I₃ α = tripleDivisorDisc a q x M I₂ I₁ I₃ α := fun I₁ I₂ I₃ q => by
    dsimp [tripleDivisorDisc]; refine Finset.sum_congr rfl fun m _ => congrArg (α m * ·) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₃ _ => ?_
    rw [show m * n₁ * n₂ * n₃ = m * n₂ * n₁ * n₃ by ring]
  have hSwap23 : ∀ (I₁ I₂ I₃ : Finset ℕ) (q : ℕ),
      tripleDivisorDisc a q x M I₁ I₂ I₃ α = tripleDivisorDisc a q x M I₁ I₃ I₂ α := fun I₁ I₂ I₃ q => by
    dsimp [tripleDivisorDisc]; refine Finset.sum_congr rfl fun m _ => congrArg (α m * ·) ?_
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [show m * n₁ * n₂ * n₃ = m * n₁ * n₃ * n₂ by ring]
  by_cases h12 : N₂ ≤ N₁
  · by_cases h23 : N₃ ≤ N₂
    · exact hTD N₁ N₂ N₃ L₁ U₁ L₂ U₂ L₃ U₃ hN3lo h23 h12 hN1hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3
    · have h32 : N₂ ≤ N₃ := le_of_not_ge h23
      by_cases h13 : N₃ ≤ N₁
      · simp_rw [hSwap23 (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃)]
        exact hTD N₁ N₃ N₂ L₁ U₁ L₃ U₃ L₂ U₂ hN2lo h32 h13 hN1hi
          (by linarith only [hProdLo, show N₁ * N₃ * N₂ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₁ * N₃ * N₂ * M = N₁ * N₂ * N₃ * M by ring]) hL1 hU1 hL3 hU3 hL2 hU2
      · have h31 : N₁ ≤ N₃ := le_of_not_ge h13
        have hSw : ∀ q, tripleDivisorDisc a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleDivisorDisc a q x M (Finset.Icc L₃ U₃) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α := fun q => by
          rw [hSwap23, hSwap12]
        simp_rw [hSw]
        exact hTD N₃ N₁ N₂ L₃ U₃ L₁ U₁ L₂ U₂ hN2lo h12 h31 hN3hi
          (by linarith only [hProdLo, show N₃ * N₁ * N₂ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₃ * N₁ * N₂ * M = N₁ * N₂ * N₃ * M by ring]) hL3 hU3 hL1 hU1 hL2 hU2
  · have h21 : N₁ ≤ N₂ := le_of_not_ge h12
    by_cases h13 : N₃ ≤ N₁
    · simp_rw [hSwap12 (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃)]
      exact hTD N₂ N₁ N₃ L₂ U₂ L₁ U₁ L₃ U₃ hN3lo h13 h21 hN2hi
        (by linarith only [hProdLo, show N₂ * N₁ * N₃ * M = N₁ * N₂ * N₃ * M by ring])
        (by linarith only [hProdHi, show N₂ * N₁ * N₃ * M = N₁ * N₂ * N₃ * M by ring]) hL2 hU2 hL1 hU1 hL3 hU3
    · have h31 : N₁ ≤ N₃ := le_of_not_ge h13
      by_cases h23 : N₃ ≤ N₂
      · have hSw : ∀ q, tripleDivisorDisc a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleDivisorDisc a q x M (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) (Finset.Icc L₁ U₁) α := fun q => by
          rw [hSwap12, hSwap23]
        simp_rw [hSw]
        exact hTD N₂ N₃ N₁ L₂ U₂ L₃ U₃ L₁ U₁ hN1lo h31 h23 hN2hi
          (by linarith only [hProdLo, show N₂ * N₃ * N₁ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₂ * N₃ * N₁ * M = N₁ * N₂ * N₃ * M by ring]) hL2 hU2 hL3 hU3 hL1 hU1
      · have h32 : N₂ ≤ N₃ := le_of_not_ge h23
        have hSw : ∀ q, tripleDivisorDisc a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleDivisorDisc a q x M (Finset.Icc L₃ U₃) (Finset.Icc L₂ U₂) (Finset.Icc L₁ U₁) α := fun q => by
          rw [hSwap12, hSwap23, hSwap12]
        simp_rw [hSw]
        exact hTD N₃ N₂ N₁ L₃ U₃ L₂ U₂ L₁ U₁ hN1lo h21 h32 hN3hi
          (by linarith only [hProdLo, show N₃ * N₂ * N₁ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₃ * N₂ * N₁ * M = N₁ * N₂ * N₃ * M by ring]) hL3 hU3 hL2 hU2 hL1 hU1


private lemma threePrimes_step4_diff_le
    {a : ℤ} {A c₂ C_ss x Q₁ Q₂ P₁ P₂ P₃ : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ A₁ A₂ A₃ : ℕ}
    {α_m : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hc2Pos : 0 < c₂)
    (_hQ1 : 1 ≤ Q₁) (_hQ2 : 1 ≤ Q₂) (_hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hz0Big : 2 * (Real.log x) ^ (h5ThreePrimes_smallSetsExp 2 3 A) + 2 ≤ z0Param x)
    (hP1_1 : 1 ≤ P₁) (hP2_1 : 1 ≤ P₂) (hP3_1 : 1 ≤ P₃)
    (hProdHi : P₁ * P₂ * P₃ ≤ c₂ * x)
    (hA1_1 : 1 ≤ A₁) (hA2_1 : 1 ≤ A₂) (hA3_1 : 1 ≤ A₃)
    (hSc1 : ⌊P₁ / (A₁ : ℝ)⌋₊ < (L₁ - 1) / A₁ + 1 ∧ U₁ / A₁ ≤ ⌊2 * (P₁ / (A₁ : ℝ))⌋₊)
    (hSc2 : ⌊P₂ / (A₂ : ℝ)⌋₊ < (L₂ - 1) / A₂ + 1 ∧ U₂ / A₂ ≤ ⌊2 * (P₂ / (A₂ : ℝ))⌋₊)
    (hSc3 : ⌊P₃ / (A₃ : ℝ)⌋₊ < (L₃ - 1) / A₃ + 1 ∧ U₃ / A₃ ≤ ⌊2 * (P₃ / (A₃ : ℝ))⌋₊)
    (hDivαm : DivisorBounded 2 α_m)
    (hSS : ∀ (All Bad : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (prod : (ℕ × ℕ) × (ℕ × ℕ) → ℕ) (α : (ℕ × ℕ) × (ℕ × ℕ) → ℂ),
      Bad ⊆ All →
      (∀ t ∈ All, 1 ≤ prod t ∧ prod t ≤ ⌊16 * c₂ * x⌋₊) →
      (∀ t ∈ All, ‖α t‖ ≤ ((prod t).divisors.card : ℝ) ^ 2) →
      (∀ n ∈ Finset.Icc 1 ⌊16 * c₂ * x⌋₊, (All.filter (fun t => prod t = n)).card ≤ n.divisors.card ^ 3) →
      (Bad.card : ℝ) ≤ (96 * c₂) * x / (Real.log x) ^ (h5ThreePrimes_smallSetsExp 2 3 A) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ t ∈ Bad, α t * apWeightC a (q₁ * q₂) (prod t)‖ ≤ C_ss * x / (Real.log x) ^ A) :
    let M_0 : ℝ := ((A₁ * A₂ * A₃ : ℕ) : ℝ) / 2
    let I₁' := Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)
    let I₂' := Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)
    let I₃' := Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖(∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
            ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
              ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃)) -
         (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
            ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
              ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃))‖ ≤
      C_ss * x / (Real.log x) ^ A := by
  intro M_0 I₁' I₂' I₃'
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let E_bad : ℕ := h5ThreePrimes_smallSetsExp 2 3 A
  have hA123_1 : 1 ≤ A₁ * A₂ * A₃ := Nat.mul_pos (Nat.mul_pos hA1_1 hA2_1) hA3_1
  have hM0half : (1 : ℝ) / 2 ≤ M_0 := by
    dsimp [M_0]
    have h123R : (1 : ℝ) ≤ ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by exact_mod_cast hA123_1
    linarith only [h123R]
  let N₁ : ℝ := P₁ / (A₁ : ℝ); let N₂ : ℝ := P₂ / (A₂ : ℝ); let N₃ : ℝ := P₃ / (A₃ : ℝ)
  let All := (Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊ ×ˢ I₁') ×ˢ (I₂' ×ˢ I₃')
  let Bad := All.filter (fun t =>
    (IsRoughGe (z0Param x) t.1.2 ∧ IsRoughGe (z0Param x) t.2.1 ∧ IsRoughGe (z0Param x) t.2.2) ∧
    ¬ (IsRoughGt (z0Param x) t.1.2 ∧ IsRoughGt (z0Param x) t.2.1 ∧ IsRoughGt (z0Param x) t.2.2))
  let prod4 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2
  let coeff4 : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun t => -α_m t.1.1
  have hEqBad : ∀ q : ℕ,
      (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃)) -
       (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃)) =
      ∑ t ∈ Bad, coeff4 t * apWeightC a q (prod4 t) := fun q => by
    have hGt : (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃)) =
        ∑ t ∈ All, if IsRoughGt (z0Param x) t.1.2 ∧ IsRoughGt (z0Param x) t.2.1 ∧ IsRoughGt (z0Param x) t.2.2
          then α_m t.1.1 * apWeightC a q (prod4 t) else 0 := by
      simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      symm; dsimp only [All]; rw [Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases h1 : IsRoughGt (z0Param x) n₁
      · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        by_cases h2 : IsRoughGt (z0Param x) n₂
        · simp only [h2, true_and, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₃ _ => by by_cases h3 : IsRoughGt (z0Param x) n₃ <;> simp [h3, prod4]
        · simp only [h2, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hGe : (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃)) =
        ∑ t ∈ All, if IsRoughGe (z0Param x) t.1.2 ∧ IsRoughGe (z0Param x) t.2.1 ∧ IsRoughGe (z0Param x) t.2.2
          then α_m t.1.1 * apWeightC a q (prod4 t) else 0 := by
      simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      symm; dsimp only [All]; rw [Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases h1 : IsRoughGe (z0Param x) n₁
      · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        by_cases h2 : IsRoughGe (z0Param x) n₂
        · simp only [h2, true_and, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₃ _ => by by_cases h3 : IsRoughGe (z0Param x) n₃ <;> simp [h3, prod4]
        · simp only [h2, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hGt, hGe, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hImp : (IsRoughGt (z0Param x) t.1.2 ∧ IsRoughGt (z0Param x) t.2.1 ∧ IsRoughGt (z0Param x) t.2.2) →
        (IsRoughGe (z0Param x) t.1.2 ∧ IsRoughGe (z0Param x) t.2.1 ∧ IsRoughGe (z0Param x) t.2.2) := fun ⟨h1, h2, h3⟩ =>
      ⟨fun p hp hd => (h1 p hp hd).le, fun p hp hd => (h2 p hp hd).le, fun p hp hd => (h3 p hp hd).le⟩
    by_cases hT : IsRoughGt (z0Param x) t.1.2 ∧ IsRoughGt (z0Param x) t.2.1 ∧ IsRoughGt (z0Param x) t.2.2
    · simp [hT, hImp hT]
    · by_cases hE : IsRoughGe (z0Param x) t.1.2 ∧ IsRoughGe (z0Param x) t.2.1 ∧ IsRoughGe (z0Param x) t.2.2
      · simp [hT, hE, coeff4]
      · simp [hT, hE]
  simp_rw [hEqBad]
  have hProdBd : ∀ t ∈ All, 1 ≤ prod4 t ∧ prod4 t ≤ ⌊16 * c₂ * x⌋₊ := fun t ht => by
    obtain ⟨hmn1, hn23⟩ := Finset.mem_product.mp ht
    obtain ⟨hm, hn1⟩ := Finset.mem_product.mp hmn1; obtain ⟨hn2, hn3⟩ := Finset.mem_product.mp hn23
    have hm1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
    have h1_1 : 1 ≤ t.1.2 := by have := (Finset.mem_Icc.mp hn1).1; omega
    have h2_1 : 1 ≤ t.2.1 := by have := (Finset.mem_Icc.mp hn2).1; omega
    have h3_1 : 1 ≤ t.2.2 := by have := (Finset.mem_Icc.mp hn3).1; omega
    refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm1 h1_1) h2_1) h3_1, Nat.le_floor ?_⟩
    have hmLe : (t.1.1 : ℝ) ≤ 4 * M_0 := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM0half]))
    have hn1Le : (t.1.2 : ℝ) ≤ 2 * N₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn1).2.trans hSc1.2)).trans (Nat.floor_le (by positivity))
    have hn2Le : (t.2.1 : ℝ) ≤ 2 * N₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn2).2.trans hSc2.2)).trans (Nat.floor_le (by positivity))
    have hn3Le : (t.2.2 : ℝ) ≤ 2 * N₃ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn3).2.trans hSc3.2)).trans (Nat.floor_le (by positivity))
    have hProdN : (4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃) = 16 * (P₁ * P₂ * P₃) := by
      dsimp [M_0, N₁, N₂, N₃]; push_cast
      have hA1ne : (A₁ : ℝ) ≠ 0 := by positivity
      have hA2ne : (A₂ : ℝ) ≠ 0 := by positivity
      have hA3ne : (A₃ : ℝ) ≠ 0 := by positivity
      field_simp [hA1ne, hA2ne, hA3ne]; ring
    dsimp [prod4]; push_cast
    calc (t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)
        ≤ (4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃) :=
          mul_le_mul (mul_le_mul (mul_le_mul hmLe hn1Le (Nat.cast_nonneg _) (by linarith only [hM0half])) hn2Le (Nat.cast_nonneg _) (by positivity))
            hn3Le (Nat.cast_nonneg _) (by positivity)
      _ = 16 * (P₁ * P₂ * P₃) := hProdN
      _ ≤ 16 * (c₂ * x) := mul_le_mul_of_nonneg_left hProdHi (by norm_num)
      _ = 16 * c₂ * x := by ring
  have hCoeffBd : ∀ t ∈ All, ‖coeff4 t‖ ≤ ((prod4 t).divisors.card : ℝ) ^ 2 := fun t ht => by
    have hm1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1).1; omega
    have hpr0 : prod4 t ≠ 0 := by have := (hProdBd t ht).1; omega
    have hDm : ((t.1.1).divisors.card : ℝ) ≤ ((prod4 t).divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t.1.2 * t.2.1 * t.2.2, by dsimp [prod4]; ring⟩))
    dsimp only [coeff4]; rw [norm_neg]
    have h1 := (hDivαm t.1.1 hm1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hDm (by norm_num))
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have hFib : ∀ n ∈ Finset.Icc 1 ⌊16 * c₂ * x⌋₊, (All.filter (fun t => prod4 t = n)).card ≤ n.divisors.card ^ 3 := by
    intro n hn; have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun t => ((t.1.1, t.1.2), t.2.1)
    have hInj : Set.InjOn f (All.filter (fun t => prod4 t = n)) := fun t₁ h1 t₂ h2 heq => by
      have hp1 : prod4 t₁ = n := (Finset.mem_filter.mp h1).2
      have hp2 : prod4 t₂ = n := (Finset.mem_filter.mp h2).2
      have h1a : t₁.1.1 = t₂.1.1 := congrArg (fun z => z.1.1) heq
      have h1b : t₁.1.2 = t₂.1.2 := congrArg (fun z => z.1.2) heq
      have h1c : t₁.2.1 = t₂.2.1 := congrArg (fun z => z.2) heq
      have hpos : 0 < t₁.1.1 * t₁.1.2 * t₁.2.1 := by
        have := (hProdBd t₁ (Finset.mem_filter.mp h1).1).1; dsimp [prod4] at this; exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at this; omega
      have h1d : t₁.2.2 = t₂.2.2 := Nat.eq_of_mul_eq_mul_left hpos (by dsimp [prod4] at hp1 hp2; rw [h1a, h1b, h1c] at hp1 ⊢; exact hp1.trans hp2.symm)
      ext <;> assumption
    have hImg : (All.filter (fun t => prod4 t = n)).image f ⊆ (n.divisors ×ˢ n.divisors) ×ˢ n.divisors := by
      intro y hy; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      have hp : t.1.1 * t.1.2 * t.2.1 * t.2.2 = n := (Finset.mem_filter.mp ht).2
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨t.1.2 * t.2.1 * t.2.2, by linarith only [hp, show t.1.1 * (t.1.2 * t.2.1 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩,
         Nat.mem_divisors.mpr ⟨⟨t.1.1 * t.2.1 * t.2.2, by linarith only [hp, show t.1.2 * (t.1.1 * t.2.1 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩⟩,
        Nat.mem_divisors.mpr ⟨⟨t.1.1 * t.1.2 * t.2.2, by linarith only [hp, show t.2.1 * (t.1.1 * t.1.2 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩⟩
    calc (All.filter (fun t => prod4 t = n)).card = ((All.filter (fun t => prod4 t = n)).image f).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ ((n.divisors ×ˢ n.divisors) ×ˢ n.divisors).card := Finset.card_le_card hImg
      _ = n.divisors.card ^ 3 := by simp [Finset.card_product]; ring
  have hBadCard : (Bad.card : ℝ) ≤ (96 * c₂) * x / (Real.log x) ^ E_bad := by
    let p₀ : ℕ := ⌊z0Param x⌋₊
    have hlogEbdnn : 0 ≤ (Real.log x) ^ E_bad := pow_nonneg hlogPos.le E_bad
    have hp0Ge : (Real.log x) ^ E_bad ≤ (p₀ : ℝ) := by
      have := Nat.lt_floor_add_one (z0Param x); linarith only [hz0Big, this, hlogEbdnn]
    have hp0Pos : 0 < p₀ := by
      have h1 : (1 : ℝ) ≤ (p₀ : ℝ) := by linarith only [Nat.lt_floor_add_one (z0Param x), hz0Big, hlogEbdnn]
      exact_mod_cast (show (0 : ℝ) < (p₀ : ℝ) by linarith only [h1])
    have hDvdOfNotGt : ∀ n : ℕ, IsRoughGe (z0Param x) n → ¬ IsRoughGt (z0Param x) n → p₀ ∣ n := fun n hGe hNotGt => by
      simp only [IsRoughGt] at hNotGt; push Not at hNotGt
      obtain ⟨p, hpPr, hpDvd, hpLe⟩ := hNotGt
      have hpGe := hGe p hpPr hpDvd
      have hpEq : (p : ℝ) = z0Param x := le_antisymm hpLe hpGe
      have hpEqP0 : p = p₀ := by dsimp [p₀]; rw [← hpEq, Nat.floor_natCast]
      exact hpEqP0 ▸ hpDvd
    have hDivCard : ∀ (I : Finset ℕ) (N : ℝ), 0 ≤ N → (∀ n ∈ I, 1 ≤ n ∧ n ≤ ⌊2 * N⌋₊) →
        ((I.filter (fun n => p₀ ∣ n)).card : ℝ) ≤ 2 * N / (Real.log x) ^ E_bad := fun I N hN hI => by
      have hMap : (I.filter (fun n => p₀ ∣ n)).image (fun n => n / p₀) ⊆ Finset.Icc 1 (⌊2 * N⌋₊ / p₀) := by
        intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnHi⟩ := hI n hnI
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by have := Nat.mul_div_cancel' hdvd; rw [h0, mul_zero] at this; omega,
          Nat.div_le_div_right hnHi⟩
      have hInj : Set.InjOn (fun n => n / p₀) (I.filter (fun n => p₀ ∣ n)) := fun n₁ h1 n₂ h2 heq => by
        have d1 := (Finset.mem_filter.mp h1).2; have d2 := (Finset.mem_filter.mp h2).2
        dsimp only at heq; rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
      have hCard : (I.filter (fun n => p₀ ∣ n)).card ≤ ⌊2 * N⌋₊ / p₀ := by
        rw [← Finset.card_image_of_injOn hInj]
        exact (Finset.card_le_card hMap).trans_eq (by simp [Nat.card_Icc])
      calc ((I.filter (fun n => p₀ ∣ n)).card : ℝ)
          ≤ ((⌊2 * N⌋₊ / p₀ : ℕ) : ℝ) := by exact_mod_cast hCard
        _ ≤ (⌊2 * N⌋₊ : ℝ) / (p₀ : ℝ) := Nat.cast_div_le
        _ ≤ (2 * N) / (Real.log x) ^ E_bad :=
            div_le_div₀ (by linarith only [hN]) (Nat.floor_le (by linarith only [hN])) (pow_pos hlogPos E_bad) hp0Ge
    let B1 := (Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊ ×ˢ I₁'.filter (fun n => p₀ ∣ n)) ×ˢ (I₂' ×ˢ I₃')
    let B2 := (Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊ ×ˢ I₁') ×ˢ (I₂'.filter (fun n => p₀ ∣ n) ×ˢ I₃')
    let B3 := (Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊ ×ˢ I₁') ×ˢ (I₂' ×ˢ I₃'.filter (fun n => p₀ ∣ n))
    have hBadSub3 : Bad ⊆ B1 ∪ B2 ∪ B3 := by
      intro t ht
      obtain ⟨htAll, ⟨hGe1, hGe2, hGe3⟩, hNotGt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hmn1, hn23⟩ := Finset.mem_product.mp htAll
      obtain ⟨hm, hn1⟩ := Finset.mem_product.mp hmn1; obtain ⟨hn2, hn3⟩ := Finset.mem_product.mp hn23
      by_cases g1 : IsRoughGt (z0Param x) t.1.2
      · by_cases g2 : IsRoughGt (z0Param x) t.2.1
        · have g3 : ¬ IsRoughGt (z0Param x) t.2.2 := fun g3 => hNotGt ⟨g1, g2, g3⟩
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hmn1, Finset.mem_product.mpr ⟨hn2, Finset.mem_filter.mpr ⟨hn3, hDvdOfNotGt _ hGe3 g3⟩⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hmn1, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hn2, hDvdOfNotGt _ hGe2 g2⟩, hn3⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm, Finset.mem_filter.mpr ⟨hn1, hDvdOfNotGt _ hGe1 g1⟩⟩, hn23⟩))
    have hCardM : ((Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊).card : ℝ) ≤ 4 * M_0 := by
      have hc : (Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊).card ≤ ⌊4 * M_0⌋₊ := by rw [Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith only [hM0half]))
    have hCardI : ∀ (I : Finset ℕ) (N : ℝ), 0 ≤ N → (∀ n ∈ I, 1 ≤ n ∧ n ≤ ⌊2 * N⌋₊) → (I.card : ℝ) ≤ 2 * N := fun I N hN hI =>
      (Nat.cast_le.mpr ((Finset.card_le_card (fun n hn => Finset.mem_Icc.mpr (hI n hn))).trans_eq (by simp [Nat.card_Icc]))).trans
        (Nat.floor_le (by linarith only [hN]))
    have hI1bd : ∀ n ∈ I₁', 1 ≤ n ∧ n ≤ ⌊2 * N₁⌋₊ := fun n hn => ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2.trans hSc1.2⟩
    have hI2bd : ∀ n ∈ I₂', 1 ≤ n ∧ n ≤ ⌊2 * N₂⌋₊ := fun n hn => ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2.trans hSc2.2⟩
    have hI3bd : ∀ n ∈ I₃', 1 ≤ n ∧ n ≤ ⌊2 * N₃⌋₊ := fun n hn => ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2.trans hSc3.2⟩
    have hProdN : (4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃) = 16 * (P₁ * P₂ * P₃) := by
      dsimp [M_0, N₁, N₂, N₃]; push_cast
      have hA1ne : (A₁ : ℝ) ≠ 0 := by positivity
      have hA2ne : (A₂ : ℝ) ≠ 0 := by positivity
      have hA3ne : (A₃ : ℝ) ≠ 0 := by positivity
      field_simp [hA1ne, hA2ne, hA3ne]; ring
    have hB1 : (B1.card : ℝ) ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
      dsimp [B1]; simp only [Finset.card_product, Nat.cast_mul]
      calc _ ≤ ((4 * M_0) * (2 * N₁ / (Real.log x) ^ E_bad)) * ((2 * N₂) * (2 * N₃)) :=
            mul_le_mul (mul_le_mul hCardM (hDivCard I₁' N₁ (by positivity) hI1bd) (Nat.cast_nonneg _) (by linarith only [hM0half]))
              (mul_le_mul (hCardI I₂' N₂ (by positivity) hI2bd) (hCardI I₃' N₃ (by positivity) hI3bd) (Nat.cast_nonneg _) (by positivity))
              (by positivity) (mul_nonneg (by linarith only [hM0half]) (div_nonneg (by positivity) hlogEbdnn))
        _ = ((4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃)) / (Real.log x) ^ E_bad := by ring
        _ ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
            rw [hProdN]; exact div_le_div_of_nonneg_right (by linarith only [hProdHi]) hlogEbdnn
    have hB2 : (B2.card : ℝ) ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
      dsimp [B2]; simp only [Finset.card_product, Nat.cast_mul]
      calc _ ≤ ((4 * M_0) * (2 * N₁)) * ((2 * N₂ / (Real.log x) ^ E_bad) * (2 * N₃)) :=
            mul_le_mul (mul_le_mul hCardM (hCardI I₁' N₁ (by positivity) hI1bd) (Nat.cast_nonneg _) (by linarith only [hM0half]))
              (mul_le_mul (hDivCard I₂' N₂ (by positivity) hI2bd) (hCardI I₃' N₃ (by positivity) hI3bd) (Nat.cast_nonneg _) (div_nonneg (by positivity) hlogEbdnn))
              (by positivity) (by positivity)
        _ = ((4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃)) / (Real.log x) ^ E_bad := by ring
        _ ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
            rw [hProdN]; exact div_le_div_of_nonneg_right (by linarith only [hProdHi]) hlogEbdnn
    have hB3 : (B3.card : ℝ) ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
      dsimp [B3]; simp only [Finset.card_product, Nat.cast_mul]
      calc _ ≤ ((4 * M_0) * (2 * N₁)) * ((2 * N₂) * (2 * N₃ / (Real.log x) ^ E_bad)) :=
            mul_le_mul (mul_le_mul hCardM (hCardI I₁' N₁ (by positivity) hI1bd) (Nat.cast_nonneg _) (by linarith only [hM0half]))
              (mul_le_mul (hCardI I₂' N₂ (by positivity) hI2bd) (hDivCard I₃' N₃ (by positivity) hI3bd) (Nat.cast_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = ((4 * M_0) * (2 * N₁) * (2 * N₂) * (2 * N₃)) / (Real.log x) ^ E_bad := by ring
        _ ≤ 16 * c₂ * x / (Real.log x) ^ E_bad := by
            rw [hProdN]; exact div_le_div_of_nonneg_right (by linarith only [hProdHi]) hlogEbdnn
    have hU : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hBadSub3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
    have h48 : 16 * c₂ * x / (Real.log x) ^ E_bad + 16 * c₂ * x / (Real.log x) ^ E_bad + 16 * c₂ * x / (Real.log x) ^ E_bad ≤
        (96 * c₂) * x / (Real.log x) ^ E_bad := by
      have hnn : 0 ≤ c₂ * x / (Real.log x) ^ E_bad := div_nonneg (mul_nonneg hc2Pos.le hxPos.le) hlogEbdnn
      linarith only [hnn, show 16 * c₂ * x / (Real.log x) ^ E_bad = 16 * (c₂ * x / (Real.log x) ^ E_bad) by ring,
        show (96 * c₂) * x / (Real.log x) ^ E_bad = 96 * (c₂ * x / (Real.log x) ^ E_bad) by ring]
    linarith only [hU, hB1, hB2, hB3, h48]
  exact hSS All Bad prod4 coeff4 (Finset.filter_subset _ _) hProdBd hCoeffBd hFib hBadCard




lemma h5ThreePrimes_threePrimes_step4_le
    (hTD : PropTripleDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_4 : ℝ, 0 < C_4 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ A₃ B₃ J₁ J₂ J₃ : ℕ) (E₁ E₂ E₃ : ℝ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₂ → P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₃ → P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        4 ≤ J₁ → 4 ≤ J₂ → 4 ≤ J₃ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / (A₁ : ℝ)) J₂ A₂ B₂ E₂ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ))) J₃ A₃ B₃ E₃ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                  ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₂ : ℂ) *
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₃ : ℂ) *
                    apWeightC a (q₁ * q₂) (d₁ * d₂ * d₃ * n₁ * n₂ * n₃)‖ ≤
          C_4 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hc2Pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  let E_bad : ℕ := h5ThreePrimes_smallSetsExp 2 3 A
  obtain ⟨C_ss, hCssPos, x_ss, hxSS16, hSS⟩ :=
    h5ThreePrimes_threePrimes_smallSets_q1q2_le (ι := (ℕ × ℕ) × (ℕ × ℕ)) 2 3 a A (16 * c₂) (96 * c₂) hA (by positivity) (by positivity)
  obtain ⟨C_td, hCtdPos, hTD_app⟩ := hTD a ha ε₁ A 2 (c₁ / 2) c₂ hε1Pos (by linarith only [hε1Le]) hA (by norm_num) (by positivity) (by linarith only [hc1, hc12])
  have hEv : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ E_bad + 2 ≤ z0Param x := by
    have hz := z0Param_eventually_ge_log_rpow ((E_bad : ℝ) + 2)
    filter_upwards [hz, eventually_ge_atTop (16 : ℝ)] with x hzx hx16
    have hlogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have h1 : 2 * (Real.log x) ^ E_bad + 2 ≤ (Real.log x) ^ ((E_bad : ℝ) + 2) := by
      rw [Real.rpow_add (by linarith only [hlogGe2]), Real.rpow_natCast, Real.rpow_two]
      have h4 : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
      have hp1 : (1 : ℝ) ≤ (Real.log x) ^ E_bad := one_le_pow₀ (by linarith only [hlogGe2])
      nlinarith only [h4, hp1]
    exact (h1.trans (Real.rpow_le_rpow (by linarith only [hlogGe2]) (Real.log_le_log (by linarith only [hx16]) (by linarith only [hx16])) (by positivity))).trans hzx
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  refine ⟨C_ss + 2 * C_td, by positivity, max x_ss x_ev, hxSS16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ A₃ B₃ J₁ J₂ J₃ E₁ E₂ E₃
    hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hJ2 hJ3 hSP1 hSP2 hSP3
  have hxSS : x_ss ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := hxSS16.trans hxSS
  have hxPos : 0 < x := by linarith only [hx16]
  have hx1 : 1 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hz0Big : 2 * (Real.log x) ^ E_bad + 2 ≤ z0Param x := hxEv x ((le_max_right _ _).trans hx0)
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hy3_100, hy3_16, _, _⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  have hy3nn : 0 ≤ y3Param x ε Q₁ Q₂ := (Real.rpow_nonneg hxPos.le _).trans hy3_100
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1_1 : 1 ≤ P₁ := hZ1ge1.trans hP1lo
  have hP2_1 : 1 ≤ P₂ := hZ1ge1.trans hP2lo
  have hP3_1 : 1 ≤ P₃ := hZ1ge1.trans hP3lo
  have hA1_1 : 1 ≤ A₁ := hSP1.1; have hA2_1 : 1 ≤ A₂ := hSP2.1; have hA3_1 : 1 ≤ A₃ := hSP3.1
  have hA123_1 : 1 ≤ A₁ * A₂ * A₃ := Nat.mul_pos (Nat.mul_pos hA1_1 hA2_1) hA3_1
  have hA123LeY3 : ((A₁ * A₂ * A₃ : ℕ) : ℝ) ≤ y3Param x ε Q₁ Q₂ := by
    have h1 : (A₃ : ℝ) ≤ y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)) := (Nat.cast_le.mpr hSP3.2.1).trans hSP3.2.2.1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (A₁ : ℝ) * (A₂ : ℝ))).mp h1
    push_cast; linarith only [h2]
  have hB123Le2A : B₁ * B₂ * B₃ ≤ 2 * (A₁ * A₂ * A₃) := by
    have h1 : ∀ {Y' : ℝ} {J A B : ℕ} {E : ℝ}, 4 ≤ J → h5ThreePrimes_IsShortPiece Y' J A B E → (B : ℝ) ≤ (5 / 4 : ℝ) * (A : ℝ) := fun {Y' J A B E} hJ hSP => by
      have hJ4 : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      have h1J : (1 : ℝ) / (J : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hJ4
      nlinarith only [hSP.2.2.2.1, h1J, Nat.cast_nonneg (α := ℝ) A]
    have hR : ((B₁ * B₂ * B₃ : ℕ) : ℝ) ≤ (2 : ℝ) * ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by
      push_cast
      calc (B₁ : ℝ) * (B₂ : ℝ) * (B₃ : ℝ)
          ≤ ((5 / 4 : ℝ) * (A₁ : ℝ) * ((5 / 4 : ℝ) * (A₂ : ℝ))) * ((5 / 4 : ℝ) * (A₃ : ℝ)) :=
            mul_le_mul (mul_le_mul (h1 hJ1 hSP1) (h1 hJ2 hSP2) (Nat.cast_nonneg B₂) (by positivity))
              (h1 hJ3 hSP3) (Nat.cast_nonneg B₃) (by positivity)
        _ = (125 / 64 : ℝ) * ((A₁ : ℝ) * (A₂ : ℝ) * (A₃ : ℝ)) := by ring
        _ ≤ 2 * ((A₁ : ℝ) * (A₂ : ℝ) * (A₃ : ℝ)) := by nlinarith only [show (0 : ℝ) ≤ (A₁ : ℝ) * (A₂ : ℝ) * (A₃ : ℝ) by positivity]
    exact_mod_cast hR
  let M_0 : ℝ := ((A₁ * A₂ * A₃ : ℕ) : ℝ) / 2
  have hM0half : (1 : ℝ) / 2 ≤ M_0 := by
    dsimp [M_0]
    have h123R : (1 : ℝ) ≤ ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by exact_mod_cast hA123_1
    linarith only [h123R]
  let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
  let α_m : ℕ → ℂ := restrictedConv (Finset.Icc 1 (B₁ * B₂)) (Finset.Icc A₃ B₃)
    (restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b) α_b
  let I₁' := Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)
  let I₂' := Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)
  let I₃' := Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)
  let N₁ : ℝ := P₁ / (A₁ : ℝ); let N₂ : ℝ := P₂ / (A₂ : ℝ); let N₃ : ℝ := P₃ / (A₃ : ℝ)
  have hSc1 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP1_1]) hA1_1 hL1 hU1
  have hSc2 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP2_1]) hA2_1 hL2 hU2
  have hSc3 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP3_1]) hA3_1 hL3 hU3
  have hDivαb : DivisorBounded 0 α_b := fun d _ => by
    dsimp [α_b]; rw [Complex.norm_real, Real.rpow_zero]; exact abs_buchstabAlpha_le_one _ _ d
  have hDivαm : DivisorBounded 2 α_m := by
    have h12 := divisorBounded_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := Finset.Icc A₂ B₂) le_rfl le_rfl
      (fun d hd => hA1_1.trans (Finset.mem_Icc.mp hd).1) (fun d hd => hA2_1.trans (Finset.mem_Icc.mp hd).1) hDivαb hDivαb
    rw [show (0 : ℝ) + 0 + 1 = 1 by norm_num] at h12
    have h123 := divisorBounded_restrictedConv (I₁ := Finset.Icc 1 (B₁ * B₂)) (I₂ := Finset.Icc A₃ B₃) zero_le_one le_rfl
      (fun u hu => (Finset.mem_Icc.mp hu).1) (fun d hd => hA3_1.trans (Finset.mem_Icc.mp hd).1) h12 hDivαb
    simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using h123

  have hCollapseM : ∀ (f : ℕ → ℂ),
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
        α_b d₁ * α_b d₂ * α_b d₃ * f (d₁ * d₂ * d₃)) =
      ∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m * f m := fun f => by
    have hMem12 : ∀ d₁ ∈ Finset.Icc A₁ B₁, ∀ d₂ ∈ Finset.Icc A₂ B₂, d₁ * d₂ ∈ Finset.Icc 1 (B₁ * B₂) := fun d₁ h1 d₂ h2 =>
      Finset.mem_Icc.mpr ⟨Nat.mul_pos (hA1_1.trans (Finset.mem_Icc.mp h1).1) (hA2_1.trans (Finset.mem_Icc.mp h2).1),
        Nat.mul_le_mul (Finset.mem_Icc.mp h1).2 (Finset.mem_Icc.mp h2).2⟩
    have hMem123 : ∀ d₁ ∈ Finset.Icc A₁ B₁, ∀ d₂ ∈ Finset.Icc A₂ B₂, ∀ d₃ ∈ Finset.Icc A₃ B₃,
        d₁ * d₂ * d₃ ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊ := fun d₁ h1 d₂ h2 d₃ h3 => by
      have hlo : A₁ * A₂ * A₃ ≤ d₁ * d₂ * d₃ := Nat.mul_le_mul (Nat.mul_le_mul (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1) (Finset.mem_Icc.mp h3).1
      have hhi : d₁ * d₂ * d₃ ≤ B₁ * B₂ * B₃ := Nat.mul_le_mul (Nat.mul_le_mul (Finset.mem_Icc.mp h1).2 (Finset.mem_Icc.mp h2).2) (Finset.mem_Icc.mp h3).2
      have hflLt : ⌊M_0⌋₊ < A₁ * A₂ * A₃ := by
        have h1' : (⌊M_0⌋₊ : ℝ) ≤ M_0 := Nat.floor_le (by linarith only [hM0half])
        have h2' : M_0 < ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by
          dsimp [M_0]
          have hpos : (0 : ℝ) < ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by exact_mod_cast hA123_1
          linarith only [hpos]
        exact_mod_cast (h1'.trans_lt h2')
      have hfl4 : 4 * M_0 = ((2 * (A₁ * A₂ * A₃) : ℕ) : ℝ) := by dsimp [M_0]; push_cast; ring
      refine Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hflLt hlo, ?_⟩
      rw [hfl4, Nat.floor_natCast]; exact hhi.trans hB123Le2A
    have h12eq : (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
          α_b d₁ * α_b d₂ * α_b d₃ * f (d₁ * d₂ * d₃)) =
        ∑ u ∈ Finset.Icc 1 (B₁ * B₂), ∑ d₃ ∈ Finset.Icc A₃ B₃,
          restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u * α_b d₃ * f (u * d₃) := by
      have h := sum_mul_eq_sum_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := Finset.Icc A₂ B₂)
        (J := Finset.Icc 1 (B₁ * B₂)) (f₁ := α_b) (f₂ := α_b)
        (w := fun u => ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f (u * d₃)) hMem12
      calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, α_b d₁ * α_b d₂ *
                ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f ((d₁ * d₂) * d₃) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ Finset.Icc 1 (B₁ * B₂), restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u *
              ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f (u * d₃) := h
        _ = _ := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h12eq]
    have hSupp : ∀ u ∈ Finset.Icc 1 (B₁ * B₂), ∀ d₃ ∈ Finset.Icc A₃ B₃,
        restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u * α_b d₃ * f (u * d₃) =
        ∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, if u * d₃ = m then
          restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u * α_b d₃ * f m else 0 := fun u _ d₃ hd3 => by
      by_cases hne : restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u = 0
      · simp [hne]
      · have hEx : ∃ d₁ ∈ Finset.Icc A₁ B₁, ∃ d₂ ∈ Finset.Icc A₂ B₂, d₁ * d₂ = u := by
          by_contra hno; push Not at hno; apply hne; dsimp [restrictedConv]
          exact Finset.sum_eq_zero fun d₁ h1 => Finset.sum_eq_zero fun d₂ h2 => by simp [hno d₁ h1 d₂ h2]
        obtain ⟨d₁, h1, d₂, h2, rfl⟩ := hEx
        symm
        rw [Finset.sum_eq_single (d₁ * d₂ * d₃)]
        · simp only [↓reduceIte]
        · intro m _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
        · intro hnot; exact absurd (hMem123 d₁ h1 d₂ h2 d₃ hd3) hnot
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun d₃ hd3 => hSupp u hu d₃ hd3]
    calc _ = ∑ u ∈ Finset.Icc 1 (B₁ * B₂), ∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, ∑ d₃ ∈ Finset.Icc A₃ B₃, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, ∑ u ∈ Finset.Icc 1 (B₁ * B₂), ∑ d₃ ∈ Finset.Icc A₃ B₃, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ => by
            dsimp only [α_m]
            conv_rhs => lhs; rw [restrictedConv]
            simp_rw [Finset.sum_mul, ite_mul, zero_mul]

  have hDiffBound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖(∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
              ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
                ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃)) -
           (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
              ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
                ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃))‖) ≤
      C_ss * x / (Real.log x) ^ A :=
    threePrimes_step4_diff_le hx16 hc2Pos hQ1 hQ2 hQ34 hz0Big hP1_1 hP2_1 hP3_1 hProdHi
      hA1_1 hA2_1 hA3_1 hSc1 hSc2 hSc3 hDivαm
      (fun All Bad prod α => hSS x Q₁ Q₂ All Bad prod α hxSS hQ1 hQ2 hQ34)

  have hGeBound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
              ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
                ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃)‖) ≤
      2 * C_td * x / (Real.log x) ^ A := by
    obtain ⟨hC1, hC2, hC3⟩ := maynardModuliRegion_tripleDivisor_bounds hx16 hε hReg
    have hNiBounds : ∀ {P : ℝ} {A' : ℕ}, z1Param x ε ≤ P → P ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) →
        1 ≤ A' → (A' : ℝ) ≤ y3Param x ε Q₁ Q₂ →
        x ^ ε₁ ≤ P / (A' : ℝ) ∧ P / (A' : ℝ) ≤ x ^ ((3 : ℝ) / 7 + ε₁) := fun {P A'} hPlo hPhi hA1 hAle => by
      have hApos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA1
      have hAge1 : (1 : ℝ) ≤ (A' : ℝ) := by exact_mod_cast hA1
      constructor
      · calc x ^ ε₁ ≤ x ^ ((1 : ℝ) / 7 + 5 * ε₁ - ((1 : ℝ) / 16 - (337 : ℝ) / 16 * ε₁)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos, hε1Le])
          _ = x ^ ((1 : ℝ) / 7 + 5 * ε₁) / x ^ ((1 : ℝ) / 16 - (337 : ℝ) / 16 * ε₁) := Real.rpow_sub hxPos _ _
          _ ≤ P / (A' : ℝ) := div_le_div₀ (by linarith only [hZ1ge1, hPlo]) hPlo hApos (hAle.trans hy3_16)
      · exact (div_le_self (by linarith only [hZ1ge1, hPlo]) hAge1).trans
          (hPhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    have hN1b := hNiBounds hP1lo hP1hi hA1_1 ((Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1)
    have hN2b := hNiBounds hP2lo hP2hi hA2_1 (by
      have : (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ / (A₁ : ℝ) := (Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1
      exact this.trans (div_le_self hy3nn (by exact_mod_cast hA1_1)))
    have hN3b := hNiBounds hP3lo hP3hi hA3_1 (by
      have : (A₃ : ℝ) ≤ y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)) := (Nat.cast_le.mpr hSP3.2.1).trans hSP3.2.2.1
      have h12 : (1 : ℝ) ≤ (A₁ : ℝ) * (A₂ : ℝ) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA1_1) (by exact_mod_cast hA2_1)
      exact this.trans (div_le_self hy3nn h12))
    have hEachM : ∀ (M : ℝ), M_0 ≤ M → M ≤ 2 * M_0 →
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖tripleDivisorDisc a (q₁ * q₂) x M I₁' I₂' I₃' α_m‖) ≤ C_td * x / (Real.log x) ^ A := fun M hMlo hMhi => by
      have hSw : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖tripleDivisorDisc a (q₁ * q₂) x M I₁' I₂' I₃' α_m‖) =
          ∑ q ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
            ∑ r ∈ (dyadicIoc Q₁).filter (fun r => Nat.Coprime r a.natAbs),
              ‖tripleDivisorDisc a (q * r) x M I₁' I₂' I₃' α_m‖ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
      rw [hSw]
      have hProdM : N₁ * N₂ * N₃ * (2 * M_0) = P₁ * P₂ * P₃ := by
        dsimp [M_0, N₁, N₂, N₃]; push_cast
        have hA1ne : (A₁ : ℝ) ≠ 0 := by positivity
        have hA2ne : (A₂ : ℝ) ≠ 0 := by positivity
        have hA3ne : (A₃ : ℝ) ≠ 0 := by positivity
        field_simp [hA1ne, hA2ne, hA3ne]
      have hProdLoM : (c₁ / 2) * x ≤ N₁ * N₂ * N₃ * M := by
        have h1 : N₁ * N₂ * N₃ * M_0 ≤ N₁ * N₂ * N₃ * M := mul_le_mul_of_nonneg_left hMlo (by positivity)
        linarith only [h1, hProdM, hProdLo, show N₁ * N₂ * N₃ * M_0 = (N₁ * N₂ * N₃ * (2 * M_0)) / 2 by ring]
      have hProdHiM : N₁ * N₂ * N₃ * M ≤ c₂ * x := by
        have h1 : N₁ * N₂ * N₃ * M ≤ N₁ * N₂ * N₃ * (2 * M_0) := mul_le_mul_of_nonneg_left hMhi (by positivity)
        linarith only [h1, hProdM, hProdHi]
      have hMlt : M < x ^ (1 - 20 * ε₁) / (Q₂ * Q₁) ^ ((15 : ℝ) / 8) := by
        have h2M0 : 2 * M_0 ≤ y3Param x ε Q₁ Q₂ := by dsimp [M_0]; linarith only [hA123LeY3]
        have hLt : y3Param x ε Q₁ Q₂ < x ^ (1 - 20 * ε₁) / (Q₂ * Q₁) ^ ((15 : ℝ) / 8) := by
          dsimp [y3Param, ε₁]; rw [mul_comm Q₂ Q₁]
          exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith only [hε1Pos]))
            (Real.rpow_pos_of_pos (mul_pos (by linarith only [hQ1]) (by linarith only [hQ2])) _)
        exact (hMhi.trans h2M0).trans_lt hLt
      exact tripleDivisor_unordered_le (c₁ := c₁ / 2) (c₂ := c₂)
        hN1b.1 hN1b.2 hN2b.1 hN2b.2 hN3b.1 hN3b.2
        hProdLoM hProdHiM hSc1.1.le hSc1.2 hSc2.1.le hSc2.2 hSc3.1.le hSc3.2
        (fun N₁' N₂' N₃' L₁' U₁' L₂' U₂' L₃' U₃' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
          hTD_app x Q₂ Q₁ N₁' N₂' N₃' M hx16 (by linarith only [hQ2]) (by linarith only [hQ1])
            (by rw [mul_comm]; exact hQlo) hC1 hC2 hC3 h1 h2 h3 h4 (hM0half.trans hMlo) h5 h6 hMlt
            α_m hDivαm L₁' U₁' L₂' U₂' L₃' U₃' h7 h8 h9 h10 h11 h12)
    have hSplitM : ∀ q : ℕ,
        (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃)) =
        tripleDivisorDisc a q x M_0 I₁' I₂' I₃' α_m + tripleDivisorDisc a q x (2 * M_0) I₁' I₂' I₃' α_m := fun q => by
      have hBi := Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [hM0half]) 2
      have hDisj := pairwiseDisjoint_dyadicIoc_pow2 (by linarith only [hM0half]) 2
      rw [show (4 : ℝ) * M_0 = (2 : ℝ) ^ (2 : ℕ) * M_0 by norm_num, hBi, Finset.sum_biUnion hDisj]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, pow_one]; rfl
    simp_rw [hSplitM]
    have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
        norm_add_le (tripleDivisorDisc a (q₁ * q₂) x M_0 I₁' I₂' I₃' α_m)
          (tripleDivisorDisc a (q₁ * q₂) x (2 * M_0) I₁' I₂' I₃' α_m)
    simp only [Finset.sum_add_distrib] at hTri
    have h1 := hEachM M_0 le_rfl (by linarith only [hM0half])
    have h2 := hEachM (2 * M_0) (by linarith only [hM0half]) le_rfl
    linarith only [hTri, h1, h2, show C_td * x / (Real.log x) ^ A + C_td * x / (Real.log x) ^ A = 2 * C_td * x / (Real.log x) ^ A by ring]

  have hColQ : ∀ q : ℕ,
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
        ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
          ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)),
            (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
            (buchstabAlpha (z0Param x) (z1Param x ε) d₂ : ℂ) *
            (buchstabAlpha (z0Param x) (z1Param x ε) d₃ : ℂ) *
            apWeightC a q (d₁ * d₂ * d₃ * n₁ * n₂ * n₃)) =
      ∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
        ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
          ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃) := fun q => by
    have h1 := hCollapseM (fun m => ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
      ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃))
    rw [← h1]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₃ _ => ?_
    simp_rw [Finset.mul_sum]; rfl
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hColQ (q₁ * q₂))).trans_le ?_
  have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      norm_le_norm_sub_add
        (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃))
        (∑ m ∈ Finset.Ioc ⌊M_0⌋₊ ⌊4 * M_0⌋₊, α_m m *
          ∑ n₁ ∈ I₁'.filter (IsRoughGe (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGe (z0Param x)),
            ∑ n₃ ∈ I₃'.filter (IsRoughGe (z0Param x)), apWeightC a (q₁ * q₂) (m * n₁ * n₂ * n₃))
  simp only [Finset.sum_add_distrib] at hTri
  linarith only [hTri, hDiffBound, hGeBound, show C_ss * x / (Real.log x) ^ A + 2 * C_td * x / (Real.log x) ^ A =
    (C_ss + 2 * C_td) * x / (Real.log x) ^ A by ring]




end
end Conjectures.Goldbach.Maynard11over21
