import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropZhangExpPart3
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropZhangExp
private lemma zhang_exp1_diag_bound {a : ℤ} {Q R N T_div : ℝ} {H₂ : ℕ}
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N) (hQN : Q ≤ N)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * (H₂ : ℝ) * R ^ 2 → (m.divisors.card : ℝ) ≤ T_div) :
    let Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
    let Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
    let Tset := ((Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)) ×ˢ Hset
    let N_cut : ℕ := ⌊3 * N⌋₊ + 1
    let Dset := (Tset ×ˢ Tset).filter
      (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))
    (∑ p ∈ Dset, ∑ q ∈ Qset,
        if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      2720 * N ^ 2 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set Tset := ((Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)) ×ˢ Hset
  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  set Dset := (Tset ×ˢ Tset).filter
    (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))
  have hNcut_le : (N_cut : ℝ) ≤ 4 * N := by
    dsimp only [N_cut]; push_cast
    linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * N), hN]
  have hQ_card : (Qset.card : ℝ) ≤ 5 * Q := by
    have h1 : (Qset.card : ℝ) ≤ ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) ≤ 3 * Q + 1 := by
      simp; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
    linarith only [h1, h2, hQ]
  have htriv_q : ∀ p ∈ Dset, ∀ q ∈ Qset,
      (if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      68 * N ^ 2 / Q := by
    intro p _ q hq
    split_ifs
    · have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
      set M₁ := q * Nat.gcd p.1.1.1 p.2.1.1 * (p.1.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.2.1.1 / Nat.gcd p.1.1.1 p.2.1.1)
      set M₂ := Nat.gcd p.1.1.2 p.2.1.2 * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2)
      set b₁ : ℤ := a * (p.1.2 * ((p.2.1.1 / Nat.gcd p.1.1.1 p.2.1.1 : ℕ) : ℤ) * (((p.1.1.2 : ZMod (q * p.1.1.1))⁻¹).val : ℤ) -
          p.2.2 * ((p.1.1.1 / Nat.gcd p.1.1.1 p.2.1.1 : ℕ) : ℤ) * (((p.2.1.2 : ZMod (q * p.2.1.1))⁻¹).val : ℤ))
      set b₂ : ℤ := a * (p.1.2 * ((p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2 : ℕ) : ℤ) * ((((q * p.1.1.1 : ℕ) : ZMod p.1.1.2)⁻¹).val : ℤ) -
          p.2.2 * ((p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2 : ℕ) : ℤ) * ((((q * p.2.1.1 : ℕ) : ZMod p.2.1.2)⁻¹).val : ℤ))
      unfold h5PropZhangExp_zhangE2DoubleSum
      dsimp only
      refine (norm_sum_le _ _).trans ?_
      have hn1_bd : ∀ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
          ‖SwitchSqrt.bumpC ((n₁ : ℝ) / N) * SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
              SwitchSqrt.bumpC ((n₂ : ℝ) / N) * SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤ 17 * N / Q := by
        intro n₁ hn₁
        rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
        have hbf1 : ‖SwitchSqrt.bumpC ((n₁ : ℝ) / N)‖ ≤ 1 := by
          dsimp only [SwitchSqrt.bumpC]; rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
          exact SwitchSqrt.bumpFun_le_one _
        refine (mul_le_of_le_one_left (norm_nonneg _) hbf1).trans ?_
        refine (norm_sum_le _ _).trans ?_
        have hn2_1 : ∀ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
            ‖SwitchSqrt.bumpC ((n₂ : ℝ) / N) * SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤ (1 : ℝ) := fun n₂ _ => by
          rw [norm_mul, SwitchSqrt.norm_eC, mul_one]; dsimp only [SwitchSqrt.bumpC]
          rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
          exact SwitchSqrt.bumpFun_le_one _
        refine (Finset.sum_le_sum hn2_1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

        set K : ℕ := ⌊8 * N / Q⌋₊
        set F2 := (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))
        have hsub : ((Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).card ≤ F2.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨hx1, _, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hx1, hx2⟩
        have hto : ∀ n₂ ∈ F2, ((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          intro n₂ hn₂
          obtain ⟨hn₂I, hdvd⟩ := Finset.mem_filter.mp hn₂
          have hn₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1
          obtain ⟨k, hk⟩ := hdvd
          have hk_eq : ((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) = k := by
            rw [hk, Int.mul_ediv_cancel_left k (by exact_mod_cast (by omega : q ≠ 0))]
          rw [hk_eq]
          have hdiff_le : |(n₂ : ℝ) - (n₁ : ℝ)| ≤ 4 * N := by
            have h1 : (n₁ : ℝ) ≤ 4 * N := (Nat.cast_le.mpr hn₁I.2).trans hNcut_le
            have h2 : (n₂ : ℝ) ≤ 4 * N := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₂I).2).trans hNcut_le
            rw [abs_le]; constructor <;> linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) n₁, Nat.cast_nonneg (α := ℝ) n₂]
          have hkR : |(k : ℝ)| * (q : ℝ) = |(n₂ : ℝ) - (n₁ : ℝ)| := by
            have h1 : (n₂ : ℝ) - (n₁ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
            rw [h1, abs_mul, abs_of_pos (by exact_mod_cast hq1 : (0 : ℝ) < (q : ℝ)), mul_comm]
          have hk_le : (k.natAbs : ℝ) ≤ 8 * N / Q := by
            have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [habs, le_div_iff₀ hQ_pos]
            have h1 : |(k : ℝ)| * (Q / 2) ≤ |(k : ℝ)| * (q : ℝ) := mul_le_mul_of_nonneg_left hq_gt.le (abs_nonneg _)
            linarith only [h1, hkR, hdiff_le]
          have hk_le_K : k.natAbs ≤ K := Nat.le_floor hk_le
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hinj : Set.InjOn (fun n₂ : ℕ => ((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)) F2 := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx_eq := Int.mul_ediv_cancel' (Finset.mem_filter.mp hx).2
          have hy_eq := Int.mul_ediv_cancel' (Finset.mem_filter.mp hy).2
          have hsub : (x : ℤ) - (n₁ : ℤ) = (y : ℤ) - (n₁ : ℤ) := by rw [← hx_eq, ← hy_eq, hxy]
          omega
        have hcardF2 : (F2.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
          have hc := Finset.card_le_card_of_injOn _ hto hinj
          rw [Int.card_Icc] at hc
          have hnat : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
          rw [hnat] at hc; exact_mod_cast hc
        have hK_le : (K : ℝ) ≤ 8 * N / Q := Nat.floor_le (by positivity)
        have h1_le : (1 : ℝ) ≤ N / Q := (one_le_div hQ_pos).mpr hQN
        have h2K1 : 2 * (K : ℝ) + 1 ≤ 17 * N / Q := by
          have h2K : 2 * (K : ℝ) ≤ 16 * N / Q :=
            (mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
          linarith only [h2K, h1_le, show 16 * N / Q + N / Q = 17 * N / Q by ring]
        exact (Nat.cast_le.mpr hsub).trans (hcardF2.trans h2K1)
      refine (Finset.sum_le_sum hn1_bd).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc1 : (((Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁)).card : ℝ) ≤ 4 * N := by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ M₁) (Finset.Icc 1 N_cut))
        have h2 : (((Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁)).card : ℝ) ≤ (N_cut : ℝ) := by
          simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ).mpr h1)
        exact h2.trans hNcut_le
      exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans_eq (by ring)
    · positivity
  have hD_card : (Dset.card : ℝ) ≤ 8 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 := by
    have hsub : Dset ⊆ (((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset) ×ˢ ((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset)).filter
        (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ)) := by
      intro p hp
      obtain ⟨hmem, hdiag⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      obtain ⟨hrr1, hh1⟩ := Finset.mem_product.mp hp1
      obtain ⟨hrr2, hh2⟩ := Finset.mem_product.mp hp2
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrr1).1
      obtain ⟨hr1', hr2'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrr2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1).1, (Finset.mem_filter.mp hr2).1⟩, hh1⟩,
         Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1').1, (Finset.mem_filter.mp hr2').1⟩, hh2⟩⟩, hdiag⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h5PropZhangExp_zhang_diag3_card hR hT)
  calc ∑ p ∈ Dset, ∑ q ∈ Qset, (if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0)
      ≤ ∑ _p ∈ Dset, ∑ _q ∈ Qset, (68 * N ^ 2 / Q) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => htriv_q p hp q hq
    _ = (Dset.card : ℝ) * ((Qset.card : ℝ) * (68 * N ^ 2 / Q)) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4) * ((5 * Q) * (68 * N ^ 2 / Q)) :=
        mul_le_mul hD_card (mul_le_mul_of_nonneg_right hQ_card (by positivity)) (by positivity) (by positivity)
    _ = 2720 * N ^ 2 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 := by field_simp [hQ_pos.ne']; ring

private lemma zhang_exp1_offdiag_per_pq {a : ℤ} (ha : a ≠ 0)
    {Q R N C_dw T_div : ℝ} {H₂ : ℕ}
    (hCdw : 0 < C_dw)
    (hdouble : ∀ (q M₁ M₂ : ℕ) [NeZero q] [NeZero M₁] [NeZero M₂],
      q ∣ M₁ → Nat.Coprime q M₂ → ∀ (b₁ b₂ : ℤ) (N0 : ℝ), 0 < N0 →
      ∀ (N_cut : ℕ), 3 * N0 ≤ (N_cut : ℝ) →
        ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N0) *
              SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
              SwitchSqrt.bumpC ((n₂ : ℝ) / N0) *
                SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤
          C_dw * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
            (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (N0 / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (8 * (H₂ : ℝ) * R ^ 2) → (m.divisors.card : ℝ) ≤ T_div)
    {p : ((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)} {q N_cut : ℕ}
    (hNcut_ge : 3 * N ≤ (N_cut : ℝ))
    (hr₁1 : 1 ≤ p.1.1.1) (hr₂1 : 1 ≤ p.1.1.2) (hr₁'1 : 1 ≤ p.2.1.1) (hr₂'1 : 1 ≤ p.2.1.2)
    (hr₁_gt : R < (p.1.1.1 : ℝ)) (hr₁'_gt : R < (p.2.1.1 : ℝ))
    (hr₁_le : (p.1.1.1 : ℝ) ≤ 2 * R) (hr₁'_le : (p.2.1.1 : ℝ) ≤ 2 * R)
    (hcop12_1 : Nat.Coprime p.1.1.1 p.1.1.2) (hcop12_2 : Nat.Coprime p.2.1.1 p.2.1.2)
    (hM₂_le_g : ((Nat.gcd p.1.1.2 p.2.1.2 * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2) : ℕ) : ℝ) *
        (Nat.gcd p.1.1.2 p.2.1.2 : ℝ) ≤ 4 * R ^ 2)
    (hM₂_ge_g : R ^ 2 ≤ ((Nat.gcd p.1.1.2 p.2.1.2 * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2) : ℕ) : ℝ) *
        (Nat.gcd p.1.1.2 p.2.1.2 : ℝ))
    (hM₂_div : ((Nat.gcd p.1.1.2 p.2.1.2 * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2)).divisors.card : ℝ) ≤ T_div)
    (hq1 : 1 ≤ q) (hq_gt : Q / 2 < (q : ℝ)) (hq_le : (q : ℝ) ≤ 5 * Q)
    (hcq : Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q) :
    let g₁ := Nat.gcd p.1.1.1 p.2.1.1
    let u₁ := p.1.1.1 / g₁
    let u₁' := p.2.1.1 / g₁
    let g₂ := Nat.gcd p.1.1.2 p.2.1.2
    let u₂ := p.1.1.2 / g₂
    let u₂' := p.2.1.2 / g₂
    let H_g : ℝ := (Nat.gcd p.1.2.natAbs (u₁ * u₂) : ℝ) * (Nat.gcd p.2.2.natAbs (u₁' * u₂') : ℝ)
    let Δ₀ : ℤ := p.1.2 * ((u₁' * u₂' : ℕ) : ℤ) - p.2.2 * ((u₁ * u₂ : ℕ) : ℤ)
    ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ ≤
      (C_dw * T_div ^ 2) * (Nat.gcd Δ₀.natAbs q : ℝ) * H_g *
        (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  set g₁ := Nat.gcd p.1.1.1 p.2.1.1
  set u₁ := p.1.1.1 / g₁
  set u₁' := p.2.1.1 / g₁
  set g₂ := Nat.gcd p.1.1.2 p.2.1.2
  set u₂ := p.1.1.2 / g₂
  set u₂' := p.2.1.2 / g₂
  set M₂ := g₂ * u₂ * u₂'
  have hg₁1 : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left _ hr₁1
  have hg₂1 : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left _ hr₂1
  have hr1_eq : p.1.1.1 = g₁ * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hr1'_eq : p.2.1.1 = g₁ * u₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hr2_eq : p.1.1.2 = g₂ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hr2'_eq : p.2.1.2 = g₂ * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hu₁1 : 1 ≤ u₁ := by
    by_contra h0; push Not at h0; have hz : u₁ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr1_eq; omega
  have hu₁'1 : 1 ≤ u₁' := by
    by_contra h0; push Not at h0; have hz : u₁' = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr1'_eq; omega
  have hu₂1 : 1 ≤ u₂ := by
    by_contra h0; push Not at h0; have hz : u₂ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr2_eq; omega
  have hu₂'1 : 1 ≤ u₂' := by
    by_contra h0; push Not at h0; have hz : u₂' = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr2'_eq; omega
  have hM₂1 : 1 ≤ M₂ := Nat.mul_pos (Nat.mul_pos hg₂1 hu₂1) hu₂'1
  have : NeZero M₂ := ⟨by omega⟩
  have hcop_u12 : Nat.Coprime u₁ u₂ :=
    (hcop12_1.coprime_dvd_left ⟨g₁, by rw [hr1_eq]; ring⟩).coprime_dvd_right ⟨g₂, by rw [hr2_eq]; ring⟩
  have hcop_u12' : Nat.Coprime u₁' u₂' :=
    (hcop12_2.coprime_dvd_left ⟨g₁, by rw [hr1'_eq]; ring⟩).coprime_dvd_right ⟨g₂, by rw [hr2'_eq]; ring⟩
  set H_g : ℝ := (Nat.gcd p.1.2.natAbs (u₁ * u₂) : ℝ) * (Nat.gcd p.2.2.natAbs (u₁' * u₂') : ℝ)
  have hHg_eq : (Nat.gcd p.1.2.natAbs u₁ : ℝ) * (Nat.gcd p.1.2.natAbs u₂ : ℝ) *
      ((Nat.gcd p.2.2.natAbs u₁' : ℝ) * (Nat.gcd p.2.2.natAbs u₂' : ℝ)) = H_g := by
    dsimp only [H_g]
    rw [← Nat.cast_mul, ← Nat.cast_mul, h5PropZhangExp_gcd_mul_of_coprime_eq hcop_u12, h5PropZhangExp_gcd_mul_of_coprime_eq hcop_u12']
  have hHg_ge1 : 1 ≤ H_g := by
    have a1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs (u₁ * u₂) : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hu₁1 hu₂1)
    have a2 : (1 : ℝ) ≤ (Nat.gcd p.2.2.natAbs (u₁' * u₂') : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hu₁'1 hu₂'1)
    nlinarith only [a1, a2]
  set Δ₀ : ℤ := p.1.2 * ((u₁' * u₂' : ℕ) : ℤ) - p.2.2 * ((u₁ * u₂ : ℕ) : ℤ)
  set M₁ := q * g₁ * u₁ * u₁'
  have hM₁1 : 1 ≤ M₁ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 hg₁1) hu₁1) hu₁'1
  have : NeZero q := ⟨by omega⟩
  have : NeZero M₁ := ⟨by omega⟩
  have hqM₁ : q ∣ M₁ := ⟨g₁ * u₁ * u₁', by dsimp only [M₁]; ring⟩
  have hcop_qM₂ : Nat.Coprime q M₂ := by
    have c_g : Nat.Coprime q g₂ := hcq.1.symm.coprime_dvd_right (Nat.gcd_dvd_left p.1.1.2 p.2.1.2)
    have c_u : Nat.Coprime q u₂ := hcq.1.symm.coprime_dvd_right ⟨g₂, by rw [hr2_eq]; ring⟩
    have c_u' : Nat.Coprime q u₂' := hcq.2.symm.coprime_dvd_right ⟨g₂, by rw [hr2'_eq]; ring⟩
    exact (c_g.mul_right c_u).mul_right c_u'
  have hM₁_eq : (M₁ : ℝ) * (g₁ : ℝ) = (q : ℝ) * (p.1.1.1 : ℝ) * (p.2.1.1 : ℝ) := by
    dsimp only [M₁]; rw [hr1_eq, hr1'_eq]; push_cast; ring
  have hM₁_le_g : (M₁ : ℝ) * (g₁ : ℝ) ≤ 20 * Q * R ^ 2 := by
    rw [hM₁_eq]
    have h1 : (p.1.1.1 : ℝ) * (p.2.1.1 : ℝ) ≤ 4 * R ^ 2 := by
      have := mul_le_mul hr₁_le hr₁'_le (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
    have := mul_le_mul hq_le h1 (by positivity) (by positivity)
    linarith only [this]
  have hM₁_ge_g : Q * R ^ 2 / 2 ≤ (M₁ : ℝ) * (g₁ : ℝ) := by
    rw [hM₁_eq]
    have h1 : R ^ 2 ≤ (p.1.1.1 : ℝ) * (p.2.1.1 : ℝ) := by
      rw [sq]; exact (mul_lt_mul'' hr₁_gt hr₁'_gt hR_pos.le hR_pos.le).le
    have := mul_le_mul hq_gt.le h1 (by positivity) (by positivity)
    linarith only [this]
  have hM₁_div : (M₁.divisors.card : ℝ) ≤ T_div := by
    have hM₁_le : (M₁ : ℝ) ≤ 20 * Q * R ^ 2 := by
      have hg1_ge1 : (1 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast hg₁1
      nlinarith only [hM₁_le_g, hg1_ge1, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
    exact hT M₁ hM₁1 (hM₁_le.trans (le_max_left _ _))
  have hcop_r2_1 : Nat.Coprime p.1.1.2 (q * p.1.1.1) := hcq.1.mul_right hcop12_1.symm
  have hcop_r2_2 : Nat.Coprime p.2.1.2 (q * p.2.1.1) := hcq.2.mul_right hcop12_2.symm
  set b₁ : ℤ := a * (p.1.2 * (u₁' : ℤ) * (((p.1.1.2 : ZMod (q * p.1.1.1))⁻¹).val : ℤ) -
      p.2.2 * (u₁ : ℤ) * (((p.2.1.2 : ZMod (q * p.2.1.1))⁻¹).val : ℤ))
  set b₂ : ℤ := a * (p.1.2 * (u₂' : ℤ) * ((((q * p.1.1.1 : ℕ) : ZMod p.1.1.2)⁻¹).val : ℤ) -
      p.2.2 * (u₂ : ℤ) * ((((q * p.2.1.1 : ℕ) : ZMod p.2.1.2)⁻¹).val : ℤ))
  have hG1 : (Nat.gcd b₁.natAbs M₁ : ℝ) ≤
      (a.natAbs : ℝ) * (Nat.gcd Δ₀.natAbs q : ℝ) * (g₁ : ℝ) *
        (Nat.gcd p.1.2.natAbs u₁ : ℝ) * (Nat.gcd p.2.2.natAbs u₁' : ℝ) := by
    exact_mod_cast h5PropZhangExp_zhang_gcd_mod_u ha hq1 hr₁1 hr₁'1 hcop_r2_1 hcop_r2_2
  have hG2 : (Nat.gcd b₂.natAbs M₂ : ℝ) ≤
      (a.natAbs : ℝ) * (g₂ : ℝ) * (Nat.gcd p.1.2.natAbs u₂ : ℝ) * (Nat.gcd p.2.2.natAbs u₂' : ℝ) := by
    exact_mod_cast h5PropZhangExp_zhang_gcd_b2_le ha hr₂1 hr₂'1 hcop_r2_1.symm hcop_r2_2.symm
  set Gq : ℝ := (Nat.gcd Δ₀.natAbs q : ℝ)
  have hGq_ge1 : 1 ≤ Gq := by dsimp only [Gq]; exact_mod_cast Nat.gcd_pos_of_pos_right _ hq1
  set H1 : ℝ := (Nat.gcd p.1.2.natAbs u₁ : ℝ) * (Nat.gcd p.2.2.natAbs u₁' : ℝ)
  set H2 : ℝ := (Nat.gcd p.1.2.natAbs u₂ : ℝ) * (Nat.gcd p.2.2.natAbs u₂' : ℝ)
  have hH12 : H1 * H2 = H_g := by
    dsimp only [H1, H2]
    calc _ = (Nat.gcd p.1.2.natAbs u₁ : ℝ) * (Nat.gcd p.1.2.natAbs u₂ : ℝ) *
          ((Nat.gcd p.2.2.natAbs u₁' : ℝ) * (Nat.gcd p.2.2.natAbs u₂' : ℝ)) := by ring
      _ = H_g := hHg_eq
  have hH1_ge1 : 1 ≤ H1 := by
    have a1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs u₁ : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu₁1
    have a2 : (1 : ℝ) ≤ (Nat.gcd p.2.2.natAbs u₁' : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu₁'1
    nlinarith only [a1, a2]
  have hH2_ge1 : 1 ≤ H2 := by
    have a1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs u₂ : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu₂1
    have a2 : (1 : ℝ) ≤ (Nat.gcd p.2.2.natAbs u₂' : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu₂'1
    nlinarith only [a1, a2]
  have hsqrt_GqH : Real.sqrt (Gq * H1) * Real.sqrt H2 ≤ Gq * H_g := by
    rw [← Real.sqrt_mul (by positivity), show Gq * H1 * H2 = Gq * H_g by rw [mul_assoc, hH12]]
    have hge1 : 1 ≤ Gq * H_g := by nlinarith only [hGq_ge1, hHg_ge1]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hge1]⟩
  have hsqrt_GqH_H2 : Real.sqrt (Gq * H1) * H2 ≤ Gq * H_g := by
    have hle1 : Real.sqrt (Gq * H1) ≤ Gq * H1 := by
      have hge1 : 1 ≤ Gq * H1 := by nlinarith only [hGq_ge1, hH1_ge1]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hge1]⟩
    calc Real.sqrt (Gq * H1) * H2 ≤ (Gq * H1) * H2 := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = Gq * H_g := by rw [mul_assoc, hH12]
  have hGM1 : Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) ≤
      Real.sqrt 20 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R * Real.sqrt (Gq * H1) := by
    have h1 : (Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ) ≤
        20 * (a.natAbs : ℝ) * Q * R ^ 2 * (Gq * H1) := by
      have hm := mul_le_mul_of_nonneg_right hG1 (Nat.cast_nonneg M₁)
      have hre : (a.natAbs : ℝ) * Gq * (g₁ : ℝ) * (Nat.gcd p.1.2.natAbs u₁ : ℝ) *
          (Nat.gcd p.2.2.natAbs u₁' : ℝ) * (M₁ : ℝ) =
          ((M₁ : ℝ) * (g₁ : ℝ)) * ((a.natAbs : ℝ) * (Gq * H1)) := by dsimp only [Gq, H1]; ring
      rw [hre] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_right hM₁_le_g (by positivity)).trans_eq (by ring))
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
  have hGM2 : Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) ≤
      2 * Real.sqrt (a.natAbs : ℝ) * R * Real.sqrt H2 := by
    have h1 : (Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ) ≤ 4 * (a.natAbs : ℝ) * R ^ 2 * H2 := by
      have hm := mul_le_mul_of_nonneg_right hG2 (Nat.cast_nonneg M₂)
      have hre : (a.natAbs : ℝ) * (g₂ : ℝ) * (Nat.gcd p.1.2.natAbs u₂ : ℝ) *
          (Nat.gcd p.2.2.natAbs u₂' : ℝ) * (M₂ : ℝ) =
          ((M₂ : ℝ) * (g₂ : ℝ)) * ((a.natAbs : ℝ) * H2) := by dsimp only [H2]; ring
      rw [hre] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_right hM₂_le_g (by positivity)).trans_eq (by ring))
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hR_pos.le]
  have hNM1 : (N / (M₁ : ℝ)) * (g₁ : ℝ) ≤ (2 * N / (Q * R ^ 2)) * (g₁ : ℝ) ^ 2 := by
    have hM1_inv : (1 : ℝ) / (M₁ : ℝ) ≤ 2 * (g₁ : ℝ) / (Q * R ^ 2) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hM₁1) (by positivity)]
      linarith only [hM₁_ge_g]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_inv hN_pos.le) (Nat.cast_nonneg (α := ℝ) g₁)
    rw [mul_one_div] at h1
    exact h1.trans_eq (by ring)
  have hG1_div_M1 : (N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) ≤
      2 * (a.natAbs : ℝ) * (N / (Q * R ^ 2)) * (g₁ : ℝ) ^ 2 * (Gq * H1) := by
    have h1 := mul_le_mul_of_nonneg_left hG1 (show (0 : ℝ) ≤ N / (M₁ : ℝ) by positivity)
    have hre : (N / (M₁ : ℝ)) * ((a.natAbs : ℝ) * Gq * (g₁ : ℝ) *
        (Nat.gcd p.1.2.natAbs u₁ : ℝ) * (Nat.gcd p.2.2.natAbs u₁' : ℝ)) =
        ((N / (M₁ : ℝ)) * (g₁ : ℝ)) * ((a.natAbs : ℝ) * (Gq * H1)) := by dsimp only [Gq, H1]; ring
    rw [hre] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hNM1 (by positivity)).trans_eq (by ring))
  have hG2_div_qM2 : (N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) ≤
      2 * (a.natAbs : ℝ) * (N / (Q * R ^ 2)) * (g₂ : ℝ) ^ 2 * H2 := by
    have hqM2_ge : Q * R ^ 2 / 2 ≤ ((q * M₂ : ℕ) : ℝ) * (g₂ : ℝ) := by
      push_cast
      have := mul_le_mul hq_gt.le hM₂_ge_g (by positivity) (by positivity)
      linarith only [this]
    have hinv : (1 : ℝ) / ((q * M₂ : ℕ) : ℝ) ≤ 2 * (g₂ : ℝ) / (Q * R ^ 2) := by
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hq1 hM₂1) (by positivity)]
      linarith only [hqM2_ge]
    have h1 := mul_le_mul_of_nonneg_left hG2 (show (0 : ℝ) ≤ N / ((q * M₂ : ℕ) : ℝ) by positivity)
    have hre : (N / ((q * M₂ : ℕ) : ℝ)) * ((a.natAbs : ℝ) * (g₂ : ℝ) *
        (Nat.gcd p.1.2.natAbs u₂ : ℝ) * (Nat.gcd p.2.2.natAbs u₂' : ℝ)) =
        ((1 : ℝ) / ((q * M₂ : ℕ) : ℝ)) * (N * (a.natAbs : ℝ) * (g₂ : ℝ) * H2) := by
      dsimp only [H2]; ring
    rw [hre] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by ring))
  have hdw := hdouble q M₁ M₂ hqM₁ hcop_qM₂ b₁ b₂ N hN_pos N_cut hNcut_ge
  have hdw_T : ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ ≤
      C_dw * T_div ^ 2 *
        (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
         (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
         (N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
         (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)) := by
    have hM_mul : C_dw * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) ≤ C_dw * T_div ^ 2 := by
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hM₁_div hM₂_div (Nat.cast_nonneg _)
        (by linarith only [hM₁_div, Nat.cast_nonneg (α := ℝ) M₁.divisors.card])) hCdw.le
    exact hdw.trans (mul_le_mul_of_nonneg_right hM_mul (by positivity))
  have hrt20 : 2 * Real.sqrt 20 ≤ 9 := by
    have h1 : (2 * Real.sqrt 20) ^ 2 ≤ 9 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20)]; norm_num
    exact le_of_sq_le_sq h1 (by norm_num)
  have hrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have h1 : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact le_of_sq_le_sq h1 (by norm_num)
  have htA : Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) ≤
      Gq * H_g * (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2) := by
    have h1 := mul_le_mul hGM1 hGM2 (Real.sqrt_nonneg _) (by positivity)
    have hre : Real.sqrt 20 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R * Real.sqrt (Gq * H1) *
        (2 * Real.sqrt (a.natAbs : ℝ) * R * Real.sqrt H2) =
        ((2 * Real.sqrt 20) * ((a.natAbs : ℝ) * Real.sqrt Q * R ^ 2)) *
          (Real.sqrt (Gq * H1) * Real.sqrt H2) := by
      calc _ = (2 * Real.sqrt 20) * ((Real.sqrt (a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) *
            Real.sqrt Q * R ^ 2) * (Real.sqrt (Gq * H1) * Real.sqrt H2) := by ring
        _ = _ := by rw [Real.mul_self_sqrt ha_pos.le]
    rw [hre] at h1
    have h2 := mul_le_mul
      (mul_le_mul_of_nonneg_right hrt20 (by positivity : (0 : ℝ) ≤ (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2))
      hsqrt_GqH (by positivity) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  have htB : (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
        Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) ≤
      Gq * H_g * (3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ)) := by
    have hsqM1 : (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) =
        Real.sqrt ((N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * N) := by
      have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁1
      symm
      have hrad : (N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * N =
          (N / (M₁ : ℝ)) ^ 2 * ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) := by
        field_simp [hM1_pos.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsqM1]
    have h1 : Real.sqrt ((N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * N) ≤
        Real.sqrt 2 * Real.sqrt (a.natAbs : ℝ) * (N / (Real.sqrt Q * R)) * (g₁ : ℝ) * Real.sqrt (Gq * H1) := by
      have hle1 := mul_le_mul_of_nonneg_right hG1_div_M1 hN_pos.le
      have hrad : 2 * (a.natAbs : ℝ) * (N / (Q * R ^ 2)) * (g₁ : ℝ) ^ 2 * (Gq * H1) * N =
          2 * (a.natAbs : ℝ) * (N * (g₁ : ℝ) / R) ^ 2 / Q * (Gq * H1) := by
        field_simp [hQ_pos.ne', hR_pos.ne']
      rw [hrad] at hle1
      refine (Real.sqrt_le_sqrt hle1).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', hR_pos.ne']
    have h2 := mul_le_mul h1 hGM2 (Real.sqrt_nonneg _) (by positivity)
    have hre : Real.sqrt 2 * Real.sqrt (a.natAbs : ℝ) * (N / (Real.sqrt Q * R)) * (g₁ : ℝ) * Real.sqrt (Gq * H1) *
        (2 * Real.sqrt (a.natAbs : ℝ) * R * Real.sqrt H2) =
        ((2 * Real.sqrt 2) * ((a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ))) *
          (Real.sqrt (Gq * H1) * Real.sqrt H2) := by
      have hmulR : N / (Real.sqrt Q * R) * R = N / Real.sqrt Q := by
        field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', hR_pos.ne']
      calc _ = (2 * Real.sqrt 2) * ((Real.sqrt (a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) *
            (N / (Real.sqrt Q * R) * R) * (g₁ : ℝ)) * (Real.sqrt (Gq * H1) * Real.sqrt H2) := by ring
        _ = _ := by rw [Real.mul_self_sqrt ha_pos.le, hmulR]
    rw [hre] at h2
    have h3 := mul_le_mul
      (mul_le_mul_of_nonneg_right hrt2 (by positivity : (0 : ℝ) ≤ (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ)))
      hsqrt_GqH (by positivity) (by positivity)
    exact h2.trans (h3.trans_eq (by ring))
  have htC : (N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) *
        Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) ≤
      Gq * H_g * (9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2) := by
    have h1 := mul_le_mul hG2_div_qM2 hGM1 (Real.sqrt_nonneg _) (by positivity)
    have hre : 2 * (a.natAbs : ℝ) * (N / (Q * R ^ 2)) * (g₂ : ℝ) ^ 2 * H2 *
        (Real.sqrt 20 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R * Real.sqrt (Gq * H1)) =
        ((2 * Real.sqrt 20) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2)) *
          (Real.sqrt (Gq * H1) * H2) := by
      have hfrac : N / (Q * R ^ 2) * (Real.sqrt Q * R) = N / (Real.sqrt Q * R) := by
        have hQsq : Q = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt hQ_pos.le).symm
        rw [show Q * R ^ 2 = (Real.sqrt Q * Real.sqrt Q) * R ^ 2 by rw [← hQsq]]
        field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', hR_pos.ne']
      calc _ = (2 * Real.sqrt 20) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ) *
            (N / (Q * R ^ 2) * (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2) * (Real.sqrt (Gq * H1) * H2) := by ring
        _ = _ := by rw [hfrac]
    rw [hre] at h1
    have h2 := mul_le_mul
      (mul_le_mul_of_nonneg_right hrt20
        (by positivity : (0 : ℝ) ≤ (a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2))
      hsqrt_GqH_H2 (by positivity) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  have htD : (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) *
        (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ) ≤
      Gq * H_g * (4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by
    have hre : (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) *
        (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ) =
        ((N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ)) *
        ((N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ)) := by ring
    rw [hre]
    refine (mul_le_mul hG1_div_M1 hG2_div_qM2 (by positivity) (by positivity)).trans_eq ?_
    have h1 : Gq * H1 * H2 = Gq * H_g := by rw [mul_assoc, hH12]
    calc _ = (Gq * H1 * H2) * (4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by ring
      _ = _ := by rw [h1]
  have hsum4 := add_le_add (add_le_add (add_le_add htA htB) htC) htD
  refine hdw_T.trans ((mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq ?_)
  dsimp only [Gq]; ring

private lemma zhang_exp1_offdiag_per_p {a : ℤ} (ha : a ≠ 0)
    {Q R N C_dw T_div : ℝ} {H₂ : ℕ}
    (hCdw : 0 < C_dw)
    (hdouble : ∀ (q M₁ M₂ : ℕ) [NeZero q] [NeZero M₁] [NeZero M₂],
      q ∣ M₁ → Nat.Coprime q M₂ → ∀ (b₁ b₂ : ℤ) (N0 : ℝ), 0 < N0 →
      ∀ (N_cut : ℕ), 3 * N0 ≤ (N_cut : ℝ) →
        ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N0) *
              SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
              SwitchSqrt.bumpC ((n₂ : ℝ) / N0) *
                SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤
          C_dw * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
            (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (N0 / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N) (hH₂ : 1 ≤ H₂)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (8 * (H₂ : ℝ) * R ^ 2) → (m.divisors.card : ℝ) ≤ T_div)
    {p : ((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)}
    (hp : p ∈ ((((dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs) ×ˢ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)).filter
        (fun rr => Nat.Coprime rr.1 rr.2) ×ˢ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0) ×ˢ
        (((dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs) ×ˢ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)).filter
        (fun rr => Nat.Coprime rr.1 rr.2) ×ˢ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0)).filter
        (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) ≠ p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))) :
    let Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    let N_cut : ℕ := ⌊3 * N⌋₊ + 1
    (∑ q ∈ Qset, if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      (5 * C_dw * T_div ^ 3) *
        (Nat.gcd p.1.2.natAbs ((p.1.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
        (Nat.gcd p.2.2.natAbs ((p.2.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
        (9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (Nat.gcd p.1.1.1 p.2.1.1 : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (Nat.gcd p.1.1.2 p.2.1.2 : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) *
           (Nat.gcd p.1.1.1 p.2.1.1 : ℝ) ^ 2 * (Nat.gcd p.1.1.2 p.2.1.2 : ℝ) ^ 2) := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hH₂_ge1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  have hNcut_ge : 3 * N ≤ (N_cut : ℝ) := by
    dsimp only [N_cut]; push_cast; linarith [Nat.lt_floor_add_one (3 * N)]
  have hQmax : (⌊3 * Q⌋₊ : ℝ) + 1 ≤ 5 * Q := by
    linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q), hQ]
  obtain ⟨hmem, hne_diag⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
  obtain ⟨hrr1, hh1⟩ := Finset.mem_product.mp hp1
  obtain ⟨hrr2, hh2⟩ := Finset.mem_product.mp hp2
  obtain ⟨hr12_1, hcop12_1⟩ := Finset.mem_filter.mp hrr1
  obtain ⟨hr12_2, hcop12_2⟩ := Finset.mem_filter.mp hrr2
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hr12_1
  obtain ⟨hr₁', hr₂'⟩ := Finset.mem_product.mp hr12_2
  have hr₁_dy := (Finset.mem_filter.mp hr₁).1
  have hr₂_dy := (Finset.mem_filter.mp hr₂).1
  have hr₁'_dy := (Finset.mem_filter.mp hr₁').1
  have hr₂'_dy := (Finset.mem_filter.mp hr₂').1
  have hr₁1 : 1 ≤ p.1.1.1 := by have := (Finset.mem_Ioc.mp hr₁_dy).1; omega
  have hr₂1 : 1 ≤ p.1.1.2 := by have := (Finset.mem_Ioc.mp hr₂_dy).1; omega
  have hr₁'1 : 1 ≤ p.2.1.1 := by have := (Finset.mem_Ioc.mp hr₁'_dy).1; omega
  have hr₂'1 : 1 ≤ p.2.1.2 := by have := (Finset.mem_Ioc.mp hr₂'_dy).1; omega
  have hr₁_gt : R < (p.1.1.1 : ℝ) := by
    have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.1.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁_dy).1
    linarith [Nat.lt_floor_add_one R]
  have hr₂_gt : R < (p.1.1.2 : ℝ) := by
    have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.1.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂_dy).1
    linarith [Nat.lt_floor_add_one R]
  have hr₁'_gt : R < (p.2.1.1 : ℝ) := by
    have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.2.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁'_dy).1
    linarith [Nat.lt_floor_add_one R]
  have hr₂'_gt : R < (p.2.1.2 : ℝ) := by
    have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.2.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂'_dy).1
    linarith [Nat.lt_floor_add_one R]
  have hr₁_le : (p.1.1.1 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁_dy).2).trans (Nat.floor_le (by positivity))
  have hr₂_le : (p.1.1.2 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂_dy).2).trans (Nat.floor_le (by positivity))
  have hr₁'_le : (p.2.1.1 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁'_dy).2).trans (Nat.floor_le (by positivity))
  have hr₂'_le : (p.2.1.2 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂'_dy).2).trans (Nat.floor_le (by positivity))
  set g₁ := Nat.gcd p.1.1.1 p.2.1.1
  set u₁ := p.1.1.1 / g₁
  set u₁' := p.2.1.1 / g₁
  set g₂ := Nat.gcd p.1.1.2 p.2.1.2
  set u₂ := p.1.1.2 / g₂
  set u₂' := p.2.1.2 / g₂
  set M₂ := g₂ * u₂ * u₂'
  have hg₁1 : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left _ hr₁1
  have hg₂1 : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left _ hr₂1
  have hr1_eq : p.1.1.1 = g₁ * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hr1'_eq : p.2.1.1 = g₁ * u₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hr2_eq : p.1.1.2 = g₂ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hr2'_eq : p.2.1.2 = g₂ * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hu₁1 : 1 ≤ u₁ := by
    by_contra h0; push Not at h0; have hz : u₁ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr1_eq; omega
  have hu₁'1 : 1 ≤ u₁' := by
    by_contra h0; push Not at h0; have hz : u₁' = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr1'_eq; omega
  have hu₂1 : 1 ≤ u₂ := by
    by_contra h0; push Not at h0; have hz : u₂ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr2_eq; omega
  have hu₂'1 : 1 ≤ u₂' := by
    by_contra h0; push Not at h0; have hz : u₂' = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hr2'_eq; omega
  have hM₂1 : 1 ≤ M₂ := Nat.mul_pos (Nat.mul_pos hg₂1 hu₂1) hu₂'1
  set H_g : ℝ := (Nat.gcd p.1.2.natAbs (u₁ * u₂) : ℝ) * (Nat.gcd p.2.2.natAbs (u₁' * u₂') : ℝ)
  have hHg_ge1 : 1 ≤ H_g := by
    have a1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs (u₁ * u₂) : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hu₁1 hu₂1)
    have a2 : (1 : ℝ) ≤ (Nat.gcd p.2.2.natAbs (u₁' * u₂') : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hu₁'1 hu₂'1)
    nlinarith only [a1, a2]
  set Δ₀ : ℤ := p.1.2 * ((u₁' * u₂' : ℕ) : ℤ) - p.2.2 * ((u₁ * u₂ : ℕ) : ℤ)
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h0; apply hne_diag
    have hmul : ((g₁ * g₂ : ℕ) : ℤ) * Δ₀ =
        p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) - p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ) := by
      dsimp only [Δ₀]; rw [hr1_eq, hr1'_eq, hr2_eq, hr2'_eq]; push_cast; ring
    rw [h0, mul_zero] at hmul; linarith
  have hΔ₀_pos : 1 ≤ Δ₀.natAbs := Int.natAbs_pos.mpr hΔ₀_ne
  have hΔ₀_le : (Δ₀.natAbs : ℝ) ≤ 8 * (H₂ : ℝ) * R ^ 2 := by
    have hh1_le : (p.1.2.natAbs : ℝ) ≤ (H₂ : ℝ) := by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh1).2; exact_mod_cast (by omega : p.1.2.natAbs ≤ H₂)
    have hh2_le : (p.2.2.natAbs : ℝ) ≤ (H₂ : ℝ) := by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh2).2; exact_mod_cast (by omega : p.2.2.natAbs ≤ H₂)
    have hu1_le : (u₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hr₁_le
    have hu2_le : (u₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hr₂_le
    have hu1'_le : (u₁' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hr₁'_le
    have hu2'_le : (u₂' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hr₂'_le
    have habs : (Δ₀.natAbs : ℝ) = |(Δ₀ : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [habs]; dsimp only [Δ₀]; push_cast
    have h1 : |(p.1.2 : ℝ) * ((u₁' : ℝ) * (u₂' : ℝ)) - (p.2.2 : ℝ) * ((u₁ : ℝ) * (u₂ : ℝ))| ≤
        |(p.1.2 : ℝ)| * ((u₁' : ℝ) * (u₂' : ℝ)) + |(p.2.2 : ℝ)| * ((u₁ : ℝ) * (u₂ : ℝ)) := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact le_rfl
    have ha1 : |(p.1.2 : ℝ)| = (p.1.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have ha2 : |(p.2.2 : ℝ)| = (p.2.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [ha1, ha2] at h1
    have hp12' : (u₁' : ℝ) * (u₂' : ℝ) ≤ 4 * R ^ 2 := by
      have := mul_le_mul hu1'_le hu2'_le (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
    have hp12 : (u₁ : ℝ) * (u₂ : ℝ) ≤ 4 * R ^ 2 := by
      have := mul_le_mul hu1_le hu2_le (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
    have hm1 := mul_le_mul hh1_le hp12' (by positivity) (Nat.cast_nonneg _)
    have hm2 := mul_le_mul hh2_le hp12 (by positivity) (Nat.cast_nonneg _)
    linarith only [h1, hm1, hm2]
  have hΔ₀_div : (Δ₀.natAbs.divisors.card : ℝ) ≤ T_div :=
    hT Δ₀.natAbs hΔ₀_pos (hΔ₀_le.trans (le_max_right _ _))
  have hM₂_eq : (M₂ : ℝ) * (g₂ : ℝ) = (p.1.1.2 : ℝ) * (p.2.1.2 : ℝ) := by
    dsimp only [M₂]; rw [hr2_eq, hr2'_eq]; push_cast; ring
  have hM₂_le_g : (M₂ : ℝ) * (g₂ : ℝ) ≤ 4 * R ^ 2 := by
    rw [hM₂_eq]
    have := mul_le_mul hr₂_le hr₂'_le (Nat.cast_nonneg _) (by positivity)
    linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
  have hM₂_ge_g : R ^ 2 ≤ (M₂ : ℝ) * (g₂ : ℝ) := by
    rw [hM₂_eq, sq]; exact (mul_lt_mul'' hr₂_gt hr₂'_gt hR_pos.le hR_pos.le).le
  have hM₂_div : (M₂.divisors.card : ℝ) ≤ T_div := by
    have hM₂_le : (M₂ : ℝ) ≤ 4 * R ^ 2 := by
      have hg2_ge1 : (1 : ℝ) ≤ (g₂ : ℝ) := by exact_mod_cast hg₂1
      nlinarith only [hM₂_le_g, hg2_ge1, show (0 : ℝ) ≤ (M₂ : ℝ) by positivity]
    exact hT M₂ hM₂1 (hM₂_le.trans (le_trans (by nlinarith only [hH₂_ge1, hR_pos]) (le_max_right _ _)))
  have hsum_nn : 0 ≤ 9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
      3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
      9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
      4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2 := by
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := ha_pos.le
    have hrtQ_nn : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
    have hrtA_nn : 0 ≤ Real.sqrt (a.natAbs : ℝ) := Real.sqrt_nonneg _
    have hN_nn : 0 ≤ N := hN_pos.le
    have hR_nn : 0 ≤ R := hR_pos.le
    have hQ_nn : 0 ≤ Q := hQ_pos.le
    have t1 : 0 ≤ 9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_nn) hrtQ_nn) (sq_nonneg R)
    have t2 : 0 ≤ 3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_nn) (div_nonneg hN_nn hrtQ_nn)) (Nat.cast_nonneg _)
    have t3 : 0 ≤ 9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha_nn hrtA_nn))
        (div_nonneg hN_nn (mul_nonneg hrtQ_nn hR_nn))) (sq_nonneg _)
    have t4 : 0 ≤ 4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (div_nonneg (sq_nonneg N) (mul_nonneg (sq_nonneg Q) (pow_nonneg hR_nn 4)))) (sq_nonneg _)) (sq_nonneg _)
    linarith only [t1, t2, t3, t4]
  have hfac_nn : 0 ≤ (C_dw * T_div ^ 2) * H_g *
      (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
       3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
       9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
       4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCdw.le (sq_nonneg T_div)) (by linarith only [hHg_ge1])) hsum_nn
  have hper_q : ∀ q ∈ Qset,
      (if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      (C_dw * T_div ^ 2) * (Nat.gcd Δ₀.natAbs q : ℝ) * H_g *
        (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by
    intro q hq
    by_cases hcq : Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q
    · rw [ite_eq_left hcq]
      have hq_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have hq1 : 1 ≤ q := hq_I.1
      have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
      have hq_le : (q : ℝ) ≤ 5 * Q := (Nat.cast_le.mpr hq_I.2).trans (by push_cast; exact hQmax)
      exact zhang_exp1_offdiag_per_pq ha hCdw hdouble hQ hR hN hT hNcut_ge hr₁1 hr₂1 hr₁'1 hr₂'1
        hr₁_gt hr₁'_gt hr₁_le hr₁'_le hcop12_1 hcop12_2 hM₂_le_g hM₂_ge_g hM₂_div hq1 hq_gt hq_le hcq
    · rw [ite_eq_right hcq]
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.gcd Δ₀.natAbs q)) hfac_nn
      linarith only [hnn]
  have hq_gcd_sum : (∑ q ∈ Qset, (Nat.gcd Δ₀.natAbs q : ℝ)) ≤ 5 * Q * T_div := by
    have hsub : Qset ⊆ Finset.Icc 1 (⌊3 * Q⌋₊ + 1) := Finset.filter_subset _ _
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans ?_
    refine (h5PropZhangExp_sum_gcd_Icc_le hΔ₀_pos (⌊3 * Q⌋₊ + 1)).trans ?_
    have hQcast : ((⌊3 * Q⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Q := by push_cast; exact hQmax
    exact mul_le_mul hQcast hΔ₀_div (Nat.cast_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hper_q).trans ?_
  have hpull : (∑ q ∈ Qset, (C_dw * T_div ^ 2) * (Nat.gcd Δ₀.natAbs q : ℝ) * H_g *
        (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) =
      (∑ q ∈ Qset, (Nat.gcd Δ₀.natAbs q : ℝ)) *
        ((C_dw * T_div ^ 2) * H_g *
          (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
           3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
           9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
           4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _; ring
  rw [hpull]
  refine (mul_le_mul_of_nonneg_right hq_gcd_sum hfac_nn).trans_eq ?_
  have hQ_div_rtQ : Q * (N / Real.sqrt Q) = Real.sqrt Q * N := by
    calc Q * (N / Real.sqrt Q) = (Real.sqrt Q * Real.sqrt Q) * (N / Real.sqrt Q) := by rw [Real.mul_self_sqrt hQ_pos.le]
      _ = Real.sqrt Q * N := by field_simp [(Real.sqrt_pos.mpr hQ_pos).ne']
  have hQ_div_rtQR : Q * (N / (Real.sqrt Q * R)) = Real.sqrt Q * (N / R) := by
    calc Q * (N / (Real.sqrt Q * R)) = (Real.sqrt Q * Real.sqrt Q) * (N / (Real.sqrt Q * R)) := by rw [Real.mul_self_sqrt hQ_pos.le]
      _ = Real.sqrt Q * (N / R) := by field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', hR_pos.ne']
  have hQ_div_Q2 : Q * (N ^ 2 / (Q ^ 2 * R ^ 4)) = N ^ 2 / (Q * R ^ 4) := by
    field_simp [hQ_pos.ne', hR_pos.ne']
  have halg : (5 * Q * T_div) * ((C_dw * T_div ^ 2) * H_g *
        (9 * (a.natAbs : ℝ) * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * (N / Real.sqrt Q) * (g₁ : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (N / (Real.sqrt Q * R)) * (g₂ : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q ^ 2 * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) =
      (5 * C_dw * T_div ^ 3) * H_g *
        (9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (g₁ : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (g₂ : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by
    calc _ = (5 * C_dw * T_div ^ 3) * H_g *
          (9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2 +
           3 * (a.natAbs : ℝ) * (Q * (N / Real.sqrt Q)) * (g₁ : ℝ) +
           9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * (Q * (N / (Real.sqrt Q * R))) * (g₂ : ℝ) ^ 2 +
           4 * (a.natAbs : ℝ) ^ 2 * (Q * (N ^ 2 / (Q ^ 2 * R ^ 4))) * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2) := by ring
      _ = _ := by rw [hQ_div_rtQ, hQ_div_rtQR, hQ_div_Q2]; ring
  rw [halg]
  dsimp only [H_g, g₁, g₂, u₁, u₂, u₁', u₂']
  ring

private lemma zhang_exp1_offdiag_bound {a : ℤ} (ha : a ≠ 0)
    {Q R N C_dw T_div : ℝ} {H₂ : ℕ}
    (hCdw : 0 < C_dw)
    (hdouble : ∀ (q M₁ M₂ : ℕ) [NeZero q] [NeZero M₁] [NeZero M₂],
      q ∣ M₁ → Nat.Coprime q M₂ → ∀ (b₁ b₂ : ℤ) (N0 : ℝ), 0 < N0 →
      ∀ (N_cut : ℕ), 3 * N0 ≤ (N_cut : ℝ) →
        ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N0) *
              SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
              SwitchSqrt.bumpC ((n₂ : ℝ) / N0) *
                SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤
          C_dw * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
            (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
             (N0 / ((q * M₂ : ℕ) : ℝ)) * (N0 / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N) (hH₂ : 1 ≤ H₂) (hT1 : 1 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (8 * (H₂ : ℝ) * R ^ 2) → (m.divisors.card : ℝ) ≤ T_div) :
    let Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
    let Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
    let Tset := ((Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)) ×ˢ Hset
    let N_cut : ℕ := ⌊3 * N⌋₊ + 1
    let Oset := (Tset ×ˢ Tset).filter
      (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) ≠ p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))
    (∑ p ∈ Oset, ∑ q ∈ Qset,
        if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      C_dw * T_div ^ 5 *
        (2880 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 6 * (H₂ : ℝ) ^ 2 +
         960 * (a.natAbs : ℝ) * Real.sqrt Q * N * R ^ 4 * (1 + Real.log (2 * R)) * (H₂ : ℝ) ^ 2 +
         (2880 * 8 : ℝ) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * N * R ^ 4 * (H₂ : ℝ) ^ 2 +
         (80 * 1024 : ℝ) * (a.natAbs : ℝ) ^ 2 * (N ^ 2 * R ^ 2 * (H₂ : ℝ) ^ 2 / Q)) := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hT_pos : 0 < T_div := by linarith only [hT1]
  have hH₂_ge1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set Tset := ((Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)) ×ˢ Hset
  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  set Oset := (Tset ×ˢ Tset).filter
    (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) ≠ p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))
  have hpt_p : ∀ p ∈ Oset,
      (∑ q ∈ Qset, if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0) ≤
      (5 * C_dw * T_div ^ 3) *
        (Nat.gcd p.1.2.natAbs ((p.1.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
        (Nat.gcd p.2.2.natAbs ((p.2.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
        (9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2 +
         3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (Nat.gcd p.1.1.1 p.2.1.1 : ℝ) +
         9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (Nat.gcd p.1.1.2 p.2.1.2 : ℝ) ^ 2 +
         4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) *
           (Nat.gcd p.1.1.1 p.2.1.1 : ℝ) ^ 2 * (Nat.gcd p.1.1.2 p.2.1.2 : ℝ) ^ 2) :=
    fun _ hp => zhang_exp1_offdiag_per_p ha hCdw hdouble hQ hR hN hH₂ hT hp

  have hsub_O : Oset ⊆ (((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset) ×ˢ ((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hrr1, hh1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hrr2, hh2⟩ := Finset.mem_product.mp hp2
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrr1).1
    obtain ⟨hr1', hr2'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrr2).1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1).1, (Finset.mem_filter.mp hr2).1⟩, hh1⟩,
       Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1').1, (Finset.mem_filter.mp hr2').1⟩, hh2⟩⟩
  refine (Finset.sum_le_sum hpt_p).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_O fun _ _ _ => by positivity).trans ?_

  have hsum_hh : ∀ r₁ ∈ dyadicIoc R, ∀ r₂ ∈ dyadicIoc R, ∀ r₁' ∈ dyadicIoc R, ∀ r₂' ∈ dyadicIoc R,
      (∑ h ∈ Hset, ∑ h' ∈ Hset,
        (Nat.gcd h.natAbs ((r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂')) : ℝ) *
        (Nat.gcd h'.natAbs ((r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂')) : ℝ)) ≤
      4 * (H₂ : ℝ) ^ 2 * T_div ^ 2 := by
    intro r₁ hr₁ r₂ hr₂ r₁' hr₁' r₂' hr₂'
    have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
    have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂).1; omega
    have hr₁'1 : 1 ≤ r₁' := by have := (Finset.mem_Ioc.mp hr₁').1; omega
    have hr₂'1 : 1 ≤ r₂' := by have := (Finset.mem_Ioc.mp hr₂').1; omega
    have hr₁_le : (r₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁).2).trans (Nat.floor_le (by positivity))
    have hr₂_le : (r₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂).2).trans (Nat.floor_le (by positivity))
    have hr₁'_le : (r₁' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁').2).trans (Nat.floor_le (by positivity))
    have hr₂'_le : (r₂' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂').2).trans (Nat.floor_le (by positivity))
    have hu1 : 1 ≤ r₁ / Nat.gcd r₁ r₁' := by
      have hm := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')).symm
      by_contra h0; push Not at h0; have hz : r₁ / Nat.gcd r₁ r₁' = 0 := Nat.lt_one_iff.mp h0; rw [hz, mul_zero] at hm; omega
    have hu2 : 1 ≤ r₂ / Nat.gcd r₂ r₂' := by
      have hm := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ r₂')).symm
      by_contra h0; push Not at h0; have hz : r₂ / Nat.gcd r₂ r₂' = 0 := Nat.lt_one_iff.mp h0; rw [hz, mul_zero] at hm; omega
    have hu1' : 1 ≤ r₁' / Nat.gcd r₁ r₁' := by
      have hm := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')).symm
      by_contra h0; push Not at h0; have hz : r₁' / Nat.gcd r₁ r₁' = 0 := Nat.lt_one_iff.mp h0; rw [hz, mul_zero] at hm; omega
    have hu2' : 1 ≤ r₂' / Nat.gcd r₂ r₂' := by
      have hm := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₂ r₂')).symm
      by_contra h0; push Not at h0; have hz : r₂' / Nat.gcd r₂ r₂' = 0 := Nat.lt_one_iff.mp h0; rw [hz, mul_zero] at hm; omega
    have h12_pos : 1 ≤ (r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂') := Nat.mul_pos hu1 hu2
    have h12'_pos : 1 ≤ (r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂') := Nat.mul_pos hu1' hu2'
    have h12_le : (((r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂') : ℕ) : ℝ) ≤ 8 * (H₂ : ℝ) * R ^ 2 := by
      push_cast
      have h1_le : ((r₁ / Nat.gcd r₁ r₁' : ℕ) : ℝ) ≤ 2 * R :=
        (Nat.cast_le (α := ℝ).mpr (Nat.div_le_self r₁ (Nat.gcd r₁ r₁'))).trans hr₁_le
      have h2_le : ((r₂ / Nat.gcd r₂ r₂' : ℕ) : ℝ) ≤ 2 * R :=
        (Nat.cast_le (α := ℝ).mpr (Nat.div_le_self r₂ (Nat.gcd r₂ r₂'))).trans hr₂_le
      have hm := mul_le_mul h1_le h2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith only [hm, hH₂_ge1, hR_pos]
    have h12'_le : (((r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂') : ℕ) : ℝ) ≤ 8 * (H₂ : ℝ) * R ^ 2 := by
      push_cast
      have h1_le : ((r₁' / Nat.gcd r₁ r₁' : ℕ) : ℝ) ≤ 2 * R :=
        (Nat.cast_le (α := ℝ).mpr (Nat.div_le_self r₁' (Nat.gcd r₁ r₁'))).trans hr₁'_le
      have h2_le : ((r₂' / Nat.gcd r₂ r₂' : ℕ) : ℝ) ≤ 2 * R :=
        (Nat.cast_le (α := ℝ).mpr (Nat.div_le_self r₂' (Nat.gcd r₂ r₂'))).trans hr₂'_le
      have hm := mul_le_mul h1_le h2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith only [hm, hH₂_ge1, hR_pos]
    have hd1 := hT _ h12_pos (h12_le.trans (le_max_right _ _))
    have hd2 := hT _ h12'_pos (h12'_le.trans (le_max_right _ _))
    have hs1 : (∑ h ∈ Hset, (Nat.gcd h.natAbs ((r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂')) : ℝ)) ≤ 2 * (H₂ : ℝ) * T_div :=
      (h5PropZhangExp_sum_gcd_Icc_int_le h12_pos H₂).trans (mul_le_mul_of_nonneg_left hd1 (by positivity))
    have hs2 : (∑ h' ∈ Hset, (Nat.gcd h'.natAbs ((r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂')) : ℝ)) ≤ 2 * (H₂ : ℝ) * T_div :=
      (h5PropZhangExp_sum_gcd_Icc_int_le h12'_pos H₂).trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
    have hfac : (∑ h ∈ Hset, ∑ h' ∈ Hset,
          (Nat.gcd h.natAbs ((r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂')) : ℝ) *
          (Nat.gcd h'.natAbs ((r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂')) : ℝ)) =
        (∑ h ∈ Hset, (Nat.gcd h.natAbs ((r₁ / Nat.gcd r₁ r₁') * (r₂ / Nat.gcd r₂ r₂')) : ℝ)) *
        (∑ h' ∈ Hset, (Nat.gcd h'.natAbs ((r₁' / Nat.gcd r₁ r₁') * (r₂' / Nat.gcd r₂ r₂')) : ℝ)) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h _; rw [Finset.mul_sum]
    rw [hfac]
    exact (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

  let W (r₁ r₂ r₁' r₂' : ℕ) : ℝ :=
    9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2 +
    3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (Nat.gcd r₁ r₁' : ℝ) +
    9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (Nat.gcd r₂ r₂' : ℝ) ^ 2 +
    4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) * (Nat.gcd r₁ r₁' : ℝ) ^ 2 * (Nat.gcd r₂ r₂' : ℝ) ^ 2
  have hfold :
      (∑ p ∈ (((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset) ×ˢ ((dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset)),
        (5 * C_dw * T_div ^ 3) *
          (Nat.gcd p.1.2.natAbs ((p.1.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.1.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
          (Nat.gcd p.2.2.natAbs ((p.2.1.1 / Nat.gcd p.1.1.1 p.2.1.1) * (p.2.1.2 / Nat.gcd p.1.1.2 p.2.1.2)) : ℝ) *
          W p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2) ≤
      (20 * C_dw * T_div ^ 5 * (H₂ : ℝ) ^ 2) *
        ∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, W r₁ r₂ r₁' r₂' := by
    rw [Finset.sum_product]
    have hre1 : ∀ x ∈ (dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset,
        (∑ y ∈ (dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset,
          (5 * C_dw * T_div ^ 3) *
            (Nat.gcd x.2.natAbs ((x.1.1 / Nat.gcd x.1.1 y.1.1) * (x.1.2 / Nat.gcd x.1.2 y.1.2)) : ℝ) *
            (Nat.gcd y.2.natAbs ((y.1.1 / Nat.gcd x.1.1 y.1.1) * (y.1.2 / Nat.gcd x.1.2 y.1.2)) : ℝ) *
            W x.1.1 x.1.2 y.1.1 y.1.2) =
        ∑ rr' ∈ dyadicIoc R ×ˢ dyadicIoc R, ∑ h' ∈ Hset,
          (5 * C_dw * T_div ^ 3) *
            (Nat.gcd x.2.natAbs ((x.1.1 / Nat.gcd x.1.1 rr'.1) * (x.1.2 / Nat.gcd x.1.2 rr'.2)) : ℝ) *
            (Nat.gcd h'.natAbs ((rr'.1 / Nat.gcd x.1.1 rr'.1) * (rr'.2 / Nat.gcd x.1.2 rr'.2)) : ℝ) *
            W x.1.1 x.1.2 rr'.1 rr'.2 := fun _ _ => Finset.sum_product _ _ _
    rw [Finset.sum_congr rfl hre1, Finset.sum_product]
    have hstep : (∑ rr ∈ dyadicIoc R ×ˢ dyadicIoc R, ∑ h ∈ Hset, ∑ rr' ∈ dyadicIoc R ×ˢ dyadicIoc R, ∑ h' ∈ Hset,
          (5 * C_dw * T_div ^ 3) *
            (Nat.gcd h.natAbs ((rr.1 / Nat.gcd rr.1 rr'.1) * (rr.2 / Nat.gcd rr.2 rr'.2)) : ℝ) *
            (Nat.gcd h'.natAbs ((rr'.1 / Nat.gcd rr.1 rr'.1) * (rr'.2 / Nat.gcd rr.2 rr'.2)) : ℝ) *
            W rr.1 rr.2 rr'.1 rr'.2) ≤
        (20 * C_dw * T_div ^ 5 * (H₂ : ℝ) ^ 2) *
          ∑ rr ∈ dyadicIoc R ×ˢ dyadicIoc R, ∑ rr' ∈ dyadicIoc R ×ˢ dyadicIoc R, W rr.1 rr.2 rr'.1 rr'.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun rr hrr => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun rr' hrr' => ?_
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hrr
      obtain ⟨hr1', hr2'⟩ := Finset.mem_product.mp hrr'
      have hpull : (∑ h ∈ Hset, ∑ h' ∈ Hset,
            (5 * C_dw * T_div ^ 3) *
              (Nat.gcd h.natAbs ((rr.1 / Nat.gcd rr.1 rr'.1) * (rr.2 / Nat.gcd rr.2 rr'.2)) : ℝ) *
              (Nat.gcd h'.natAbs ((rr'.1 / Nat.gcd rr.1 rr'.1) * (rr'.2 / Nat.gcd rr.2 rr'.2)) : ℝ) *
              W rr.1 rr.2 rr'.1 rr'.2) =
          (5 * C_dw * T_div ^ 3) * W rr.1 rr.2 rr'.1 rr'.2 *
            (∑ h ∈ Hset, ∑ h' ∈ Hset,
              (Nat.gcd h.natAbs ((rr.1 / Nat.gcd rr.1 rr'.1) * (rr.2 / Nat.gcd rr.2 rr'.2)) : ℝ) *
              (Nat.gcd h'.natAbs ((rr'.1 / Nat.gcd rr.1 rr'.1) * (rr'.2 / Nat.gcd rr.2 rr'.2)) : ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h' _; ring
      rw [hpull]
      have hW_nn : 0 ≤ W rr.1 rr.2 rr'.1 rr'.2 := by dsimp only [W]; positivity
      exact (mul_le_mul_of_nonneg_left (hsum_hh rr.1 hr1 rr.2 hr2 rr'.1 hr1' rr'.2 hr2') (by positivity)).trans_eq (by ring)
    refine hstep.trans_eq ?_
    apply congrArg ((20 * C_dw * T_div ^ 5 * (H₂ : ℝ) ^ 2) * ·)
    rw [Finset.sum_product]
    have hre2 : ∀ r₁ ∈ dyadicIoc R,
        (∑ r₂ ∈ dyadicIoc R, ∑ rr' ∈ dyadicIoc R ×ˢ dyadicIoc R, W r₁ r₂ rr'.1 rr'.2) =
        ∑ r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, W r₁ r₂ r₁' r₂' := by
      intro r₁ _
      have h1 : ∀ r₂ ∈ dyadicIoc R,
          (∑ rr' ∈ dyadicIoc R ×ˢ dyadicIoc R, W r₁ r₂ rr'.1 rr'.2) =
          ∑ r₁' ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, W r₁ r₂ r₁' r₂' := fun _ _ => Finset.sum_product _ _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl hre2
  refine hfold.trans ?_
  have hR_card : ((dyadicIoc R).card : ℝ) ≤ 2 * R := by
    unfold dyadicIoc; rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hS1 : (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, (1 : ℝ)) ≤ 4 * R ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (mul_le_mul hR_card hR_card (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hSg := h5PropZhangExp_sum_gcd_pairs_dyadic_le hR
  have hSsq := h5PropZhangExp_sum_gcd_sq_pairs_dyadic_le hR

  have hW_sum : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, W r₁ r₂ r₁' r₂') ≤
      144 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 6 +
      48 * (a.natAbs : ℝ) * Real.sqrt Q * N * R ^ 4 * (1 + Real.log (2 * R)) +
      1152 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * N * R ^ 4 +
      (4 * 1024 : ℝ) * (a.natAbs : ℝ) ^ 2 * (N ^ 2 * R ^ 2 / Q) := by
    dsimp only [W]
    simp_rw [Finset.sum_add_distrib]
    have hsA : (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, ∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R,
          9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2) ≤
        144 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 6 := by
      have hfac : (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, ∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R,
            9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2) =
          (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, (1 : ℝ)) *
          (∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R, (1 : ℝ)) *
          (9 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      rw [hfac]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hS1 hS1 (by positivity) (by positivity)) (by positivity)).trans_eq (by ring)
    have hsB : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R,
          3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (Nat.gcd r₁ r₁' : ℝ)) ≤
        48 * (a.natAbs : ℝ) * Real.sqrt Q * N * R ^ 4 * (1 + Real.log (2 * R)) := by
      have hfac : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R,
            3 * (a.natAbs : ℝ) * Real.sqrt Q * N * (Nat.gcd r₁ r₁' : ℝ)) =
          (3 * (a.natAbs : ℝ) * Real.sqrt Q * N) *
          (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, (Nat.gcd r₁ r₁' : ℝ)) *
          (∑ _r₂ ∈ dyadicIoc R, ∑ _r₂' ∈ dyadicIoc R, (1 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r₁ _; apply Finset.sum_congr rfl; intro r₁' _; ring
      rw [hfac]
      have hlog_nn : 0 ≤ 1 + Real.log (2 * R) := by
        have : (1 : ℝ) ≤ 2 * R := by linarith only [hR]
        linarith only [Real.log_nonneg this]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hSg (by positivity)) hS1 (by positivity) (by positivity)).trans_eq (by ring)
    have hsC : (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R,
          9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (Nat.gcd r₂ r₂' : ℝ) ^ 2) ≤
        1152 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * N * R ^ 4 := by
      have hfac : (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R,
            9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R) * (Nat.gcd r₂ r₂' : ℝ) ^ 2) =
          (9 * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * (N / R)) *
          (∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, (1 : ℝ)) *
          (∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, (Nat.gcd r₂ r₂' : ℝ) ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r₂ _; apply Finset.sum_congr rfl; intro r₂' _; ring
      rw [hfac]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by positivity)) hSsq (by positivity) (by positivity)).trans_eq ?_
      field_simp [hR_pos.ne']; ring
    have hsD : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R,
          4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) * (Nat.gcd r₁ r₁' : ℝ) ^ 2 * (Nat.gcd r₂ r₂' : ℝ) ^ 2) ≤
        (4 * 1024 : ℝ) * (a.natAbs : ℝ) ^ 2 * (N ^ 2 * R ^ 2 / Q) := by
      have hfac : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R,
            4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4)) * (Nat.gcd r₁ r₁' : ℝ) ^ 2 * (Nat.gcd r₂ r₂' : ℝ) ^ 2) =
          (4 * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / (Q * R ^ 4))) *
          (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, (Nat.gcd r₁ r₁' : ℝ) ^ 2) *
          (∑ r₂ ∈ dyadicIoc R, ∑ r₂' ∈ dyadicIoc R, (Nat.gcd r₂ r₂' : ℝ) ^ 2) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r₁ _; apply Finset.sum_congr rfl; intro r₁' _
        apply Finset.sum_congr rfl; intro r₂ _; apply Finset.sum_congr rfl; intro r₂' _; ring
      rw [hfac]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hSsq (by positivity)) hSsq (by positivity) (by positivity)).trans_eq ?_
      field_simp [hQ_pos.ne', hR_pos.ne']; ring
    exact add_le_add (add_le_add (add_le_add hsA hsB) hsC) hsD
  refine (mul_le_mul_of_nonneg_left hW_sum (by positivity)).trans_eq ?_
  ring

private lemma zhang_exp1_combine {η C_dw K_τ x Q R N S : ℝ} {a : ℤ} {H₂ : ℕ}
    (hη : 0 < η) (hCdw : 0 < C_dw) (hKτ1 : 1 ≤ K_τ) (ha : a ≠ 0)
    (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N)
    (hRx : R ≤ x) (hH₂ : 1 ≤ H₂)
    (hsq_sum : S ≤
      (16 / (Q ^ 2 * R ^ 4)) *
        (2720 * N ^ 2 * (H₂ : ℝ) * R ^ 2 * (K_τ * x ^ (η / 6)) ^ 4 +
         (K_τ * x ^ (η / 6)) ^ 5 * C_dw * (H₂ : ℝ) ^ 2 *
           (2880 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 6 +
            960 * (a.natAbs : ℝ) * Real.sqrt Q * N * R ^ 4 * (1 + Real.log (2 * R)) +
            (2880 * 8) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * N * R ^ 4 +
            (80 * 1024) * (a.natAbs : ℝ) ^ 2 * (N ^ 2 / Q) * R ^ 2))) :
    let K_log : ℝ := 1 + (2 : ℝ) ^ η / η
    let C_base : ℝ := Real.sqrt (640 * 2720) + Real.sqrt (640 * 2880 * C_dw) +
      Real.sqrt (640 * 960 * C_dw) + Real.sqrt (640 * (2880 * 8) * C_dw) +
      Real.sqrt (640 * (80 * 1024) * C_dw)
    Real.sqrt ((40 * N ^ 2) * S) ≤
      (C_base * K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        (Real.sqrt (H₂ : ℝ) / R +
         Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
         Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N +
         (H₂ : ℝ) / (Real.sqrt Q * R)) := by
  dsimp only
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
  have hH₂_pos : (0 : ℝ) < (H₂ : ℝ) := by exact_mod_cast hH₂
  set T_div : ℝ := K_τ * x ^ (η / 6)
  have hT1 : 1 ≤ T_div := by
    have hx_pow : 1 ≤ x ^ (η / 6) := Real.one_le_rpow hx1 (by positivity)
    dsimp only [T_div]; nlinarith only [hKτ1, hx_pow]
  set K_log : ℝ := 1 + (2 : ℝ) ^ η / η
  have hKlog1 : 1 ≤ K_log := by
    have : 0 ≤ (2 : ℝ) ^ η / η := by positivity
    dsimp only [K_log]; linarith only [this]
  set C_base : ℝ := Real.sqrt (640 * 2720) + Real.sqrt (640 * 2880 * C_dw) +
    Real.sqrt (640 * 960 * C_dw) + Real.sqrt (640 * (2880 * 8) * C_dw) +
    Real.sqrt (640 * (80 * 1024) * C_dw)
  have hprod_le : (40 * N ^ 2) * S ≤
      (640 * 2720) * T_div ^ 4 * (N ^ 2 / Q) ^ 2 * ((H₂ : ℝ) / R ^ 2) +
      (640 * 2880 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * (Q ^ ((3 : ℝ) / 2) * R ^ 2 * (H₂ : ℝ) ^ 2 / N ^ 2) +
      (640 * 960 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (1 + Real.log (2 * R)) * (N ^ 2 / Q) ^ 2 * (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N) +
      (640 * (2880 * 8) * C_dw) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N) +
      (640 * (80 * 1024) * C_dw) * (a.natAbs : ℝ) ^ 2 * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * ((H₂ : ℝ) ^ 2 / (Q * R ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left hsq_sum (by positivity)).trans_eq ?_
    have hQ32 : Q ^ ((3 : ℝ) / 2) = Q * Real.sqrt Q := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hQ_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hQ32]
    field_simp [hQ_pos.ne', hR_pos.ne', hN_pos.ne']
    ring
  have hlog_le : 1 + Real.log (2 * R) ≤ K_log * x ^ η := by
    have h2R_pos : 0 < 2 * R := by positivity
    have h2R_le : 2 * R ≤ 2 * x := by linarith only [hRx]
    have hl1 : Real.log (2 * R) ≤ (2 * R) ^ η / η := by
      have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2R_pos η)
      rw [Real.log_rpow h2R_pos] at h0
      rw [le_div_iff₀ hη]; linarith only [h0]
    have hpow : (2 * R) ^ η ≤ (2 : ℝ) ^ η * x ^ η := by
      rw [← Real.mul_rpow (by norm_num) hx_pos.le]
      exact Real.rpow_le_rpow h2R_pos.le h2R_le hη.le
    have h1x : (1 : ℝ) ≤ 1 * x ^ η := by rw [one_mul]; exact Real.one_le_rpow hx1 hη.le
    have h2 : Real.log (2 * R) ≤ ((2 : ℝ) ^ η / η) * x ^ η := by
      calc Real.log (2 * R) ≤ (2 * R) ^ η / η := hl1
        _ ≤ ((2 : ℝ) ^ η * x ^ η) / η := div_le_div_of_nonneg_right hpow hη.le
        _ = ((2 : ℝ) ^ η / η) * x ^ η := by ring
    dsimp only [K_log]; linarith only [h1x, h2]
  have hT5_le : Real.sqrt (T_div ^ 5) ≤ K_τ ^ 3 * x ^ (η / 2) := by
    have h1 : T_div ^ 5 ≤ T_div ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
    have h2 : T_div ^ 6 = (K_τ ^ 3 * x ^ (η / 2)) ^ 2 := by
      dsimp only [T_div]
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (x ^ (η / 6)) 6, ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_natCast (x ^ (η / 2)) 2, ← Real.rpow_mul hx_pos.le]
      have e1 : η / 6 * ((6 : ℕ) : ℝ) = η / 2 * ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [e1]
    exact (Real.sqrt_le_sqrt (h1.trans_eq h2)).trans_eq (Real.sqrt_sq (by positivity))
  have hT4_le : Real.sqrt (T_div ^ 4) ≤ K_τ ^ 3 * x ^ η := by
    have h1 : T_div ^ 4 ≤ T_div ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
    have h2 : x ^ (η / 2) ≤ x ^ η := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
    exact (Real.sqrt_le_sqrt h1).trans (hT5_le.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hT5_x : Real.sqrt (T_div ^ 5) ≤ K_τ ^ 3 * x ^ η := by
    have h2 : x ^ (η / 2) ≤ x ^ η := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
    exact hT5_le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hT5_log : Real.sqrt (T_div ^ 5) * Real.sqrt (1 + Real.log (2 * R)) ≤ K_τ ^ 3 * Real.sqrt K_log * x ^ η := by
    have h1 : Real.sqrt (1 + Real.log (2 * R)) ≤ Real.sqrt K_log * x ^ (η / 2) := by
      refine (Real.sqrt_le_sqrt hlog_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ η), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    have h2 := mul_le_mul hT5_le h1 (Real.sqrt_nonneg _) (by positivity)
    refine h2.trans_eq ?_
    calc K_τ ^ 3 * x ^ (η / 2) * (Real.sqrt K_log * x ^ (η / 2))
        = K_τ ^ 3 * Real.sqrt K_log * (x ^ (η / 2) * x ^ (η / 2)) := by ring
      _ = K_τ ^ 3 * Real.sqrt K_log * x ^ η := by rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hrtKlog1 : 1 ≤ Real.sqrt K_log := by
    have := Real.sqrt_le_sqrt hKlog1; rwa [Real.sqrt_one] at this
  have ha_pow : ∀ p : ℝ, p ≤ 1 + η → (a.natAbs : ℝ) ^ p ≤ (a.natAbs : ℝ) ^ (1 + η) := fun p hp =>
    Real.rpow_le_rpow_of_exponent_le ha1 hp
  have h1_a : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := Real.one_le_rpow ha1 (by positivity)
  have hsq_a : Real.sqrt (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    rw [Real.sqrt_eq_rpow]; exact ha_pow _ (by linarith only [hη])
  have h34_a : Real.sqrt ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    rw [Real.sqrt_mul ha_pos.le, Real.sqrt_eq_rpow (a.natAbs : ℝ), Real.sqrt_eq_rpow ((a.natAbs : ℝ) ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos]
    exact ha_pow _ (by linarith only [hη])
  have hlin_a : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    conv_lhs => rw [← Real.rpow_one (a.natAbs : ℝ)]
    exact ha_pow _ (by linarith only [hη])
  have hQ34 : Real.sqrt (Q ^ ((3 : ℝ) / 2)) = Q ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow (Q ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hQ_pos.le]; congr 1; norm_num
  have hQ14 : Real.sqrt (Real.sqrt Q) = Q ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow Q, Real.sqrt_eq_rpow (Q ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hQ_pos.le]; congr 1; norm_num
  have hlog_nn : 0 ≤ 1 + Real.log (2 * R) := by
    have : (1 : ℝ) ≤ 2 * R := by linarith only [hR]
    linarith only [Real.log_nonneg this]
  have hsplit : Real.sqrt ((40 * N ^ 2) * S) ≤
      Real.sqrt ((640 * 2720) * T_div ^ 4 * (N ^ 2 / Q) ^ 2 * ((H₂ : ℝ) / R ^ 2)) +
      Real.sqrt ((640 * 2880 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * (Q ^ ((3 : ℝ) / 2) * R ^ 2 * (H₂ : ℝ) ^ 2 / N ^ 2)) +
      Real.sqrt ((640 * 960 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (1 + Real.log (2 * R)) * (N ^ 2 / Q) ^ 2 * (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N)) +
      Real.sqrt ((640 * (2880 * 8) * C_dw) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N)) +
      Real.sqrt ((640 * (80 * 1024) * C_dw) * (a.natAbs : ℝ) ^ 2 * T_div ^ 5 * (N ^ 2 / Q) ^ 2 * ((H₂ : ℝ) ^ 2 / (Q * R ^ 2))) := by
    refine (Real.sqrt_le_sqrt hprod_le).trans ?_
    exact h5PropZhangExp_sqrt_add5_le (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  have ht1 : Real.sqrt ((640 * 2720) * T_div ^ 4 * (N ^ 2 / Q) ^ 2 * ((H₂ : ℝ) / R ^ 2)) ≤
      Real.sqrt (640 * 2720) * (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        (Real.sqrt (H₂ : ℝ) / R) := by
    have hinner : Real.sqrt ((H₂ : ℝ) / R ^ 2) = Real.sqrt (H₂ : ℝ) / R := by
      rw [Real.sqrt_div (Nat.cast_nonneg H₂), Real.sqrt_sq hR_pos.le]
    rw [h5PropZhangExp_sqrt_mul4 (by positivity) (by positivity) (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N ^ 2 / Q), hinner]
    have hK : Real.sqrt (T_div ^ 4) ≤ (K_τ ^ 3 * Real.sqrt K_log) * x ^ η :=
      hT4_le.trans (by have := mul_le_mul_of_nonneg_left hrtKlog1 (by positivity : (0 : ℝ) ≤ K_τ ^ 3 * x ^ η); linarith only [this])
    have h0 := mul_le_mul h1_a hK (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (640 * 2720 : ℝ))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (N ^ 2 / Q) * (Real.sqrt (H₂ : ℝ) / R))
    linarith only [h2]
  have ht2 : Real.sqrt ((640 * 2880 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 *
        (Q ^ ((3 : ℝ) / 2) * R ^ 2 * (H₂ : ℝ) ^ 2 / N ^ 2)) ≤
      Real.sqrt (640 * 2880 * C_dw) * (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        (Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N) := by
    have hinner : Real.sqrt (Q ^ ((3 : ℝ) / 2) * R ^ 2 * (H₂ : ℝ) ^ 2 / N ^ 2) =
        Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        hQ34, Real.sqrt_sq hR_pos.le, Real.sqrt_sq (Nat.cast_nonneg H₂), Real.sqrt_sq hN_pos.le]
    rw [h5PropZhangExp_sqrt_mul5 (by positivity) ha_pos.le (by positivity) (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N ^ 2 / Q), hinner]
    have hK : Real.sqrt (T_div ^ 5) ≤ (K_τ ^ 3 * Real.sqrt K_log) * x ^ η :=
      hT5_x.trans (by have := mul_le_mul_of_nonneg_left hrtKlog1 (by positivity : (0 : ℝ) ≤ K_τ ^ 3 * x ^ η); linarith only [this])
    have h0 := mul_le_mul hsq_a hK (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (640 * 2880 * C_dw))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (N ^ 2 / Q) * (Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N))
    linarith only [h2]
  have ht3 : Real.sqrt ((640 * 960 * C_dw) * (a.natAbs : ℝ) * T_div ^ 5 * (1 + Real.log (2 * R)) * (N ^ 2 / Q) ^ 2 *
        (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N)) ≤
      Real.sqrt (640 * 960 * C_dw) * (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        (Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N) := by
    have hinner : Real.sqrt (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N) = Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.sqrt_nonneg Q), hQ14, Real.sqrt_sq (Nat.cast_nonneg H₂)]
    rw [h5PropZhangExp_sqrt_mul6 (by positivity) ha_pos.le (by positivity) hlog_nn (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N ^ 2 / Q), hinner]
    have h0 := mul_le_mul hsq_a hT5_log (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (640 * 960 * C_dw))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N))
    linarith only [h2]
  have ht4 : Real.sqrt ((640 * (2880 * 8) * C_dw) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * T_div ^ 5 * (N ^ 2 / Q) ^ 2 *
        (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N)) ≤
      Real.sqrt (640 * (2880 * 8) * C_dw) * (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        (Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N) := by
    have hinner : Real.sqrt (Real.sqrt Q * (H₂ : ℝ) ^ 2 / N) = Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.sqrt_nonneg Q), hQ14, Real.sqrt_sq (Nat.cast_nonneg H₂)]
    rw [h5PropZhangExp_sqrt_mul5 (by positivity) (by positivity) (by positivity) (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N ^ 2 / Q), hinner]
    have hK : Real.sqrt (T_div ^ 5) ≤ (K_τ ^ 3 * Real.sqrt K_log) * x ^ η :=
      hT5_x.trans (by have := mul_le_mul_of_nonneg_left hrtKlog1 (by positivity : (0 : ℝ) ≤ K_τ ^ 3 * x ^ η); linarith only [this])
    have h0 := mul_le_mul h34_a hK (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (640 * (2880 * 8) * C_dw))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N))
    linarith only [h2]
  have ht5 : Real.sqrt ((640 * (80 * 1024) * C_dw) * (a.natAbs : ℝ) ^ 2 * T_div ^ 5 * (N ^ 2 / Q) ^ 2 *
        ((H₂ : ℝ) ^ 2 / (Q * R ^ 2))) ≤
      Real.sqrt (640 * (80 * 1024) * C_dw) * (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
        ((H₂ : ℝ) / (Real.sqrt Q * R)) := by
    have hinner : Real.sqrt ((H₂ : ℝ) ^ 2 / (Q * R ^ 2)) = (H₂ : ℝ) / (Real.sqrt Q * R) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg H₂), Real.sqrt_mul hQ_pos.le, Real.sqrt_sq hR_pos.le]
    rw [h5PropZhangExp_sqrt_mul5 (by positivity) (sq_nonneg _) (by positivity) (sq_nonneg _),
      Real.sqrt_sq ha_pos.le, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N ^ 2 / Q), hinner]
    have hK : Real.sqrt (T_div ^ 5) ≤ (K_τ ^ 3 * Real.sqrt K_log) * x ^ η :=
      hT5_x.trans (by have := mul_le_mul_of_nonneg_left hrtKlog1 (by positivity : (0 : ℝ) ≤ K_τ ^ 3 * x ^ η); linarith only [this])
    have h0 := mul_le_mul hlin_a hK (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (640 * (80 * 1024) * C_dw))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (N ^ 2 / Q) * ((H₂ : ℝ) / (Real.sqrt Q * R)))
    linarith only [h2]
  refine hsplit.trans ((add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5).trans ?_)
  set M_fac : ℝ := (K_τ ^ 3 * Real.sqrt K_log) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q)
  have hM_nn : 0 ≤ M_fac := by dsimp only [M_fac]; positivity
  have hc1 : Real.sqrt (640 * 2720) ≤ C_base := by
    dsimp only [C_base]
    have : 0 ≤ Real.sqrt (640 * 2880 * C_dw) + Real.sqrt (640 * 960 * C_dw) +
        Real.sqrt (640 * (2880 * 8) * C_dw) + Real.sqrt (640 * (80 * 1024) * C_dw) := by positivity
    linarith only [this]
  have hc2 : Real.sqrt (640 * 2880 * C_dw) ≤ C_base := by
    dsimp only [C_base]
    have : 0 ≤ Real.sqrt (640 * 2720) + Real.sqrt (640 * 960 * C_dw) +
        Real.sqrt (640 * (2880 * 8) * C_dw) + Real.sqrt (640 * (80 * 1024) * C_dw) := by positivity
    linarith only [this]
  have hc34 : Real.sqrt (640 * 960 * C_dw) + Real.sqrt (640 * (2880 * 8) * C_dw) ≤ C_base := by
    dsimp only [C_base]
    have : 0 ≤ Real.sqrt (640 * 2720) + Real.sqrt (640 * 2880 * C_dw) +
        Real.sqrt (640 * (80 * 1024) * C_dw) := by positivity
    linarith only [this]
  have hc5 : Real.sqrt (640 * (80 * 1024) * C_dw) ≤ C_base := by
    dsimp only [C_base]
    have : 0 ≤ Real.sqrt (640 * 2720) + Real.sqrt (640 * 2880 * C_dw) +
        Real.sqrt (640 * 960 * C_dw) + Real.sqrt (640 * (2880 * 8) * C_dw) := by positivity
    linarith only [this]
  have hs1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ M_fac * (Real.sqrt (H₂ : ℝ) / R))
  have hs2 := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ M_fac * (Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N))
  have hs34 := mul_le_mul_of_nonneg_right hc34 (by positivity : (0 : ℝ) ≤ M_fac * (Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N))
  have hs5 := mul_le_mul_of_nonneg_right hc5 (by positivity : (0 : ℝ) ≤ M_fac * ((H₂ : ℝ) / (Real.sqrt Q * R)))
  dsimp only [M_fac] at hs1 hs2 hs34 hs5 ⊢
  linarith only [hs1, hs2, hs34, hs5]



theorem zhang_exp1 {η : ℝ} (hη : 0 < η) :
    ∃ C_z1 : ℝ, 0 < C_z1 ∧
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
        Q ≤ N → Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
          C_z1 * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
            (Real.sqrt (H₂ : ℝ) / R +
             Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
             Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N +
             (H₂ : ℝ) / (Real.sqrt Q * R)) := by
  obtain ⟨C_dw, hCdw, hdouble⟩ := h5PropZhangExp_zhang_double_weil_bound
  obtain ⟨C_τ, hCτ, hτ_bd⟩ := divisors_rpow_le_rpow (B := 1) (ε := η / 36) (by norm_num) (by positivity)
  set K_τ : ℝ := max 1 (C_τ * (20 : ℝ) ^ (η / 36))
  set K_log : ℝ := 1 + (2 : ℝ) ^ η / η
  set C_base : ℝ := Real.sqrt (640 * 2720) + Real.sqrt (640 * 2880 * C_dw) +
    Real.sqrt (640 * 960 * C_dw) + Real.sqrt (640 * (2880 * 8) * C_dw) +
    Real.sqrt (640 * (80 * 1024) * C_dw)
  set C_z1 : ℝ := C_base * K_τ ^ 3 * Real.sqrt K_log
  have hKτ1 : 1 ≤ K_τ := le_max_left _ _
  have hKlog1 : 1 ≤ K_log := by
    have : 0 ≤ (2 : ℝ) ^ η / η := by positivity
    dsimp only [K_log]; linarith only [this]
  have hCbase_pos : 0 < C_base := by dsimp only [C_base]; positivity
  refine ⟨C_z1, by positivity, ?_⟩
  intro a ha x Q R M N Δ H₂ lam α hx hQ hR _hM hN hQN hQx hRx _hMx _hNx hH₂_le hΔ hlam hα
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
  by_cases hH0 : H₂ = 0
  · subst hH0
    have hz : dispersionE2 a Q R M N Δ 0 lam α = 0 := by
      unfold dispersionE2
      apply Finset.sum_eq_zero; intro q _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro r₁ _
      apply Finset.sum_eq_zero; intro r₂ _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro n₁ _
      apply Finset.sum_eq_zero; intro n₂ _
      rw [mul_eq_zero]; right
      simp
    rw [hz, norm_zero]; positivity
  have hH₂ : 1 ≤ H₂ := Nat.one_le_iff_ne_zero.mpr hH0
  have hH₂_pos : (0 : ℝ) < (H₂ : ℝ) := by exact_mod_cast hH₂
  set T_div : ℝ := K_τ * x ^ (η / 6)
  have hT1 : 1 ≤ T_div := by
    have hx_pow : 1 ≤ x ^ (η / 6) := Real.one_le_rpow hx1 (by positivity)
    dsimp only [T_div]; nlinarith only [hKτ1, hx_pow]
  have hT_unif : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (8 * (H₂ : ℝ) * R ^ 2) →
      (m.divisors.card : ℝ) ≤ T_div := by
    intro m hm1 hm_le
    have hmax_le : max (20 * Q * R ^ 2) (8 * (H₂ : ℝ) * R ^ 2) ≤ 20 * x ^ 6 := by
      apply max_le
      · have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR_pos.le hRx 2
        have h1 : Q * R ^ 2 ≤ x ^ 3 := by
          have := mul_le_mul hQx hR2 (by positivity) hx_pos.le
          linarith only [this, show x * x ^ 2 = x ^ 3 by ring]
        have h36 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith only [h1, h36]
      · have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR_pos.le hRx 2
        have h1 : (H₂ : ℝ) * R ^ 2 ≤ x ^ 6 := by
          have := mul_le_mul hH₂_le hR2 (by positivity) (by positivity)
          linarith only [this, show x ^ 4 * x ^ 2 = x ^ 6 by ring]
        linarith only [h1, show (0 : ℝ) ≤ x ^ 6 by positivity]
    have htau := hτ_bd m hm1
    rw [Real.rpow_one] at htau
    have hpow : (m : ℝ) ^ (η / 36) ≤ (20 * x ^ 6) ^ (η / 36) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (hm_le.trans hmax_le) (by positivity)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 6, ← Real.rpow_mul hx_pos.le] at hpow
    have hexp : ((6 : ℕ) : ℝ) * (η / 36) = η / 6 := by push_cast; ring
    rw [hexp] at hpow
    calc (m.divisors.card : ℝ)
        ≤ C_τ * (m : ℝ) ^ (η / 36) := htau
      _ ≤ C_τ * ((20 : ℝ) ^ (η / 36) * x ^ (η / 6)) := mul_le_mul_of_nonneg_left hpow hCτ.le
      _ = (C_τ * (20 : ℝ) ^ (η / 36)) * x ^ (η / 6) := by ring
      _ ≤ K_τ * x ^ (η / 6) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set RRset := (Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)
  set Tset := RRset ×ˢ Hset
  set Oset := (Qset ×ˢ (dyadicIoc N ×ˢ dyadicIoc N)).filter
    (fun t => Nat.Coprime t.2.1 t.2.2 ∧ (t.1 : ℤ) ∣ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) ∧ Δ ≤ |(t.2.1 : ℝ) - (t.2.2 : ℝ)|)
  let Inner₂ (q n₁ n₂ : ℕ) : ℂ :=
    ∑ rr ∈ RRset,
      if Nat.Coprime rr.2 q ∧ Nat.Coprime n₁ (q * rr.1) ∧ Nat.Coprime n₂ (q * rr.2) then
        (lam q rr.1 * starRingEnd ℂ (lam q rr.2) / ((q * rr.1 * rr.2 : ℕ) : ℂ)) *
        ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * rr.1 * rr.2 : ℕ) : ℝ)) *
          SwitchSqrt.eC (
            ((a : ℝ) * (h : ℝ) * ((((n₁ * rr.2 : ℕ) : ZMod (q * rr.1))⁻¹).val : ℝ)) / ((q * rr.1 : ℕ) : ℝ) +
            ((a : ℝ) * (h : ℝ) * ((((n₂ * q * rr.1 : ℕ) : ZMod rr.2)⁻¹).val : ℝ)) / (rr.2 : ℝ))
      else 0

  have hE2_le : ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤ ∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ := by
    unfold dispersionE2
    let BodyQ (q : ℕ) : ℂ :=
      ∑ r₁ ∈ Rset,
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC (
                  ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                  ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))
    have hrestrict :
        (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * BodyQ q) =
        ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * BodyQ q := by
      rw [show Qset = ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).filter (fun q : ℕ => Q / 2 < (q : ℝ)) by
        ext q; simp only [Qset, Finset.mem_filter]; tauto]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
      have hle : (q : ℝ) ≤ Q / 2 := by
        by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hq, hgt⟩)
      have hbf0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 := by
        apply SwitchSqrt.bumpFun_eq_zero_of_le; rw [div_le_iff₀ hQ_pos]; linarith only [hle]
      rw [hbf0]; simp
    have hbody_eq : ∀ q ∈ Qset,
        BodyQ q = ∑ n₁ ∈ dyadicIoc N,
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) * Inner₂ q n₁ n₂ := by
      intro q _
      dsimp only [BodyQ, Inner₂]

      have h1 : ∀ r₁ ∈ Rset,
          (∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (
                    ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                    ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) =
          ∑ r₂ ∈ Rset.filter (fun r₂ => Nat.Coprime r₁ r₂),
            ∑ n₁ ∈ dyadicIoc N,
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                  if Nat.Coprime r₂ q ∧ Nat.Coprime n₁ (q * r₁) ∧ Nat.Coprime n₂ (q * r₂) then
                    (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                    ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                      SwitchSqrt.eC (
                        ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                        ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))
                  else 0 := by
        intro r₁ _
        have hrf : (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) =
            (Rset.filter (fun r₂ => Nat.Coprime r₁ r₂)).filter (fun r₂ => Nat.Coprime r₂ q) := by
          ext r₂; simp only [Rset, Finset.mem_filter]; tauto
        rw [hrf, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro r₂ _
        by_cases hcq : Nat.Coprime r₂ q
        · rw [ite_eq_left hcq, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro n₁ _
          by_cases hcn1 : Nat.Coprime n₁ (q * r₁)
          · rw [ite_eq_left hcn1, Finset.mul_sum]
            have hnf : (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) =
                ((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)) := by
              ext n₂; simp only [Finset.mem_filter]; tauto
            rw [hnf, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro n₂ _
            by_cases hcn2 : Nat.Coprime n₂ (q * r₂)
            · rw [ite_eq_left hcn2, ite_eq_left ⟨hcq, hcn1, hcn2⟩]; ring
            · rw [ite_eq_right hcn2, ite_eq_right (fun h => hcn2 h.2.2), mul_zero]
          · rw [ite_eq_right hcn1]
            symm; apply Finset.sum_eq_zero; intro n₂ _
            rw [ite_eq_right (fun h => hcn1 h.2.1), mul_zero]
        · rw [ite_eq_right hcq]
          symm; apply Finset.sum_eq_zero; intro n₁ _
          apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right (fun h => hcq h.1), mul_zero]
      rw [Finset.sum_congr rfl h1]
      have hrr_eq : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset.filter (fun r₂ => Nat.Coprime r₁ r₂),
            ∑ n₁ ∈ dyadicIoc N,
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                  if Nat.Coprime r₂ q ∧ Nat.Coprime n₁ (q * r₁) ∧ Nat.Coprime n₂ (q * r₂) then
                    (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                    ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                      SwitchSqrt.eC (
                        ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                        ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))
                  else 0) =
          ∑ rr ∈ RRset, ∑ n₁ ∈ dyadicIoc N,
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
                if Nat.Coprime rr.2 q ∧ Nat.Coprime n₁ (q * rr.1) ∧ Nat.Coprime n₂ (q * rr.2) then
                  (lam q rr.1 * starRingEnd ℂ (lam q rr.2) / ((q * rr.1 * rr.2 : ℕ) : ℂ)) *
                  ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * rr.1 * rr.2 : ℕ) : ℝ)) *
                    SwitchSqrt.eC (
                      ((a : ℝ) * (h : ℝ) * ((((n₁ * rr.2 : ℕ) : ZMod (q * rr.1))⁻¹).val : ℝ)) / ((q * rr.1 : ℕ) : ℝ) +
                      ((a : ℝ) * (h : ℝ) * ((((n₂ * q * rr.1 : ℕ) : ZMod rr.2)⁻¹).val : ℝ)) / (rr.2 : ℝ))
                else 0 := by
        dsimp only [RRset]
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_filter]
      rw [hrr_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n₂ _
      rw [Finset.mul_sum]
    change ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * BodyQ q‖ ≤ _
    rw [hrestrict]
    have hO_eq : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖) =
        ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|), ‖Inner₂ q n₁ n₂‖ := by
      dsimp only [Oset]
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.sum_filter]
    rw [hO_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
    rw [hbody_eq q hq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hn1_1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn₁).1; omega
    have hn2_1 : 1 ≤ n₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1; omega
    have hα12 : ‖α n₁‖ * ‖α n₂‖ ≤ 1 := by
      have := mul_le_mul (hα n₁ hn1_1) (hα n₂ hn2_1) (norm_nonneg _) zero_le_one
      linarith only [this]
    exact mul_le_of_le_one_left (norm_nonneg _) hα12

  have hCS : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖) ≤
      Real.sqrt (40 * N ^ 2) * Real.sqrt (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) := by
    have hcs0 : (∑ t ∈ Oset, (1 : ℝ) * ‖Inner₂ t.1 t.2.1 t.2.2‖) ^ 2 ≤
        (∑ _t ∈ Oset, (1 : ℝ) ^ 2) * (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcard := h5PropZhangExp_zhang_exp1_outer_card (a := a) hQ hN hΔ
    dsimp only at hcard
    have h1 : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖) ^ 2 ≤
        (40 * N ^ 2) * (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) := by
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs0
      exact hcs0.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.sqrt_mul (by positivity)] at hsq
    exact hsq

  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  have hsq_sum : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) ≤
      (16 / (Q ^ 2 * R ^ 4)) *
        (2720 * N ^ 2 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 +
         C_dw * T_div ^ 5 *
           (2880 * (a.natAbs : ℝ) * Q * Real.sqrt Q * R ^ 6 * (H₂ : ℝ) ^ 2 +
            960 * (a.natAbs : ℝ) * Real.sqrt Q * N * R ^ 4 * (1 + Real.log (2 * R)) * (H₂ : ℝ) ^ 2 +
            (2880 * 8 : ℝ) * ((a.natAbs : ℝ) * Real.sqrt (a.natAbs : ℝ)) * Real.sqrt Q * N * R ^ 4 * (H₂ : ℝ) ^ 2 +
            (80 * 1024 : ℝ) * (a.natAbs : ℝ) ^ 2 * (N ^ 2 * R ^ 2 * (H₂ : ℝ) ^ 2 / Q))) := by
    have hdrop : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) ≤
        ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          ‖Inner₂ q n₁ n₂‖ ^ 2 := by
      have hO_eq : (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2) =
          ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|), ‖Inner₂ q n₁ n₂‖ ^ 2 := by
        dsimp only [Oset]
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.sum_filter]
      rw [hO_eq]
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun n₁ _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n₂ hn₂ => ?_) (fun _ _ _ => sq_nonneg _)
      obtain ⟨h1, _, h2, _⟩ := Finset.mem_filter.mp hn₂
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    have hexp : (∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          ‖Inner₂ q n₁ n₂‖ ^ 2) ≤
        (16 / (Q ^ 2 * R ^ 4)) *
          ∑ p ∈ Tset ×ˢ Tset, ∑ q ∈ Qset,
            if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0 := by
      have hq_exp : ∀ q ∈ Qset,
          (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
              ‖Inner₂ q n₁ n₂‖ ^ 2) ≤
          (16 / (Q ^ 2 * R ^ 4)) * ∑ p ∈ Tset ×ˢ Tset,
            if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖ else 0 := by
        intro q hq
        have h := h5PropZhangExp_zhang_exp1_per_q_expand (a := a) (M := M) (H₂ := H₂) hQ hR hN hlam
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (Finset.mem_filter.mp hq).2.2
        dsimp only at h
        exact h
      refine (Finset.sum_le_sum hq_exp).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    refine hdrop.trans (hexp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [← Finset.sum_filter_add_sum_filter_not (Tset ×ˢ Tset)
      (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))]
    have hT_diag : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * (H₂ : ℝ) * R ^ 2 → (m.divisors.card : ℝ) ≤ T_div := fun m hm1 hmle =>
      hT_unif m hm1 (hmle.trans (le_trans (by nlinarith only [hH₂_pos, hR_pos]) (le_max_right _ _)))
    exact add_le_add (zhang_exp1_diag_bound hQ hR hN hQN hT_diag)
      (zhang_exp1_offdiag_bound ha hCdw hdouble hQ hR hN hH₂ hT1 hT_unif)

  have hmain : ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
      Real.sqrt ((40 * N ^ 2) * (∑ t ∈ Oset, ‖Inner₂ t.1 t.2.1 t.2.2‖ ^ 2)) := by
    rw [Real.sqrt_mul (by positivity)]
    exact hE2_le.trans hCS
  exact hmain.trans (zhang_exp1_combine hη hCdw hKτ1 ha hx hQ hR hN hRx hH₂
    (hsq_sum.trans_eq (by dsimp only [T_div]; ring)))

end PropZhangExp

end Conjectures.Goldbach.Maynard11over21
