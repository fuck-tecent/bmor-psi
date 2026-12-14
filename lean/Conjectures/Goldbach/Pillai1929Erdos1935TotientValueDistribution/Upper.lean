import Mathlib
import Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution.Core
import Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution.ShiftedPrime

noncomputable section

namespace PillaiErdosTotient

open Finset Filter Real

/-! ### Helper inequalities for logarithmic growth -/

private lemma log_three_halves_ge : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have h1 : (2 : ℝ) ≤ 5 * Real.log (3 / 2 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.le_log_iff_exp_le (by positivity)]
    have hexp2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    norm_num at he ⊢
    nlinarith only [he, he0, hexp2]
  linarith only [h1]

private lemma exists_log_log_le_rpow {α : ℝ} (hα : 0 < α) (A : ℝ) (hA : 0 < A) :
    ∃ L0 : ℝ, 16 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → A * (12 * Real.log L + 2) ≤ L ^ α := by
  obtain ⟨M0, hM0, hgrow⟩ := exists_log_pow_le_rpow hα 1 (28 * A)
  refine ⟨max 16 ((M0 : ℝ) + 1), le_max_left _ _, fun L hL => ?_⟩
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hLM0 : (M0 : ℝ) + 1 ≤ L := le_trans (le_max_right _ _) hL
  set m := ⌊L⌋₊
  have hm_ge : M0 ≤ m := Nat.le_floor (by linarith only [hLM0])
  have hm_le : (m : ℝ) ≤ L := Nat.floor_le (by linarith only [hL16])
  have hL_le : L ≤ 2 * (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one L
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ M0) hm_ge)
    linarith only [hlt, hm1]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ M0) hm_ge)
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h16m : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hM0 hm_ge)
    rw [Real.le_log_iff_exp_le hm_pos]
    linarith only [Real.exp_one_lt_d9, h16m]
  have hlogL_le : Real.log L ≤ 2 * Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (by linarith only [hL16]) hL_le
    rw [Real.log_mul (by norm_num) hm_pos.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9, hlogm_ge1]
  have hg := hgrow m hm_ge
  rw [pow_one] at hg
  have hpow : (m : ℝ) ^ α ≤ L ^ α := Real.rpow_le_rpow hm_pos.le hm_le hα.le
  nlinarith only [hA, hlogL_le, hlogm_ge1, hg, hpow]

/-! ### Case 4 slice bound: squarefree q ∈ (√Q, Q] with ∑_{p ∣ q} Ω(p - 1) < K -/

private lemma case4_slice_card_le {η γ : ℝ} (hη : 0 < η) (_hγ : 0 < γ)
    {Q K : ℕ} (hQ16 : 16 ≤ Q) (G : Finset ℕ)
    (hG : ∀ q ∈ G, q ∈ Finset.Ioc (Nat.sqrt Q) Q ∧ Squarefree q ∧
      (∑ p ∈ q.primeFactors, bigOmega (p - 1)) < K)
    (hsumQ : (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
        Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)) ≤
      γ * Real.log (Real.log (Q : ℝ))) :
    (G.card : ℝ) ≤
      Real.exp (η * (K : ℝ)) * (16 * (Q : ℝ) / Real.log (Q : ℝ)) * (Real.log (Q : ℝ)) ^ γ := by
  let w : ℕ → ℝ := fun p => Real.exp (-η * (bigOmega (p - 1) : ℝ))
  have hw0 : ∀ p, 0 ≤ w p := fun p => Real.exp_nonneg _
  have hw1 : ∀ p, w p ≤ 1 := fun p =>
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (bigOmega (p - 1))])
  have hGsub : G ⊆ Finset.Ioc (Nat.sqrt Q) Q := fun q hq => (hG q hq).1
  have hmarkov : Real.exp (-η * (K : ℝ)) * (G.card : ℝ) ≤
      ∑ q ∈ Finset.Ioc (Nat.sqrt Q) Q, compMultOfPrimeWeight w q := by
    calc Real.exp (-η * (K : ℝ)) * (G.card : ℝ)
        = ∑ _q ∈ G, Real.exp (-η * (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ G, compMultOfPrimeWeight w q := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hqIcc, hqsq, hqOm⟩ := hG q hq
          have hqI := Finset.mem_Ioc.mp hqIcc
          have hq0 : q ≠ 0 := by omega
          rw [compMultOfPrimeWeight_eq_prod_primeFactors_of_squarefree w hq0 hqsq]
          dsimp [w]
          rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum]
          apply Real.exp_le_exp.mpr
          have hlt : ((∑ p ∈ q.primeFactors, bigOmega (p - 1) : ℕ) : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast hqOm.le
          nlinarith only [hη, hlt]
      _ ≤ ∑ q ∈ Finset.Ioc (Nat.sqrt Q) Q, compMultOfPrimeWeight w q :=
          Finset.sum_le_sum_of_subset_of_nonneg hGsub
            fun q _ _ => compMultOfPrimeWeight_nonneg hw0 q
  have hmult := sum_compMult_unit_le hw0 hw1 Q hQ16
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hexp_sum : Real.exp (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, w p / ((p : ℝ) - 1)) ≤
      (Real.log (Q : ℝ)) ^ γ := by
    have h1 := Real.exp_le_exp.mpr hsumQ
    rw [mul_comm γ (Real.log (Real.log (Q : ℝ))), Real.exp_mul, Real.exp_log hlogQ_pos] at h1
    exact h1
  have hQ_nn : 0 ≤ 16 * (Q : ℝ) / Real.log (Q : ℝ) := by positivity
  have hcomb : Real.exp (-η * (K : ℝ)) * (G.card : ℝ) ≤
      (16 * (Q : ℝ) / Real.log (Q : ℝ)) * (Real.log (Q : ℝ)) ^ γ :=
    hmarkov.trans (hmult.trans (mul_le_mul_of_nonneg_left hexp_sum hQ_nn))
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (η * (K : ℝ)))
  have hcancel : Real.exp (η * (K : ℝ)) * (Real.exp (-η * (K : ℝ)) * (G.card : ℝ)) = (G.card : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add]
    have : η * (K : ℝ) + -η * (K : ℝ) = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel, ← mul_assoc] at hmul
  exact hmul

/-! ### Main upper bound of Pillai–Erdős: V(X) ≤ X / (log X)^(1 - ε) -/

lemma upper_bound_totient_values (ε : ℝ) (hε : 0 < ε) :
    letI := Classical.propDecidable
    ∃ X0 : ℕ, 3 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)).card : ℝ) ≤
        ((X : ℝ) / ((Real.log (X : ℝ)) ^ (1 - ε))) := by
  classical
  -- Shrink ε to δ = min ε (1/4) ∈ (0, 1/4]
  let δ : ℝ := min ε (1 / 4)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  let η : ℝ := δ / 24
  let γ : ℝ := δ / 4
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  -- External inputs from Core and ShiftedPrime
  obtain ⟨C1, hC1, hsum32⟩ := exists_sum_three_halves_bigOmega
  obtain ⟨Q0, hQ016, hsum_exp⟩ := sum_exp_neg_bigOmega_pred_le hη0 hγ0
  -- Asymptotic thresholds on X
  -- 1) 4 * log X ≤ X^(1/4)  (Case 1)
  obtain ⟨X1, hX1, hgrow1⟩ := exists_log_pow_le_rpow (α := (1 / 4 : ℝ)) (by norm_num) 1 4
  -- 2) 4000 * (log X)^8 ≤ X^(1/4)  (Case 4: Q ≥ X^(1/2) and q > √Q)
  obtain ⟨X2, hX2, hgrow2⟩ := exists_log_pow_le_rpow (α := (1 / 4 : ℝ)) (by norm_num) 8 4000
  -- 3) C4 * (12 * log L + 2) ≤ L^(δ/4) where C4 = 1024 * exp η * exp γ (Case 4)
  let C4 : ℝ := 1024 * Real.exp η * Real.exp γ
  obtain ⟨L0_4, hL04, hgrowL4⟩ := exists_log_log_le_rpow (α := δ / 4) (by positivity) C4 (by dsimp [C4]; positivity)
  -- 4) 16 * (12 * log L + 2) ≤ L^(1/2) ≤ L  (Case 3)
  obtain ⟨L0_3, hL03, hgrowL3⟩ := exists_log_log_le_rpow (α := (1 / 2 : ℝ)) (by norm_num) 16 (by norm_num)
  -- 5) L ≥ (4 * C1)^(5/4) + 1  (Case 2)
  let L0 : ℝ := max (max L0_4 L0_3) (max 16 ((4 * C1) ^ (5 / 4 : ℝ) + 1))
  let X3 : ℕ := max (⌈Real.exp L0⌉₊ + 1) (max (Q0 * Q0 + 1) 1000)
  let X0 : ℕ := max X1 (max X2 X3)
  refine ⟨X0, by dsimp [X0, X3]; omega, fun X hX => ?_⟩
  -- Basic inequalities on X, L, L2
  have hXX1 : X1 ≤ X := le_trans (le_max_left X1 _) hX
  have hXX2 : X2 ≤ X := le_trans (le_trans (le_max_left X2 X3) (le_max_right X1 _)) hX
  have hXX3 : X3 ≤ X := le_trans (le_trans (le_max_right X2 X3) (le_max_right X1 _)) hX
  have hX1000 : 1000 ≤ X := le_trans (le_trans (le_max_right _ 1000) (le_max_right _ _)) hXX3
  have hX_Q0sq : Q0 * Q0 ≤ X :=
    le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_left _ 1000) (le_max_right _ _)) hXX3)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  set L : ℝ := Real.log (X : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge_L0 : L0 ≤ L := by
    have h1 : Real.exp L0 ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hXX3) :
        ⌈Real.exp L0⌉₊ ≤ X))
    have h2 := Real.log_le_log (Real.exp_pos L0) h1
    rwa [Real.log_exp] at h2
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_left 16 _) (le_max_right _ _)) hL_ge_L0
  have hLpos : 0 < L := by linarith only [hL16]
  have hL2_ge2 : 2 ≤ L2 := by
    have h1 : Real.exp (2 : ℝ) ≤ (16 : ℝ) := by
      have hexp2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 := Real.log_le_log (Real.exp_pos 2) (h1.trans hL16)
    rwa [Real.log_exp] at h2
  have hL2_pos : 0 < L2 := by linarith only [hL2_ge2]
  -- Parameters K, N, T, M0
  set K : ℕ := ⌈12 * L2⌉₊
  set N : ℕ := (K + 1) * X
  set T : ℕ := ⌈L⌉₊
  set M0 : ℕ := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have hK_lo : 12 * L2 ≤ (K : ℝ) := Nat.le_ceil (12 * L2)
  have hK_hi : (K : ℝ) ≤ 12 * L2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK1_hi : ((K + 1 : ℕ) : ℝ) ≤ 12 * L2 + 2 := by push_cast; linarith only [hK_hi]
  have hT_lo : L ≤ (T : ℝ) := Nat.le_ceil L
  have hT_hi : (T : ℝ) ≤ 2 * L := by
    have h := (Nat.ceil_lt_add_one hLpos.le).le
    linarith only [h, hL16]
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : (T : ℝ) = 0 := by exact_mod_cast h0
    linarith only [hT_lo, hL16, this])
  -- Partition V into 4 cases using a witness function n(m)
  set V := (Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)
  let witness : ℕ → ℕ := fun m => if h : ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m then Classical.choose h else 1
  have hwit : ∀ m ∈ V, 1 ≤ witness m ∧ Nat.totient (witness m) = m := by
    intro m hm
    have hex : ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m := (Finset.mem_filter.mp hm).2
    dsimp [witness]; rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hwit_inj : Set.InjOn witness (V : Set ℕ) := by
    intro a ha b hb hab
    have h1 := (hwit a ha).2
    have h2 := (hwit b hb).2
    rw [← h1, hab, h2]
  set V1 := V.filter (fun m => m ≤ M0)
  set V2 := V.filter (fun m => M0 < m ∧ K ≤ bigOmega m)
  set V3 := V.filter (fun m => M0 < m ∧ bigOmega m < K ∧ T ^ 7 < sqFullPart (witness m))
  set V4 := V.filter (fun m => M0 < m ∧ bigOmega m < K ∧ sqFullPart (witness m) ≤ T ^ 7)
  have hV_cover : V ⊆ ((V1 ∪ V2) ∪ V3) ∪ V4 := by
    intro m hm
    simp only [Finset.mem_union, V1, V2, V3, V4, Finset.mem_filter]
    by_cases h1 : m ≤ M0
    · exact Or.inl (Or.inl (Or.inl ⟨hm, h1⟩))
    · by_cases h2 : K ≤ bigOmega m
      · exact Or.inl (Or.inl (Or.inr ⟨hm, by omega, h2⟩))
      · by_cases h3 : T ^ 7 < sqFullPart (witness m)
        · exact Or.inl (Or.inr ⟨hm, by omega, by omega, h3⟩)
        · exact Or.inr ⟨hm, by omega, by omega, by omega⟩
  have hV_card_split : (V.card : ℝ) ≤ (V1.card : ℝ) + (V2.card : ℝ) + (V3.card : ℝ) + (V4.card : ℝ) := by
    have hnat : V.card ≤ V1.card + V2.card + V3.card + V4.card :=
      (Finset.card_le_card hV_cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast hnat
  -- Bound Case 1: V1.card ≤ X / (4 L)
  have hV1_le : (V1.card : ℝ) ≤ (X : ℝ) / (4 * L) := by
    have hsub : V1 ⊆ Finset.Icc 1 M0 := by
      intro m hm
      have h1 := Finset.mem_filter.mp hm
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
      exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
    have hc : (V1.card : ℝ) ≤ (M0 : ℝ) := by
      have : V1.card ≤ M0 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hM0_le : (M0 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hg1 := hgrow1 X hXX1
    rw [pow_one] at hg1
    have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (4 * L) ≤ (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ))
      rw [← Real.rpow_add hXpos] at h
      norm_num at h
      exact h
    have hle : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / (4 * L) := (le_div_iff₀ (by positivity)).mpr hmul
    linarith only [hc, hM0_le, hle]
  -- Bound Case 2: V2.card ≤ X / (4 L)
  have hV2_le : (V2.card : ℝ) ≤ (X : ℝ) / (4 * L) := by
    have hsqrt_le_M0 : Nat.sqrt X ≤ M0 := by
      apply Nat.le_floor
      have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      have h2 : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith only [h1, h2]
    have hsub : V2 ⊆ Finset.Ioc (Nat.sqrt X) X := by
      intro m hm
      have h1 := Finset.mem_filter.mp hm
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
      exact Finset.mem_Ioc.mpr ⟨by omega, h2.2⟩
    have hmarkov : (3 / 2 : ℝ) ^ K * (V2.card : ℝ) ≤ C1 * (X : ℝ) * L ^ 3 := by
      calc (3 / 2 : ℝ) ^ K * (V2.card : ℝ)
          = ∑ _m ∈ V2, (3 / 2 : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ V2, (3 / 2 : ℝ) ^ (bigOmega m) := by
            refine Finset.sum_le_sum fun m hm => ?_
            exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hm).2.2
        _ ≤ ∑ m ∈ Finset.Ioc (Nat.sqrt X) X, (3 / 2 : ℝ) ^ (bigOmega m) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ C1 * (X : ℝ) * L ^ 3 := hsum32 X (by omega)
    have hpow_ge : L ^ (24 / 5 : ℝ) ≤ (3 / 2 : ℝ) ^ K := by
      have h1 : (24 / 5 : ℝ) * L2 ≤ (K : ℝ) * Real.log (3 / 2 : ℝ) := by
        have hlt := log_three_halves_ge
        nlinarith only [hK_lo, hlt, hL2_pos]
      rw [Real.rpow_def_of_pos hLpos, show (3 / 2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (3 / 2 : ℝ)) by
        rw [mul_comm (K : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    have hL45 : 4 * C1 ≤ L ^ (4 / 5 : ℝ) := by
      have h1 : (4 * C1) ^ (5 / 4 : ℝ) ≤ L := by
        have := le_trans (le_max_right 16 ((4 * C1) ^ (5 / 4 : ℝ) + 1)) (le_max_right (max L0_4 L0_3) _)
        linarith only [this, hL_ge_L0]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hdenom : 4 * C1 * L ^ 4 ≤ (3 / 2 : ℝ) ^ K := by
      have h1 : L ^ (4 / 5 : ℝ) * L ^ (4 : ℝ) = L ^ (24 / 5 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h2 : 4 * C1 * L ^ 4 ≤ L ^ (4 / 5 : ℝ) * L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hL45 (by positivity)
      linarith only [h1, h2, hpow_ge]
    have hmul : (4 * C1 * L ^ 4) * (V2.card : ℝ) ≤ C1 * (X : ℝ) * L ^ 3 :=
      (mul_le_mul_of_nonneg_right hdenom (Nat.cast_nonneg _)).trans hmarkov
    rw [le_div_iff₀ (by positivity)]
    have hC1L3 : 0 < C1 * L ^ 3 := by positivity
    have hmul2 : (C1 * L ^ 3) * ((V2.card : ℝ) * (4 * L)) ≤ (C1 * L ^ 3) * (X : ℝ) := by
      linarith only [hmul]
    exact le_of_mul_le_mul_left hmul2 hC1L3
  -- Common bound on witness m for m ∈ V3 ∪ V4: witness m ≤ N
  have hwit_le_N : ∀ m ∈ V, bigOmega m < K → witness m ≤ N := by
    intro m hm hOm
    have hwm := hwit m hm
    have hmX : m ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hcard := card_primeFactors_le_bigOmega_totient_succ (by omega : witness m ≠ 0)
    rw [hwm.2] at hcard
    have hle := le_card_succ_mul_totient hwm.1
    rw [hwm.2] at hle
    have h1 : (witness m).primeFactors.card + 1 ≤ K + 1 := by omega
    exact hle.trans (Nat.mul_le_mul h1 hmX)
  -- Bound Case 3: V3.card ≤ X / (4 L)
  have hV3_le : (V3.card : ℝ) ≤ (X : ℝ) / (4 * L) := by
    have himg : V3.image witness ⊆ (Finset.Icc 1 N).filter (fun n => T ^ 7 < sqFullPart n) := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have hmf := Finset.mem_filter.mp hm
      have hwm := hwit m hmf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwm.1, hwit_le_N m hmf.1 hmf.2.2.1⟩, hmf.2.2.2⟩
    have hinj : Set.InjOn witness (V3 : Set ℕ) :=
      hwit_inj.mono (by intro m hm; exact (Finset.mem_filter.mp hm).1)
    have hcard_le : (V3.card : ℝ) ≤ 4 * (N : ℝ) / (T : ℝ) ^ 2 := by
      have h1 : V3.card ≤ ((Finset.Icc 1 N).filter (fun n => T ^ 7 < sqFullPart n)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      exact (by exact_mod_cast h1 : (V3.card : ℝ) ≤ _).trans (card_large_sqFullPart_le N T hT1)
    have hL_L03 : L0_3 ≤ L := le_trans (le_trans (le_max_right L0_4 L0_3) (le_max_left _ _)) hL_ge_L0
    have hK_le_L : 16 * ((K + 1 : ℕ) : ℝ) ≤ L := by
      have hg3 := hgrowL3 L hL_L03
      have hsqrt_le : L ^ (1 / 2 : ℝ) ≤ L :=
        Real.rpow_le_self_of_one_le (by linarith only [hL16]) (by norm_num)
      linarith only [hK1_hi, hg3, hsqrt_le]
    have hN_eq : (N : ℝ) = ((K + 1 : ℕ) : ℝ) * (X : ℝ) := by dsimp [N]; push_cast; ring
    have hT2_ge : L ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith only [hT_lo, hLpos]
    have hfrac : 4 * (N : ℝ) / (T : ℝ) ^ 2 ≤ (X : ℝ) / (4 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hN_eq]
      have h1 : 16 * ((K + 1 : ℕ) : ℝ) * L ≤ L ^ 2 := by nlinarith only [hK_le_L, hLpos]
      nlinarith only [h1, hT2_ge, hXpos]
    exact hcard_le.trans hfrac
  -- Bound Case 4: V4.card ≤ X / (4 L^(1 - δ))
  have hV4_le : (V4.card : ℝ) ≤ (X : ℝ) / (4 * L ^ (1 - δ)) := by
    set Ssf := (Finset.Icc 1 (T ^ 7)).filter (fun s => ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3)
    let GoodQ (s : ℕ) : Finset ℕ := (Finset.Ioc (Nat.sqrt (N / s)) (N / s)).filter (fun q =>
      Squarefree q ∧ (∑ p ∈ q.primeFactors, bigOmega (p - 1)) < K)
    -- Key numeric bounds for s ≤ T^7: Q = N / s ≥ X^(1/2) ≥ Q0, and q > √(N/s)
    have hT7_le : ((T ^ 7 : ℕ) : ℝ) ≤ 128 * L ^ 7 := by
      rw [Nat.cast_pow]
      have h := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_hi 7
      have heq : (2 * L) ^ 7 = 128 * L ^ 7 := by ring
      linarith only [h, heq]
    have hK1_le_L : ((K + 1 : ℕ) : ℝ) ≤ L := by
      have hL_L03 : L0_3 ≤ L := le_trans (le_trans (le_max_right L0_4 L0_3) (le_max_left _ _)) hL_ge_L0
      have hg3 := hgrowL3 L hL_L03
      have hsqrt_le : L ^ (1 / 2 : ℝ) ≤ L :=
        Real.rpow_le_self_of_one_le (by linarith only [hL16]) (by norm_num)
      linarith only [hK1_hi, hg3, hsqrt_le]
    have hg2 := hgrow2 X hXX2
    have hX14_ge : 4000 * L ^ 8 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := hg2
    -- Map V4 injectively into Ssf.sigma GoodQ via m ↦ ⟨sqFullPart (witness m), sqFreePart (witness m)⟩
    have hV4_embed : V4.card ≤ ∑ s ∈ Ssf, (GoodQ s).card := by
      let f : ℕ → (Σ _ : ℕ, ℕ) := fun m => ⟨sqFullPart (witness m), sqFreePart (witness m)⟩
      have hf_mem : ∀ m ∈ V4, f m ∈ Ssf.sigma GoodQ := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hwm := hwit m hmf.1
        have hn0 : witness m ≠ 0 := by omega
        have hnN : witness m ≤ N := hwit_le_N m hmf.1 hmf.2.2.1
        have hmul := sqFreePart_mul_sqFullPart hn0
        obtain ⟨a, b, ha1, hb1, hs_eq⟩ := sqFullPart_exists_sq_cube (witness m)
        have hs1 : 1 ≤ sqFullPart (witness m) := by
          rw [hs_eq]; exact Nat.mul_pos (pow_pos ha1 2) (pow_pos hb1 3)
        have hs_mem : sqFullPart (witness m) ∈ Ssf :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hmf.2.2.2⟩, ⟨a, b, ha1, hb1, hs_eq⟩⟩
        have hq_le : sqFreePart (witness m) ≤ N / sqFullPart (witness m) :=
          (Nat.le_div_iff_mul_le hs1).mpr (by omega)
        have hq_gt : Nat.sqrt (N / sqFullPart (witness m)) < sqFreePart (witness m) := by
          -- Show (√N : ℝ) < (M0 : ℝ) / (T^7 : ℝ) ≤ q
          have hsqrtN_le : (Nat.sqrt (N / sqFullPart (witness m)) : ℝ) ≤ L * (X : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : Nat.sqrt (N / sqFullPart (witness m)) ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
            have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le N
            have hN_le : (N : ℝ) ≤ L ^ 2 * (X : ℝ) := by
              have hNeq : (N : ℝ) = ((K + 1 : ℕ) : ℝ) * (X : ℝ) := by dsimp [N]; push_cast; ring
              have hKsq : ((K + 1 : ℕ) : ℝ) ≤ L ^ 2 := by nlinarith only [hK1_le_L, hL16]
              rw [hNeq]; exact mul_le_mul_of_nonneg_right hKsq hXpos.le
            have h3 : Real.sqrt (N : ℝ) ≤ L * (X : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hLpos.le, ← Real.sqrt_mul (sq_nonneg L)]
              exact Real.sqrt_le_sqrt hN_le
            exact ((by exact_mod_cast h1 : (Nat.sqrt (N / sqFullPart (witness m)) : ℝ) ≤ _).trans h2).trans h3
          have hq_ge : (X : ℝ) ^ (3 / 4 : ℝ) / (128 * L ^ 7) ≤ (sqFreePart (witness m) : ℝ) := by
            have hn_ge_m : m ≤ witness m := by
              calc m = Nat.totient (witness m) := hwm.2.symm
                _ ≤ witness m := Nat.totient_le (witness m)
            have hn_gt_M0 : M0 < witness m := lt_of_lt_of_le hmf.2.1 hn_ge_m
            have hn_ge_rpow : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (witness m : ℝ) := by
              have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 4 : ℝ))
              have h1 : ((M0 + 1 : ℕ) : ℝ) ≤ (witness m : ℝ) := by exact_mod_cast hn_gt_M0
              push_cast at h1; linarith only [hlt, h1]
            have hmulR : (sqFreePart (witness m) : ℝ) * (sqFullPart (witness m) : ℝ) = (witness m : ℝ) := by
              exact_mod_cast hmul
            have hs_leR : (sqFullPart (witness m) : ℝ) ≤ 128 * L ^ 7 :=
              (by exact_mod_cast hmf.2.2.2 : (sqFullPart (witness m) : ℝ) ≤ ((T ^ 7 : ℕ) : ℝ)).trans hT7_le
            rw [div_le_iff₀ (by positivity)]
            have hs_pos : (0 : ℝ) < (sqFullPart (witness m) : ℝ) := by exact_mod_cast hs1
            have hq_nn : (0 : ℝ) ≤ (sqFreePart (witness m) : ℝ) := Nat.cast_nonneg _
            nlinarith only [hn_ge_rpow, hmulR, hs_leR, hq_nn]
          have hstrict : L * (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) ^ (3 / 4 : ℝ) / (128 * L ^ 7) := by
            rw [lt_div_iff₀ (by positivity)]
            have hlhs : L * (X : ℝ) ^ (1 / 2 : ℝ) * (128 * L ^ 7) = (128 * L ^ 8) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
            rw [hlhs]
            have hpow : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have hlt : 128 * L ^ 8 < (X : ℝ) ^ (1 / 4 : ℝ) := by
              have hL8pos : 0 < L ^ 8 := by positivity
              linarith only [hX14_ge, hL8pos]
            have := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ))
            rwa [hpow] at this
          have hR : (Nat.sqrt (N / sqFullPart (witness m)) : ℝ) < (sqFreePart (witness m) : ℝ) :=
            lt_of_le_of_lt hsqrtN_le (lt_of_lt_of_le hstrict hq_ge)
          exact_mod_cast hR
        have hOm_lt : (∑ p ∈ (sqFreePart (witness m)).primeFactors, bigOmega (p - 1)) < K := by
          have h1 : (∑ p ∈ (sqFreePart (witness m)).primeFactors, bigOmega (p - 1)) ≤
              ∑ p ∈ (witness m).primeFactors, bigOmega (p - 1) :=
            Finset.sum_le_sum_of_subset (sqFreePart_primeFactors_sub (witness m))
          have h2 := sum_bigOmega_pred_le_bigOmega_totient hn0
          rw [hwm.2] at h2
          omega
        exact Finset.mem_sigma.mpr ⟨hs_mem,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, sqFreePart_squarefree, hOm_lt⟩⟩
      have hf_inj : Set.InjOn f (V4 : Set ℕ) := by
        intro a ha b hb hab
        have h1 : sqFullPart (witness a) = sqFullPart (witness b) := congrArg Sigma.fst hab
        have h2 : sqFreePart (witness a) = sqFreePart (witness b) := by
          have := congrArg Sigma.snd hab; simpa using this
        have ha0 : witness a ≠ 0 := by have := (hwit a (Finset.mem_filter.mp ha).1).1; omega
        have hb0 : witness b ≠ 0 := by have := (hwit b (Finset.mem_filter.mp hb).1).1; omega
        have hweq : witness a = witness b := by
          rw [← sqFreePart_mul_sqFullPart ha0, ← sqFreePart_mul_sqFullPart hb0, h1, h2]
        exact hwit_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hweq
      have hcard_img : V4.card = (V4.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      rw [hcard_img, ← Finset.card_sigma]
      exact Finset.card_le_card (fun x hx => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        exact hf_mem m hm)
    -- Bound each slice (GoodQ s).card for s ∈ Ssf
    have hslice : ∀ s ∈ Ssf, ((GoodQ s).card : ℝ) ≤
        ((64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4)) * (1 / (s : ℝ)) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      set Q := N / s
      have hs_leR : (s : ℝ) ≤ 128 * L ^ 7 :=
        (by exact_mod_cast hsI.2 : (s : ℝ) ≤ ((T ^ 7 : ℕ) : ℝ)).trans hT7_le
      have hQ_ge_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (N : ℝ) / (s : ℝ) := by
          have hNgeX : (X : ℝ) ≤ (N : ℝ) := by
            dsimp [N]; exact_mod_cast Nat.le_mul_of_pos_left X (Nat.succ_pos K)
          have hfrac : (X : ℝ) / (128 * L ^ 7) ≤ (N : ℝ) / (s : ℝ) := by
            have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hsI.1
            exact (div_le_div_of_nonneg_left hXpos.le hspos hs_leR).trans
              (div_le_div_of_nonneg_right hNgeX hspos.le)
          have h2 : (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (X : ℝ) / (128 * L ^ 7) := by
            rw [le_div_iff₀ (by positivity)]
            have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
              Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
            have hX34 : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have hX34_le : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) :=
              Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
            have h256 : 256 * L ^ 7 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
              have hL7 : L ^ 7 ≤ L ^ 8 := by
                have : L ^ 7 * 1 ≤ L ^ 7 * L := mul_le_mul_of_nonneg_left (by linarith only [hL16]) (by positivity)
                linarith only [this, show L ^ 7 * L = L ^ 8 by ring]
              linarith only [hX14_ge, hL7, show 0 ≤ L ^ 7 by positivity]
            have hL7nn : 0 ≤ L ^ 7 := by positivity
            nlinarith only [hX12, h256, hX34, hX34_le, hL7nn]
          linarith only [hfrac, h2]
        have hdiv : (N : ℝ) / (s : ℝ) - 1 < (Q : ℝ) := by
          have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hsI.1
          have hlt := Nat.lt_mul_div_succ N hsI.1
          have hltR : (N : ℝ) < (s : ℝ) * ((Q : ℝ) + 1) := by exact_mod_cast hlt
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hspos]
          linarith only [hltR]
        linarith only [h1, hdiv]
      have hQ_ge_Q0 : Q0 ≤ Q := by
        have h1 : (Q0 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
          rw [sq]; exact_mod_cast hX_Q0sq
        exact_mod_cast (h1.trans hQ_ge_sqrtX)
      have hQ16 : 16 ≤ Q := le_trans hQ016 hQ_ge_Q0
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      have hlogQ_ge : (1 / 2 : ℝ) * L ≤ Real.log (Q : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ)) hQ_ge_sqrtX
        rw [Real.log_rpow hXpos] at h
        exact h
      have hlogQ_le : Real.log (Q : ℝ) ≤ 2 * L := by
        have hQ_le_X2 : (Q : ℝ) ≤ (X : ℝ) ^ 2 := by
          have h1 : Q ≤ N := Nat.div_le_self N s
          have h2 : (N : ℝ) = ((K + 1 : ℕ) : ℝ) * (X : ℝ) := by dsimp [N]; push_cast; ring
          have hL_le_X : L ≤ (X : ℝ) := (Real.log_le_sub_one_of_pos hXpos).trans (by linarith only)
          have h3 : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
          nlinarith only [h3, h2, hK1_le_L, hL_le_X, hXpos]
        have h := Real.log_le_log hQpos hQ_le_X2
        rw [Real.log_pow] at h
        simpa using h
      have hQ_le_Ns : (Q : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hsI.1 : (0 : ℝ) < (s : ℝ))]
        exact_mod_cast Nat.div_mul_le_self N s
      -- Apply case4_slice_card_le
      have hbase := case4_slice_card_le (K := K) hη0 hγ0 hQ16 (GoodQ s)
        (fun q hq => by
          have hqf := Finset.mem_filter.mp hq
          exact ⟨hqf.1, hqf.2.1, hqf.2.2⟩)
        (hsum_exp Q hQ_ge_Q0)
      -- Bound each factor:
      -- 1) exp (η * K) ≤ exp η * L^(δ/2)
      have hf1 : Real.exp (η * (K : ℝ)) ≤ Real.exp η * L ^ (δ / 2) := by
        have h1 : η * (K : ℝ) ≤ η + (δ / 2) * L2 := by
          have heq : η * (12 * L2 + 1) = η + (δ / 2) * L2 := by dsimp [η]; ring
          have h2 := mul_le_mul_of_nonneg_left hK_hi hη0.le
          linarith only [h2, heq]
        have h2 := Real.exp_le_exp.mpr h1
        have h3 : Real.exp (η + (δ / 2) * L2) = Real.exp η * L ^ (δ / 2) := by
          rw [Real.exp_add, mul_comm (δ / 2) L2, Real.exp_mul, show Real.exp L2 = L from Real.exp_log hLpos]
        exact h2.trans_eq h3
      -- 2) 16 * Q / log Q ≤ 32 * (K + 1) * X / (L * s)
      have hf2 : 16 * (Q : ℝ) / Real.log (Q : ℝ) ≤ (32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ)) := by
        have h1 : 16 * (Q : ℝ) / Real.log (Q : ℝ) ≤ 16 * ((N : ℝ) / (s : ℝ)) / ((1 / 2 : ℝ) * L) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hQ_le_Ns (by norm_num)) (by positivity) hlogQ_ge
        have hNeq : (N : ℝ) = ((K + 1 : ℕ) : ℝ) * (X : ℝ) := by dsimp [N]; push_cast; ring
        have heq : 16 * ((N : ℝ) / (s : ℝ)) / ((1 / 2 : ℝ) * L) =
            (32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ)) := by
          rw [hNeq]; field_simp [hLpos.ne', (show (s : ℝ) ≠ 0 by exact_mod_cast (by omega : s ≠ 0))]; ring
        linarith only [h1, heq]
      -- 3) (log Q)^γ ≤ (2 L)^γ ≤ 2 * exp γ * L^(δ/4)  (in fact 2^γ ≤ 2 ≤ 2 * exp γ)
      have hf3 : (Real.log (Q : ℝ)) ^ γ ≤ 2 * Real.exp γ * L ^ (δ / 4) := by
        have h1 : (Real.log (Q : ℝ)) ^ γ ≤ (2 * L) ^ γ :=
          Real.rpow_le_rpow (by linarith only [hlogQ_ge, hLpos]) hlogQ_le hγ0.le
        rw [Real.mul_rpow (by norm_num) hLpos.le] at h1
        have h2g : (2 : ℝ) ^ γ ≤ 2 * Real.exp γ := by
          have ha : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [γ]; linarith only [hδ4])
          rw [Real.rpow_one] at ha
          have hb : (1 : ℝ) ≤ Real.exp γ := Real.one_le_exp hγ0.le
          linarith only [ha, hb]
        have h3 := mul_le_mul_of_nonneg_right h2g (Real.rpow_nonneg hLpos.le γ)
        exact h1.trans h3
      -- Combine the 3 factors
      have hprod12 : Real.exp (η * (K : ℝ)) * (16 * (Q : ℝ) / Real.log (Q : ℝ)) ≤
          (Real.exp η * L ^ (δ / 2)) * ((32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ))) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
      have hprod123 : Real.exp (η * (K : ℝ)) * (16 * (Q : ℝ) / Real.log (Q : ℝ)) * (Real.log (Q : ℝ)) ^ γ ≤
          ((Real.exp η * L ^ (δ / 2)) * ((32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ)))) *
            (2 * Real.exp γ * L ^ (δ / 4)) :=
        mul_le_mul hprod12 hf3 (by positivity) (by positivity)
      have hpow_combine : L ^ (δ / 2) * L ^ (δ / 4) / L = 1 / L ^ (1 - 3 * δ / 4) := by
        rw [← Real.rpow_add hLpos, show δ / 2 + δ / 4 = 3 * δ / 4 by ring]
        rw [div_eq_div_iff hLpos.ne' (Real.rpow_pos_of_pos hLpos _).ne', one_mul,
          ← Real.rpow_add hLpos, show 3 * δ / 4 + (1 - 3 * δ / 4) = 1 by ring, Real.rpow_one]
      have hsimp : ((Real.exp η * L ^ (δ / 2)) * ((32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ)))) *
            (2 * Real.exp γ * L ^ (δ / 4)) =
          ((64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4)) * (1 / (s : ℝ)) := by
        have hrew : ((Real.exp η * L ^ (δ / 2)) * ((32 * ((K + 1 : ℕ) : ℝ) * (X : ℝ) / L) * (1 / (s : ℝ)))) *
            (2 * Real.exp γ * L ^ (δ / 4)) =
            (64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) * (L ^ (δ / 2) * L ^ (δ / 4) / L) * (1 / (s : ℝ)) := by
          ring
        rw [hrew, hpow_combine]; ring
      exact hbase.trans (hprod123.trans_eq hsimp)
    -- Sum hslice over s ∈ Ssf and apply sum_sqFull_recip_le_four
    have hsum_sf : (∑ s ∈ Ssf, (1 : ℝ) / (s : ℝ)) ≤ 4 :=
      sum_sqFull_recip_le_four (T ^ 7) Ssf fun s hs => Finset.mem_filter.mp hs
    have hV4_step1 : (V4.card : ℝ) ≤
        (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4) := by
      have h1 : (V4.card : ℝ) ≤ ∑ s ∈ Ssf, ((GoodQ s).card : ℝ) := by exact_mod_cast hV4_embed
      have h2 : (∑ s ∈ Ssf, ((GoodQ s).card : ℝ)) ≤
          ((64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4)) *
            (∑ s ∈ Ssf, (1 : ℝ) / (s : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hslice
      have h3 := mul_le_mul_of_nonneg_left hsum_sf
        (by positivity : 0 ≤ (64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4))
      have heq : ((64 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4)) * 4 =
          (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4) := by ring
      linarith only [h1, h2, h3, heq]
    -- Absorb 256 * exp η * exp γ * (K + 1) ≤ (1/4) * L^(δ/4) using hgrowL4
    have hL_L04 : L0_4 ≤ L := le_trans (le_trans (le_max_left L0_4 L0_3) (le_max_left _ _)) hL_ge_L0
    have hcoeff_le : 4 * (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) ≤ L ^ (δ / 4) := by
      have hg4 := hgrowL4 L hL_L04
      have h1 : 4 * (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) ≤ C4 * (12 * L2 + 2) := by
        dsimp [C4]
        have hpos : 0 ≤ 1024 * Real.exp η * Real.exp γ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hK1_hi hpos
        linarith only [hmul]
      exact h1.trans hg4
    have hfinal4 : (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * (X : ℝ) / L ^ (1 - 3 * δ / 4) ≤
        (X : ℝ) / (4 * L ^ (1 - δ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : L ^ (δ / 4) * L ^ (1 - δ) = L ^ (1 - 3 * δ / 4) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have h1 : 4 * (256 * Real.exp η * Real.exp γ * ((K + 1 : ℕ) : ℝ)) * L ^ (1 - δ) ≤ L ^ (1 - 3 * δ / 4) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hXpos.le
      linarith only [h2]
    exact hV4_step1.trans hfinal4
  -- Combine all 4 cases: V ≤ 3 * X / (4 L) + X / (4 L^(1 - δ)) ≤ X / L^(1 - δ) ≤ X / L^(1 - ε)
  have hL_mono1 : L ^ (1 - δ) ≤ L := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16] : (1 : ℝ) ≤ L) (by linarith only [hδ0] : 1 - δ ≤ 1)
    rwa [Real.rpow_one] at h
  have hfrac_L : (X : ℝ) / (4 * L) ≤ (X : ℝ) / (4 * L ^ (1 - δ)) :=
    div_le_div_of_nonneg_left hXpos.le (by positivity) (by linarith only [hL_mono1])
  have hsum4 : (V.card : ℝ) ≤ (X : ℝ) / L ^ (1 - δ) := by
    have h4 : (X : ℝ) / (4 * L ^ (1 - δ)) + (X : ℝ) / (4 * L ^ (1 - δ)) +
        (X : ℝ) / (4 * L ^ (1 - δ)) + (X : ℝ) / (4 * L ^ (1 - δ)) = (X : ℝ) / L ^ (1 - δ) := by ring
    linarith only [hV_card_split, hV1_le, hV2_le, hV3_le, hV4_le, hfrac_L, h4]
  have hL_mono2 : L ^ (1 - ε) ≤ L ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16] : (1 : ℝ) ≤ L) (by linarith only [hδε])
  exact hsum4.trans (div_le_div_of_nonneg_left hXpos.le (by positivity) hL_mono2)

end PillaiErdosTotient
