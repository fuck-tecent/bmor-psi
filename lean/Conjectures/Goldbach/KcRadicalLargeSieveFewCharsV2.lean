import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

namespace KcRadLargeSieveV2

private lemma char_sum_Icc_bound {eps C : ℝ} (heps : 0 < eps) (hC : 1 ≤ C)
    (hqd : ∀ (q H X : ℕ) [NeZero q] [NeZero H], 1 ≤ X →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (if n.Coprime H then (1 : ℂ) else 0)‖ ≤
          C * ((q : ℝ) * (H : ℝ)) ^ eps * (X : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + eps))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)‖ ≤
      2 * C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
  have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a
    norm_num
  have hclean : ∀ X : ℕ, 1 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 X, (χ (n : ZMod q) : ℂ)‖ ≤
        C * (q : ℝ) ^ eps * (X : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
    intro X hX
    have h1 := hqd q 1 X hX χ hχ
    rw [hq0a, Nat.cast_one, mul_one] at h1
    refine le_trans (le_of_eq (congrArg norm ?_)) h1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Nat.coprime_one_right]
  have hb1 : 1 ≤ b := le_trans ha hab
  by_cases ha1 : a = 1
  · subst ha1
    have h1 := hclean b hb1
    have hnn : 0 ≤ C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by positivity
    linarith
  · have ha2 : 2 ≤ a := by omega
    have ham1 : 1 ≤ a - 1 := by omega
    have hsplit : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Icc] at h1 h2
      omega
    have hsum_split : (∑ n ∈ Finset.Icc 1 b, (χ (n : ZMod q) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 (a - 1), (χ (n : ZMod q) : ℂ)) +
          (∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hsub : (∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 b, (χ (n : ZMod q) : ℂ)) -
          (∑ n ∈ Finset.Icc 1 (a - 1), (χ (n : ZMod q) : ℂ)) := by
      rw [hsum_split]; ring
    rw [hsub]
    have h1 := hclean b hb1
    have h2 := hclean (a - 1) ham1
    have hmono : ((a - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
      exact_mod_cast (show a - 1 ≤ b by omega)
    have h2' : C * (q : ℝ) ^ eps * ((a - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤
        C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    exact (norm_sub_le _ _).trans (by linarith)


private lemma mul_conj_char {q : ℕ} [NeZero q] (ψ₁ ψ₂ : DirichletCharacter ℂ q) (n : ℕ) :
    ψ₁ (n : ZMod q) * (starRingEnd ℂ) (ψ₂ (n : ZMod q)) = (ψ₁ * ψ₂⁻¹) (n : ZMod q) := by
  by_cases hu : IsUnit (n : ZMod q)
  · obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    have hinv : (starRingEnd ℂ) (ψ₂ (u : ZMod q)) = ψ₂⁻¹ (u : ZMod q) := by
      have h1 : ‖ψ₂ (u : ZMod q)‖ = 1 := by
        have hpow : ∃ k : ℕ, 0 < k ∧ (ψ₂ (u : ZMod q)) ^ k = 1 := by
          refine ⟨Fintype.card (ZMod q)ˣ, Fintype.card_pos, ?_⟩
          rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        obtain ⟨k, hk, hpk⟩ := hpow
        have hn : ‖ψ₂ (u : ZMod q)‖ ^ k = 1 := by
          rw [← norm_pow, hpk, norm_one]
        have hnn : 0 ≤ ‖ψ₂ (u : ZMod q)‖ := norm_nonneg _
        rcases lt_trichotomy ‖ψ₂ (u : ZMod q)‖ 1 with hlt | heq | hgt
        · exfalso
          have : ‖ψ₂ (u : ZMod q)‖ ^ k < 1 ^ k := pow_lt_pow_left₀ hlt hnn hk.ne'
          rw [one_pow] at this; linarith
        · exact heq
        · exfalso
          have : 1 ^ k < ‖ψ₂ (u : ZMod q)‖ ^ k := pow_lt_pow_left₀ hgt zero_le_one hk.ne'
          rw [one_pow] at this; linarith
      have hmul_conj : ψ₂ (u : ZMod q) * (starRingEnd ℂ) (ψ₂ (u : ZMod q)) = 1 := by
        rw [Complex.mul_conj', h1]; norm_num
      have hmul_inv : ψ₂ (u : ZMod q) * ψ₂⁻¹ (u : ZMod q) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
      have hne : ψ₂ (u : ZMod q) ≠ 0 := by intro h; rw [h, zero_mul] at hmul_inv; exact zero_ne_one hmul_inv
      exact mul_left_cancel₀ hne (hmul_conj.trans hmul_inv.symm)
    rw [hinv, MulChar.mul_apply]
  · rw [MulChar.map_nonunit ψ₁ hu, MulChar.map_nonunit (ψ₁ * ψ₂⁻¹) hu, zero_mul]

private lemma halasz_montgomery_chars {q : ℕ} [NeZero q] (I : Finset ℕ)
    (T : Finset (DirichletCharacter ℂ q)) (b : ℕ → ℂ) (G : ℝ) (hG : 0 ≤ G)
    (hoff : ∀ ψ₁ ∈ T, ∀ ψ₂ ∈ T, ψ₁ ≠ ψ₂ → ‖∑ n ∈ I, (ψ₁ * ψ₂⁻¹) (n : ZMod q)‖ ≤ G) :
    (∑ ψ ∈ T, ‖∑ n ∈ I, b n * ψ (n : ZMod q)‖ ^ 2) ≤
      ((I.card : ℝ) + (T.card : ℝ) * G) * ∑ n ∈ I, ‖b n‖ ^ 2 := by
  let S : ℝ := ∑ ψ ∈ T, ‖∑ n ∈ I, b n * ψ (n : ZMod q)‖ ^ 2
  let c : DirichletCharacter ℂ q → ℂ := fun ψ => (starRingEnd ℂ) (∑ n ∈ I, b n * ψ (n : ZMod q))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [show (∑ ψ ∈ T, ‖∑ n ∈ I, b n * ψ (n : ZMod q)‖ ^ 2) = S from rfl, hS0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hS_eq : (S : ℂ) = ∑ n ∈ I, b n * ∑ ψ ∈ T, c ψ * ψ (n : ZMod q) := by
    have h1 : (S : ℂ) = ∑ ψ ∈ T, c ψ * ∑ n ∈ I, b n * ψ (n : ZMod q) := by
      dsimp only [S, c]
      push_cast
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Complex.conj_mul']
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun ψ _ => by ring
  have hS_le : S ≤ ∑ n ∈ I, ‖b n‖ * ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
    rw [h1, hS_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
  have hCS : S ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 := by
    calc S ^ 2 ≤ (∑ n ∈ I, ‖b n‖ * ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖) ^ 2 :=
          pow_le_pow_left₀ hS_nn hS_le 2
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq I _ _
  have hdual_eq : ((∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      ∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, c ψ₁ * (starRingEnd ℂ) (c ψ₂) * ∑ n ∈ I, (ψ₁ * ψ₂⁻¹) (n : ZMod q) := by
    push_cast
    have hexp : ∀ n ∈ I, ((‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ : ℂ) ^ 2) =
        ∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, c ψ₁ * (starRingEnd ℂ) (c ψ₂) * (ψ₁ * ψ₂⁻¹) (n : ZMod q) := by
      intro n _
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ₂ _ => ?_
      rw [map_mul, ← mul_conj_char ψ₁ ψ₂ n]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ₂ _ => ?_
    rw [← Finset.mul_sum]
  have hdual_le : (∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2) ≤
      ((I.card : ℝ) + (T.card : ℝ) * G) * S := by
    have hnn : 0 ≤ ∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2) =
        ‖((∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [h1, hdual_eq]
    have htri : ‖∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, c ψ₁ * (starRingEnd ℂ) (c ψ₂) * ∑ n ∈ I, (ψ₁ * ψ₂⁻¹) (n : ZMod q)‖ ≤
        ∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, (if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else G * (‖c ψ₁‖ * ‖c ψ₂‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ₁ hψ₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ₂ hψ₂ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj (c ψ₂)]
      by_cases heq : ψ₁ = ψ₂
      · subst heq
        rw [ite_eq_left rfl]
        have hI : ‖∑ n ∈ I, (ψ₁ * ψ₁⁻¹) (n : ZMod q)‖ ≤ (I.card : ℝ) := by
          calc ‖∑ n ∈ I, (ψ₁ * ψ₁⁻¹) (n : ZMod q)‖ ≤ ∑ n ∈ I, ‖(ψ₁ * ψ₁⁻¹) (n : ZMod q)‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ I, (1 : ℝ) := Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one _ _
            _ = (I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        calc ‖c ψ₁‖ * ‖c ψ₁‖ * ‖∑ n ∈ I, (ψ₁ * ψ₁⁻¹) (n : ZMod q)‖
            ≤ ‖c ψ₁‖ * ‖c ψ₁‖ * (I.card : ℝ) := mul_le_mul_of_nonneg_left hI (by positivity)
          _ = (I.card : ℝ) * ‖c ψ₁‖ ^ 2 := by ring
      · rw [ite_eq_right heq]
        have ho := hoff ψ₁ hψ₁ ψ₂ hψ₂ heq
        calc ‖c ψ₁‖ * ‖c ψ₂‖ * ‖∑ n ∈ I, (ψ₁ * ψ₂⁻¹) (n : ZMod q)‖
            ≤ ‖c ψ₁‖ * ‖c ψ₂‖ * G := mul_le_mul_of_nonneg_left ho (by positivity)
          _ = G * (‖c ψ₁‖ * ‖c ψ₂‖) := by ring
    refine htri.trans ?_
    have hsplit : ∀ ψ₁ ∈ T, ∀ ψ₂ ∈ T,
        (if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else G * (‖c ψ₁‖ * ‖c ψ₂‖)) ≤
          (if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else 0) + G * (‖c ψ₁‖ * ‖c ψ₂‖) := by
      intro ψ₁ _ ψ₂ _
      by_cases heq : ψ₁ = ψ₂
      · rw [ite_eq_left heq, ite_eq_left heq]; linarith [show 0 ≤ G * (‖c ψ₁‖ * ‖c ψ₂‖) by positivity]
      · rw [ite_eq_right heq, ite_eq_right heq, zero_add]
    have hsum_c : (∑ ψ ∈ T, ‖c ψ‖ ^ 2) = S := by
      dsimp only [S, c]
      refine Finset.sum_congr rfl fun ψ _ => by rw [Complex.norm_conj]
    have hdiag : (∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else 0) = (I.card : ℝ) * S := by
      rw [← hsum_c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ₁ hψ₁ => ?_
      rw [Finset.sum_ite_eq T ψ₁ (fun _ => (I.card : ℝ) * ‖c ψ₁‖ ^ 2), ite_eq_left hψ₁]
    have hoff_sum : (∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, G * (‖c ψ₁‖ * ‖c ψ₂‖)) ≤ (T.card : ℝ) * G * S := by
      have hfactor : (∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, G * (‖c ψ₁‖ * ‖c ψ₂‖)) = G * (∑ ψ ∈ T, ‖c ψ‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hfactor]
      have hcsT : (∑ ψ ∈ T, ‖c ψ‖) ^ 2 ≤ (T.card : ℝ) * S := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun ψ => ‖c ψ‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        exact h.trans_eq (by rw [hsum_c])
      calc G * (∑ ψ ∈ T, ‖c ψ‖) ^ 2 ≤ G * ((T.card : ℝ) * S) := mul_le_mul_of_nonneg_left hcsT hG
        _ = (T.card : ℝ) * G * S := by ring
    calc (∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else G * (‖c ψ₁‖ * ‖c ψ₂‖))
        ≤ ∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, ((if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else 0) + G * (‖c ψ₁‖ * ‖c ψ₂‖)) :=
          Finset.sum_le_sum fun ψ₁ hψ₁ => Finset.sum_le_sum fun ψ₂ hψ₂ => hsplit ψ₁ hψ₁ ψ₂ hψ₂
      _ = (∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, if ψ₁ = ψ₂ then (I.card : ℝ) * ‖c ψ₁‖ ^ 2 else 0) +
            ∑ ψ₁ ∈ T, ∑ ψ₂ ∈ T, G * (‖c ψ₁‖ * ‖c ψ₂‖) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (I.card : ℝ) * S + (T.card : ℝ) * G * S := add_le_add (le_of_eq hdiag) hoff_sum
      _ = ((I.card : ℝ) + (T.card : ℝ) * G) * S := by ring
  have hS2 : S * S ≤ (((I.card : ℝ) + (T.card : ℝ) * G) * ∑ n ∈ I, ‖b n‖ ^ 2) * S := by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖∑ ψ ∈ T, c ψ * ψ (n : ZMod q)‖ ^ 2 := hCS
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (((I.card : ℝ) + (T.card : ℝ) * G) * S) :=
          mul_le_mul_of_nonneg_left hdual_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (((I.card : ℝ) + (T.card : ℝ) * G) * ∑ n ∈ I, ‖b n‖ ^ 2) * S := by ring
  exact le_of_mul_le_mul_right hS2 hS_pos

private lemma cb_pos_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    0 < 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ))) ∧
    1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ))) ≤ 1 / 100 := by
  have h2400 : (4800 : ℝ) ≤ 2400 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog : (1 : ℝ) ≤ Real.log (6 * (2400 / δ)) := by
    have h1 : Real.exp 1 ≤ 6 * (2400 / δ) := by linarith [Real.exp_one_lt_three]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hden : (100 : ℝ) ≤ 8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)) := by
    have hsq : (100 : ℝ) ≤ 8 * (3 * (2400 / δ)) ^ 2 := by nlinarith
    nlinarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hden⟩

theorem core : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M₂ : ℝ, (N : ℝ) ^ δ ≤ M₂ → M₂ ≤ (N : ℝ) →
        ∀ [NeZero (N * κ)] (T : Finset (DirichletCharacter ℂ (N * κ))),
          (T.card : ℝ) ≤ M₂ ^ (cb δ) →
        ∀ (bn : ℕ → ℂ), ∀ a b : ℕ, M₂ < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M₂ →
        (∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b, bn n * (ψ ((n : ℕ) : ZMod (N * κ)) : ℂ)‖ ^ 2) ≤
          4 * M₂ * ∑ n ∈ Finset.Icc a b, ‖bn n‖ ^ 2) := by
  classical
  dsimp only
  intro As hAs A₀ hA₀ δ hδ0 hδ1
  let eps : ℝ := δ / 16
  have heps : 0 < eps := by positivity
  obtain ⟨C, hC, hqd⟩ := GoldbachQuasiRh.qd8 (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  have ht1 : Filter.Tendsto (fun L : ℝ => L ^ (A₀ * eps) * Real.exp (-(δ / 10) * L))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A₀ * eps) (δ / 10) (by positivity)
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      L ^ (A₀ * eps) * Real.exp (-(δ / 10) * L) ≤ 1 / (4 * C) ∧ 1 ≤ L :=
    (ht1.eventually (ge_mem_nhds (by positivity))).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈Real.exp (max L₀ 1)⌉₊ + 3, by omega, ?_⟩
  intro N hN _hrad κ hκ1 hκL M₂ hMlo hMhi inst T hT bn a b ha hab hb
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLge : max L₀ 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h1 : Real.exp (max L₀ 1) ≤ (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈Real.exp (max L₀ 1)⌉₊ ≤ N by omega)
    linarith
  obtain ⟨hdec_L, hL1⟩ := hL₀ (Real.log (N : ℝ)) (le_trans (le_max_left _ _) hLge)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hM1 : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow (by linarith) hδ0.le) hMlo
  have hMpos : 0 < M₂ := by linarith
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ (a : ℝ) := (lt_of_le_of_lt hM1 ha).le
    exact_mod_cast this
  obtain ⟨hcb_pos, hcb_le⟩ := cb_pos_le δ hδ0 hδ1
  set cb : ℝ := 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
  have hoff : ∀ ψ₁ ∈ T, ∀ ψ₂ ∈ T, ψ₁ ≠ ψ₂ →
      ‖∑ n ∈ Finset.Icc a b, (ψ₁ * ψ₂⁻¹) (n : ZMod (N * κ))‖ ≤ M₂ ^ (1 - 2 * cb) := by
    intro ψ₁ _ ψ₂ _ hne
    have hχ : ψ₁ * ψ₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
    refine (char_sum_Icc_bound heps hC hqd (ψ₁ * ψ₂⁻¹) hχ ha1 hab).trans ?_
    have hb_rpow : (b : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 * M₂ ^ ((3 : ℝ) / 4 + eps) := by
      have h1 : (b : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 * M₂) ^ ((3 : ℝ) / 4 + eps) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by positivity)
      rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
      have h2 : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 := by
        have : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [eps]; linarith)
        rwa [Real.rpow_one] at this
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hMpos.le _))
    have hq_rpow : ((N * κ : ℕ) : ℝ) ^ eps ≤ M₂ ^ ((1 : ℝ) / 16) * (Real.log (N : ℝ)) ^ (A₀ * eps) := by
      rw [Nat.cast_mul, Real.mul_rpow hNpos.le (Nat.cast_nonneg κ)]
      have h1 : (N : ℝ) ^ eps ≤ M₂ ^ ((1 : ℝ) / 16) := by
        calc (N : ℝ) ^ eps = ((N : ℝ) ^ δ) ^ ((1 : ℝ) / 16) := by
              rw [← Real.rpow_mul hNpos.le]; congr 1; dsimp only [eps]; ring
          _ ≤ M₂ ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hMlo (by norm_num)
      have h2 : (κ : ℝ) ^ eps ≤ (Real.log (N : ℝ)) ^ (A₀ * eps) := by
        calc (κ : ℝ) ^ eps ≤ ((Real.log (N : ℝ)) ^ A₀) ^ eps :=
              Real.rpow_le_rpow (Nat.cast_nonneg κ) hκL heps.le
          _ = (Real.log (N : ℝ)) ^ (A₀ * eps) := by rw [← Real.rpow_mul hLpos.le]
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hMpos.le _)
    have hexp_M : M₂ ^ ((1 : ℝ) / 16) * M₂ ^ ((3 : ℝ) / 4 + eps) ≤ M₂ ^ ((27 : ℝ) / 32) := by
      rw [← Real.rpow_add hMpos]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by dsimp only [eps]; linarith)
    have hM_save : M₂ ^ (-(1 : ℝ) / 10) ≤ Real.exp (-(δ / 10) * Real.log (N : ℝ)) := by
      calc M₂ ^ (-(1 : ℝ) / 10) ≤ ((N : ℝ) ^ δ) ^ (-(1 : ℝ) / 10) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos δ) hMlo (by norm_num)
        _ = (N : ℝ) ^ (-(δ / 10)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        _ = Real.exp (-(δ / 10) * Real.log (N : ℝ)) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
    have hsmall : 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M₂ ^ (-(1 : ℝ) / 10) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hM_save (show 0 ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) by positivity)
      refine h1.trans ?_
      calc 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(δ / 10) * Real.log (N : ℝ))
          = (4 * C) * ((Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(δ / 10) * Real.log (N : ℝ))) := by ring
        _ ≤ (4 * C) * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hdec_L (by positivity)
        _ = 1 := by field_simp [(show (4 * C : ℝ) ≠ 0 by linarith)]
    have hfinal_exp : M₂ ^ ((27 : ℝ) / 32) = M₂ ^ (-(1 : ℝ) / 10) * M₂ ^ ((151 : ℝ) / 160) := by
      rw [← Real.rpow_add hMpos]; congr 1; norm_num
    have htarget_exp : M₂ ^ ((151 : ℝ) / 160) ≤ M₂ ^ (1 - 2 * cb) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    calc 2 * C * ((N * κ : ℕ) : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps)
        ≤ 2 * C * (M₂ ^ ((1 : ℝ) / 16) * (Real.log (N : ℝ)) ^ (A₀ * eps)) * (2 * M₂ ^ ((3 : ℝ) / 4 + eps)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow (by positivity)) hb_rpow
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * (M₂ ^ ((1 : ℝ) / 16) * M₂ ^ ((3 : ℝ) / 4 + eps)) := by ring
      _ ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M₂ ^ ((27 : ℝ) / 32) :=
          mul_le_mul_of_nonneg_left hexp_M (by positivity)
      _ = (4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M₂ ^ (-(1 : ℝ) / 10)) * M₂ ^ ((151 : ℝ) / 160) := by
          rw [hfinal_exp]; ring
      _ ≤ 1 * M₂ ^ ((151 : ℝ) / 160) := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hMpos.le _)
      _ = M₂ ^ ((151 : ℝ) / 160) := one_mul _
      _ ≤ M₂ ^ (1 - 2 * cb) := htarget_exp
  have hHM := halasz_montgomery_chars (Finset.Icc a b) T bn (M₂ ^ (1 - 2 * cb))
    (Real.rpow_nonneg hMpos.le _) hoff
  refine hHM.trans ?_
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * M₂ := by
    rw [Nat.card_Icc]
    have hsub : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hsub]
    linarith
  have hTG : (T.card : ℝ) * M₂ ^ (1 - 2 * cb) ≤ M₂ := by
    calc (T.card : ℝ) * M₂ ^ (1 - 2 * cb)
        ≤ M₂ ^ cb * M₂ ^ (1 - 2 * cb) :=
          mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hMpos.le _)
      _ = M₂ ^ (1 - cb) := by rw [← Real.rpow_add hMpos]; congr 1; ring
      _ ≤ M₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = M₂ := Real.rpow_one M₂
  have hcoef : ((Finset.Icc a b).card : ℝ) + (T.card : ℝ) * M₂ ^ (1 - 2 * cb) ≤ 4 * M₂ := by linarith
  exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end KcRadLargeSieveV2

theorem Conjectures.Goldbach.KcRadicalLargeSieveFewCharsV2 : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M₂ : ℝ, (N : ℝ) ^ δ ≤ M₂ → M₂ ≤ (N : ℝ) →
        ∀ [NeZero (N * κ)] (T : Finset (DirichletCharacter ℂ (N * κ))),
          (T.card : ℝ) ≤ M₂ ^ (cb δ) →
        ∀ (bn : ℕ → ℂ), ∀ a b : ℕ, M₂ < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M₂ →
        (∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b, bn n * (ψ ((n : ℕ) : ZMod (N * κ)) : ℂ)‖ ^ 2) ≤
          4 * M₂ * ∑ n ∈ Finset.Icc a b, ‖bn n‖ ^ 2) := by
  exact KcRadLargeSieveV2.core
