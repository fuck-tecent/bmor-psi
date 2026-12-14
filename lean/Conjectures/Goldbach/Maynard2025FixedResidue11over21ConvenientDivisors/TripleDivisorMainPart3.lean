import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMainPart2
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset Filter
open scoped BigOperators Classical
noncomputable section
private lemma fsumBox_k2_k3_bound {ε c₁ : ℝ} {C_k3 C_d1 : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hCk3 : 0 < C_k3) (hCd1 : 0 < C_d1)
    (hK3_thm : ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max : ℕ)
        (P₁ P₂ P₃ : ℕ → Prop) (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ R₀ → R₀ ≤ R →
        1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ → 1 ≤ M_max →
        M_fin ⊆ Finset.Icc 1 M_max →
        (∀ q r, ‖c q r‖ ≤ 1) → (∀ m ∈ M_fin, ‖α m‖ ≤ 1) →
        let X : ℝ := ((Q * R * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ)
        ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2 ≤
          C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X ^ (ε / 100) *
            ((Q : ℝ) ^ 2 * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) +
             (Q : ℝ) ^ ((5 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 +
             ((Q : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) * (Real.log (R : ℝ) + 1) *
               (M_max : ℝ) ^ 2 * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) ^ 2))
    (hdiv1 : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ 1 ≤ C_d1 * (n : ℝ) ^ (ε / 40))
    {x Q R N₁ N₂ N₃ M Q_a R_a S_H Y_d C_1 C_2 C_3 X_max : ℝ}
    (hx : 16 ≤ x) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R) (hM : 1 / 2 ≤ M)
    (hN3_pos : 0 < N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁)
    (hprod_lo : c₁ * x ≤ N₁ * N₂ * N₃ * M)
    (hQa_pos : 0 < Q_a) (hRa_pos : 0 < R_a) (hRa_le : R_a ≤ 4 * Q * R) (hQR_le_QaRa : Q * R ≤ Q_a * R_a)
    (hSH : 1 ≤ S_H) (hYd : 1 ≤ Y_d) (hC1 : 0 < C_1) (hC2 : 0 < C_2) (hC3 : 0 < C_3) (hXmax : 1 ≤ X_max)
    (hI1 : Q_a ^ 3 * R_a ^ 2 * M * N₁ ≤ C_1 * x ^ (2 - 15 * ε))
    (hI2 : Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁) ≤ C_2 * x ^ (-(15 * ε)))
    (hI3 : Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2 ≤ C_3 * x ^ (2 - 15 * ε))
    (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ L₁ U₁ L₂ U₂ M_max : ℕ)
    (σ₁ σ₂ σ₃ : ℤ) (hσ₁ : σ₁ = -1 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1) (hσ₃ : σ₃ = -1 ∨ σ₃ = 1)
    (b₁ b₂ b₃ : ZMod d) (M_fin : Finset ℕ) (w_q : ℕ → ℂ) (c_pair : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (hd : 1 ≤ d) (hQ₀ : 1 ≤ Q₀) (hQ' : Q₀ ≤ Q') (hQ'_le : (Q' : ℝ) ≤ 4 * Q * R)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃) (hMmax : 1 ≤ M_max)
    (hMsub : M_fin ⊆ Finset.Icc 1 M_max) (hM_ub : (M_max : ℝ) ≤ 2 * Y_d * M)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hU1_rat : U₁ ≤ 4 * L₁) (hU2_rat : U₂ ≤ 4 * L₂)
    (hU1_ub : (U₁ : ℝ) ≤ Q_a) (hU2_ub : (U₂ : ℝ) ≤ R_a)
    (hH1_ub : (H₁ : ℝ) ≤ S_H * (Q * R) / N₃) (hH2_ub : (H₂ : ℝ) ≤ S_H * (Q * R) / N₂)
    (hH3_ub : (H₃ : ℝ) ≤ S_H * (Q * R) / N₁)
    (hX_ub : ((U₁ * U₂ * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ) ≤ X_max)
    (hw_le : ∀ q ∈ Finset.Icc Q₀ Q', ‖w_q q‖ ≤ 1)
    (hc_le : ∀ q₁ q₂, ‖c_pair q₁ q₂‖ ≤ 1)
    (hα_le : ∀ m ∈ M_fin, ‖α m‖ ≤ 1)
    (hsq_supp : ∀ q,
      (w_q q * ∑ q₁ ∈ Finset.Icc L₁ U₁, ∑ q₂ ∈ Finset.Icc L₂ U₂, if q₁ * q₂ = q then c_pair q₁ q₂ else 0) ≠ 0 →
      Squarefree q) :
    let c_merged (q : ℕ) : ℂ :=
      w_q q * ∑ q₁ ∈ Finset.Icc L₁ U₁, ∑ q₂ ∈ Finset.Icc L₂ U₂, if q₁ * q₂ = q then c_pair q₁ q₂ else 0
    let K3_pref : ℝ :=
      C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X_max ^ (ε / 100) *
        (Real.log (4 * Q * R) + 1) * (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁)
    ‖FsumBox a d Q₀ Q' H₁ H₂ H₃ σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin c_merged α‖ ≤
      (Q' : ℝ) * (C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2))) *
        (Real.log (H₁ : ℝ) + 1) * (Real.log (Q' : ℝ) + 1) ^ 8 := by
  intro c_merged K3_pref
  have hx_pos : 0 < x := by linarith
  have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
  have hlogH_nn : 0 ≤ Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast Nat.mul_pos hH₁ hH₂ : (1 : ℝ) ≤ ((H₁ * H₂ : ℕ) : ℝ))]
  have hlog4QR_nn : 0 ≤ Real.log (4 * Q * R) + 1 := by
    linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 4 * Q * R)]
  have hmin_pos : 0 < min (c₁ ^ 2) c₁ := lt_min (sq_pos_of_pos hc₁) hc₁
  have hK3_pref_nn : 0 ≤ K3_pref := by dsimp only [K3_pref]; positivity
  let B_K2 : ℝ := C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2))
  have hBK2_nn : 0 ≤ B_K2 := by dsimp only [B_K2]; positivity
  rw [FsumBox_eq_FsumBoxSqfree hsq_supp]
  refine triple_K2_common_factors a d Q₀ Q' H₁ H₂ H₃ hd hQ₀ hQ' hH₁ hH₂ hH₃ hσ₁ hσ₂ hσ₃ b₁ b₂ b₃ M_fin
    c_merged α hBK2_nn ?_
  intro d₀ d₁ e₁ e₂ e₃ b₁' b₂' b₃' hd0 _ hd1 hd01_le hsq01 _ he1 he2 he3 _ _
  have hd01_pos : 1 ≤ d₀ * d₁ := Nat.mul_pos hd0 hd1
  have he1_pos : 1 ≤ e₁ := Nat.pos_of_dvd_of_pos he1 hd1
  have he2_pos : 1 ≤ e₂ := Nat.pos_of_dvd_of_pos he2 hd1
  have he3_pos : 1 ≤ e₃ := Nat.pos_of_dvd_of_pos he3 hd1
  have htau_01 : ((d₀ * d₁).divisors.card : ℝ) ≤ C_d1 * (4 * Q * R) ^ (ε / 40) := by
    have h1 := hdiv1 (d₀ * d₁) hd01_pos
    rw [pow_one] at h1
    have hle : ((d₀ * d₁ : ℕ) : ℝ) ≤ 4 * Q * R := (Nat.cast_le.mpr hd01_le).trans hQ'_le
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith)) hCd1.le)
  let B_each : ℝ :=
    Real.sqrt K3_pref * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2)) *
      ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ)))
  have hB_each_nn : 0 ≤ B_each := by dsimp only [B_each]; positivity
  have hK2_pair := norm_K2Sum_pair_le a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ L₁ U₁ L₂ U₂
    σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c_pair w_q α hd hQ₀ hQ' hd0 hd1 hsq01 he1 he2 he3 hσ₁ hσ₂ hσ₃ hL₁ hL₂
    hw_le hc_le hB_each_nn ?_
  · refine hK2_pair.trans ?_
    have h1 := mul_le_mul_of_nonneg_right htau_01 hB_each_nn
    refine h1.trans_eq ?_
    dsimp only [B_K2, B_each]; ring
  · intro a₁ ha1_dvd ha1_pos a₂ Q₁_lo Q₁_hi Q₂_lo Q₂_hi hQ1_lo hQ1_le hQ2_lo hQ2_le c_k3 hc_k3
    have ha12 : a₁ * a₂ = d₀ * d₁ := Nat.mul_div_cancel' ha1_dvd
    have ha2_pos : 1 ≤ a₂ := Nat.div_pos (Nat.le_of_dvd hd01_pos ha1_dvd) ha1_pos
    by_cases hHpos : 1 ≤ H₁ / (d₀ * e₁) ∧ 1 ≤ H₂ / (d₀ * e₂) ∧ 1 ≤ H₃ / (d₀ * e₃)
    · obtain ⟨hH1', hH2', hH3'⟩ := hHpos
      have hα'_le : ∀ m ∈ M_fin, ‖(if Nat.Coprime m (d₀ * d₁) then α m else 0)‖ ≤ 1 := fun m hm => by
        split_ifs
        · exact hα_le m hm
        · rw [norm_zero]; exact zero_le_one
      have hK3_sq := hK3_thm (σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) ((d * d₁) ^ 3)
        Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃)) M_max
        (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (d₁ / e₁))
        (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (d₁ / e₂))
        (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (d₁ / e₃))
        M_fin c_k3 (fun m => if Nat.Coprime m (d₀ * d₁) then α m else 0)
        hQ1_lo hQ1_le hQ2_lo hQ2_le hH1' hH2' hH3' hMmax hMsub hc_k3 hα'_le
      have hQ1_rat : Q₁_hi ≤ 4 * Q₁_lo := by
        have h1 : a₁ * Q₁_hi ≤ a₁ * (4 * Q₁_lo) := by
          have ha1_hi : a₁ * Q₁_hi ≤ U₁ := Nat.mul_div_le U₁ a₁
          have ha1_lo : L₁ ≤ a₁ * Q₁_lo := by
            have hdm := Nat.div_add_mod (L₁ + a₁ - 1) a₁
            have hmod := Nat.mod_lt (L₁ + a₁ - 1) ha1_pos
            dsimp only [Q₁_lo]; omega
          calc a₁ * Q₁_hi ≤ U₁ := ha1_hi
            _ ≤ 4 * L₁ := hU1_rat
            _ ≤ 4 * (a₁ * Q₁_lo) := Nat.mul_le_mul_left 4 ha1_lo
            _ = a₁ * (4 * Q₁_lo) := by ring
        exact Nat.le_of_mul_le_mul_left h1 ha1_pos
      have hQ2_rat : Q₂_hi ≤ 4 * Q₂_lo := by
        have h1 : a₂ * Q₂_hi ≤ a₂ * (4 * Q₂_lo) := by
          have ha2_hi : a₂ * Q₂_hi ≤ U₂ := Nat.mul_div_le U₂ a₂
          have ha2_lo : L₂ ≤ a₂ * Q₂_lo := by
            have hdm := Nat.div_add_mod (L₂ + a₂ - 1) a₂
            have hmod := Nat.mod_lt (L₂ + a₂ - 1) ha2_pos
            dsimp only [Q₂_lo]; omega
          calc a₂ * Q₂_hi ≤ U₂ := ha2_hi
            _ ≤ 4 * L₂ := hU2_rat
            _ ≤ 4 * (a₂ * Q₂_lo) := Nat.mul_le_mul_left 4 ha2_lo
            _ = a₂ * (4 * Q₂_lo) := by ring
        exact Nat.le_of_mul_le_mul_left h1 ha2_pos
      have hQ1a : (Q₁_hi : ℝ) * (a₁ : ℝ) ≤ Q_a := by
        have h1 : Q₁_hi * a₁ ≤ U₁ := by rw [Nat.mul_comm]; exact Nat.mul_div_le U₁ a₁
        exact (by exact_mod_cast h1 : (Q₁_hi : ℝ) * (a₁ : ℝ) ≤ (U₁ : ℝ)).trans hU1_ub
      have hQ2a : (Q₂_hi : ℝ) * (a₂ : ℝ) ≤ R_a := by
        have h1 : Q₂_hi * a₂ ≤ U₂ := by rw [Nat.mul_comm]; exact Nat.mul_div_le U₂ a₂
        exact (by exact_mod_cast h1 : (Q₂_hi : ℝ) * (a₂ : ℝ) ≤ (U₂ : ℝ)).trans hU2_ub
      have hX_le : ((Q₁_hi * Q₂_hi * M_max * (H₁ / (d₀ * e₁)) * (H₂ / (d₀ * e₂)) * (H₃ / (d₀ * e₃)) : ℕ) : ℝ) ≤
          X_max := by
        have hnat : Q₁_hi * Q₂_hi * M_max * (H₁ / (d₀ * e₁)) * (H₂ / (d₀ * e₂)) * (H₃ / (d₀ * e₃)) ≤
            U₁ * U₂ * M_max * H₁ * H₂ * H₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.div_le_self U₁ a₁) (Nat.div_le_self U₂ a₂)) le_rfl)
            (Nat.div_le_self H₁ _)) (Nat.div_le_self H₂ _)) (Nat.div_le_self H₃ _)
        exact (Nat.cast_le.mpr hnat).trans hX_ub
      have halg := h5TripleDivisorMain_k3_term_algebra_bound hx hε hc₁ hQ hR hN3_pos hN32 hN21 hM hprod_lo
        hQa_pos hRa_pos hQR_le_QaRa hRa_le hCk3 hC1 hC2 hC3 hSH hYd
        hQ1_lo hQ1_le hQ1_rat hQ2_lo hQ2_le hQ2_rat
        hd0 hd1 he1 he2 he3 ha1_pos ha2_pos ha12
        hQ1a hQ2a hH1' hH2' hH3' hMmax hH1_ub hH2_ub hH3_ub hM_ub hI1 hI2 hI3
      have hX_pow : ((Q₁_hi * Q₂_hi * M_max * (H₁ / (d₀ * e₁)) * (H₂ / (d₀ * e₂)) * (H₃ / (d₀ * e₃)) : ℕ) : ℝ) ^
          (ε / 100) ≤ X_max ^ (ε / 100) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by linarith)
      have hsq_le :
          ‖K3Sum (σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) ((d * d₁) ^ 3)
            Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
            (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (d₁ / e₁))
            (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (d₁ / e₂))
            (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (d₁ / e₃))
            M_fin c_k3 (fun m => if Nat.Coprime m (d₀ * d₁) then α m else 0)‖ ^ 2 ≤ B_each ^ 2 := by
        have hstep2 :
            C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (Real.log (4 * Q * R) + 1) *
              ((Q₁_hi * Q₂_hi * M_max * (H₁ / (d₀ * e₁)) * (H₂ / (d₀ * e₂)) * (H₃ / (d₀ * e₃)) : ℕ) : ℝ) ^ (ε / 100) *
              (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) *
              (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) *
              ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) ^ 2 ≤
            K3_pref * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) *
              ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) ^ 2 := by
          have hpref_le :
              C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (Real.log (4 * Q * R) + 1) *
                ((Q₁_hi * Q₂_hi * M_max * (H₁ / (d₀ * e₁)) * (H₂ / (d₀ * e₂)) * (H₃ / (d₀ * e₃)) : ℕ) : ℝ) ^ (ε / 100) *
                (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) ≤
              K3_pref := by
            dsimp only [K3_pref]
            rw [mul_right_comm (C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1)) (X_max ^ (ε / 100))]
            have hcs_nn : 0 ≤ 32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁ := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hX_pow (mul_nonneg (mul_nonneg hCk3.le hlogH_nn) hlog4QR_nn)) hcs_nn
          have hnn1 : 0 ≤ M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε)) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref_le hnn1) (sq_nonneg _)
        have hBe2 : B_each ^ 2 =
            K3_pref * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) *
              ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) ^ 2 := by
          dsimp only [B_each]
          have hxsq : (x ^ (-(15 * ε / 2))) ^ 2 = x ^ (-(15 * ε)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK3_pref_nn, hxsq]; ring
        rw [hBe2]
        exact (hK3_sq.trans halg).trans hstep2
      exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq hB_each_nn)
    ·
      have hzero : K3Sum (σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) ((d * d₁) ^ 3)
          Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
          (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (d₁ / e₁))
          (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (d₁ / e₂))
          (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (d₁ / e₃))
          M_fin c_k3 (fun m => if Nat.Coprime m (d₀ * d₁) then α m else 0) = 0 := by
        unfold K3Sum
        rcases not_and_or.mp hHpos with h1 | h23
        · have hemp : Finset.Icc 1 (H₁ / (d₀ * e₁)) = ∅ := Finset.Icc_eq_empty (by omega)
          simp [hemp]
        · rcases not_and_or.mp h23 with h2 | h3
          · have hemp : Finset.Icc 1 (H₂ / (d₀ * e₂)) = ∅ := Finset.Icc_eq_empty (by omega)
            simp [hemp]
          · have hemp : Finset.Icc 1 (H₃ / (d₀ * e₃)) = ∅ := Finset.Icc_eq_empty (by omega)
            simp [hemp]
      rw [hzero, norm_zero]; exact hB_each_nn


private lemma smooth_slot_props {x ε C_sm N : ℝ} {d L U : ℕ}
    (hx1 : 1 ≤ x) (hε : 0 < ε) (hlog_ge1 : 1 ≤ Real.log x + 1)
    (hN : x ^ ε ≤ N) (hd : 1 ≤ d) (hU : U ≤ ⌊2 * N⌋₊)
    (hAB : (L : ℝ) + 5 * (N / (Real.log x + 1) ^ C_sm) ≤ (U : ℝ) - 5 * (N / (Real.log x + 1) ^ C_sm)) :
    let Δ := N / (Real.log x + 1) ^ C_sm
    let A' := ((L : ℝ) + 5 * Δ) / (d : ℝ)
    let B' := ((U : ℝ) - 5 * Δ) / (d : ℝ)
    let Δ' := Δ / (d : ℝ)
    let N' := ⌊2 * N / (d : ℝ)⌋₊ + 1
    0 < Δ' ∧ 4 * Δ' ≤ A' ∧ A' ≤ B' ∧ B' + 5 * Δ' ≤ (N' : ℝ) ∧
    0 ≤ B' - A' + 4 * Δ' ∧ B' - A' + 4 * Δ' ≤ 2 * N / (d : ℝ) ∧
    (B' - A' + 4 * Δ') / Δ' ≤ 2 * (Real.log x + 1) ^ C_sm ∧
    B' + 3 * Δ' ≤ 2 * N / (d : ℝ) ∧ (N' : ℝ) ≤ 3 * N := by
  intro Δ A' B' Δ' N'
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN
  have hLsm_pos : 0 < (Real.log x + 1) ^ C_sm := Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _
  have hΔ_pos : 0 < Δ := div_pos hN_pos hLsm_pos
  have hΔ'_pos : 0 < Δ' := div_pos hΔ_pos hd_pos
  have hU_le : (U : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by linarith only [hN_pos]))
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  refine ⟨hΔ'_pos, ?_, div_le_div_of_nonneg_right hAB hd_pos.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [A', Δ']; rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd_pos]; linarith only [hΔ_pos, hL_nn]
  · dsimp only [B', Δ', N']
    have h1 : B' + 5 * Δ' = (U : ℝ) / (d : ℝ) := by dsimp only [B', Δ']; field_simp [hd_pos.ne']; ring
    rw [h1]
    exact (div_le_div_of_nonneg_right hU_le hd_pos.le).trans (by push_cast; exact (Nat.lt_floor_add_one _).le)
  · have := div_le_div_of_nonneg_right hAB hd_pos.le; dsimp only [A', B']; linarith only [this, hΔ'_pos]
  · have h1 : B' - A' + 4 * Δ' = ((U : ℝ) - (L : ℝ) - 6 * Δ) / (d : ℝ) := by
      dsimp only [A', B', Δ']; field_simp [hd_pos.ne']; ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [hU_le, hΔ_pos, hL_nn]) hd_pos.le
  · have h1 : B' - A' + 4 * Δ' ≤ 2 * N / (d : ℝ) := by
      have heq : B' - A' + 4 * Δ' = ((U : ℝ) - (L : ℝ) - 6 * Δ) / (d : ℝ) := by
        dsimp only [A', B', Δ']; field_simp [hd_pos.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hU_le, hΔ_pos, hL_nn]) hd_pos.le
    refine (div_le_div_of_nonneg_right h1 hΔ'_pos.le).trans_eq ?_
    dsimp only [Δ', Δ]; field_simp [hd_pos.ne', hN_pos.ne', hLsm_pos.ne']
  · have h1 : B' + 3 * Δ' = ((U : ℝ) - 2 * Δ) / (d : ℝ) := by
      dsimp only [B', Δ']; field_simp [hd_pos.ne']; ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [hU_le, hΔ_pos]) hd_pos.le
  · dsimp only [N']; push_cast
    have h1 : (⌊2 * N / (d : ℝ)⌋₊ : ℝ) ≤ 2 * N / (d : ℝ) := Nat.floor_le (div_nonneg (by linarith only [hN_pos]) hd_pos.le)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : 2 * N / (d : ℝ) ≤ 2 * N := div_le_self (by linarith only [hN_pos]) hd_ge1
    have hN_ge1 : 1 ≤ N := (Real.one_le_rpow hx1 hε.le).trans hN
    linarith only [h1, h2, hN_ge1]


private lemma smooth_H_props {x ε C_sm Q R N : ℝ} {d : ℕ}
    (hx1 : 1 ≤ x) (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hCsm : 0 ≤ C_sm)
    (hlog_ge1 : 1 ≤ Real.log x + 1) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R)
    (hQR_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R) (hy0_ge1 : 1 ≤ y0Param x)
    (hN_pos : 0 < N) (hN_le : N ≤ x ^ ((3 : ℝ) / 7 + ε)) (hd : 1 ≤ d) (hd_le : (d : ℝ) ≤ y0Param x) :
    let Δ' := (N / (Real.log x + 1) ^ C_sm) / (d : ℝ)
    let H := ⌊x ^ (ε / 20) * (4 * Q * R) / Δ'⌋₊ + 1
    let S_H : ℝ := 8 * y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)
    (H : ℝ) ≤ S_H * (Q * R) / N ∧ 4 * Q * R / ((H : ℝ) * Δ') ≤ x ^ (-(ε / 20)) := by
  intro Δ' H S_H
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hLsm_pos : 0 < (Real.log x + 1) ^ C_sm := Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _
  have hΔ'_pos : 0 < Δ' := div_pos (div_pos hN_pos hLsm_pos) hd_pos
  have hH_pos : (0 : ℝ) < (H : ℝ) := by dsimp only [H]; positivity
  have hQR_div_N : 1 ≤ Q * R / N := by
    rw [one_le_div hN_pos]
    exact hN_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε_le])).trans hQR_lo)
  constructor
  · have hfl : (⌊x ^ (ε / 20) * (4 * Q * R) / Δ'⌋₊ : ℝ) ≤ x ^ (ε / 20) * (4 * Q * R) / Δ' :=
      Nat.floor_le (div_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hQ])) (by linarith only [hR]))) hΔ'_pos.le)
    have hrew : x ^ (ε / 20) * (4 * Q * R) / Δ' =
        4 * (d : ℝ) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) := by
      dsimp only [Δ']; field_simp [hd_pos.ne', hN_pos.ne', hLsm_pos.ne']
    have h1_le : (1 : ℝ) ≤ 4 * y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) := by
      have ha : (1 : ℝ) ≤ y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hy0_ge1 (Real.one_le_rpow hlog_ge1 hCsm))
          (Real.one_le_rpow hx1 (by linarith only [hε]))
      have hb : (1 : ℝ) ≤ y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) :=
        one_le_mul_of_one_le_of_one_le ha hQR_div_N
      linarith only [hb]
    have h2 : 4 * (d : ℝ) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) ≤
        4 * y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) := by
      have hnn : 0 ≤ (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) :=
        mul_nonneg (mul_nonneg hLsm_pos.le (Real.rpow_nonneg hx_pos.le _)) (div_nonneg hQR_pos.le hN_pos.le)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 4)) hnn
      simpa only [mul_assoc] using this
    have hfl' : (⌊x ^ (ε / 20) * (4 * Q * R) / Δ'⌋₊ : ℝ) ≤
        4 * (d : ℝ) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) := hfl.trans_eq hrew
    dsimp only [H, S_H]; push_cast
    have h3 : (⌊x ^ (ε / 20) * (4 * Q * R) / Δ'⌋₊ : ℝ) + 1 ≤
        8 * y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (Q * R / N) := by
      linarith only [hfl', h1_le, h2]
    refine h3.trans_eq ?_
    exact (fun a b c d e : ℝ => (by ring : 8 * a * b * c * (d / e) = 8 * a * b * c * d / e))
      (y0Param x) ((Real.log x + 1) ^ C_sm) (x ^ (ε / 20)) (Q * R) N
  · have hgt : x ^ (ε / 20) * (4 * Q * R) / Δ' ≤ (H : ℝ) := by
      dsimp only [H]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hmul : x ^ (ε / 20) * (4 * Q * R) ≤ (H : ℝ) * Δ' := (div_le_iff₀ hΔ'_pos).mp hgt
    rw [div_le_iff₀ (mul_pos hH_pos hΔ'_pos)]
    have hinv : x ^ (-(ε / 20)) * x ^ (ε / 20) = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    have := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hx_pos.le (-(ε / 20)))
    calc 4 * Q * R = (x ^ (-(ε / 20)) * x ^ (ε / 20)) * (4 * Q * R) := by rw [hinv, one_mul]
      _ = x ^ (-(ε / 20)) * (x ^ (ε / 20) * (4 * Q * R)) := mul_assoc _ _ _
      _ ≤ x ^ (-(ε / 20)) * ((H : ℝ) * Δ') := this



private lemma smooth_pair_fsum_sup {ε c₁ c₂ D_α C_k3 C_d1 B_c_a S_H : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hCk3 : 0 < C_k3) (hCd1 : 0 < C_d1) (hBca_pos : 0 < B_c_a)
    (hK3_thm : ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max : ℕ)
        (P₁ P₂ P₃ : ℕ → Prop) (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ R₀ → R₀ ≤ R →
        1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ → 1 ≤ M_max →
        M_fin ⊆ Finset.Icc 1 M_max →
        (∀ q r, ‖c q r‖ ≤ 1) → (∀ m ∈ M_fin, ‖α m‖ ≤ 1) →
        let X : ℝ := ((Q * R * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ)
        ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2 ≤
          C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X ^ (ε / 100) *
            ((Q : ℝ) ^ 2 * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) +
             (Q : ℝ) ^ ((5 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 +
             ((Q : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) * (Real.log (R : ℝ) + 1) *
               (M_max : ℝ) ^ 2 * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) ^ 2))
    (hdiv1 : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ 1 ≤ C_d1 * (n : ℝ) ^ (ε / 40))
    {a : ℤ} {x Q R N₁ N₂ N₃ M : ℝ}
    (hx16 : 16 ≤ x) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R)
    (hQR_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R)
    (hQ7R9 : Q ^ 7 * R ^ 9 < x ^ 4) (hQ9R : Q ^ 9 * R < x ^ ((32 : ℝ) / 7))
    (hQR_hi : Q * R < x ^ ((11 : ℝ) / 21))
    (hN3 : x ^ ε ≤ N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁) (hN1 : N₁ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hM : 1 / 2 ≤ M) (hprod_lo : c₁ * x ≤ N₁ * N₂ * N₃ * M) (hprod_hi : N₁ * N₂ * N₃ * M ≤ c₂ * x)
    (hM_ub : M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8))
    (hy0_ge1 : 1 ≤ y0Param x) (hy0_r : y0Param x ≤ x ^ (ε / 100))
    (hSH_ge1 : 1 ≤ S_H) (hSH_le : S_H ≤ x ^ (ε / 10))
    (h100c2 : 100 * c₂ ≤ x ^ (ε / 40))
    {q₀ b₁ b₂ Q₀ Q₁ L_q1 U_q1 L_q2 U_q2 H₁ H₂ H₃ M_max : ℕ}
    {M_fin' : Finset ℕ} {c_pair : ℕ → ℕ → ℂ} {α' : ℕ → ℂ}
    (hq0 : 1 ≤ q₀) (hQ0_pos : 1 ≤ Q₀) (_hQ01 : Q₀ ≤ Q₁)
    (hQ0_eq : Q₀ = L_q1 * L_q2) (hQ1_eq : Q₁ = U_q1 * U_q2)
    (hQ1_hi : (Q₁ : ℝ) * (q₀ : ℝ) ≤ 4 * Q * R) (hQ1_rat : Q₁ ≤ 4 * Q₀)
    (hb1_pos : 1 ≤ b₁) (hb2_pos : 1 ≤ b₂)
    (hb1_U : (b₁ : ℝ) * (U_q1 : ℝ) ≤ 2 * Q) (hb2_U : (b₂ : ℝ) * (U_q2 : ℝ) ≤ 2 * R)
    (hLq1_pos : 1 ≤ L_q1) (hLq2_pos : 1 ≤ L_q2)
    (hU1_rat : U_q1 ≤ 4 * L_q1) (hU2_rat : U_q2 ≤ 4 * L_q2)
    (_hH1 : 1 ≤ H₁) (_hH2 : 1 ≤ H₂) (_hH3 : 1 ≤ H₃)
    (hH1_ub : (H₁ : ℝ) ≤ S_H * (Q * R) / N₃)
    (hH2_ub : (H₂ : ℝ) ≤ S_H * (Q * R) / N₂)
    (hH3_ub : (H₃ : ℝ) ≤ S_H * (Q * R) / N₁)
    (hMmax_pos : 1 ≤ M_max) (hMsub : M_fin' ⊆ Finset.Icc 1 M_max)
    (hM_ub_d : (M_max : ℝ) ≤ 2 * y0Param x ^ 3 * M)
    (hc_pair_le : ∀ q₁ q₂, ‖c_pair q₁ q₂‖ ≤ 1)
    (hc_raw_le : ∀ q ∈ Finset.Icc Q₀ Q₁,
      ‖∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0‖ ≤ B_c_a)
    (hc_raw_sq : ∀ q,
      (∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0) ≠ 0 →
      Squarefree q)
    (hα'_le : ∀ m' ∈ M_fin', ‖α' m'‖ ≤ (Real.log x + 1) ^ D_α) :
    let c_raw (q : ℕ) : ℂ :=
      ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0
    let C_comb : ℝ := max (64 + 32 * c₁ ^ (-(1 : ℝ) / 3) + 128) (32 + 64 + 256)
    let K3_pref_uni : ℝ :=
      C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (x ^ (8 : ℕ)) ^ (ε / 100) *
        (Real.log (4 * Q * R) + 1) * (32 * C_comb * S_H ^ 6 * (y0Param x ^ 3) ^ 2 / min (c₁ ^ 2) c₁)
    let M_sup : ℝ :=
      max B_c_a 1 * (Real.log x + 1) ^ D_α * (Q₁ : ℝ) *
        (C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref_uni * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2))) *
        (Real.log (H₁ : ℝ) + 1) * (Real.log (Q₁ : ℝ) + 1) ^ 8
    ∀ Q' ∈ Finset.Icc Q₀ Q₁, ∀ H₁' ∈ Finset.Icc 1 H₁, ∀ H₂' ∈ Finset.Icc 1 H₂, ∀ H₃' ∈ Finset.Icc 1 H₃,
      ∀ σ₁ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₂ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₃ ∈ ({(-1 : ℤ), 1} : Finset ℤ),
      ∀ bq bm b₁_r b₂_r b₃_r : ZMod q₀,
        ‖FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
          (fun q => if (q : ZMod q₀) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c_raw q else 0)
          (fun m => if Nat.Coprime m q₀ ∧ (m : ZMod q₀) = bm then α' m else 0)‖ ≤ M_sup := by
  intro c_raw C_comb K3_pref_uni M_sup Q' hQ' H₁' hH₁' H₂' hH₂' H₃' hH₃' σ₁ hσ₁ σ₂ hσ₂ σ₃ hσ₃ bq bm b₁_r b₂_r b₃_r
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hx_pos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
  have hM_pos : 0 < M := by linarith only [hM]
  have hN3_pos : 0 < N₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN3
  have hN3_1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hQR_le_x : Q * R ≤ x :=
    hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
  have hYd_ge1 : 1 ≤ y0Param x ^ 3 := one_le_pow₀ hy0_ge1
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith only [Real.log_nonneg hx1]
  have hX_ub_any (U₁_a U₂_a : ℕ) (hU12 : (U₁_a : ℝ) * (U₂_a : ℝ) ≤ 4 * Q * R) :
      ((U₁_a * U₂_a * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ) ≤ x ^ (8 : ℕ) := by
    have hM_le_c2x : M ≤ c₂ * x := by
      have h1 : 1 ≤ N₁ * N₂ * N₃ :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (hN3_1.trans (hN32.trans hN21)) (hN3_1.trans hN32)) hN3_1
      exact (le_mul_of_one_le_left hM_pos.le h1).trans hprod_hi
    have hMmax_x2 : (M_max : ℝ) ≤ x ^ (2 : ℕ) := by
      calc (M_max : ℝ) ≤ 2 * y0Param x ^ 3 * M := hM_ub_d
        _ ≤ 2 * (x ^ (ε / 100)) ^ 3 * (c₂ * x) := by
            have hY : y0Param x ^ 3 ≤ (x ^ (ε / 100)) ^ 3 := pow_le_pow_left₀ (by linarith only [hy0_ge1]) hy0_r 3
            exact mul_le_mul (mul_le_mul_of_nonneg_left hY zero_le_two) hM_le_c2x hM_pos.le (by positivity)
        _ = (2 * c₂) * x ^ (1 + 3 * ε / 100) := by
            rw [← Real.rpow_natCast (x ^ (ε / 100)) 3, ← Real.rpow_mul hx_pos.le]
            have hp : x ^ (ε / 100 * ((3 : ℕ) : ℝ)) * x = x ^ (1 + 3 * ε / 100) := by
              conv_lhs => arg 2; rw [← Real.rpow_one x]
              rw [← Real.rpow_add hx_pos]; congr 1; push_cast; ring
            calc 2 * x ^ (ε / 100 * ((3 : ℕ) : ℝ)) * (c₂ * x)
                = (2 * c₂) * (x ^ (ε / 100 * ((3 : ℕ) : ℝ)) * x) := by ring
              _ = (2 * c₂) * x ^ (1 + 3 * ε / 100) := by rw [hp]
        _ ≤ x ^ (ε / 40) * x ^ (1 + 3 * ε / 100) :=
            mul_le_mul_of_nonneg_right (by linarith only [h100c2, hc₂]) (Real.rpow_nonneg hx_pos.le _)
        _ ≤ x ^ (2 : ℕ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast x 2]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hε_le])
    have hH_x (H : ℕ) (N : ℝ) (hN1' : 1 ≤ N) (hHub : (H : ℝ) ≤ S_H * (Q * R) / N) :
        (H : ℝ) ≤ x ^ (1 + ε / 10) := by
      have h1 : (H : ℝ) ≤ x ^ (ε / 10) * x :=
        hHub.trans ((div_le_self (mul_nonneg (by linarith only [hSH_ge1]) hQR_pos.le) hN1').trans
          (mul_le_mul hSH_le hQR_le_x hQR_pos.le (Real.rpow_nonneg hx_pos.le _)))
      exact h1.trans_eq (by rw [mul_comm]; (conv_lhs => arg 1; rw [← Real.rpow_one x]); rw [← Real.rpow_add hx_pos])
    have hH1x := hH_x H₁ N₃ hN3_1 hH1_ub
    have hH2x := hH_x H₂ N₂ (hN3_1.trans hN32) hH2_ub
    have hH3x := hH_x H₃ N₁ (hN3_1.trans (hN32.trans hN21)) hH3_ub
    have h4QR_x : 4 * Q * R ≤ x ^ (2 : ℕ) := by
      have h4 : (4 : ℝ) ≤ x := by linarith only [hx16]
      have := mul_le_mul h4 hQR_le_x hQR_pos.le hx_pos.le
      linarith [show x * x = x ^ (2 : ℕ) by ring]
    push_cast
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hU12.trans h4QR_x) hMmax_x2 (Nat.cast_nonneg _) (by positivity))
      hH1x (Nat.cast_nonneg _) (by positivity)) hH2x (Nat.cast_nonneg _) (by positivity)) hH3x (Nat.cast_nonneg _) (by positivity)
    refine h1.trans ?_
    have hx2 : x ^ (2 : ℕ) * x ^ (2 : ℕ) = x ^ (4 : ℝ) := by
      rw [← pow_add, ← Real.rpow_natCast]; norm_num
    rw [hx2, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_natCast x 8]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hε_le])
  obtain ⟨hQ0_Q', hQ'_Q1⟩ := mem_Icc.mp hQ'
  obtain ⟨hH1'_1, hH1'_le⟩ := mem_Icc.mp hH₁'
  obtain ⟨hH2'_1, hH2'_le⟩ := mem_Icc.mp hH₂'
  obtain ⟨hH3'_1, hH3'_le⟩ := mem_Icc.mp hH₃'
  have hσ1_or : σ₁ = -1 ∨ σ₁ = 1 := by simpa using hσ₁
  have hσ2_or : σ₂ = -1 ∨ σ₂ = 1 := by simpa using hσ₂
  have hσ3_or : σ₃ = -1 ∨ σ₃ = 1 := by simpa using hσ₃
  have hQ'_le_4QR : (Q' : ℝ) ≤ 4 * Q * R := by
    have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0
    calc (Q' : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ'_Q1
      _ ≤ (Q₁ : ℝ) * (q₀ : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hq0_ge1
      _ ≤ 4 * Q * R := hQ1_hi
  have hH1'_ub : (H₁' : ℝ) ≤ S_H * (Q * R) / N₃ := (Nat.cast_le.mpr hH1'_le).trans hH1_ub
  have hH2'_ub : (H₂' : ℝ) ≤ S_H * (Q * R) / N₂ := (Nat.cast_le.mpr hH2'_le).trans hH2_ub
  have hH3'_ub : (H₃' : ℝ) ≤ S_H * (Q * R) / N₁ := (Nat.cast_le.mpr hH3'_le).trans hH3_ub
  let w_q (q : ℕ) : ℂ := if (q : ZMod q₀) = bq then ((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) : ℂ) else 0
  have hw_le (q : ℕ) (hq : q ∈ Finset.Icc Q₀ Q') : ‖w_q q‖ ≤ 1 := by
    dsimp only [w_q]; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hqlo : Q₀ ≤ q := (mem_Icc.mp hq).1
      have hrat : (Q₀ : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (by exact_mod_cast hqlo)
      calc ((Q₀ : ℝ) / (q : ℝ)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) hrat 3
        _ = 1 := one_pow 3
    · rw [norm_zero]; exact zero_le_one
  let Bα_eff : ℝ := (Real.log x + 1) ^ D_α
  have hBα_pos : 0 < Bα_eff := Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) D_α
  let α_norm (m : ℕ) : ℂ :=
    ((Bα_eff⁻¹ : ℝ) : ℂ) * (if Nat.Coprime m q₀ ∧ (m : ZMod q₀) = bm then α' m else 0)
  have hα_norm_le (m : ℕ) (hm : m ∈ M_fin') : ‖α_norm m‖ ≤ 1 := by
    dsimp only [α_norm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBα_pos.le)]
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (hα'_le m hm) (inv_nonneg.mpr hBα_pos.le)).trans_eq (inv_mul_cancel₀ hBα_pos.ne')
    · rw [norm_zero, mul_zero]; exact zero_le_one
  have hFsum_scale (s_c s_α : ℂ) (c_f α_f : ℕ → ℂ) :
      FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
        (fun q => s_c * c_f q) (fun m => s_α * α_f m) =
      s_c * s_α * FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin' c_f α_f := by
    unfold FsumBox; rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp_rw [mul_assoc s_α, ← mul_sum]
    ring
  have hmono_Msup {C_s scale_c : ℝ} (hCs_nn : 0 ≤ C_s) (hCs : C_s ≤ C_comb) (hscale_nn : 0 ≤ scale_c) (hscale_le : scale_c ≤ max B_c_a 1) :
      let K3_p := C_k3 * (Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1) * (x ^ (8 : ℕ)) ^ (ε / 100) *
        (Real.log (4 * Q * R) + 1) * (32 * C_s * S_H ^ 6 * (y0Param x ^ 3) ^ 2 / min (c₁ ^ 2) c₁)
      scale_c * Bα_eff * ((Q' : ℝ) * (C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_p * M * (Q * R) ^ 2 *
        x ^ (-(15 * ε / 2))) * (Real.log (H₁' : ℝ) + 1) * (Real.log (Q' : ℝ) + 1) ^ 8) ≤ M_sup := by
    intro K3_p
    have hmin_pos : 0 < min (c₁ ^ 2) c₁ := lt_min (sq_pos_of_pos hc₁) hc₁
    have hlogH_le : Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1 ≤ Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 := by
      linarith [Real.log_le_log (by exact_mod_cast Nat.mul_pos hH1'_1 hH2'_1)
        (by exact_mod_cast Nat.mul_le_mul hH1'_le hH2'_le : ((H₁' * H₂' : ℕ) : ℝ) ≤ ((H₁ * H₂ : ℕ) : ℝ))]
    have hlogH1_le : Real.log (H₁' : ℝ) + 1 ≤ Real.log (H₁ : ℝ) + 1 := by
      linarith [Real.log_le_log (by exact_mod_cast hH1'_1) (by exact_mod_cast hH1'_le : (H₁' : ℝ) ≤ (H₁ : ℝ))]
    have hlogQ'_le : Real.log (Q' : ℝ) + 1 ≤ Real.log (Q₁ : ℝ) + 1 := by
      linarith [Real.log_le_log (by exact_mod_cast (hQ0_pos.trans hQ0_Q')) (by exact_mod_cast hQ'_Q1 : (Q' : ℝ) ≤ (Q₁ : ℝ))]
    have hlog4QR_nn : 0 ≤ Real.log (4 * Q * R) + 1 := by linarith only [Real.log_nonneg (by nlinarith only [hQ, hR] : (1 : ℝ) ≤ 4 * Q * R)]
    have hlogH1'_nn : 0 ≤ Real.log (H₁' : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hH1'_1 : (1 : ℝ) ≤ (H₁' : ℝ))]
    have hlogQ'_nn : 0 ≤ Real.log (Q' : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (hQ0_pos.trans hQ0_Q') : (1 : ℝ) ≤ (Q' : ℝ))]
    have hKp_le : K3_p ≤ K3_pref_uni := by
      dsimp only [K3_p, K3_pref_uni]
      refine mul_le_mul ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCs (by norm_num)) (by positivity)) (by positivity)) hmin_pos.le)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogH_le hCk3.le) (by positivity)) hlog4QR_nn
    have hsq_le : Real.sqrt K3_p ≤ Real.sqrt K3_pref_uni := Real.sqrt_le_sqrt hKp_le
    have hQ'_le : (Q' : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ'_Q1
    have hmid_le :
        C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_p * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2)) ≤
        C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref_uni * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hCd1.le (Real.rpow_nonneg (by positivity) _)))
            hM_pos.le)
          (sq_nonneg _))
        (Real.rpow_nonneg hx_pos.le _)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hscale_le hBα_pos.le) hQ'_le (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hmid_le (by positivity) (by positivity)
    have h3 := mul_le_mul (mul_le_mul h2 hlogH1_le hlogH1'_nn (by positivity))
      (pow_le_pow_left₀ hlogQ'_nn hlogQ'_le 8) (by positivity) (by positivity)
    exact (le_of_eq (by ring)).trans h3
  by_cases hCaseA : N₁ < x ^ (2 - 15 * ε) / (Q ^ 3 * R ^ 3 * M)
  · obtain ⟨hI1, hI2, hI3⟩ := h5TripleDivisorMain_case_A_ineqs hx16 hε hε_le hc₁ hQ hR hQR_lo hN3_pos hN32 hN21 hM hprod_lo hM_ub hCaseA
    let c_pairA (q₁ _q₂ : ℕ) : ℂ := ((B_c_a⁻¹ : ℝ) : ℂ) * c_raw q₁
    have hcA_le (q₁ q₂ : ℕ) : ‖c_pairA q₁ q₂‖ ≤ 1 := by
      dsimp only [c_pairA]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBca_pos.le)]
      by_cases hq : q₁ ∈ Finset.Icc Q₀ Q₁
      · exact (mul_le_mul_of_nonneg_left (hc_raw_le q₁ hq) (inv_nonneg.mpr hBca_pos.le)).trans_eq (inv_mul_cancel₀ hBca_pos.ne')
      · have h0 : c_raw q₁ = 0 := by
          dsimp only [c_raw]; refine sum_eq_zero fun p₁ hp1 => sum_eq_zero fun p₂ hp2 => ?_
          split_ifs with heq
          · exfalso; apply hq; subst heq; rw [hQ0_eq, hQ1_eq]
            exact mem_Icc.mpr ⟨Nat.mul_le_mul (mem_Icc.mp hp1).1 (mem_Icc.mp hp2).1,
              Nat.mul_le_mul (mem_Icc.mp hp1).2 (mem_Icc.mp hp2).2⟩
          · rfl
        rw [h0, norm_zero, mul_zero]; exact zero_le_one
    have hmatch_c : ∀ q ∈ Finset.Icc Q₀ Q',
        (if (q : ZMod q₀) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c_raw q else 0) =
        ((B_c_a : ℂ) * (w_q q * ∑ q₁ ∈ Finset.Icc Q₀ Q₁, ∑ q₂ ∈ Finset.Icc 1 1,
          if q₁ * q₂ = q then c_pairA q₁ q₂ else 0)) := by
      intro q hq
      have hqI : q ∈ Finset.Icc Q₀ Q₁ := mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQ'_Q1⟩
      have hsum1 : (∑ q₁ ∈ Finset.Icc Q₀ Q₁, ∑ q₂ ∈ Finset.Icc 1 1, if q₁ * q₂ = q then c_pairA q₁ q₂ else 0) =
          c_pairA q 1 := by
        simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Finset.sum_ite_eq', hqI, ↓reduceIte]
      rw [hsum1]; dsimp only [w_q, c_pairA]
      have hBcne : (B_c_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBca_pos.ne'
      split_ifs
      · push_cast; field_simp [hBcne]
      · ring
    have hF_eq :
        FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
          (fun q => if (q : ZMod q₀) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c_raw q else 0)
          (fun m => if Nat.Coprime m q₀ ∧ (m : ZMod q₀) = bm then α' m else 0) =
        (B_c_a : ℂ) * (Bα_eff : ℂ) *
          FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
            (fun q => w_q q * ∑ q₁ ∈ Finset.Icc Q₀ Q₁, ∑ q₂ ∈ Finset.Icc 1 1,
              if q₁ * q₂ = q then c_pairA q₁ q₂ else 0) α_norm := by
      rw [← hFsum_scale]
      unfold FsumBox
      refine sum_congr rfl fun q hq => ?_
      dsimp only
      rw [hmatch_c q (mem_filter.mp hq).1]
      congr 1; refine sum_congr rfl fun m _ => ?_
      congr 1; dsimp only [α_norm]
      have hne : (Bα_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBα_pos.ne'
      rw [← mul_assoc]; push_cast; rw [mul_inv_cancel₀ hne, one_mul]
    have hsqA : ∀ q, (w_q q * ∑ q₁ ∈ Finset.Icc Q₀ Q₁, ∑ q₂ ∈ Finset.Icc 1 1,
        if q₁ * q₂ = q then c_pairA q₁ q₂ else 0) ≠ 0 → Squarefree q := by
      intro q hne
      have h1 : (∑ q₁ ∈ Finset.Icc Q₀ Q₁, ∑ q₂ ∈ Finset.Icc 1 1, if q₁ * q₂ = q then c_pairA q₁ q₂ else 0) ≠ 0 :=
        fun h => hne (by rw [h, mul_zero])
      simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Finset.sum_ite_eq'] at h1
      by_cases hqI : q ∈ Finset.Icc Q₀ Q₁
      · simp only [hqI, ↓reduceIte] at h1
        exact hc_raw_sq q fun h0 => h1 (by dsimp only [c_pairA, c_raw]; rw [h0, mul_zero])
      · simp only [hqI, ↓reduceIte] at h1; exact absurd rfl h1
    have hU1_ub : (Q₁ : ℝ) ≤ 4 * Q * R :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hq0)).trans hQ1_hi
    have hX_A : ((Q₁ * 1 * M_max * H₁' * H₂' * H₃' : ℕ) : ℝ) ≤ x ^ (8 : ℕ) := by
      have h1 : Q₁ * 1 * M_max * H₁' * H₂' * H₃' ≤ Q₁ * 1 * M_max * H₁ * H₂ * H₃ :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hH1'_le) hH2'_le) hH3'_le
      exact (Nat.cast_le.mpr h1).trans (hX_ub_any Q₁ 1 (by simp only [Nat.cast_one, mul_one]; exact hU1_ub))
    have hfb := fsumBox_k2_k3_bound hε hε_le hc₁ hCk3 hCd1 hK3_thm hdiv1 hx16 hQ hR hM hN3_pos hN32 hN21 hprod_lo
      (by positivity : 0 < 4 * Q * R) zero_lt_one (by nlinarith only [hQ, hR]) (by nlinarith only [hQ, hR]) hSH_ge1 hYd_ge1
      (by norm_num) (by positivity) (by norm_num) (one_le_pow₀ hx1) hI1 hI2 hI3
      a q₀ Q₀ Q' H₁' H₂' H₃' Q₀ Q₁ 1 1 M_max σ₁ σ₂ σ₃ hσ1_or hσ2_or hσ3_or b₁_r b₂_r b₃_r
      M_fin' w_q c_pairA α_norm hq0 hQ0_pos hQ0_Q' hQ'_le_4QR hH1'_1 hH2'_1 hH3'_1 hMmax_pos hMsub hM_ub_d
      hQ0_pos le_rfl hQ1_rat (by omega) hU1_ub (by norm_num) hH1'_ub hH2'_ub hH3'_ub hX_A hw_le hcA_le hα_norm_le hsqA
    rw [hF_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hBca_pos.le, Real.norm_of_nonneg hBα_pos.le]
    exact (mul_le_mul_of_nonneg_left hfb (mul_nonneg hBca_pos.le hBα_pos.le)).trans
      (hmono_Msup (by positivity) (le_max_left _ _) hBca_pos.le (le_max_left _ _))
  · push Not at hCaseA
    obtain ⟨hI1, hI2, hI3⟩ := h5TripleDivisorMain_case_B_ineqs hx16 hε hQ hR hQ7R9 hQ9R hN1 hM hM_ub hCaseA
    have hF_eq :
        FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
          (fun q => if (q : ZMod q₀) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c_raw q else 0)
          (fun m => if Nat.Coprime m q₀ ∧ (m : ZMod q₀) = bm then α' m else 0) =
        (1 : ℂ) * (Bα_eff : ℂ) *
          FsumBox a q₀ Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁_r b₂_r b₃_r M_fin'
            (fun q => w_q q * ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
              if q₁ * q₂ = q then c_pair q₁ q₂ else 0) α_norm := by
      rw [← hFsum_scale]
      unfold FsumBox
      refine sum_congr rfl fun q _ => ?_
      dsimp only
      have hc_eq : (if (q : ZMod q₀) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c_raw q else 0) =
          (1 : ℂ) * (w_q q * c_raw q) := by dsimp only [w_q]; split_ifs <;> ring
      rw [hc_eq]; congr 1
      refine sum_congr rfl fun m _ => ?_
      congr 1; dsimp only [α_norm]
      have hne : (Bα_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBα_pos.ne'
      rw [← mul_assoc]; push_cast; rw [mul_inv_cancel₀ hne, one_mul]
    have hsqB : ∀ q, (w_q q * c_raw q) ≠ 0 → Squarefree q :=
      fun q hne => hc_raw_sq q fun h0 => hne (by dsimp only [c_raw]; rw [h0, mul_zero])
    have hU1_ub : (U_q1 : ℝ) ≤ 2 * Q :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hb1_pos)).trans hb1_U
    have hU2_ub : (U_q2 : ℝ) ≤ 2 * R :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hb2_pos)).trans hb2_U
    have hX_B : ((U_q1 * U_q2 * M_max * H₁' * H₂' * H₃' : ℕ) : ℝ) ≤ x ^ (8 : ℕ) := by
      have h1 : U_q1 * U_q2 * M_max * H₁' * H₂' * H₃' ≤ U_q1 * U_q2 * M_max * H₁ * H₂ * H₃ :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hH1'_le) hH2'_le) hH3'_le
      exact (Nat.cast_le.mpr h1).trans (hX_ub_any U_q1 U_q2
        (by have := mul_le_mul hU1_ub hU2_ub (Nat.cast_nonneg _) (by positivity); linarith))
    have hfb := fsumBox_k2_k3_bound hε hε_le hc₁ hCk3 hCd1 hK3_thm hdiv1 hx16 hQ hR hM hN3_pos hN32 hN21 hprod_lo
      (by positivity : 0 < 2 * Q) (by positivity : 0 < 2 * R) (by nlinarith only [hQ, hR]) (by nlinarith only [hQ, hR]) hSH_ge1 hYd_ge1
      (by norm_num) (by norm_num) (by norm_num) (one_le_pow₀ hx1) hI1 hI2 hI3
      a q₀ Q₀ Q' H₁' H₂' H₃' L_q1 U_q1 L_q2 U_q2 M_max σ₁ σ₂ σ₃ hσ1_or hσ2_or hσ3_or b₁_r b₂_r b₃_r
      M_fin' w_q c_pair α_norm hq0 hQ0_pos hQ0_Q' hQ'_le_4QR hH1'_1 hH2'_1 hH3'_1 hMmax_pos hMsub hM_ub_d
      hLq1_pos hLq2_pos hU1_rat hU2_rat hU1_ub hU2_ub hH1'_ub hH2'_ub hH3'_ub hX_B hw_le hc_pair_le hα_norm_le hsqB
    rw [hF_eq, norm_mul, norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg hBα_pos.le]
    exact (mul_le_mul_of_nonneg_left hfb (mul_nonneg zero_le_one hBα_pos.le)).trans
      (hmono_Msup (by norm_num) (le_max_right _ _) zero_le_one (le_max_right _ _))



private lemma smooth_pair_main_bound {ε c₁ c₂ D_α C_k3 C_d1 M_sh B_c_a S_H : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCk3 : 0 < C_k3) (hCd1 : 0 < C_d1) (hM_sh : 0 < M_sh)
    {x Q R N₁ N₂ N₃ M : ℝ}
    (hx16 : 16 ≤ x) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R) (hQR_hi : Q * R < x ^ ((11 : ℝ) / 21))
    (hN3 : x ^ ε ≤ N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁)
    (hM : 1 / 2 ≤ M) (hprod_hi : N₁ * N₂ * N₃ * M ≤ c₂ * x)
    (hlog_ge1 : 1 ≤ Real.log x + 1)
    (hy0_ge1 : 1 ≤ y0Param x) (hy0_r : y0Param x ≤ x ^ (ε / 100))
    (hSH_ge1 : 1 ≤ S_H) (hSH_le : S_H ≤ x ^ (ε / 10))
    (hDα_r : (Real.log x + 1) ^ D_α ≤ x ^ (ε / 40))
    (hlog_x_10 : (Real.log x + 1) ^ 10 ≤ x ^ (ε / 40))
    (h4x_rpow : (4 * x) ^ (ε / 40) ≤ 2 * x ^ (ε / 40))
    (hBca_le_2 : B_c_a ≤ 2 * C_d1 * x ^ (ε / 40))
    {q₀ Q₀ Q₁ H₁ H₂ H₃ d₁ d₂ d₃ : ℕ}
    {A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃' : ℝ}
    (hq0 : 1 ≤ q₀) (hq0_pow6 : (q₀ : ℝ) ^ 6 ≤ x ^ (ε / 40))
    (hQ0_pos : 1 ≤ Q₀) (hQ01 : Q₀ ≤ Q₁)
    (hQ0_lo : Q * R ≤ (Q₀ : ℝ) * (q₀ : ℝ)) (hQ1_hi : (Q₁ : ℝ) * (q₀ : ℝ) ≤ 4 * Q * R)
    (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂) (hd3 : 1 ≤ d₃)
    (hH1 : 1 ≤ H₁) (hH2 : 1 ≤ H₂) (hH3 : 1 ≤ H₃)
    (_hL1'_nn : 0 ≤ B₁' - A₁' + 4 * Δ₁') (hL1'_ub : B₁' - A₁' + 4 * Δ₁' ≤ 2 * N₃)
    (hR1'_nn : 0 ≤ B₁' + 3 * Δ₁') (hR1'_d : B₁' + 3 * Δ₁' ≤ 2 * N₃ / (d₃ : ℝ))
    (hL2'_nn : 0 ≤ B₂' - A₂' + 4 * Δ₂') (hL2'_ub : B₂' - A₂' + 4 * Δ₂' ≤ 2 * N₂)
    (hR2'_nn : 0 ≤ B₂' + 3 * Δ₂') (hR2'_d : B₂' + 3 * Δ₂' ≤ 2 * N₂ / (d₂ : ℝ))
    (hL3'_nn : 0 ≤ B₃' - A₃' + 4 * Δ₃') (hL3'_ub : B₃' - A₃' + 4 * Δ₃' ≤ 2 * N₁)
    (hR3'_nn : 0 ≤ B₃' + 3 * Δ₃') (hR3'_d : B₃' + 3 * Δ₃' ≤ 2 * N₁ / (d₁ : ℝ))
    (hH1_ub : (H₁ : ℝ) ≤ S_H * (Q * R) / N₃)
    (hH2_ub : (H₂ : ℝ) ≤ S_H * (Q * R) / N₂)
    (hH3_ub : (H₃ : ℝ) ≤ S_H * (Q * R) / N₁)
    (hbig2 :
      2 * ((3 : ℝ) ^ 10 * 128 * (32 * c₂) * (48 * M_sh) ^ 3 * (2 * C_d1) * max (2 * C_d1) 1 *
        Real.sqrt (C_k3 * (32 * max (64 + 32 * c₁ ^ (-(1 : ℝ) / 3) + 128) (32 + 64 + 256) / min (c₁ ^ 2) c₁))) + 100 ≤
      x ^ ε) :
    let C_comb : ℝ := max (64 + 32 * c₁ ^ (-(1 : ℝ) / 3) + 128) (32 + 64 + 256)
    let K3_pref_uni : ℝ :=
      C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (x ^ (8 : ℕ)) ^ (ε / 100) *
        (Real.log (4 * Q * R) + 1) * (32 * C_comb * S_H ^ 6 * (y0Param x ^ 3) ^ 2 / min (c₁ ^ 2) c₁)
    let M_sup : ℝ :=
      max B_c_a 1 * (Real.log x + 1) ^ D_α * (Q₁ : ℝ) *
        (C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref_uni * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2))) *
        (Real.log (H₁ : ℝ) + 1) * (Real.log (Q₁ : ℝ) + 1) ^ 8
    128 * ((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
      (M_sh + M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) * ((H₁ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) ^ 2 * (((H₁ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
      (M_sh + M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) * ((H₂ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) ^ 2 * (((H₂ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
      (M_sh + M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) * ((H₃ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) ^ 2 * (((H₃ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) * M_sup ≤
    (1 / 2) * x ^ (1 - ε / 2) := by
  intro C_comb K3_pref_uni M_sup
  have hx_pos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
  have hM_pos : 0 < M := by linarith only [hM]
  have hN3_pos : 0 < N₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN3
  have hN2_pos : 0 < N₂ := lt_of_lt_of_le hN3_pos hN32
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN2_pos hN21
  have hQR_le_x : Q * R ≤ x :=
    hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
  let Y_d : ℝ := y0Param x ^ 3
  have hYd_ge1 : 1 ≤ Y_d := one_le_pow₀ hy0_ge1
  let C_main : ℝ :=
    (3 : ℝ) ^ 10 * 128 * (32 * c₂) * (48 * M_sh) ^ 3 * (2 * C_d1) * max (2 * C_d1) 1 *
      Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))
  have hKabel_le (R_s N : ℝ) (H d : ℕ) (hN_pos : 0 < N) (hd : 1 ≤ d) (hH : 1 ≤ H)
      (hRs_nn : 0 ≤ R_s) (hRs_ub : R_s ≤ 2 * N / (d : ℝ)) (hHub : (H : ℝ) ≤ S_H * (Q * R) / N) :
      M_sh + M_sh * (R_s / (q₀ : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * (R_s / (q₀ : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 ≤ 48 * M_sh * S_H ^ 2 := by
    have hH1_2 : ((H + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by push_cast; linarith [(by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ))]
    have hfac : (R_s / (q₀ : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) ≤ 4 * S_H := by
      have h1 : R_s ≤ 2 * N := hRs_ub.trans (div_le_self (by positivity) (by exact_mod_cast hd))
      have h2 : ((H + 1 : ℕ) : ℝ) ≤ 2 * S_H * (Q * R) / N :=
        hH1_2.trans ((mul_le_mul_of_nonneg_left hHub zero_le_two).trans_eq (by ring))
      have hnum : R_s * ((H + 1 : ℕ) : ℝ) ≤ 4 * S_H * (Q * R) :=
        (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by field_simp [hN_pos.ne']; ring)
      have hden : Q * R ≤ (q₀ : ℝ) * (Q₀ : ℝ) := by linarith only [hQ0_lo]
      calc (R_s / (q₀ : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ)
          = R_s * ((H + 1 : ℕ) : ℝ) / ((q₀ : ℝ) * (Q₀ : ℝ)) := by ring
        _ ≤ (4 * S_H * (Q * R)) / (Q * R) := div_le_div₀ (by positivity) hnum hQR_pos hden
        _ = 4 * S_H := by field_simp [hQR_pos.ne']
    have hfac2 : (R_s / (q₀ : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 ≤ 16 * S_H ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hfac 2
      exact (le_of_eq (by ring)).trans (hsq.trans_eq (by ring))
    have hS1 : 1 ≤ S_H ^ 2 := one_le_pow₀ hSH_ge1
    have hS2 : S_H ≤ S_H ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hSH_ge1]) hSH_ge1
    have h4S : 4 * S_H ≤ 4 * S_H ^ 2 := by linarith only [hS2]
    have ha : M_sh * (R_s / (q₀ : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) ≤ 4 * M_sh * S_H ^ 2 :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (hfac.trans h4S) hM_sh.le).trans_eq (by ring))
    have hb : M_sh * (R_s / (q₀ : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 ≤ 16 * M_sh * S_H ^ 2 :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hfac2 hM_sh.le).trans_eq (by ring))
    nlinarith only [hM_sh, hS1, ha, hb]
  have hKa1 := hKabel_le (B₁' + 3 * Δ₁') N₃ H₁ d₃ hN3_pos hd3 hH1 hR1'_nn hR1'_d hH1_ub
  have hKa2 := hKabel_le (B₂' + 3 * Δ₂') N₂ H₂ d₂ hN2_pos hd2 hH2 hR2'_nn hR2'_d hH2_ub
  have hKa3 := hKabel_le (B₃' + 3 * Δ₃') N₁ H₃ d₁ hN1_pos hd1 hH3 hR3'_nn hR3'_d hH3_ub
  have hgeom :
      ((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
        ((Q₁ : ℝ) * M * (Q * R) ^ 2) ≤ 32 * c₂ * x * (q₀ : ℝ) ^ 6 := by
    have hLprod : (B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') ≤ 8 * c₂ * x / M := by
      have h1 := mul_le_mul (mul_le_mul hL1'_ub hL2'_ub hL2'_nn (by positivity)) hL3'_ub hL3'_nn (by positivity)
      have h2 : 2 * N₃ * (2 * N₂) * (2 * N₁) = 8 * (N₁ * N₂ * N₃) := by ring
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀ hM_pos).mpr hprod_hi) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring))
    have hQ0_inv : (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 7 / (Q * R) ^ 3 := by
      have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0
      have hQ0_posR : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
      rw [div_le_div_iff₀ (pow_pos hQ0_posR 3) (pow_pos hQR_pos 3)]
      have hcube := pow_le_pow_left₀ hQR_pos.le hQ0_lo 3
      have := mul_le_mul_of_nonneg_left hcube (pow_nonneg hq0_pos.le 4)
      linarith [show (q₀ : ℝ) ^ 4 * ((Q₀ : ℝ) * (q₀ : ℝ)) ^ 3 = (q₀ : ℝ) ^ 7 * (Q₀ : ℝ) ^ 3 by ring]
    have hQ1_div : (Q₁ : ℝ) ≤ 4 * Q * R / (q₀ : ℝ) := (le_div_iff₀ (by exact_mod_cast hq0)).mpr hQ1_hi
    have h1 := mul_le_mul (mul_le_mul hLprod hQ0_inv (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ1_div hM_pos.le) (sq_nonneg (Q * R)))
      (by positivity) (by positivity)
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0
    calc
      ((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
          ((Q₁ : ℝ) * M * (Q * R) ^ 2)
        = ((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * ((q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3)) *
            ((Q₁ : ℝ) * M * (Q * R) ^ 2) := by ring
      _ ≤ (8 * c₂ * x / M * ((q₀ : ℝ) ^ 7 / (Q * R) ^ 3)) * (4 * Q * R / (q₀ : ℝ) * M * (Q * R) ^ 2) := h1
      _ = 32 * c₂ * x * (q₀ : ℝ) ^ 6 := by field_simp [hM_pos.ne', hQR_pos.ne', hq0_pos.ne']; ring
  have hlogH12 : Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 ≤ 3 * (Real.log x + 1) := by
    have hN3_1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
    have h1 : ((H₁ * H₂ : ℕ) : ℝ) ≤ x ^ (3 : ℕ) := by
      have ha : (H₁ : ℝ) ≤ x ^ (1 + ε / 10) :=
        (hH1_ub.trans ((div_le_self (mul_nonneg (by linarith only [hSH_ge1]) hQR_pos.le) hN3_1).trans
          (mul_le_mul hSH_le hQR_le_x hQR_pos.le (Real.rpow_nonneg hx_pos.le _)))).trans_eq
          (by rw [mul_comm]; (conv_lhs => arg 1; rw [← Real.rpow_one x]); rw [← Real.rpow_add hx_pos])
      have hb : (H₂ : ℝ) ≤ x ^ (1 + ε / 10) :=
        (hH2_ub.trans ((div_le_self (mul_nonneg (by linarith only [hSH_ge1]) hQR_pos.le) (hN3_1.trans hN32)).trans
          (mul_le_mul hSH_le hQR_le_x hQR_pos.le (Real.rpow_nonneg hx_pos.le _)))).trans_eq
          (by rw [mul_comm]; (conv_lhs => arg 1; rw [← Real.rpow_one x]); rw [← Real.rpow_add hx_pos])
      rw [Nat.cast_mul]
      exact (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)).trans
        (by rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast x 3]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hε_le]))
    have hlog := Real.log_le_log (by exact_mod_cast Nat.mul_pos hH1 hH2) h1
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith only [hlog, Real.log_nonneg hx1]
  have hlog4QR : Real.log (4 * Q * R) + 1 ≤ 3 * (Real.log x + 1) := by
    have h1 : 4 * Q * R ≤ x ^ (2 : ℕ) := by
      have := mul_le_mul (by linarith only [hx16] : (4 : ℝ) ≤ x) hQR_le_x hQR_pos.le hx_pos.le
      linarith [show x * x = x ^ (2 : ℕ) by ring]
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith only [hlog, Real.log_nonneg hx1]
  have hlogQ1 : Real.log (Q₁ : ℝ) + 1 ≤ 3 * (Real.log x + 1) := by
    have h1 : (Q₁ : ℝ) ≤ 4 * Q * R :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hq0)).trans hQ1_hi
    have hle : Real.log (Q₁ : ℝ) + 1 ≤ Real.log (4 * Q * R) + 1 := by
      linarith only [Real.log_le_log (by exact_mod_cast (hQ0_pos.trans hQ01)) h1]
    exact hle.trans hlog4QR
  have hlogH1 : Real.log (H₁ : ℝ) + 1 ≤ 3 * (Real.log x + 1) := by
    have h1 : (H₁ : ℝ) ≤ ((H₁ * H₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right H₁ hH2
    have hle : Real.log (H₁ : ℝ) + 1 ≤ Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 := by
      linarith only [Real.log_le_log (by exact_mod_cast hH1) h1]
    exact hle.trans hlogH12
  have hsqrt_K3 : Real.sqrt K3_pref_uni ≤
      Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) * (3 * (Real.log x + 1)) * x ^ (4 * ε / 100) * S_H ^ 3 * Y_d := by
    have hmin_pos : 0 < min (c₁ ^ 2) c₁ := lt_min (sq_pos_of_pos hc₁) hc₁
    have hX8 : (x ^ (8 : ℕ)) ^ (ε / 100) = (x ^ (4 * ε / 100)) ^ 2 := by
      rw [← Real.rpow_natCast x 8, ← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast (x ^ (4 * ε / 100)) 2,
        ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hle_sq : K3_pref_uni ≤
        (Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) * (3 * (Real.log x + 1)) *
          x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) ^ 2 := by
      have hlog_prod : (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (Real.log (4 * Q * R) + 1) ≤
          (3 * (Real.log x + 1)) ^ 2 := by
        rw [sq]; exact mul_le_mul hlogH12 hlog4QR (by linarith only [Real.log_nonneg (by nlinarith only [hQ, hR] : (1 : ℝ) ≤ 4 * Q * R)]) (by positivity)
      have hCcomb_nn : 0 ≤ C_comb := le_trans (by norm_num : (0 : ℝ) ≤ 32 + 64 + 256) (le_max_right _ _)
      have hsq_rhs : (Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) * (3 * (Real.log x + 1)) *
          x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) ^ 2 =
          (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) * (3 * (Real.log x + 1)) ^ 2 *
            (x ^ (4 * ε / 100)) ^ 2 * S_H ^ 6 * Y_d ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_rhs]
      dsimp only [K3_pref_uni]; rw [hX8]
      have hrew : C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (x ^ (4 * ε / 100)) ^ 2 *
          (Real.log (4 * Q * R) + 1) * (32 * C_comb * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) =
          (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) *
            ((Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (Real.log (4 * Q * R) + 1)) *
            (x ^ (4 * ε / 100)) ^ 2 * S_H ^ 6 * Y_d ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_prod (by positivity)) (by positivity)) (by positivity)) (by positivity)
    exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hmax_Bca : max B_c_a 1 ≤ max (2 * C_d1) 1 * x ^ (ε / 40) := by
    apply max_le
    · exact hBca_le_2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
    · exact (Real.one_le_rpow hx1 (by linarith only [hε])).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) (le_max_right _ _))
  have hCd_4QR : C_d1 * (4 * Q * R) ^ (ε / 40) ≤ 2 * C_d1 * x ^ (ε / 40) := by
    have h1 : (4 * Q * R) ^ (ε / 40) ≤ (4 * x) ^ (ε / 40) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hQR_le_x]) (by linarith only [hε])
    exact (mul_le_mul_of_nonneg_left (h1.trans h4x_rpow) hCd1.le).trans_eq (by ring)
  have hlog_10_fac : (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) ^ 8 ≤
      (3 : ℝ) ^ 10 * x ^ (ε / 40) := by
    have heq : (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) ^ 8 =
        (3 : ℝ) ^ 10 * (Real.log x + 1) ^ 10 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hlog_x_10 (by positivity)
  have hKa_prod :
      (M_sh + M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) * ((H₁ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) ^ 2 * (((H₁ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
      (M_sh + M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) * ((H₂ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) ^ 2 * (((H₂ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
      (M_sh + M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) * ((H₃ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) ^ 2 * (((H₃ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) ≤
      (48 * M_sh) ^ 3 * S_H ^ 6 := by
    have h1 := mul_le_mul (mul_le_mul hKa1 hKa2 (by positivity) (by positivity)) hKa3 (by positivity) (by positivity)
    refine h1.trans_eq ?_; ring
  have hYd_r : Y_d ≤ x ^ (3 * ε / 100) := by
    dsimp only [Y_d]
    calc y0Param x ^ 3 ≤ (x ^ (ε / 100)) ^ 3 := pow_le_pow_left₀ (by linarith only [hy0_ge1]) hy0_r 3
      _ = x ^ (3 * ε / 100) := by
          rw [← Real.rpow_natCast (x ^ (ε / 100)) 3, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
  have hSH9_r : S_H ^ 6 * S_H ^ 3 ≤ x ^ (9 * ε / 10) := by
    calc S_H ^ 6 * S_H ^ 3 = S_H ^ 9 := by ring
      _ ≤ (x ^ (ε / 10)) ^ 9 := pow_le_pow_left₀ (by linarith only [hSH_ge1]) hSH_le 9
      _ = x ^ (9 * ε / 10) := by
          rw [← Real.rpow_natCast (x ^ (ε / 10)) 9, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
  have hlog_Q1_8 : (Real.log (Q₁ : ℝ) + 1) ^ 8 ≤ (3 * (Real.log x + 1)) ^ 8 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast (hQ0_pos.trans hQ01) : (1 : ℝ) ≤ (Q₁ : ℝ))]) hlogQ1 8
  have hM_re :
      128 * ((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
        (M_sh + M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) * ((H₁ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) ^ 2 * (((H₁ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
        (M_sh + M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) * ((H₂ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) ^ 2 * (((H₂ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
        (M_sh + M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) * ((H₃ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) ^ 2 * (((H₃ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) * M_sup =
      128 *
        (((B₁' - A₁' + 4 * Δ₁') * (B₂' - A₂' + 4 * Δ₂') * (B₃' - A₃' + 4 * Δ₃') * (q₀ : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
          ((Q₁ : ℝ) * M * (Q * R) ^ 2)) *
        ((M_sh + M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) * ((H₁ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₁' + 3 * Δ₁') / (q₀ : ℝ)) ^ 2 * (((H₁ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
        (M_sh + M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) * ((H₂ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₂' + 3 * Δ₂') / (q₀ : ℝ)) ^ 2 * (((H₂ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2) *
        (M_sh + M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) * ((H₃ + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh * ((B₃' + 3 * Δ₃') / (q₀ : ℝ)) ^ 2 * (((H₃ + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2)) *
        (max B_c_a 1 * (Real.log x + 1) ^ D_α * (C_d1 * (4 * Q * R) ^ (ε / 40)) *
          Real.sqrt K3_pref_uni * (Real.log (H₁ : ℝ) + 1) * (Real.log (Q₁ : ℝ) + 1) ^ 8 * x ^ (-(15 * ε / 2))) := by
    have h : ∀ g k1 k2 k3 mb ld q1 cd sk m qr xe lh lq : ℝ,
        128 * g * k1 * k2 * k3 * (mb * ld * q1 * (cd * sk * m * qr * xe) * lh * lq) =
        128 * (g * (q1 * m * qr)) * (k1 * k2 * k3) * (mb * ld * cd * sk * lh * lq * xe) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hM_re]
  have htail_bd :
      max B_c_a 1 * (Real.log x + 1) ^ D_α * (C_d1 * (4 * Q * R) ^ (ε / 40)) *
        Real.sqrt K3_pref_uni * (Real.log (H₁ : ℝ) + 1) * (Real.log (Q₁ : ℝ) + 1) ^ 8 ≤
      ((3 : ℝ) ^ 10 * (2 * C_d1) * max (2 * C_d1) 1 *
        Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))) *
        (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) := by
    have h1 := mul_le_mul (mul_le_mul hmax_Bca hDα_r (by positivity) (by positivity)) hCd_4QR (by positivity) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (mul_le_mul h1 hsqrt_K3 (Real.sqrt_nonneg _) (by positivity))
      hlogH1 (by linarith [Real.log_nonneg (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H₁ : ℝ))]) (by positivity))
      hlog_Q1_8 (by positivity) (by positivity)
    have hrew :
        (max (2 * C_d1) 1 * x ^ (ε / 40) * x ^ (ε / 40) * (2 * C_d1 * x ^ (ε / 40)) *
          (Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)) * (3 * (Real.log x + 1)) *
            x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) * (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) ^ 8) =
        ((2 * C_d1) * max (2 * C_d1) 1 * Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))) *
          ((3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) * (3 * (Real.log x + 1)) ^ 8) *
          (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) :=
      (fun m1 p4 c2 sk l3 p40 s3 y : ℝ => (by ring :
        m1 * p4 * p4 * (c2 * p4) * (sk * l3 * p40 * s3 * y) * l3 * l3 ^ 8 =
        (c2 * m1 * sk) * (l3 * l3 * l3 ^ 8) * (p4 * p4 * p4 * p40 * s3 * y))) _ _ _ _ _ _ _ _
    refine (h2.trans_eq hrew).trans ?_
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (a := (2 * C_d1) * max (2 * C_d1) 1 * Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁)))
        hlog_10_fac (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCd1.le) (le_trans zero_le_one (le_max_right _ _))) (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le (ε / 40)) (Real.rpow_nonneg hx_pos.le (ε / 40)))
        (Real.rpow_nonneg hx_pos.le (ε / 40))) (Real.rpow_nonneg hx_pos.le (4 * ε / 100)))
        (pow_nonneg (by linarith only [hSH_ge1] : (0 : ℝ) ≤ S_H) 3)) (by linarith only [hYd_ge1] : (0 : ℝ) ≤ Y_d))
    refine h3.trans_eq ?_
    exact (fun c2 m1 sk p4 p40 s3 y : ℝ => (by ring :
      c2 * m1 * sk * ((3 : ℝ) ^ 10 * p4) * (p4 * p4 * p4 * p40 * s3 * y) =
      (3 : ℝ) ^ 10 * c2 * m1 * sk * (p4 * p4 * p4 * p4 * p40 * s3 * y))) _ _ _ _ _ _ _
  have hgeom_x : 32 * c₂ * x * (q₀ : ℝ) ^ 6 ≤ 32 * c₂ * x * x ^ (ε / 40) :=
    mul_le_mul_of_nonneg_left hq0_pow6 (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hx_pos.le)
  have hstep := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hgeom.trans hgeom_x) (by norm_num : (0 : ℝ) ≤ 128))
    hKa_prod (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right htail_bd (Real.rpow_nonneg hx_pos.le (-(15 * ε / 2)))) (by positivity) (by positivity)
  have hreorg :
      128 * (32 * c₂ * x * x ^ (ε / 40)) * ((48 * M_sh) ^ 3 * S_H ^ 6) *
        (((3 : ℝ) ^ 10 * (2 * C_d1) * max (2 * C_d1) 1 *
          Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))) *
          (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (4 * ε / 100) * S_H ^ 3 * Y_d) *
          x ^ (-(15 * ε / 2))) =
      C_main * x * (S_H ^ 6 * S_H ^ 3) * Y_d *
        (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) *
          x ^ (4 * ε / 100) * x ^ (-(15 * ε / 2))) := by
    dsimp only [C_main]
    exact (fun c2 xx p4 ms s6 c2d m1 sk p40 s3 y xm : ℝ => (by ring :
      128 * (32 * c2 * xx * p4) * (ms * s6) * (((3 : ℝ) ^ 10 * c2d * m1 * sk) * (p4 * p4 * p4 * p4 * p40 * s3 * y) * xm) =
      (3 : ℝ) ^ 10 * 128 * (32 * c2) * ms * c2d * m1 * sk * xx * (s6 * s3) * y * (p4 * p4 * p4 * p4 * p4 * p40 * xm)))
      c₂ x (x ^ (ε / 40)) ((48 * M_sh) ^ 3) (S_H ^ 6) (2 * C_d1) (max (2 * C_d1) 1)
      (Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))) (x ^ (4 * ε / 100)) (S_H ^ 3) Y_d (x ^ (-(15 * ε / 2)))
  have hCmain_x : C_main ≤ (1 / 2) * x ^ ε := by dsimp only [C_main, C_comb]; linarith only [hbig2]
  calc
    _ ≤ C_main * x * (S_H ^ 6 * S_H ^ 3) * Y_d *
          (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) *
            x ^ (4 * ε / 100) * x ^ (-(15 * ε / 2))) := hstep.trans_eq hreorg
    _ ≤ ((1 / 2) * x ^ ε) * x * x ^ (9 * ε / 10) * x ^ (3 * ε / 100) *
          (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) *
            x ^ (4 * ε / 100) * x ^ (-(15 * ε / 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCmain_x hx_pos.le)
          hSH9_r (by positivity) (by positivity)) hYd_r (by positivity) (by positivity)) (by positivity)
    _ = (1 / 2) * x ^ (1 - 5405 * ε / 1000) := by
        have hp : x ^ ε * x * x ^ (9 * ε / 10) * x ^ (3 * ε / 100) *
            (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) *
              x ^ (4 * ε / 100) * x ^ (-(15 * ε / 2))) = x ^ (1 - 5405 * ε / 1000) := by
          (conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [← Real.rpow_one x])
          simp only [← Real.rpow_add hx_pos]; congr 1; ring
        rw [← hp]
        exact (fun a b c d e : ℝ => (by ring : 1 / 2 * a * b * c * d * e = 1 / 2 * (a * b * c * d * e))) _ _ _ _ _
    _ ≤ (1 / 2) * x ^ (1 - ε / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)



private lemma smooth_pair_linearize (a : ℤ) (q₀ b₁ b₂ d₁ d₂ d₃ L_q1 U_q1 L_q2 U_q2 N₁' N₂' N₃' : ℕ)
    (M A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃' : ℝ) (α_lo : ℕ → ℂ)
    (hb12 : b₁ * b₂ = q₀) (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂) (hd3 : 1 ≤ d₃) :
    let d123 : ℕ := d₁ * d₂ * d₃
    let M_fin' : Finset ℕ := (dyadicIoc M).image (fun m => d123 * m)
    let α' (m' : ℕ) : ℂ := α_lo (m' / d123)
    let inner_z (q : ℕ) : ℂ :=
      ∑ m' ∈ M_fin', α' m' *
        ∑ n₁' ∈ Finset.Icc 1 N₁', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₃' ∈ Finset.Icc 1 N₃',
          trapBumpC A₁' B₁' Δ₁' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₃' B₃' Δ₃' (n₃' : ℝ) *
            apWeightC a (q * q₀) (m' * n₁' * n₂' * n₃')
    let phase (z : ℂ) : ℂ := if z = 0 then 0 else star z / (‖z‖ : ℂ)
    let c_pair (q₁ q₂ : ℕ) : ℂ :=
      if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then phase (inner_z (q₁ * q₂)) else 0
    let c_raw (q : ℕ) : ℂ :=
      ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0
    (∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
      if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then
        ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁' ∈ Finset.Icc 1 N₃', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₃' ∈ Finset.Icc 1 N₁',
            trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) *
              apWeightC a (b₁ * q₁ * (b₂ * q₂)) ((d123 * m) * n₁' * n₂' * n₃')‖
      else 0) =
    ‖smoothTripleSum a q₀ (L_q1 * L_q2) (U_q1 * U_q2) N₁' N₂' N₃' A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃' M_fin' c_raw α'‖ := by
  intro d123 M_fin' α' inner_z phase c_pair c_raw
  have hd123_pos : 1 ≤ d123 := Nat.mul_pos (Nat.mul_pos hd1 hd2) hd3
  have hinner_eq (q₁ q₂ : ℕ) :
      (∑ m ∈ dyadicIoc M, α_lo m *
        ∑ n₁' ∈ Finset.Icc 1 N₃', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₃' ∈ Finset.Icc 1 N₁',
          trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) *
            apWeightC a (b₁ * q₁ * (b₂ * q₂)) ((d123 * m) * n₁' * n₂' * n₃')) =
      inner_z (q₁ * q₂) := by
    dsimp only [inner_z, M_fin']
    have hinj : Set.InjOn (fun m => d123 * m) ((dyadicIoc M) : Set ℕ) :=
      fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd123_pos h
    rw [Finset.sum_image hinj]
    refine sum_congr rfl fun m _ => ?_
    have hαeq : α' (d123 * m) = α_lo m := by dsimp only [α']; rw [Nat.mul_div_cancel_left m hd123_pos]
    rw [hαeq]; refine congrArg (α_lo m * ·) ?_
    have hq_eq : b₁ * q₁ * (b₂ * q₂) = q₁ * q₂ * q₀ := by rw [← hb12]; ring
    rw [hq_eq]
    calc
      (∑ n₁' ∈ Finset.Icc 1 N₃', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₃' ∈ Finset.Icc 1 N₁',
          trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) *
            apWeightC a (q₁ * q₂ * q₀) (d123 * m * n₁' * n₂' * n₃'))
        = ∑ n₁' ∈ Finset.Icc 1 N₃', ∑ n₃' ∈ Finset.Icc 1 N₁', ∑ n₂' ∈ Finset.Icc 1 N₂',
            trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) *
              apWeightC a (q₁ * q₂ * q₀) (d123 * m * n₁' * n₂' * n₃') :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ n₃' ∈ Finset.Icc 1 N₁', ∑ n₁' ∈ Finset.Icc 1 N₃', ∑ n₂' ∈ Finset.Icc 1 N₂',
            trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) *
              apWeightC a (q₁ * q₂ * q₀) (d123 * m * n₁' * n₂' * n₃') := sum_comm
      _ = ∑ n₃' ∈ Finset.Icc 1 N₁', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₁' ∈ Finset.Icc 1 N₃',
            trapBumpC A₁' B₁' Δ₁' (n₃' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₃' B₃' Δ₃' (n₁' : ℝ) *
              apWeightC a (q₁ * q₂ * q₀) (d123 * m * n₃' * n₂' * n₁') := by
          refine sum_congr rfl fun n₃' _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun n₂' _ => sum_congr rfl fun n₁' _ => ?_
          have hmul : d123 * m * n₁' * n₂' * n₃' = d123 * m * n₃' * n₂' * n₁' := by ring
          rw [hmul]; ring
  have hphase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
    dsimp only [phase]; split_ifs with hz
    · subst hz; simp
    · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [div_mul_eq_mul_div, mul_comm (star z), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp [hnz]
  have hcast_eq :
      (((∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
        if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then ‖inner_z (q₁ * q₂)‖ else 0 : ℝ) : ℂ)) =
      smoothTripleSum a q₀ (L_q1 * L_q2) (U_q1 * U_q2) N₁' N₂' N₃' A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃' M_fin' c_raw α' := by
    unfold smoothTripleSum
    change _ = ∑ q ∈ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
      c_raw q * inner_z q
    have hsum_q :
        (∑ q ∈ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
          c_raw q * inner_z q) =
        ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
          if Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then c_pair q₁ q₂ * inner_z (q₁ * q₂) else 0 := by
      dsimp only [c_raw]
      have h1 :
          (∑ q ∈ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
            (∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
              if q₁ * q₂ = q then c_pair q₁ q₂ else 0) * inner_z q) =
          ∑ q ∈ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
            ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
              if q₁ * q₂ = q then c_pair q₁ q₂ * inner_z q else 0 := by
        refine sum_congr rfl fun q _ => ?_
        simp_rw [sum_mul]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, sum_comm]
      refine sum_congr rfl fun q₁ hq1 => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q₂ hq2 => ?_
      obtain ⟨hq1_lo, hq1_hi⟩ := mem_Icc.mp hq1
      obtain ⟨hq2_lo, hq2_hi⟩ := mem_Icc.mp hq2
      rw [Finset.sum_ite_eq]
      have hmem_I : q₁ * q₂ ∈ Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2) :=
        mem_Icc.mpr ⟨Nat.mul_le_mul hq1_lo hq2_lo, Nat.mul_le_mul hq1_hi hq2_hi⟩
      by_cases hc : Nat.Coprime (q₁ * q₂) (a.natAbs * q₀)
      · have hmem : q₁ * q₂ ∈ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)) :=
          mem_filter.mpr ⟨hmem_I, hc⟩
        simp only [eq_true hmem, eq_true hc, ↓reduceIte]
      · have hnmem : q₁ * q₂ ∉ (Finset.Icc (L_q1 * L_q2) (U_q1 * U_q2)).filter (fun q => Nat.Coprime q (a.natAbs * q₀)) :=
          fun h => hc (mem_filter.mp h).2
        simp only [eq_false hnmem, eq_false hc, ↓reduceIte]
    rw [hsum_q, Complex.ofReal_sum]
    refine sum_congr rfl fun q₁ _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun q₂ _ => ?_
    dsimp only [c_pair]
    by_cases hc : Nat.Coprime (q₁ * q₂) (a.natAbs * q₀)
    · by_cases hsq : Squarefree (q₁ * q₂)
      · simp only [eq_true hsq, eq_true hc, and_self, ↓reduceIte]
        exact (hphase_mul _).symm
      · simp only [eq_false hsq, eq_true hc, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    · simp only [eq_false hc, and_false, ↓reduceIte, Complex.ofReal_zero]
  have hlhs_nn : 0 ≤ ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
      if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then ‖inner_z (q₁ * q₂)‖ else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  calc
    _ = ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
          if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then ‖inner_z (q₁ * q₂)‖ else 0 :=
        sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => by
          by_cases h : Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀)
          · simp only [eq_true h, ↓reduceIte]; exact congrArg norm (hinner_eq q₁ q₂)
          · simp only [eq_false h, ↓reduceIte]
    _ = ‖(((∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
          if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then ‖inner_z (q₁ * q₂)‖ else 0 : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hlhs_nn]
    _ = _ := congrArg norm hcast_eq





lemma h5TripleDivisorMain_smooth_pair_sum_bound {ε c₁ c₂ C_sm D_α C_sq : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hCsm : 0 ≤ C_sm) (hDα : 0 ≤ D_α) (hCsq : 0 ≤ C_sq) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (a : ℤ) (x Q R N₁ N₂ N₃ M : ℝ),
        x₀ ≤ x →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
        Q ^ 7 * R ^ 9 < x ^ 4 → Q ^ 9 * R < x ^ ((32 : ℝ) / 7) → Q * R < x ^ ((11 : ℝ) / 21) →
        x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
        (1 : ℝ) / 2 ≤ M → c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
        M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
        ∀ (q₀ b₁ d₁ d₂ d₃ : ℕ),
          1 ≤ q₀ → (q₀ : ℝ) ≤ (Real.log x + 1) ^ (3 * C_sq) → Nat.Coprime q₀ a.natAbs →
          b₁ ∣ q₀ →
          1 ≤ d₁ → (d₁ : ℝ) ≤ y0Param x →
          1 ≤ d₂ → (d₂ : ℝ) ≤ y0Param x →
          1 ≤ d₃ → (d₃ : ℝ) ≤ y0Param x →
          ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
            ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
            ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
            ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
            let Δ₁ : ℝ := N₁ / (Real.log x + 1) ^ C_sm
            let Δ₂ : ℝ := N₂ / (Real.log x + 1) ^ C_sm
            let Δ₃ : ℝ := N₃ / (Real.log x + 1) ^ C_sm
            let A₁ : ℝ := (L₁ : ℝ) + 5 * Δ₁
            let B₁ : ℝ := (U₁ : ℝ) - 5 * Δ₁
            let A₂ : ℝ := (L₂ : ℝ) + 5 * Δ₂
            let B₂ : ℝ := (U₂ : ℝ) - 5 * Δ₂
            let A₃ : ℝ := (L₃ : ℝ) + 5 * Δ₃
            let B₃ : ℝ := (U₃ : ℝ) - 5 * Δ₃
            A₁ ≤ B₁ → A₂ ≤ B₂ → A₃ ≤ B₃ →
            ∀ (α_lo : ℕ → ℂ), (∀ m ∈ dyadicIoc M, ‖α_lo m‖ ≤ (Real.log x + 1) ^ D_α) →
              let L_Q : ℕ := ⌊Q⌋₊ + 1
              let U_Q : ℕ := ⌊2 * Q⌋₊
              let L_R : ℕ := ⌊R⌋₊ + 1
              let U_R : ℕ := ⌊2 * R⌋₊
              let b₂ : ℕ := q₀ / b₁
              let L_q1 : ℕ := (L_Q + b₁ - 1) / b₁
              let U_q1 : ℕ := U_Q / b₁
              let L_q2 : ℕ := (L_R + b₂ - 1) / b₂
              let U_q2 : ℕ := U_R / b₂
              (∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
                if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then
                  ‖∑ m ∈ dyadicIoc M, α_lo m *
                    ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                      ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                        ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                          trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                          trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                          trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                            apWeightC a (b₁ * q₁ * (b₂ * q₂)) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')‖
                else 0) ≤ x ^ (1 - ε / 2) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let K_deg : ℕ := Nat.ceil (200 / ε) + 1
  have hK_deg : 1 ≤ K_deg := by dsimp only [K_deg]; omega
  obtain ⟨C_cop, C_K, M_sh, hC_cop, hC_K, hM_sh, hK1⟩ := triple_smooth_K1 K_deg hK_deg
  obtain ⟨C_k3, hCk3, hK3_thm⟩ := triple_K3_bound (δ := ε / 100) (by linarith)
  obtain ⟨C_d1, hCd1, hdiv1⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 1 (ε := ε / 40) (by linarith)
  obtain ⟨x_err, hx_err, herr_bd⟩ := h5TripleDivisorMain_k1_err_sum_bound hε hε_le hc₂ hC_cop hC_K hM_sh hCsm hDα
  obtain ⟨x_y0, hx_y0, hy0_le⟩ := eventually_y0Param_le_rpow (η := ε / 100) (by linarith)
  obtain ⟨x_lsm, hx_lsm, hlsm_le⟩ := eventually_log_add_one_rpow_le (C_sm + D_α + 18 * C_sq + 20)
    (by linarith) (η := ε / 100) (by linarith)
  let C_A_sum : ℝ := 64 + 32 * c₁ ^ (-(1 : ℝ) / 3) + 128
  let C_B_sum : ℝ := 32 + 64 + 256
  let C_comb : ℝ := max C_A_sum C_B_sum
  let C_main : ℝ :=
    (3 : ℝ) ^ 10 * 128 * (32 * c₂) * (48 * M_sh) ^ 3 * (2 * C_d1) * max (2 * C_d1) 1 *
      Real.sqrt (C_k3 * (32 * C_comb / min (c₁ ^ 2) c₁))
  obtain ⟨x_big, hx_big⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 40)).eventually_ge_atTop (max (100 * c₂) (2 * C_d1 * 4 + 100))).and
     ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε)).eventually_ge_atTop (2 * C_main + 100)))
  let x₀ : ℝ := max (max (max x_err x_y0) (max x_lsm x_big)) 16
  refine ⟨x₀, le_max_right _ _, ?_⟩
  intro a x Q R N₁ N₂ N₃ M hx hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
    q₀ b₁ d₁ d₂ d₃ hq0 hq0_le hq0a hb1 hd1 hd1_le hd2 hd2_le hd3 hd3_le
    L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3 Δ₁ Δ₂ Δ₃ A₁ B₁ A₂ B₂ A₃ B₃ hAB1 hAB2 hAB3
    α_lo hα_lo L_Q U_Q L_R U_R b₂ L_q1 U_q1 L_q2 U_q2
  have hx_err' : x_err ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_y0' : x_y0 ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_lsm' : x_lsm ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_big' : x_big ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith

  by_cases hnonempty : L_q1 ≤ U_q1 ∧ L_q2 ≤ U_q2
  · obtain ⟨hLq1_le, hLq2_le⟩ := hnonempty
    obtain ⟨hbig1, hbig2⟩ := hx_big x hx_big'
    have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
    have hM_pos : 0 < M := by linarith
    have hN3_pos : 0 < N₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN3
    have hN2_pos : 0 < N₂ := lt_of_lt_of_le hN3_pos hN32
    have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN2_pos hN21
    have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx1]
    have hlog_all_100 : (Real.log x + 1) ^ (C_sm + D_α + 18 * C_sq + 20) ≤ x ^ (ε / 100) := hlsm_le x hx_lsm'
    have hlog_all : (Real.log x + 1) ^ (C_sm + D_α + 18 * C_sq + 20) ≤ x ^ (ε / 40) :=
      hlog_all_100.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
    have hy0_r : y0Param x ≤ x ^ (ε / 100) := hy0_le x hx_y0'
    have hy0_ge1 : 1 ≤ y0Param x := (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d₁ : ℝ)).trans hd1_le
    have hlsm_r : (Real.log x + 1) ^ C_sm ≤ x ^ (ε / 100) :=
      (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith only [hDα, hCsq])).trans hlog_all_100
    have hDα_r : (Real.log x + 1) ^ D_α ≤ x ^ (ε / 40) :=
      (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_all
    have hq0_pow6 : (q₀ : ℝ) ^ 6 ≤ x ^ (ε / 40) := by
      have h1 : (q₀ : ℝ) ^ 6 ≤ ((Real.log x + 1) ^ (3 * C_sq)) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hq0_le 6
      rw [← Real.rpow_mul (by linarith)] at h1
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_all)
    have hlog_x_10 : (Real.log x + 1) ^ 10 ≤ x ^ (ε / 40) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by push_cast; linarith)).trans hlog_all

    have hb1_pos : 1 ≤ b₁ := Nat.pos_of_dvd_of_pos hb1 hq0
    have hb12 : b₁ * b₂ = q₀ := Nat.mul_div_cancel' hb1
    have hb2_pos : 1 ≤ b₂ := Nat.div_pos (Nat.le_of_dvd hq0 hb1) hb1_pos
    have hLq1_pos : 1 ≤ L_q1 := Nat.div_pos (by dsimp only [L_Q]; omega) hb1_pos
    have hLq2_pos : 1 ≤ L_q2 := Nat.div_pos (by dsimp only [L_R]; omega) hb2_pos
    have hb1_L : Q < (b₁ : ℝ) * (L_q1 : ℝ) := by
      have h1 : L_Q ≤ b₁ * L_q1 := by
        have hdm := Nat.div_add_mod (L_Q + b₁ - 1) b₁; have hmod := Nat.mod_lt (L_Q + b₁ - 1) hb1_pos
        dsimp only [L_q1]; omega
      have h2 : Q < (L_Q : ℝ) := by dsimp only [L_Q]; push_cast; exact Nat.lt_floor_add_one Q
      exact h2.trans_le (by exact_mod_cast h1)
    have hb1_U : (b₁ : ℝ) * (U_q1 : ℝ) ≤ 2 * Q := by
      have h1 : b₁ * U_q1 ≤ U_Q := Nat.mul_div_le U_Q b₁
      exact (by exact_mod_cast h1 : (b₁ : ℝ) * (U_q1 : ℝ) ≤ (U_Q : ℝ)).trans (Nat.floor_le (by positivity))
    have hb2_L : R < (b₂ : ℝ) * (L_q2 : ℝ) := by
      have h1 : L_R ≤ b₂ * L_q2 := by
        have hdm := Nat.div_add_mod (L_R + b₂ - 1) b₂; have hmod := Nat.mod_lt (L_R + b₂ - 1) hb2_pos
        dsimp only [L_q2]; omega
      have h2 : R < (L_R : ℝ) := by dsimp only [L_R]; push_cast; exact Nat.lt_floor_add_one R
      exact h2.trans_le (by exact_mod_cast h1)
    have hb2_U : (b₂ : ℝ) * (U_q2 : ℝ) ≤ 2 * R := by
      have h1 : b₂ * U_q2 ≤ U_R := Nat.mul_div_le U_R b₂
      exact (by exact_mod_cast h1 : (b₂ : ℝ) * (U_q2 : ℝ) ≤ (U_R : ℝ)).trans (Nat.floor_le (by positivity))
    have hU1_rat : U_q1 ≤ 4 * L_q1 := by
      have h1 : (b₁ : ℝ) * (U_q1 : ℝ) < (b₁ : ℝ) * (2 * (L_q1 : ℝ)) := by linarith
      have h2 : (U_q1 : ℝ) < 2 * (L_q1 : ℝ) := lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg b₁)
      have h3 : U_q1 < 2 * L_q1 := by exact_mod_cast h2
      omega
    have hU2_rat : U_q2 ≤ 4 * L_q2 := by
      have h1 : (b₂ : ℝ) * (U_q2 : ℝ) < (b₂ : ℝ) * (2 * (L_q2 : ℝ)) := by linarith
      have h2 : (U_q2 : ℝ) < 2 * (L_q2 : ℝ) := lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg b₂)
      have h3 : U_q2 < 2 * L_q2 := by exact_mod_cast h2
      omega
    let Q₀ : ℕ := L_q1 * L_q2
    let Q₁ : ℕ := U_q1 * U_q2
    have hQ0_pos : 1 ≤ Q₀ := Nat.mul_pos hLq1_pos hLq2_pos
    have hQ01 : Q₀ ≤ Q₁ := Nat.mul_le_mul hLq1_le hLq2_le
    have hQ1_rat : Q₁ ≤ 4 * Q₀ := by
      have h1 : (U_q1 : ℝ) < 2 * (L_q1 : ℝ) := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg b₁)
      have h2 : (U_q2 : ℝ) < 2 * (L_q2 : ℝ) := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg b₂)
      have h3 : (U_q1 : ℝ) * (U_q2 : ℝ) ≤ 4 * ((L_q1 : ℝ) * (L_q2 : ℝ)) := by
        have := mul_le_mul h1.le h2.le (Nat.cast_nonneg _) (by positivity); linarith
      exact_mod_cast h3
    have hQ0_lo : Q * R ≤ (Q₀ : ℝ) * (q₀ : ℝ) := by
      have h1 := mul_le_mul hb1_L.le hb2_L.le (by linarith) (by positivity)
      refine h1.trans_eq ?_
      have : (b₁ : ℝ) * (b₂ : ℝ) = (q₀ : ℝ) := by exact_mod_cast hb12
      dsimp only [Q₀]; push_cast; rw [← this]; ring
    have hQ1_hi : (Q₁ : ℝ) * (q₀ : ℝ) ≤ 4 * Q * R := by
      have h1 := mul_le_mul hb1_U hb2_U (by positivity) (by positivity)
      have : (b₁ : ℝ) * (b₂ : ℝ) = (q₀ : ℝ) := by exact_mod_cast hb12
      have heq : (Q₁ : ℝ) * (q₀ : ℝ) = ((b₁ : ℝ) * (U_q1 : ℝ)) * ((b₂ : ℝ) * (U_q2 : ℝ)) := by
        dsimp only [Q₁]; push_cast; rw [← this]; ring
      rw [heq]; linarith

    let d123 : ℕ := d₁ * d₂ * d₃
    have hd123_pos : 1 ≤ d123 := Nat.mul_pos (Nat.mul_pos hd1 hd2) hd3
    let M_fin' : Finset ℕ := (dyadicIoc M).image (fun m => d123 * m)
    let α' (m' : ℕ) : ℂ := α_lo (m' / d123)
    let N₁' : ℕ := ⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1
    let N₂' : ℕ := ⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1
    let N₃' : ℕ := ⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1
    let A₁' : ℝ := A₃ / (d₃ : ℝ); let B₁' : ℝ := B₃ / (d₃ : ℝ); let Δ₁' : ℝ := Δ₃ / (d₃ : ℝ)
    let A₂' : ℝ := A₂ / (d₂ : ℝ); let B₂' : ℝ := B₂ / (d₂ : ℝ); let Δ₂' : ℝ := Δ₂ / (d₂ : ℝ)
    let A₃' : ℝ := A₁ / (d₁ : ℝ); let B₃' : ℝ := B₁ / (d₁ : ℝ); let Δ₃' : ℝ := Δ₁ / (d₁ : ℝ)
    let inner_z (q : ℕ) : ℂ :=
      ∑ m' ∈ M_fin', α' m' *
        ∑ n₁' ∈ Finset.Icc 1 N₁', ∑ n₂' ∈ Finset.Icc 1 N₂', ∑ n₃' ∈ Finset.Icc 1 N₃',
          trapBumpC A₁' B₁' Δ₁' (n₁' : ℝ) * trapBumpC A₂' B₂' Δ₂' (n₂' : ℝ) * trapBumpC A₃' B₃' Δ₃' (n₃' : ℝ) *
            apWeightC a (q * q₀) (m' * n₁' * n₂' * n₃')
    let phase (z : ℂ) : ℂ := if z = 0 then 0 else star z / (‖z‖ : ℂ)
    have hphase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
      dsimp only [phase]; split_ifs with hz
      · rw [norm_zero]; exact zero_le_one
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
    let c_pair (q₁ q₂ : ℕ) : ℂ :=
      if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then phase (inner_z (q₁ * q₂)) else 0
    have hc_pair_le (q₁ q₂ : ℕ) : ‖c_pair q₁ q₂‖ ≤ 1 := by
      dsimp only [c_pair]; split_ifs
      · exact hphase_norm _
      · rw [norm_zero]; exact zero_le_one
    let c_raw (q : ℕ) : ℂ :=
      ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0
    have hc_raw_sq (q : ℕ) (hq : c_raw q ≠ 0) : Squarefree q := by
      by_contra hnsq
      apply hq; dsimp only [c_raw]
      refine sum_eq_zero fun q₁ _ => sum_eq_zero fun q₂ _ => ?_
      split_ifs with heq
      · subst heq; dsimp only [c_pair]
        have hnf : ¬ (Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀)) := fun h => hnsq h.1
        simp only [eq_false hnf, ↓reduceIte]
      · rfl
    have hLHS_eq_smooth := smooth_pair_linearize a q₀ b₁ b₂ d₁ d₂ d₃ L_q1 U_q1 L_q2 U_q2 N₁' N₂' N₃'
      M A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃' α_lo hb12 hd1 hd2 hd3
    rw [hLHS_eq_smooth]

    have hΔ1'_pos : 0 < Δ₁' := div_pos (div_pos hN3_pos (by positivity)) (by exact_mod_cast hd3)
    have hΔ2'_pos : 0 < Δ₂' := div_pos (div_pos hN2_pos (by positivity)) (by exact_mod_cast hd2)
    have hΔ3'_pos : 0 < Δ₃' := div_pos (div_pos hN1_pos (by positivity)) (by exact_mod_cast hd1)
    let H₁ : ℕ := ⌊x ^ (ε / 20) * (4 * Q * R) / Δ₁'⌋₊ + 1
    let H₂ : ℕ := ⌊x ^ (ε / 20) * (4 * Q * R) / Δ₂'⌋₊ + 1
    let H₃ : ℕ := ⌊x ^ (ε / 20) * (4 * Q * R) / Δ₃'⌋₊ + 1
    have hH1 : 1 ≤ H₁ := by dsimp only [H₁]; omega
    have hH2 : 1 ≤ H₂ := by dsimp only [H₂]; omega
    have hH3 : 1 ≤ H₃ := by dsimp only [H₃]; omega

    obtain ⟨_, hA1'4, hAB1', hBN1', hL1'_nn, hL1'_d, hL1'_rat, hR1'_d, hN1'_ub⟩ :=
      smooth_slot_props hx1 hε hlog_ge1 hN3 hd3 hU3 hAB3
    obtain ⟨_, hA2'4, hAB2', hBN2', hL2'_nn, hL2'_d, hL2'_rat, hR2'_d, hN2'_ub⟩ :=
      smooth_slot_props hx1 hε hlog_ge1 (hN3.trans hN32) hd2 hU2 hAB2
    obtain ⟨_, hA3'4, hAB3', hBN3', hL3'_nn, hL3'_d, hL3'_rat, hR3'_d, hN3'_ub⟩ :=
      smooth_slot_props hx1 hε hlog_ge1 (hN3.trans (hN32.trans hN21)) hd1 hU1 hAB1
    have hL1'_ub : B₁' - A₁' + 4 * Δ₁' ≤ 2 * N₃ :=
      hL1'_d.trans (div_le_self (by linarith only [hN3_pos]) (by exact_mod_cast hd3))
    have hL2'_ub : B₂' - A₂' + 4 * Δ₂' ≤ 2 * N₂ :=
      hL2'_d.trans (div_le_self (by linarith only [hN2_pos]) (by exact_mod_cast hd2))
    have hL3'_ub : B₃' - A₃' + 4 * Δ₃' ≤ 2 * N₁ :=
      hL3'_d.trans (div_le_self (by linarith only [hN1_pos]) (by exact_mod_cast hd1))

    let S_H : ℝ := 8 * y0Param x * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)
    have hSH_ge1 : 1 ≤ S_H := by
      have h1 : (1 : ℝ) ≤ (Real.log x + 1) ^ C_sm := Real.one_le_rpow hlog_ge1 hCsm
      have h2 : (1 : ℝ) ≤ x ^ (ε / 20) := Real.one_le_rpow hx1 (by linarith only [hε])
      dsimp only [S_H]
      have h3 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hy0_ge1 h1) h2
      linarith only [h3]
    have hSH_le : S_H ≤ x ^ (ε / 10) := by
      have h8 : (8 : ℝ) ≤ x ^ (ε / 40) := (show (8 : ℝ) ≤ 2 * C_d1 * 4 + 100 by linarith only [hCd1]).trans
        ((le_max_right _ _).trans hbig1)
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul h8 hy0_r (by linarith only [hy0_ge1]) (Real.rpow_nonneg hx_pos.le _))
        hlsm_r (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)
        (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _)))
        (le_refl (x ^ (ε / 20))) (Real.rpow_nonneg hx_pos.le _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _)) (Real.rpow_nonneg hx_pos.le _))
      refine h1.trans ?_
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
    obtain ⟨hH1_ub, hH1_tail⟩ := smooth_H_props hx1 hε hε_le hCsm hlog_ge1 hQ hR hQR_lo hy0_ge1
      hN3_pos ((hN32.trans hN21).trans hN1) hd3 hd3_le
    obtain ⟨hH2_ub, hH2_tail⟩ := smooth_H_props hx1 hε hε_le hCsm hlog_ge1 hQ hR hQR_lo hy0_ge1
      hN2_pos (hN21.trans hN1) hd2 hd2_le
    obtain ⟨hH3_ub, hH3_tail⟩ := smooth_H_props hx1 hε hε_le hCsm hlog_ge1 hQ hR hQR_lo hy0_ge1
      hN1_pos hN1 hd1 hd1_le

    let B_c_a : ℝ := C_d1 * (4 * x) ^ (ε / 40)
    have hBca_pos : 0 < B_c_a := mul_pos hCd1 (Real.rpow_pos_of_pos (by linarith only [hx_pos]) _)
    have h4x_rpow : (4 * x) ^ (ε / 40) ≤ 2 * x ^ (ε / 40) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx_pos.le]
      have h4 : (4 : ℝ) ^ (ε / 40) ≤ 2 := by
        calc (4 : ℝ) ^ (ε / 40) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε, hε_le])
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le _)
    have hBca_le_2 : B_c_a ≤ 2 * C_d1 * x ^ (ε / 40) := by
      dsimp only [B_c_a]; have := mul_le_mul_of_nonneg_left h4x_rpow hCd1.le; linarith only [this]
    have hBca_le_x : B_c_a ≤ x ^ (ε / 20) := by
      have h2C : 2 * C_d1 ≤ x ^ (ε / 40) :=
        (by linarith only [hCd1] : 2 * C_d1 ≤ 2 * C_d1 * 4 + 100).trans ((le_max_right _ _).trans hbig1)
      have h1 := hBca_le_2.trans (mul_le_mul_of_nonneg_right h2C (Real.rpow_nonneg hx_pos.le _))
      have hadd : x ^ (ε / 40) * x ^ (ε / 40) = x ^ (ε / 20) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      exact h1.trans_eq hadd
    have hQR_le_x : Q * R ≤ x :=
      hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
    have hc_raw_le (q : ℕ) (hq : q ∈ Finset.Icc Q₀ Q₁) : ‖c_raw q‖ ≤ B_c_a := by
      have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
      have hq_le_4x : (q : ℝ) ≤ 4 * x := by
        have hqhi : q ≤ Q₁ := (mem_Icc.mp hq).2
        have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0
        calc (q : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hqhi
          _ ≤ (Q₁ : ℝ) * (q₀ : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hq0_ge1
          _ ≤ 4 * Q * R := hQ1_hi
          _ ≤ 4 * x := by linarith
      have hcard_le : (‖c_raw q‖) ≤ (q.divisors.card : ℝ) := by
        dsimp only [c_raw]
        calc ‖∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2, if q₁ * q₂ = q then c_pair q₁ q₂ else 0‖
            ≤ ∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
                if q₁ * q₂ = q then (1 : ℝ) else 0 := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun q₁ _ => (norm_sum_le _ _).trans (sum_le_sum fun q₂ _ => ?_))
              split_ifs
              · exact hc_pair_le q₁ q₂
              · rw [norm_zero]
          _ = (((Finset.Icc L_q1 U_q1 ×ˢ Finset.Icc L_q2 U_q2).filter (fun p => p.1 * p.2 = q)).card : ℝ) := by
              rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (q.divisors.card : ℝ) := by
              have hinj : Set.InjOn Prod.fst (((Finset.Icc L_q1 U_q1 ×ˢ Finset.Icc L_q2 U_q2).filter (fun p => p.1 * p.2 = q)) : Set (ℕ × ℕ)) := by
                rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha; dsimp only at ha; subst ha
                have e1 := (mem_filter.mp h₁).2; have e2 := (mem_filter.mp h₂).2
                have ha0 : 0 < a₁ := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at e1; omega
                exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 (e1.trans e2.symm))
              have hsub : ((Finset.Icc L_q1 U_q1 ×ˢ Finset.Icc L_q2 U_q2).filter (fun p => p.1 * p.2 = q)).image Prod.fst ⊆ q.divisors := by
                intro d hd; obtain ⟨⟨a₁, b₁⟩, hmem, rfl⟩ := mem_image.mp hd
                exact Nat.mem_divisors.mpr ⟨⟨b₁, (mem_filter.mp hmem).2.symm⟩, by omega⟩
              rw [← card_image_of_injOn hinj]; exact_mod_cast card_le_card hsub
      have hdiv_q : (q.divisors.card : ℝ) ≤ C_d1 * (q : ℝ) ^ (ε / 40) := by
        simpa only [pow_one] using hdiv1 q hq1
      exact hcard_le.trans (hdiv_q.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le_4x (by linarith)) hCd1.le))
    have hα'_le (m' : ℕ) (hm' : m' ∈ M_fin') : ‖α' m'‖ ≤ (Real.log x + 1) ^ D_α := by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hm'
      dsimp only [α']; rw [Nat.mul_div_cancel_left m hd123_pos]; exact hα_lo m hm
    have hMfin'_card : (M_fin'.card : ℝ) ≤ 2 * M := by
      have h1 : M_fin'.card ≤ (dyadicIoc M).card := card_image_le
      have h2 : (dyadicIoc M).card ≤ ⌊2 * M⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))

    let M_max : ℕ := max 1 (d123 * ⌊2 * M⌋₊)
    have hMmax_pos : 1 ≤ M_max := le_max_left _ _
    have hMsub : M_fin' ⊆ Finset.Icc 1 M_max := by
      intro m' hm'
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hm'
      obtain ⟨hmlo, hmhi⟩ := mem_Ioc.mp hm
      exact mem_Icc.mpr ⟨Nat.mul_pos hd123_pos (by omega),
        (Nat.mul_le_mul_left d123 hmhi).trans (le_max_right _ _)⟩
    let Y_d : ℝ := y0Param x ^ 3
    have hYd_ge1 : 1 ≤ Y_d := one_le_pow₀ hy0_ge1
    have hM_ub_d : (M_max : ℝ) ≤ 2 * Y_d * M := by
      have h1 : 1 ≤ 2 * Y_d * M := by nlinarith only [hYd_ge1, hM]
      have hd123_le : (d123 : ℝ) ≤ Y_d := by
        dsimp only [d123, Y_d]; push_cast
        have h12 := mul_le_mul hd1_le hd2_le (Nat.cast_nonneg _) (by linarith)
        have h123 := mul_le_mul h12 hd3_le (Nat.cast_nonneg _) (by positivity)
        refine h123.trans_eq ?_; ring
      have h2 : ((d123 * ⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * Y_d * M := by
        rw [Nat.cast_mul]
        have := mul_le_mul hd123_le (Nat.floor_le (by positivity : 0 ≤ 2 * M)) (Nat.cast_nonneg _) (by positivity)
        linarith
      dsimp only [M_max]; rw [Nat.cast_max, Nat.cast_one]; exact max_le h1 h2

    let K3_pref_uni : ℝ :=
      C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (x ^ (8 : ℕ)) ^ (ε / 100) *
        (Real.log (4 * Q * R) + 1) * (32 * C_comb * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁)
    let M_sup : ℝ :=
      max B_c_a 1 * (Real.log x + 1) ^ D_α * (Q₁ : ℝ) *
        (C_d1 * (4 * Q * R) ^ (ε / 40) * Real.sqrt K3_pref_uni * M * (Q * R) ^ 2 * x ^ (-(15 * ε / 2))) *
        (Real.log (H₁ : ℝ) + 1) * (Real.log (Q₁ : ℝ) + 1) ^ 8
    have hMsup_nn : 0 ≤ M_sup := by
      have hlogH1_nn : 0 ≤ Real.log (H₁ : ℝ) + 1 := by
        linarith only [Real.log_nonneg (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H₁ : ℝ))]
      have hlogQ1_nn : 0 ≤ Real.log (Q₁ : ℝ) + 1 := by
        linarith only [Real.log_nonneg (by exact_mod_cast (hQ0_pos.trans hQ01) : (1 : ℝ) ≤ (Q₁ : ℝ))]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (le_trans zero_le_one (le_max_right B_c_a 1))
        (Real.rpow_nonneg (by linarith only [hlog_ge1]) D_α))
        (Nat.cast_nonneg Q₁))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd1.le
          (Real.rpow_nonneg (by nlinarith only [hQ, hR] : (0 : ℝ) ≤ 4 * Q * R) (ε / 40)))
          (Real.sqrt_nonneg K3_pref_uni)) hM_pos.le) (sq_nonneg (Q * R)))
          (Real.rpow_nonneg hx_pos.le (-(15 * ε / 2)))))
        hlogH1_nn) (pow_nonneg hlogQ1_nn 8)
    have hSup := smooth_pair_fsum_sup (a := a) hε hε_le hc₁ hc₁₂ hCk3 hCd1 hBca_pos hK3_thm hdiv1
      hx16 hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
      hy0_ge1 hy0_r hSH_ge1 hSH_le ((le_max_left _ _).trans hbig1)
      hq0 hQ0_pos hQ01 rfl rfl hQ1_hi hQ1_rat hb1_pos hb2_pos hb1_U hb2_U hLq1_pos hLq2_pos hU1_rat hU2_rat
      hH1 hH2 hH3 hH1_ub hH2_ub hH3_ub hMmax_pos hMsub hM_ub_d hc_pair_le hc_raw_le hc_raw_sq hα'_le

    have hK1_app := hK1 a q₀ Q₀ Q₁ N₁' N₂' N₃' H₁ H₂ H₃ hq0 hq0a hQ0_pos hQ01 hH1 hH2 hH3
      A₁' B₁' Δ₁' A₂' B₂' Δ₂' A₃' B₃' Δ₃'
      hΔ1'_pos hA1'4 hAB1' hBN1' hΔ2'_pos hA2'4 hAB2' hBN2' hΔ3'_pos hA3'4 hAB3' hBN3'
      M_fin' c_raw α' (B_c := B_c_a) (B_α := (Real.log x + 1) ^ D_α) (M_sup := M_sup)
      hBca_pos.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) D_α) hMsup_nn hc_raw_le hα'_le hSup
    have hpart1 := herr_bd x Q R N₁ N₂ N₃ M a q₀ Q₀ Q₁ N₁' N₂' N₃' H₁ H₂ H₃
      (B₁' - A₁' + 4 * Δ₁') (B₂' - A₂' + 4 * Δ₂') (B₃' - A₃' + 4 * Δ₃')
      Δ₁' Δ₂' Δ₃' B_c_a ((Real.log x + 1) ^ D_α) S_H M_fin'
      hx_err' hQ hR hQR_lo hQR_hi hN3 hN32 hN21 hN1 hM hprod_hi
      hq0 hQ0_pos hQ01 hQ0_lo hQ1_hi hMfin'_card hBca_pos.le
      hBca_le_x
      (by positivity) le_rfl hSH_ge1 hSH_le hΔ1'_pos hΔ2'_pos hΔ3'_pos
      hL1'_nn hL1'_ub hL1'_rat hL2'_nn hL2'_ub hL2'_rat hL3'_nn hL3'_ub hL3'_rat
      hN1'_ub hN2'_ub hN3'_ub hH1 hH1_ub hH1_tail hH2 hH2_ub hH2_tail hH3 hH3_ub hH3_tail

    have hpart2 := smooth_pair_main_bound hε hε_le hc₁ hc₂ hCk3 hCd1 hM_sh
      hx16 hQ hR hQR_hi hN3 hN32 hN21 hM hprod_hi hlog_ge1 hy0_ge1 hy0_r hSH_ge1 hSH_le
      hDα_r hlog_x_10 h4x_rpow hBca_le_2 hq0 hq0_pow6 hQ0_pos hQ01 hQ0_lo hQ1_hi
      hd1 hd2 hd3 hH1 hH2 hH3
      hL1'_nn hL1'_ub (by linarith only [hA1'4, hAB1', hΔ1'_pos]) hR1'_d
      hL2'_nn hL2'_ub (by linarith only [hA2'4, hAB2', hΔ2'_pos]) hR2'_d
      hL3'_nn hL3'_ub (by linarith only [hA3'4, hAB3', hΔ3'_pos]) hR3'_d
      hH1_ub hH2_ub hH3_ub hbig2
    exact hK1_app.trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  ·
    rcases not_and_or.mp hnonempty with h1 | h2
    · rw [Finset.Icc_eq_empty h1, sum_empty]; positivity
    · rw [sum_eq_zero fun _ _ => by rw [Finset.Icc_eq_empty h2, sum_empty]]; positivity




end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
