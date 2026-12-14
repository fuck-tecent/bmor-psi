import Conjectures.EmberEdisonNumberTheory.OaiVojtaCentralAlgebraicTransport.Unbounded_LinearForms_Encoding_ConstantJet
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcFiniteObstruction.Unbounded_LinearForms_Encoding_Denominators
import Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding.Transcendence_Exponential_RR_FieldSpanningCost

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

lemma mon_count (ℓ n : ℕ) :
    n ^ ℓ ≤ Fintype.card (Mon (Fin ℓ) (ℓ * n)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos ℓ)
  rw [Mon.card, Fintype.card_fin, ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)

variable {ℓ s : ℕ}

 
lemma of_params {L : Type} [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J)
    (hs : 0 < s) (m : ℕ) (U B : ℝ) :
    let d := Module.finrank ℚ L
    let j := Fintype.card (Mon (Fin ℓ) (s - 1))
    let M := s * (s * m) + s
    let R := (64 : ℝ) * j * (M * U)
    d ≤ Fintype.card (Mon (Fin ℓ) m) →
    1 ≤ U →
    d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U →
    (d : ℝ) * j ≤ exp U →
    1024 * (s : ℝ) ^ 2 * M * R ≤ B →
    Encoded s (ℓ + 1) y J B := by
  intro d j M R hd hU hg hc hB
  have hj : 1 ≤ j := Fintype.card_pos
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨b, hb, σ, idx, hz⟩ := generators L hd
  have hb' i v := (hb i v).trans hg
  obtain ⟨P, Q, hP, hQ, hne, he⟩ :=
    quotient hs (σ := σ) hz hU hb' hc (M := M) le_rfl (R := R) le_rfl y hJ hy
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMU : (M : ℝ) * U ≤ R := by
    dsimp [R]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hj₁])
  have h : M ≤ R ∧ U ≤ R :=
    ⟨(le_mul_of_one_le_right (by positivity) hU).trans hMU,
      (le_mul_of_one_le_left (by positivity) hM₁).trans hMU⟩
  exact encoded_of_quotient hs hM h.1 (fun i v => (hb' i v).trans (by gcongr; exact h.2))
    hP hQ hne he hB

open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost

 
lemma encode (hs : 0 < s) (hℓ : 0 < ℓ) (u : ℝ) (hu : 3 / ℓ ≤ u)
    (k : ℝ) (hk : 100 ≤ k) (hℓk : ℓ ≤ k) (hsk : s ≤ k)
    (hjk : Fintype.card (Mon (Fin ℓ) (s - 1)) ≤ k)
    (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    Encoded s (ℓ + 1) y J (k ^ 100 * cost u L) := by
  let d := Module.finrank ℚ L
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos
  have hj : 1 ≤ j := Fintype.card_pos
  change j ≤ k at hjk
  have he : log (rootDiscr L) = normalizedLogDiscriminant L := by
    simp [normalizedLogDiscriminant, log_rootDiscr]
  have hr := root_one_le L
  have hδ : 0 ≤ normalizedLogDiscriminant L := he ▸ Real.log_nonneg hr

  let X := (d : ℝ) ^ (ℓ : ℝ)⁻¹
  have hX : 1 ≤ X := one_le_rpow hd (by positivity)
  have heq : X ^ ℓ = (d : ℝ) := rpow_inv_natCast_pow (by positivity) hℓ.ne'
  have hcub : X ^ 3 ≤ (d : ℝ) ^ u := by
    unfold X
    rw [← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
    refine rpow_le_rpow_of_exponent_le hd ?_
    simpa [div_eq_mul_inv, mul_comm] using hu

  let m := ℓ * ⌈X⌉₊
  have hk₁ : (1 : ℝ) ≤ k := by linarith only [hk]
  have hk₂ : (2 : ℝ) ≤ k := by linarith only [hk]
  have hX₀ : (0 : ℝ) ≤ X := by linarith only [hX]
  have hceil : (⌈X⌉₊ : ℝ) ≤ 2 * X := by linarith only [(Nat.ceil_lt_add_one hX₀).le, hX]
  have hceil₁ : 1 ≤ ⌈X⌉₊ := by exact_mod_cast hX.trans (Nat.le_ceil X)
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by
    refine ⟨by dsimp [m]; exact Nat.mul_pos hℓ hceil₁, ?_⟩
    calc
      (m : ℝ) = (ℓ : ℝ) * ⌈X⌉₊ := by simp [m]
      _ ≤ k * (2 * X) := mul_le_mul hℓk hceil (by positivity) (by positivity)
      _ ≤ k * (k * X) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk₂ hX₀) (by positivity)
      _ = _ := by ring
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)

  apply of_params y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · dsimp [U]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) hX)
      (by linarith only [hδ])
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hkx : k * X ≤ k ^ 2 * X := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg (show 0 ≤ k by positivity) (sub_nonneg.mpr hk₁)]) hX₀
    have hklog : log k ≤ k := log_le_self (by positivity)
    have hXlog : log X ≤ X := log_le_self hX₀
    have hdlog : log (d : ℝ) ≤ k * X := by
      rw [← heq, log_pow]
      exact mul_le_mul hℓk hXlog (Real.log_nonneg hX) (by positivity)
    have hmlog : log (m : ℝ) ≤ 2 * k + X := by
      refine (log_le_log (by positivity) hm.2).trans ?_
      rw [log_mul (by positivity) (by positivity), log_pow]
      norm_num
      linarith only [hklog, hXlog]
    have hlog64 : log (64 : ℝ) ≤ 64 := log_le_self (by norm_num)
    have hδscale : normalizedLogDiscriminant L ≤ k ^ 4 * X * normalizedLogDiscriminant L :=
      le_mul_of_one_le_left hδ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) hX)
    have hXscale : X ≤ k ^ 2 * X := le_mul_of_one_le_left hX₀ (one_le_pow₀ hk₁)
    have hkXscale : k ≤ k ^ 2 * X :=
      (le_mul_of_one_le_right (show 0 ≤ k by positivity) hX).trans hkx
    have hk4 : 6 * (k ^ 2 * X) ≤ k ^ 4 * X := by
      have hkSq : (6 : ℝ) ≤ k ^ 2 := by nlinarith only [hk, sq_nonneg (k - 100)]
      calc
        _ ≤ k ^ 2 * (k ^ 2 * X) := mul_le_mul_of_nonneg_right hkSq (by positivity)
        _ = _ := by ring
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), he, log_mul (by positivity) (by positivity)]
    dsimp [U]
    linarith only [hdlog, hmlog, hlog64, hδscale, hk, hkx, hXscale, hkXscale, hk4]
  · change (d : ℝ) * j ≤ exp U
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hdlog : log (d : ℝ) ≤ k * X := by
      rw [← heq, log_pow]
      exact mul_le_mul hℓk (log_le_self hX₀) (Real.log_nonneg hX) (by positivity)
    have hjlog : log (j : ℝ) ≤ k := (log_le_self (by positivity)).trans hjk
    have hkX : k ≤ k * X := le_mul_of_one_le_right (by positivity) hX
    have hkPow : 2 * k ≤ k ^ 4 := by
      have h := pow_le_pow_right₀ hk₁ (show 2 ≤ (4 : ℕ) by decide)
      nlinarith only [h, mul_nonneg (show 0 ≤ k by positivity) (show 0 ≤ k - 2 by linarith only [hk₂])]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity)]
    calc
      _ ≤ 2 * k * X := by linarith only [hdlog, hjlog, hkX]
      _ ≤ k ^ 4 * X := mul_le_mul_of_nonneg_right hkPow hX₀
      _ ≤ U := le_mul_of_one_le_right (by positivity) (by linarith only [hδ])
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    have hs₀ : (0 : ℝ) ≤ s := by positivity
    have hM : (M : ℝ) ≤ k ^ 5 * X := by
      have hsmall : k ≤ k ^ 4 * X := by
        refine (le_mul_of_one_le_right (show (0 : ℝ) ≤ k by positivity) hX).trans ?_
        exact mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_right₀ hk₁ (show 1 ≤ (4 : ℕ) by decide)) hX₀
      have hsum : k ^ 4 * X + k ≤ 2 * (k ^ 4 * X) := by linarith only [hsmall]
      calc
        (M : ℝ) = (s : ℝ) * (s * (m : ℝ)) + s := by simp [M]
        _ ≤ k * (k * (k ^ 2 * X)) + k := by gcongr; exact hm.2
        _ = k ^ 4 * X + k := by ring
        _ ≤ k * (k ^ 4 * X) := hsum.trans (mul_le_mul_of_nonneg_right hk₂ (by positivity))
        _ = _ := by ring
    have hcst : (1024 : ℝ) * 64 ≤ k ^ 3 := by
      calc
        (1024 : ℝ) * 64 ≤ 100 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hk _
    have hpow : k ^ 20 ≤ k ^ 100 := pow_le_pow_right₀ hk₁ (by decide)
    have hdisc : 0 ≤ 1 + normalizedLogDiscriminant L := by linarith only [hδ]
    calc
      _ = (1024 * 64) * (s : ℝ) ^ 2 * j * (M : ℝ) * M * U := by ring
      _ ≤ k ^ 3 * k ^ 2 * k * (k ^ 5 * X) * (k ^ 5 * X) * U := by gcongr <;> assumption
      _ = k ^ 20 * (X ^ 3 * (1 + normalizedLogDiscriminant L)) := by dsimp [U]; ring
      _ ≤ _ := by gcongr <;> assumption

 
theorem constantJetBoundForListObstruction : ConstantJetBound := by
  intro s hs u hu
  obtain ⟨ℓ, h⟩ := exists_nat_gt (3 / u)
  have hℓ : 0 < (ℓ : ℝ) := lt_trans (by positivity) h
  have hℓu : 3 / ℓ ≤ u := by
    rw [div_le_iff₀ hℓ, mul_comm, ← div_le_iff₀ hu]
    exact h.le
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  let k := max (max (100 : ℝ) ℓ) (max (s : ℝ) j)
  have hk : 100 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨ℓ + 1, Nat.succ_pos _, k ^ 100, one_le_pow₀ (by linarith only [hk]), ?_⟩
  exact encode (by omega) (by exact_mod_cast hℓ) u hℓu k hk
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
