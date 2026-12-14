import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs

section PartDispMainTerm

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

lemma sum_classCount_mul {q : ℕ} [NeZero q] (I : Finset ℕ) (F : ZMod q → ℂ) :
    (∑ b : ZMod q, classCount I b * F b) = ∑ i ∈ I, F (i : ZMod q) := by
  classical
  simp only [classCount, card_eq_sum_indicators, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i : ZMod q)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma classCount_conj {q : ℕ} (I : Finset ℕ) (b : ZMod q) :
    (starRingEnd ℂ) (classCount I b) = classCount I b := by
  simp [classCount]

lemma classCount_pair {q : ℕ} [NeZero q] (I : Finset ℕ) :
    (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0 := by
  rw [sum_classCount_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [classCount_conj, classCount, card_eq_sum_indicators I (fun n : ℕ => (n : ZMod q) = (i : ZMod q))]
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr ((ZMod.natCast_eq_natCast_iff _ _ _).trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩) rfl rfl

lemma classMain_variance (I : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ)
    (hI : ∀ n ∈ I, Nat.Coprime n q) :
    (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) -
      2 * (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) +
      (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) := by
  classical
  simp_rw [← classPartial_true I hI]
  have hnorm : ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b : ZMod q, classPartial I (L < ·) b * (starRingEnd ℂ) (classPartial I (L < ·) b) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hAP : (∑ b : ZMod q,
      classPartial I (fun _ => True) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  have hPA : (∑ b : ZMod q,
      classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (fun _ => True) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  simp_rw [← classPartial_split I L]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hAP, hPA]
  ring

end
end TwinSwitch.Disp

end PartDispMainTerm

section PartDispZeroThree

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

/-- The common coefficient of the progression variance at the first modulus. -/
def mainFactor (β : ℕ → ℂ) (M R S q : ℕ) : ℂ :=
  ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
    if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0

/-- Apply the common coefficient to the local zero-frequency expression. -/
def commonMain (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) * (mainFactor β M R S q * V q)

/-- The third zero frequency with the literal short-variable diagonal restored. -/
def zero3full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  commonMain β M Q R S (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then 1 else 0)

lemma zero3bulk_eq_commonMain (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3bulk I β M Q R S = commonMain β M Q R S
      (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then 1 else 0) := by
  classical
  unfold zero3bulk bulkSum commonMain
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≠ j ∧ i ≡ j [MOD q] <;> simp [h, mainFactor]

lemma sub_diagonal_count (I : Finset ℕ) (q : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0) -
      (∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then (1 : ℂ) else 0) = (I.card : ℂ) := by
  classical
  simp only [← Finset.sum_sub_distrib]
  have hconst : (I.card : ℂ) = ∑ _i ∈ I, (1 : ℂ) := by simp
  rw [hconst]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Nat.ModEq.refl]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp [hi]

lemma zero3_diagonal (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3full I β M Q R S - zero3bulk I β M Q R S =
      commonMain β M Q R S (fun _ => (I.card : ℂ)) := by
  rw [zero3full, zero3bulk_eq_commonMain]
  unfold commonMain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_sub, ← mul_sub, sub_diagonal_count]

lemma commonMain_linear (β : ℕ → ℂ) (M Q R S : ℕ) (F G H : ℕ → ℂ) :
    commonMain β M Q R S F - 2 * commonMain β M Q R S G + commonMain β M Q R S H =
      commonMain β M Q R S (fun q => F q - 2 * G q + H q) := by
  unfold commonMain
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma norm_commonMain_bump_le (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma norm_mainFactor_le (β : ℕ → ℂ) {M Q R S q : ℕ} {B : ℝ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ ETwo.qWindow Q) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖mainFactor β M R S q‖ ≤ 64 * B^2 * (M : ℝ) / Q := by
  classical
  let T := R*S
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c, hc1, hc2, hc⟩ := bumpHat_zero_real
  have hnorm0 : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hc2
  have hcard : ((bulkT R S).card : ℝ) ≤ 4*T := by
    have hh : (bulkT R S).card ≤ 4*T := by
      apply (Finset.card_filter_le _ _).trans
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hterm (t : ℕ) (ht : t ∈ bulkT R S) (u : ℕ) (hu : u ∈ bulkT R S) :
      ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ ≤
        4 * B^2 * (M : ℝ) / ((Q : ℝ)*T^2) := by
    by_cases hcop : t.Coprime u
    · have htT : (T : ℝ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have huT : (T : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have htpos : (0 : ℝ) < t := hTr.trans_le htT
      have hupos : (0 : ℝ) < u := hTr.trans_le huT
      simp only [ite_eq_left hcop, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
      calc _ ≤ B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) := by
            apply mul_le_mul
            · rw [pow_two]; exact mul_le_mul (hβ t ht) (hβ u hu) (norm_nonneg _) hB
            · exact mul_le_mul_of_nonneg_left hnorm0 (by positivity)
            · positivity
            · positivity
        _ ≤ _ := by
          have hl : (Q : ℝ)*T^2 ≤ 2*((q : ℝ)*t*u) := by
            calc (Q : ℝ)*T^2 = (Q : ℝ)*(T*T) := by ring
              _ ≤ (2*(q : ℝ))*((t : ℝ)*u) := mul_le_mul hqlo
                (mul_le_mul htT huT hTr.le htpos.le) (by positivity) (by positivity)
              _ = _ := by ring
          rw [le_div_iff₀ (by positivity : 0 < (Q : ℝ)*T^2)]
          rw [show B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) * ((Q : ℝ)*T^2) =
            (2*B^2*(M : ℝ)/((q : ℝ)*t*u))*((Q : ℝ)*T^2) by ring]
          apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
          field_simp [hqpos.ne',htpos.ne',hupos.ne']
          ring
    · simp [hcop]
      positivity
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _t ∈ bulkT R S, ∑ _u ∈ bulkT R S, 4*B^2*(M : ℝ)/((Q : ℝ)*T^2) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu => hterm t ht u hu
    _ = ((bulkT R S).card : ℝ)^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by simp; ring
    _ ≤ (4*(T : ℝ))^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by gcongr
    _ = _ := by field_simp [hQr.ne',hTr.ne']; ring

lemma norm_commonMain_le (β : ℕ → ℂ) {M Q R S : ℕ} {B : ℝ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖commonMain β M Q R S V‖ ≤
      (64 * B^2 * (M : ℝ) / Q) * ∑ q ∈ ETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hleft := norm_mainFactor_le β hQ hT hq hB hβ (M := M)
  have hinner : ‖mainFactor β M R S q‖ * ‖V q‖ ≤
      (64*B^2*(M : ℝ)/Q)*‖V q‖ := mul_le_mul_of_nonneg_right hleft (norm_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hinner

end
end TwinSwitch.Disp

end PartDispZeroThree
