import Conjectures.Erdos.ProgressionsPort.G0098
import Conjectures.Erdos.ProgressionsPort.G0100

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.IntegerWindowFactor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem integerIntervalBox_card_real {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i ≤ hi i) :
    ((Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i))).card : ℝ) =
      ∏ i, ((hi i - lo i : ℤ) : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact_mod_cast Int.card_Ico_of_le (lo i) (hi i) (hlen i)

theorem integerIntervalBox_window_factor_le {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i)
    (S : I → ℝ) (hS : ∀ i, 0 ≤ S i) {K : ℝ}
    (hside : ∀ i, S i ≤ K * ((hi i - lo i : ℤ) : ℝ)) :
    (3 : ℝ) ^ Fintype.card I * (∏ i, S i) /
      (Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i))).card ≤
        (3 * K) ^ Fintype.card I := by
  rw [integerIntervalBox_card_real lo hi (fun i => (hlen i).le)]
  have hlenR (i : I) : (0 : ℝ) < ((hi i - lo i : ℤ) : ℝ) := by
    exact_mod_cast sub_pos.mpr (hlen i)
  calc
    _ = ∏ i, 3 * (S i / ((hi i - lo i : ℤ) : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_div_distrib]
      ring
    _ ≤ ∏ _i : I, 3 * K := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (by norm_num) (div_nonneg (hS i) (hlenR i).le))
      (fun i _ => mul_le_mul_of_nonneg_left ((div_le_iff₀ (hlenR i)).mpr (hside i)) (by norm_num))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem translated_box_window_factor_le {I : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (hN : ∀ i, 0 < N i)
    (S : I → ℝ) (hS : ∀ i, 0 ≤ S i) {K : ℝ}
    (hside : ∀ i, S i ≤ K * (N i : ℝ)) :
    (3 : ℝ) ^ Fintype.card I * (∏ i, S i) / (translatedIntegerBox lo N).card ≤
      (3 * K) ^ Fintype.card I := by
  simp only [translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod]
  have hNR (i : I) : (0 : ℝ) < N i := by exact_mod_cast hN i
  calc
    _ = ∏ i, 3 * (S i / (N i : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_div_distrib]
      ring
    _ ≤ ∏ _i : I, 3 * K := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (by norm_num) (div_nonneg (hS i) (hNR i).le))
      (fun i _ => mul_le_mul_of_nonneg_left ((div_le_iff₀ (hNR i)).mpr (hside i)) (by norm_num))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmallWeightedPhysicalReplacement
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def weightedReplacementTolerance (F E epsilon : ℝ) : ℝ :=
  replacementAccuracy (F ^ 2 * (1 + E)) (epsilon ^ 2)

theorem weightedReplacementTolerance_pos {F E epsilon : ℝ}
    (hE : 0 ≤ E) (heps : 0 < epsilon) :
    0 < weightedReplacementTolerance F E epsilon :=
  (replacementAccuracy_spec (mul_nonneg (sq_nonneg F) (by linarith)) (sq_pos_of_pos heps)).1

theorem weightedReplacementTolerance_bound {F E epsilon beta : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (heps : 0 < epsilon) (hbeta : 0 ≤ beta)
    (hsmall : beta ≤ weightedReplacementTolerance F E epsilon) :
    F * Real.sqrt (E * beta + weightedReplacementTolerance F E epsilon) ≤ epsilon := by
  have htol := weightedReplacementTolerance_pos (F := F) hE heps
  have hcost := (replacementAccuracy_spec
    (mul_nonneg (sq_nonneg F) (by linarith : 0 ≤ 1 + E)) (sq_pos_of_pos heps)).2.2
  change F ^ 2 * (1 + E) * weightedReplacementTolerance F E epsilon ≤ epsilon ^ 2 at hcost
  have harg : 0 ≤ E * beta + weightedReplacementTolerance F E epsilon := by positivity
  have hsquare : (F * Real.sqrt (E * beta + weightedReplacementTolerance F E epsilon)) ^ 2 ≤
      epsilon ^ 2 := by
    calc
      _ = F ^ 2 * (E * beta + weightedReplacementTolerance F E epsilon) := by
        rw [mul_pow, Real.sq_sqrt harg]
      _ ≤ F ^ 2 * (E * weightedReplacementTolerance F E epsilon +
          weightedReplacementTolerance F E epsilon) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsmall hE) le_rfl) (sq_nonneg F)
      _ = F ^ 2 * (1 + E) * weightedReplacementTolerance F E epsilon := by ring
      _ ≤ epsilon ^ 2 := hcost
  exact (sq_le_sq₀ (mul_nonneg hF (Real.sqrt_nonneg _)) heps.le).mp hsquare

theorem cutoff_weighted_replacement_bound (d R : ℕ) {F E epsilon C M : ℝ}
    (hd : 2 ≤ d) (hF : 0 ≤ F) (hE : 0 ≤ E) (hC : 0 ≤ C) (heps : 0 < epsilon)
    (hscale : integerBoxPairScale d C (weightedReplacementTolerance F E epsilon) ≤ M)
    (hR : (R : ℝ) ≤ C * M) :
    F * Real.sqrt (E * integerBoxBadPairBudget d
      (integerBoxGcdCutoff d C (weightedReplacementTolerance F E epsilon)) R
      ⌊integerBoxNearRatio d (weightedReplacementTolerance F E epsilon) * M⌋₊ M +
      weightedReplacementTolerance F E epsilon) ≤ epsilon := by
  have htol := weightedReplacementTolerance_pos (F := F) hE heps
  have hM : 0 ≤ M := by
    have h : (integerBoxGcdCutoff d C (weightedReplacementTolerance F E epsilon) : ℝ) ≤ M :=
      (le_max_left _ _).trans hscale
    exact (Nat.cast_nonneg _).trans h
  exact weightedReplacementTolerance_bound hF hE heps
    (integerBoxBadPairBudget_nonneg _ _ _ _ hM)
    (integerBoxBadPairBudget_of_cutoffs d R hd hC htol hscale hR)

end Erdos3

end

section

namespace Erdos3

theorem weightedReplacementTolerance_inverse_le_exp {F E epsilon P : ℝ}
    (hF0 : 0 ≤ F) (hE0 : 0 ≤ E) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hF : F ≤ Real.exp P) (hE : E ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (weightedReplacementTolerance F E epsilon)⁻¹ ≤ Real.exp (6 * P + 6) := by
  have hcoef : F ^ 2 * (1 + E) ≤ Real.exp (3 * P + 2) := by
    calc
      _ ≤ (Real.exp P) ^ 2 * Real.exp (P + 1) :=
        mul_le_mul (pow_le_pow_left₀ hF0 hF 2) (one_add_le_exp_succ hP hE)
          (by linarith) (by positivity)
      _ = Real.exp (3 * P + 1) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have heps2 : (epsilon ^ 2)⁻¹ ≤ Real.exp (3 * P + 2) := by
    calc
      _ = (epsilon⁻¹) ^ 2 := by rw [inv_pow]
      _ ≤ (Real.exp P) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr heps0.le) heps 2
      _ = Real.exp (2 * P) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (2 * (3 * P + 2) + 2) :=
      replacementAccuracy_inverse_le_exp (by positivity) (sq_pos_of_pos heps0)
        (by linarith) hcoef heps2
    _ = _ := by congr 1; ring

theorem replacementWindowFactor_le_exp (m : ℕ) {K P : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ Real.exp P) :
    (3 * K) ^ m ≤ Real.exp ((m : ℝ) * (P + 3)) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hbase : 3 * K ≤ Real.exp (P + 3) := by
    calc
      _ ≤ Real.exp 3 * Real.exp P := mul_le_mul h3 hK hK0 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 3 * K) hbase m

theorem replacementSampledEnergy_le_exp (n : ℕ) {A P : ℝ}
    (hA0 : 0 ≤ A) (hA : A ≤ Real.exp P) :
    (2 : ℝ) ^ (n + 1) * A ^ n ≤ Real.exp ((n : ℝ) * P + 2 * (n + 1)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ (Real.exp 2) ^ (n + 1) * (Real.exp P) ^ n :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 _) (pow_le_pow_left₀ hA0 hA _)
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring

noncomputable def physicalReplacementInputLog (m n : ℕ) (P : ℝ) : ℝ :=
  (m : ℝ) * (P + 3) + n * P + 2 * (n + 1) + P + 1

theorem physicalReplacementInputLog_nonneg (m n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ physicalReplacementInputLog m n P := by
  unfold physicalReplacementInputLog
  positivity

theorem physicalReplacementTolerance_inverse_le_exp (m n : ℕ) {K A epsilon P : ℝ}
    (hK0 : 0 ≤ K) (hA0 : 0 ≤ A) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hK : K ≤ Real.exp P) (hA : A ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (weightedReplacementTolerance ((3 * K) ^ m) ((2 : ℝ) ^ (n + 1) * A ^ n) epsilon)⁻¹ ≤
      Real.exp (6 * physicalReplacementInputLog m n P + 6) := by
  apply weightedReplacementTolerance_inverse_le_exp (by positivity) (by positivity) heps0
    (physicalReplacementInputLog_nonneg m n hP)
  · apply (replacementWindowFactor_le_exp m hK0 hK).trans
    apply Real.exp_le_exp.mpr
    unfold physicalReplacementInputLog
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hP]
  · apply (replacementSampledEnergy_le_exp n hA0 hA).trans
    apply Real.exp_le_exp.mpr
    unfold physicalReplacementInputLog
    nlinarith [mul_nonneg (Nat.cast_nonneg m (α := ℝ)) (by linarith : 0 ≤ P + 3)]
  · apply heps.trans
    apply Real.exp_le_exp.mpr
    unfold physicalReplacementInputLog
    nlinarith [mul_nonneg (Nat.cast_nonneg m (α := ℝ)) (by linarith : 0 ≤ P + 3),
      mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hP]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalized_physical_residual_sum_energy {I : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (Q degree : ℕ) (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (modLog dimLog accLog eta : ℝ) (hmodLog : 0 ≤ modLog) (heta : eta ≤ 1)
    (hacc : Real.exp (-accLog) ≤ eta) (hQlog : (Q : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    (∑ x ∈ translatedIntegerBox lo N, physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f x ^ 2) ≤
      (1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2) * (translatedIntegerBox lo N).card := by
  let P := normalizedBoxPartitions N H ρ hlarge hwhole
  let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
  have hstep := normalizedBoxPartitions_step N H ρ hlarge hwhole
  have hN (i : I) : 0 < N i := by
    have h : (0 : ℝ) < N i := by linarith [hlarge i, hwhole i]
    exact_mod_cast h
  have hlo : lo ∈ translatedIntegerBox lo N := (mem_translatedIntegerBox lo N lo).mpr
    (fun i => ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hN i)⟩)
  let : Nonempty (translatedIntegerBox lo N) := ⟨⟨lo, hlo⟩⟩
  have hc (c : ∀ i, (P i).Label) := physicalBoxResidual_control_of_lengths lo N P hstep hpos
    (boundedPrimePower Q) (boundedPrimePower_pairwise Q) degree f hf modLog dimLog accLog eta hmodLog heta hacc
    (fun j => (Nat.cast_le.mpr (boundedPrimePower_le Q j)).trans hQlog) hdim
    (fun i c => (hlength i).trans (normalizedBoxPartitions_lengths N H ρ hlarge hwhole i c).1) c
  have h := physicalBoxResidual_energy lo N P hstep hpos (boundedPrimePower Q) degree f eta hc
  rw [FiniteProbabilityWeights.uniform_mean, Fintype.expect_eq_sum_div_card, Fintype.card_coe,
    Finset.sum_coe_sort (translatedIntegerBox lo N)
      (fun x => physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f x ^ 2)] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨lo, hlo⟩))).mp h

end Erdos3

end

section

namespace Erdos3

noncomputable def physicalMeanAccuracyLog {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ A : ℝ) (degree : ℕ) (epsilon : ℝ) : ℝ :=
  -Real.log (physicalPairMeanAccuracy n k Q C κ A degree epsilon)

theorem physicalMeanAccuracyLog_spec {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) (degree : ℕ) {A epsilon : ℝ}
    (hA : 0 ≤ A) (heps : 0 < epsilon) :
    0 ≤ physicalMeanAccuracyLog n k Q C κ A degree epsilon ∧
      Real.exp (-physicalMeanAccuracyLog n k Q C κ A degree epsilon) =
        physicalPairMeanAccuracy n k Q C κ A degree epsilon := by
  have h := physicalPairMeanAccuracy_spec n k Q C κ degree hA heps
  constructor
  · have hl := Real.log_le_log h.1 h.2.1
    rw [Real.log_one] at hl
    exact neg_nonneg.mpr hl
  · simp only [physicalMeanAccuracyLog, neg_neg, Real.exp_log h.1]

noncomputable def physicalReplacementScaleThreshold {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ A epsilon : ℝ) (degree : ℕ) (modLog dimLog : ℝ) : ℝ :=
  replacementScaleThreshold C (physicalPairPointAccuracy n k Q C κ A epsilon)
    (physicalPairGridAccuracy n k C κ A epsilon)
    (Real.exp (modLog * (2 * degree : ℕ) + physicalMeanAccuracyLog n k Q C κ A degree epsilon + dimLog + 1))
    Q 2 (8 * probabilityProfileLipschitz)

theorem physicalReplacementScaleThreshold_conditions {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) (degree : ℕ) (modLog dimLog : ℝ)
    {A epsilon L H : ℝ} {N e : ℕ} (hC : 0 ≤ C) (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hL : 1 ≤ L) (he : 2 ≤ e)
    (hscale : physicalReplacementScaleThreshold n k Q C κ A epsilon degree modLog dimLog * L ^ e ≤ H)
    (hupper : H ≤ 2 * (N : ℝ)) :
    let delta := physicalPairPointAccuracy n k Q C κ A epsilon
    let rho := physicalPairGridAccuracy n k C κ A epsilon
    let accLog := physicalMeanAccuracyLog n k Q C κ A degree epsilon
    0 < H ∧ 2 * C * L ^ 2 / H ≤ delta ∧ 4 ≤ rho * H ∧
      Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ rho * H / 4 ∧
      (Q : ℝ) ≤ N ∧ 8 * (probabilityProfileLipschitz : ℝ) ≤ H / L ∧ rho * H ≤ 2 * N := by
  have hd := physicalPairPointAccuracy_spec n k Q C κ hA heps
  have hr := physicalPairGridAccuracy_spec n k C κ hA heps
  exact replacementScaleThreshold_conditions hC hd.1 hr.1 (Real.exp_nonneg _) (Nat.cast_nonneg Q)
    (by norm_num) (by positivity) hL he hscale hupper (by nlinarith [hr.2.1])

theorem smoothPairCoefficientScale_large {I J : Type*} (H : I → ℝ) {L U : ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hH : ∀ i, U ≤ H i / L) :
    ∀ z : Option J × I, U ≤ smoothPairCoefficientScale (H z.2) L z.1 := by
  rintro ⟨j, i⟩
  cases j with
  | none =>
      exact (le_mul_of_one_le_right hU hL).trans ((le_div_iff₀ (zero_lt_one.trans_le hL)).mp (hH i))
  | some j => exact hH i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem weighted_physical_replacement {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D r : ℕ) (anchor parLo parHi : J → ℤ)
    (hpar : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (hgap : κ * L ≤ (D : ℝ) * (r + 1 : ℕ))
    (hmesh : ∀ i, 2 * C * L ^ 2 / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k0}) * smoothPairRowLipschitz k0 * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) (hside : ∀ i, (Q : ℝ) ≤ (N i : ℝ))
    (degree : ℕ) (f : (I → ℤ) → ℝ)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (eta ρ modLog dimLog accLog : ℝ) (hρ : 0 ≤ ρ) (heta : eta ≤ 1)
    (hmodLog : 0 ≤ modLog) (hacc : Real.exp (-accLog) ≤ eta)
    (hQlog : (Q : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4)
    (hQdegree : Q ≤ 2 ^ degree)
    (B R : ℕ) (hBQ : D * B ≤ Q) (hB : 0 < B) (hparamDim : 2 ≤ Fintype.card J)
    (parMin : ℝ) (hparMin : 0 < parMin)
    (hparSide : ∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ))
    (hparWidth : ∀ j, parHi j - parLo j ≤ (R : ℤ))
    (hscale : ∀ z : Option J × I, 8 * (probabilityProfileLipschitz : ℝ) ≤
      smoothPairCoefficientScale (H z.2) L z.1)
    (W : Finset (Option J × I → ℤ))
    (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2)
    (v : (Option J × I → ℤ) → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    |𝔼 z ∈ W, v z * (𝔼 t : (∀ j, Finset.Ico (parLo j) (parHi j)),
      physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
        (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z))| ≤
      ((3 : ℝ) ^ Fintype.card (Option J × I) *
        (∏ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1) / W.card) *
      Real.sqrt (((∏ i, 2 / H i) * ((1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2) *
        (translatedIntegerBox lo N).card)) * integerBoxBadPairBudget (Fintype.card J) B R r parMin +
        physicalResidualPairBudget lo N H k0 Q C κ δ degree eta ρ) := by
  let P := normalizedBoxPartitions N H ρ hlarge hwhole
  let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
  let e : (I → ℤ) → ℝ := physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
  have heta0 : 0 ≤ eta := (Real.exp_pos _).le.trans hacc
  have hepsilon := physicalResidualPairBudget_nonneg lo N H k0 Q C κ δ degree eta ρ hδ heta0 hρ
  have henergy := normalized_physical_residual_sum_energy lo N H ρ hlarge hwhole Q degree f hf
    modLog dimLog accLog eta hmodLog heta hacc hQlog hdim hlength
  have hmass := affine_parameter_bad_pair_probability parLo parHi hpar D Q B R r anchor hBQ hB hparamDim
    hparMin hparSide hparWidth
  have hgood (tu : (∀ j, Finset.Ico (parLo j) (parHi j)) × (∀ j, Finset.Ico (parLo j) (parHi j)))
      (htu : ¬ affineParameterBadPair D Q r anchor (fun j => (tu.1 j).val) (fun j => (tu.2 j).val)) :=
    retained_physical_residual_correlation k0 D r anchor parLo parHi tu.1 tu.2 H Q hH hL hC hκ hδ hδ1
      hleft hright hgap htu hmesh hsmall origin hZ lo N hside degree f f hf hf eta ρ modLog dimLog accLog
      hρ heta hmodLog hacc hQlog hdim hlarge hwhole hlength hQdegree
  have h := smooth_window_weighted_sampled_error (fun z => (origin z : ℝ))
    (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
    (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ hscale W hW
    (integerBoxUniformWeights parLo parHi hpar) (fun t j => anchor j + (D : ℤ) * (t j).val)
    (translatedIntegerBox lo N) e (physicalBoxResidual_zero_off lo N P hpos (boundedPrimePower Q) degree f)
    (by positivity : 0 ≤ 1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2) hepsilon henergy
    (fun tu => affineParameterBadPair D Q r anchor (fun j => (tu.1 j).val) (fun j => (tu.2 j).val)) hmass hgood v hv
  simpa only [integerBoxUniformWeights_mean, smoothPairCoefficientScale] using h

end Erdos3

end

section

namespace Erdos3

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem physicalMeanAccuracyLog_le (n degree : ℕ) (k : J) (Q : ℕ)
    {C κ A epsilon P : ℝ} (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hA0 : 0 ≤ A) (heps0 : 0 < epsilon) (hQ : (Q : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (heps : epsilon⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    physicalMeanAccuracyLog n k Q C κ A degree epsilon ≤ 2 * physicalPairMeanLog n degree P + 2 := by
  have hi := physicalPairMeanAccuracy_inverse_le_exp n degree k Q hP hC0 hκ0 hA0 heps0 hQ hC hκ hA heps hpow
  have hp := (physicalPairMeanAccuracy_spec n k Q C κ degree hA0 heps0).1
  have hl := Real.log_le_log (inv_pos.mpr hp) hi
  simpa only [physicalMeanAccuracyLog, Real.log_inv, Real.log_exp] using hl

noncomputable def physicalReplacementThresholdLog (n d degree : ℕ) (P : ℝ) : ℝ :=
  2 * physicalPairCoefficientLog n d P + 2 * physicalPairMeanLog n degree P +
    (2 * degree + 2) * P + 20

theorem physicalReplacementThresholdLog_bounds (n d degree : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ physicalReplacementThresholdLog n d degree P ∧
    P + 8 ≤ physicalReplacementThresholdLog n d degree P ∧
    2 * physicalPairCoefficientLog n d P + 2 ≤ physicalReplacementThresholdLog n d degree P ∧
    2 * physicalPairMeanLog n degree P + 2 + (2 * degree + 1) * P + 1 ≤
      physicalReplacementThresholdLog n d degree P := by
  have hc := (physicalPairCoefficientLog_bounds n d hP).1
  have hm := (physicalPairMeanLog_bounds n degree hP).1
  have hdegree : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
  have hprod := mul_nonneg hdegree hP
  unfold physicalReplacementThresholdLog
  constructor
  · positivity
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem physicalReplacementScaleThreshold_le_exp (n degree : ℕ) (k : J) (Q : ℕ)
    {C κ A epsilon P : ℝ} (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hA0 : 0 ≤ A) (heps0 : 0 < epsilon)
    (hn : (n : ℝ) ≤ Real.exp P) (hQ : (Q : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (heps : epsilon⁻¹ ≤ Real.exp P) (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    physicalReplacementScaleThreshold n k Q C κ A epsilon degree P P ≤
      Real.exp (2 * physicalReplacementThresholdLog n (Fintype.card {j : J // j ≠ k}) degree P + 16) := by
  let d := Fintype.card {j : J // j ≠ k}
  have hb := physicalReplacementThresholdLog_bounds n d degree hP
  have hPR : P ≤ physicalReplacementThresholdLog n d degree P := by linarith [hb.2.1]
  have hexp := Real.exp_le_exp.mpr hPR
  have hpointgrid := physicalPairPointGridAccuracy_inverse_le_exp n k Q hP hC0 hκ0 hA0 heps0
    hn hQ hC hκ hA heps hcard hrow hpow
  have hmean := physicalMeanAccuracyLog_le n degree k Q hP hC0 hκ0 hA0 heps0 hQ hC hκ hA heps hpow
  have hd := (physicalPairPointAccuracy_spec n k Q C κ hA0 heps0).1
  have hr := (physicalPairGridAccuracy_spec n k C κ hA0 heps0).1
  unfold physicalReplacementScaleThreshold
  apply replacementScaleThreshold_le_exp hC0 hd hr (Nat.cast_nonneg Q) hb.1
  · exact hC.trans hexp
  · exact hpointgrid.1.trans (Real.exp_le_exp.mpr hb.2.2.1)
  · exact hpointgrid.2.trans (Real.exp_le_exp.mpr hb.2.2.1)
  · apply Real.exp_le_exp.mpr
    push_cast
    have hlast := hb.2.2.2
    nlinarith
  · exact hQ.trans hexp
  · have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr (by linarith [hb.2.1]))
  · have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    calc
      _ ≤ Real.exp 8 * Real.exp P := mul_le_mul h8 hprofile (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (P + 8) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hb.2.1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem allocated_weighted_physical_replacement {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D r : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L C κ A epsilon : ℝ} (Q : ℕ)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (hgap : κ * L ≤ (D : ℝ) * (r + 1 : ℕ))
    (origin : Option J × I → ℤ) (lo : I → ℤ) (N : I → ℕ)
    (degree exponent : ℕ) (hexponent : 2 ≤ exponent)
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (modLog dimLog : ℝ) (hmodLog : 0 ≤ modLog)
    (hQlog : (Q : ℝ) ≤ Real.exp modLog) (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hupper : ∀ i, H i ≤ 2 * (N i : ℝ)) (hratio : ∀ i, (N i : ℝ) ≤ A * H i)
    (hsize : ∀ i, physicalReplacementScaleThreshold (Fintype.card I) k0 Q C κ A epsilon degree modLog dimLog *
      L ^ exponent ≤ H i)
    (hQdegree : Q ≤ 2 ^ degree)
    (B R : ℕ) (hBQ : D * B ≤ Q) (hB : 0 < B) (hparamDim : 2 ≤ Fintype.card J)
    (parMin : ℝ) (hparMin : 0 < parMin)
    (hparSide : ∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ))
    (hparWidth : ∀ j, parHi j - parLo j ≤ (R : ℤ))
    (W : Finset (Option J × I → ℤ))
    (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2)
    (v : (Option J × I → ℤ) → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    let rho := physicalPairGridAccuracy (Fintype.card I) k0 C κ A epsilon
    let sc := fun i => physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree modLog dimLog
      (zero_le_one.trans hC) hA heps hL hexponent (hsize i) (hupper i)
    let hlarge := fun i => (sc i).2.2.1
    let hwhole := fun i => (sc i).2.2.2.2.2.2
    let P := normalizedBoxPartitions N H rho hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H rho hlarge hwhole
    |𝔼 z ∈ W, v z * (𝔼 t : (∀ j, Finset.Ico (parLo j) (parHi j)),
      physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
        (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z))| ≤
      ((3 : ℝ) ^ Fintype.card (Option J × I) *
        (∏ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1) / W.card) *
      Real.sqrt ((2 : ℝ) ^ (Fintype.card I + 1) * A ^ Fintype.card I *
        integerBoxBadPairBudget (Fintype.card J) B R r parMin + epsilon) := by
  let delta := physicalPairPointAccuracy (Fintype.card I) k0 Q C κ A epsilon
  let rho := physicalPairGridAccuracy (Fintype.card I) k0 C κ A epsilon
  let eta := physicalPairMeanAccuracy (Fintype.card I) k0 Q C κ A degree epsilon
  let accLog := physicalMeanAccuracyLog (Fintype.card I) k0 Q C κ A degree epsilon
  have sc (i : I) := physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree modLog dimLog
    (zero_le_one.trans hC) hA heps hL hexponent (hsize i) (hupper i)
  have hH (i : I) : 0 < H i := (sc i).1
  have hlarge (i : I) : 4 ≤ rho * H i := (sc i).2.2.1
  have hwhole (i : I) : rho * H i ≤ 2 * N i := (sc i).2.2.2.2.2.2
  let P := normalizedBoxPartitions N H rho hlarge hwhole
  let hpos := normalizedBoxPartitions_positive N H rho hlarge hwhole
  have hd := physicalPairPointAccuracy_spec (Fintype.card I) k0 Q C κ hA heps
  have hr := physicalPairGridAccuracy_spec (Fintype.card I) k0 C κ hA heps
  have he := physicalPairMeanAccuracy_spec (Fintype.card I) k0 Q C κ degree hA heps
  have halog := physicalMeanAccuracyLog_spec (Fintype.card I) k0 Q C κ degree hA heps
  have hscale := smoothPairCoefficientScale_large (J := J) H hL
    (show 0 ≤ 8 * (probabilityProfileLipschitz : ℝ) by positivity) (fun i => (sc i).2.2.2.2.2.1)
  have hZ := shiftedSmoothProductMass_pos_of_large_scales (fun z => (origin z : ℝ))
    (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1) hscale
  have h := weighted_physical_replacement k0 D r anchor parLo parHi hpar H Q hH hL hC hκ hd.1.le hd.2.1
    hleft hright hgap (fun i => (sc i).2.1) hd.2.2.2 origin hZ lo N (fun i => (sc i).2.2.2.2.1)
    degree f hf eta rho modLog dimLog accLog hr.1.le he.2.1 hmodLog halog.2.le hQlog hdim hlarge hwhole
    (fun i => (sc i).2.2.2.1) hQdegree B R hBQ hB hparamDim parMin hparMin hparSide hparWidth hscale W hW v hv
  have hp := physicalResidualPairBudget_of_accuracies lo N H hH k0 Q C κ degree hA heps hratio
  have heta : 0 ≤ eta := he.1.le
  have hcap0 := residueTruncationCap_nonneg (BoundedPrime Q) degree heta
  have hcap := residueTruncationCap_le_envelope (BoundedPrime Q) degree he.2.1
  have hE : 1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2 ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcap0 hcap 2) heta
    have henergy := he.2.2.1
    change eta * residualCapEnvelope (BoundedPrime Q) degree ^ 2 ≤ 1 at henergy
    linarith
  have hvol := translated_box_volume_ratio_le lo N H hH hratio
  have henergy : (∏ i, 2 / H i) * ((1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2) *
      (translatedIntegerBox lo N).card) ≤ (2 : ℝ) ^ (Fintype.card I + 1) * A ^ Fintype.card I := by
    calc
      _ = ((2 : ℝ) ^ Fintype.card I * ((translatedIntegerBox lo N).card / ∏ i, H i)) *
          (1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
        ring
      _ ≤ ((2 : ℝ) ^ Fintype.card I * A ^ Fintype.card I) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvol (by positivity)) hE (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hbad : 0 ≤ integerBoxBadPairBudget (Fintype.card J) B R r parMin := by
    unfold integerBoxBadPairBudget
    positivity
  have hfactor : 0 ≤ (3 : ℝ) ^ Fintype.card (Option J × I) *
      (∏ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1) / W.card := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg (fun z _ => (smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1).le)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hfactor
  apply Real.sqrt_le_sqrt
  exact add_le_add (mul_le_mul_of_nonneg_right henergy hbad) hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem small_weighted_physical_replacement {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L C A epsilon K c Cwidth : ℝ}
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hK : 0 ≤ K) (hc : 0 < c) (hCwidth : 0 ≤ Cwidth) (hD : 0 < D)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (origin : Option J × I → ℤ) (lo : I → ℤ) (N : I → ℕ)
    (degree exponent : ℕ) (hexponent : 2 ≤ exponent)
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (modLog dimLog : ℝ) (hmodLog : 0 ≤ modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hupper : ∀ i, H i ≤ 2 * (N i : ℝ)) (hratio : ∀ i, (N i : ℝ) ≤ A * H i)
    (R : ℕ) (parMin : ℝ) (hparMin : 0 < parMin) (hparamDim : 2 ≤ Fintype.card J)
    (hparSide : ∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ))
    (hparWidth : ∀ j, parHi j - parLo j ≤ (R : ℤ))
    (hwidthRatio : (R : ℝ) ≤ Cwidth * parMin) (hrelative : c * L ≤ parMin)
    (winLo winHi : Option J × I → ℤ) (hwin : ∀ i, winLo i < winHi i)
    (hwinScale : ∀ i, smoothPairCoefficientScale (H i.2) L i.1 ≤
      K * ((winHi i - winLo i : ℤ) : ℝ))
    (v : (Option J × I → ℤ) → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    let F := (3 * K) ^ Fintype.card (Option J × I)
    let E := (2 : ℝ) ^ (Fintype.card I + 1) * A ^ Fintype.card I
    let tol := weightedReplacementTolerance F E epsilon
    let B := integerBoxGcdCutoff (Fintype.card J) Cwidth tol
    let Q := D * B
    let κ := integerBoxRetainedGap (Fintype.card J) D c tol
    ∀ (hparamScale : integerBoxPairScale (Fintype.card J) Cwidth tol ≤ parMin)
      (hQlog : (Q : ℝ) ≤ Real.exp modLog)
      (hsize : ∀ i, physicalReplacementScaleThreshold (Fintype.card I) k0 Q C κ A tol degree modLog dimLog *
        L ^ exponent ≤ H i)
      (hQdegree : Q ≤ 2 ^ degree),
    let W := Fintype.piFinset (fun i => Finset.Ico (winLo i) (winHi i))
    ∀ (hW : ∀ z ∈ W, ∀ i, |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2),
    let rho := physicalPairGridAccuracy (Fintype.card I) k0 C κ A tol
    let sc := fun i => physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree modLog dimLog
      (zero_le_one.trans hC) hA (weightedReplacementTolerance_pos (by positivity) heps)
      hL hexponent (hsize i) (hupper i)
    let hlarge := fun i => (sc i).2.2.1
    let hwhole := fun i => (sc i).2.2.2.2.2.2
    let P := normalizedBoxPartitions N H rho hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H rho hlarge hwhole
    |𝔼 z ∈ W, v z * (𝔼 t : (∀ j, Finset.Ico (parLo j) (parHi j)),
      physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f
        (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z))| ≤ epsilon := by
  intro F E tol B Q κ hparamScale hQlog hsize hQdegree W hW
  let r := ⌊integerBoxNearRatio (Fintype.card J) tol * parMin⌋₊
  have hF : 0 ≤ F := by positivity
  have hE : 0 ≤ E := by positivity
  have htol : 0 < tol := weightedReplacementTolerance_pos hE heps
  have hgap := integerBoxRetainedGap_spec (Fintype.card J) D hD hc htol hrelative
  have hB := (integerBoxGcdCutoff_spec (Fintype.card J) (C := Cwidth) htol).1
  have h := allocated_weighted_physical_replacement k0 D r anchor parLo parHi hpar H Q
    hL hC hgap.1 hA htol hleft hright hgap.2 origin lo N degree exponent hexponent f hf
    modLog dimLog hmodLog hQlog hdim hupper hratio hsize hQdegree B R le_rfl hB hparamDim
    parMin hparMin hparSide hparWidth W hW v hv
  have hH (i : I) : 0 < H i :=
    (physicalReplacementScaleThreshold_conditions (Fintype.card I) k0 Q C κ degree modLog dimLog
      (zero_le_one.trans hC) hA htol hL hexponent (hsize i) (hupper i)).1
  have hfactor := integerIntervalBox_window_factor_le winLo winHi hwin
    (fun i : Option J × I => smoothPairCoefficientScale (H i.2) L i.1)
    (fun i => (smoothPairCoefficientScale_pos (hH i.2) (zero_lt_one.trans_le hL) i.1).le) hwinScale
  have hfinal := cutoff_weighted_replacement_bound (Fintype.card J) R hparamDim hF hE hCwidth heps
    hparamScale hwidthRatio
  exact h.trans ((mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg _)).trans hfinal)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelPrincipalFiberSliceLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G D : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (LG : G → ℕ) (L : PrincipalTupleIndex B h → ℕ)

def kernelZeroTupleFromSumIntegerBox
    (z : integerBox (Sum.elim LG L)) : ∀ g, IntegerScalarCubeBox Empty (LG g) :=
  fun g _ => ⟨z.val (Sum.inl g), Finset.mem_Ico.mpr
    ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans
      ((mem_integerBox (Sum.elim LG L) z.val).mp z.property (Sum.inl g)).1,
      ((mem_integerBox (Sum.elim LG L) z.val).mp z.property (Sum.inl g)).2⟩⟩

def principalZeroTupleFromSumIntegerBox
    (z : integerBox (Sum.elim LG L)) : PrincipalIntegerTuples B h Empty L :=
  fun j _ => ⟨z.val (Sum.inr j), Finset.mem_Ico.mpr
    ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans
      ((mem_integerBox (Sum.elim LG L) z.val).mp z.property (Sum.inr j)).1,
      ((mem_integerBox (Sum.elim LG L) z.val).mp z.property (Sum.inr j)).2⟩⟩

namespace ResidueBoxSlice

variable {B h LG L}
variable {keep : G ⊕ PrincipalTupleIndex B h → Prop} [DecidablePred keep] {q : ℕ}
variable (S : ResidueBoxSlice (fun k : {k // keep k} => Sum.elim LG L k.val) q)
variable (hlen : ∀ k, 0 < S.length k) (fixed : {k // ¬keep k} → ℤ)
variable (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < ((Sum.elim LG L k.val : ℕ) : ℤ))
variable (hkernel : ∀ g, keep (Sum.inl g))

omit [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] [DecidablePred keep] in
theorem fiberKernelProgression_contained (g : G) :
    integerProgressionSupport (S.start ⟨Sum.inl g, hkernel g⟩ : ℤ) (q : ℤ)
        (S.length ⟨Sum.inl g, hkernel g⟩) ⊆ Finset.Ico (0 : ℤ) (LG g : ℤ) := by
  apply integerProgressionSupport_subset_of_fin
  intro t
  constructor
  · positivity
  · exact_mod_cast S.inside ⟨Sum.inl g, hkernel g⟩ t.val t.isLt

include hlen hfixed in
theorem fiberPrincipalParameter_inside (j : PrincipalTupleIndex B h)
    (t : Fin (S.fiberParameterLength (Sum.inr j))) :
    0 ≤ S.fiberParameterStart fixed (Sum.inr j) +
      (fiberParameterStride (keep := keep) (q := q) (Sum.inr j) : ℤ) * t.val ∧
      S.fiberParameterStart fixed (Sum.inr j) +
        (fiberParameterStride (keep := keep) (q := q) (Sum.inr j) : ℤ) * t.val < L j :=
  S.fiberParameter_inside hlen fixed hfixed (Sum.inr j) t

private theorem zeroScalarFinPoint_cube (H : ℕ) (t : Fin H) :
    IntegerScalarCube H (fun i => (zeroScalarFinPoint H t i : ℤ)) := by
  intro row
  have he : row = ∅ := Subsingleton.elim _ _
  simpa only [he, integerScalarCubeValue, Finset.sum_empty, add_zero, zeroScalarFinPoint]
    using And.intro (Int.natCast_nonneg t.val) (show (t.val : ℤ) < H by exact_mod_cast t.isLt)

theorem fiberSliceLaw_kernel_principal_box_complexMean
    (test : integerBox (Sum.elim LG L) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean test =
      𝔼 g : (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)),
        𝔼 p : (∀ j, Fin (S.fiberParameterLength (Sum.inr j))),
          test (S.fiberAffinePointInBox fixed hfixed
            (Sum.rec ((S.fiberKernelParameterEquiv hkernel).symm g) p)) := by
  rw [fiberSliceLaw_affine_sum_complexMean]
  apply Fintype.expect_equiv (S.fiberKernelParameterEquiv hkernel)
  intro g
  rw [Equiv.symm_apply_apply]

theorem fiberSliceLaw_kernel_principal_source_complexMean
    (hLG : ∀ g, 0 < LG g)
    (φ : (∀ g, IntegerScalarCubeBox Empty (LG g)) → PrincipalIntegerTuples B h Empty L → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun z =>
      φ (kernelZeroTupleFromSumIntegerBox B h LG L z)
        (principalZeroTupleFromSumIntegerBox B h LG L z)) =
      (FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty
        (S.length ⟨Sum.inl g, hkernel g⟩) (hlen ⟨Sum.inl g, hkernel g⟩))).complexMean (fun x =>
        (principalAffineIntervalLaw B h L
          (fun j => S.fiberParameterLength (Sum.inr j))
          (fun j => fiberParameterStride (keep := keep) (q := q) (Sum.inr j))
          (fun j => S.fiberParameterStart fixed (Sum.inr j))
          (S.fiberPrincipalParameter_inside hlen fixed hfixed)
          (fun j => S.fiberParameterLength_pos hlen (Sum.inr j))).complexMean (fun y =>
            φ (fun g => containedProgressionCubeMap Empty (LG g)
              (S.length ⟨Sum.inl g, hkernel g⟩) q (S.start ⟨Sum.inl g, hkernel g⟩)
              (hLG g) (S.fiberKernelProgression_contained hkernel g) (x g)) y)) := by
  rw [S.fiberSliceLaw_kernel_principal_box_complexMean hlen fixed hfixed hkernel,
    integerScalarCubeWeights_pi_fin_complexMean]
  apply Finset.expect_congr rfl
  intro g _
  rw [principalAffineIntervalLaw_complexMean]
  apply Finset.expect_congr rfl
  intro p _
  congr 1
  · funext i a
    apply Subtype.ext
    cases a with
    | none =>
      rw [containedProgressionCubeMap_value Empty _ _ _ _ _ _ _ (zeroScalarFinPoint_cube _ _)]
      simp only [kernelZeroTupleFromSumIntegerBox, fiberAffinePointInBox,
        fiberAffineIntegerPoint, fiberParameterStart, fiberParameterStride,
        dite_eq_left (hkernel i), ite_eq_left (hkernel i), fiberKernelParameterEquiv,
        Equiv.coe_fn_symm_mk, zeroScalarFinPoint, ite_true]
    | some a => exact isEmptyElim a

end ResidueBoxSlice
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedMeshLengths
noncomputable section
namespace OAI

section

namespace Erdos3

theorem normalizedMesh_scale_lower {delta scale inverseLog lengthLog : ℝ}
    (hdelta : 0 < delta) (hinv : delta⁻¹ ≤ Real.exp inverseLog)
    (hscale : 4 * Real.exp (inverseLog + lengthLog) ≤ scale) :
    Real.exp lengthLog ≤ delta * scale / 4 := by
  have hinv' := mul_le_mul_of_nonneg_left hinv hdelta.le
  rw [mul_inv_cancel₀ hdelta.ne'] at hinv'
  have hprod := mul_le_mul_of_nonneg_right hinv' (by positivity : 0 ≤ 4 * Real.exp lengthLog)
  have hsize := mul_le_mul_of_nonneg_left hscale hdelta.le
  rw [Real.exp_add] at hsize
  nlinarith

theorem normalizedMesh_scale_large {delta scale inverseLog lengthLog : ℝ}
    (hdelta : 0 < delta) (hinv : delta⁻¹ ≤ Real.exp inverseLog)
    (hlength : 0 ≤ lengthLog) (hscale : 4 * Real.exp (inverseLog + lengthLog) ≤ scale) :
    4 ≤ delta * scale := by
  have h := normalizedMesh_scale_lower hdelta hinv hscale
  have hone := Real.one_le_exp_iff.mpr hlength
  linarith

theorem normalizedBoxPartitions_exp_lengths {I : Type*}
    (N : I → ℕ) (scale : I → ℝ) (delta inverseLog lengthLog : ℝ)
    (hdelta : 0 < delta) (hinv : delta⁻¹ ≤ Real.exp inverseLog)
    (hscale : ∀ i, 4 * Real.exp (inverseLog + lengthLog) ≤ scale i)
    (hlarge : ∀ i, 4 ≤ delta * scale i) (hwhole : ∀ i, delta * scale i ≤ 2 * (N i : ℝ))
    (i : I) (c : (normalizedBoxPartitions N scale delta hlarge hwhole i).Label) :
    Real.exp lengthLog ≤ ((normalizedBoxPartitions N scale delta hlarge hwhole i).length c : ℝ) :=
  (normalizedMesh_scale_lower hdelta hinv (hscale i)).trans
    (normalizedBoxPartitions_lengths N scale delta hlarge hwhole i c).1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueStableBoxCongruence
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMean_congr_on_box {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f g : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateMean f lo N M a q I x = residuePrimeCoordinateMean g lo N M a q I x := by
  classical
  unfold residuePrimeCoordinateMean
  apply Finset.expect_congr rfl
  intro z _
  apply hfg
  apply (mem_translatedIntegerBox lo N _).mpr
  intro j
  exact Finset.mem_Ico.mp (Finset.mem_filter.mp (z.val j).property).1

theorem ResiduePrimeCoordinateStable.congr_on_box {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {f g : (σ → ℤ) → ℂ} {lo : σ → ℤ} {N : σ → ℕ} {M : ℕ} {a : σ → ℤ} {q : ι → ℕ}
    {r : ℕ} {δ : ℝ} {I : Finset ι} {x : ∀ i, σ → ZMod (q i)}
    (h : ResiduePrimeCoordinateStable f lo N M a q r δ I x)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z) :
    ResiduePrimeCoordinateStable g lo N M a q r δ I x := by
  intro J hIJ hJ y hxy hnonempty
  rw [← residuePrimeCoordinateMean_congr_on_box f g lo N M a q hfg I x,
    ← residuePrimeCoordinateMean_congr_on_box f g lo N M a q hfg (I ∪ J) y]
  exact h J hIJ hJ y hxy hnonempty

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CountedSlicePrimeStability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

universe u v w

theorem exists_residue_prime_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ), 0 < M → (M : ℝ) ≤ Real.exp p →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (N j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  classical
  obtain ⟨E₀, _, hstability⟩ := exists_coprime_residue_physical_stability.{u, v, w} s
  let P : Polynomial ℕ := 3 * Polynomial.X + 1 +
    (Polynomial.X + 3 * Polynomial.X ^ 2 + 2) ^ E₀
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N M a hM hmodulus hlarge
  let q : ι → ℕ := fun i => prime i ^ power i
  let K := mandatory ∪ periodPrimeCoordinates prime M
  let cap := p + 3 * p ^ 2
  let depth : ℕ := ⌈(cap + 2) ^ E₀⌉₊
  let Good := fun I x => mandatory ⊆ I ∧ ResiduePrimeCoordinateStable T.eval lo N M a q r δ I x
  have hp0 : 0 ≤ p := by linarith
  have hcap : p ≤ cap := by dsimp only [cap]; nlinarith [sq_nonneg p]
  have hcap0 : 0 ≤ cap := hp0.trans hcap
  have hpower : 3 * p + 1 + (cap + 2) ^ E₀ ≤ (p + 2) ^ E := by
    simpa [P, cap, Polynomial.eval₂_pow] using hpoly p hp0
  have hK := initialResiduePrimeMask_bounds prime power hprime hinj M hM p hp0 hmodulus hprimeBound mandatory hmandatory
  have hKcard : (K.card : ℝ) ≤ 3 * p := hK.1
  have hQ : ((M.lcm (∏ i ∈ K, q i) : ℕ) : ℝ) ≤ Real.exp cap := hK.2
  have hQpos : 0 < M.lcm (∏ i ∈ K, q i) := by
    apply Nat.pos_of_ne_zero
    apply Nat.lcm_ne_zero hM.ne'
    exact (Finset.prod_pos (fun i _ => pow_pos (hprime i).pos (power i))).ne'
  have hside : ∀ j, Real.exp ((cap + 2) ^ E₀) ≤ (N j : ℝ) := by
    intro j
    apply le_trans _ (hlarge j)
    apply Real.exp_le_exp.mpr
    linarith
  have hbranches : ∀ base : ∀ i, σ → ZMod (q i), ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (q i)),
      CoordinateDecisionTree.Valid Good K base tree depth := by
    intro base
    by_cases hnonempty : Nonempty (ResiduePrimeCoordinateCell lo N M a q K base)
    · obtain ⟨u⟩ := hnonempty
      obtain ⟨tree, d', hd', htree⟩ := hstability D cap δ (hp.trans hcap) (hσ.trans hcap) hδ
        (hδinv.trans (Real.exp_le_exp.mpr hcap)) T hpositive (hcomplexity.mono hcap)
        (fun i : {i // i ∉ K} => prime i.val) (fun i => power i.val)
        (fun i => hprime i.val) (fun i j hij => Subtype.ext (hinj hij))
        (fun i => (hprimeBound i.val).trans (Real.exp_le_exp.mpr hcap))
        ∅ r (by simpa only [Finset.card_empty, Nat.cast_zero] using hcap0) (hr.trans hcap)
        lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val) hQpos hQ
        (fun i => initialResidueCombined_coprime prime power hprime hinj M K
          Finset.subset_union_right i.val i.property) hside
      have hsub := htree.map (fun _ _ h => h.2)
      have hlift := hsub.liftOutside K base (fun S x hx =>
        (show Good (K ∪ S.image Subtype.val) (CoordinateDecisionTree.outsideAssignment K base x) from
          ⟨Finset.subset_union_left.trans Finset.subset_union_left,
            hx.lift_outside T.eval lo N M a q
              (selectedPrimePowers_pairwise_coprime prime power hprime hinj) K base u r δ S x⟩))
      have hroot : CoordinateDecisionTree.Valid Good K
          (CoordinateDecisionTree.outsideAssignment K base (fun _ _ => 0)) (tree.liftOutside K) d' := by
        simpa only [Finset.image_empty, Finset.union_empty] using hlift
      have hroot' := hroot.congr_assignment (fun I x y hxy hx =>
        (show Good I y from ⟨hx.1, hx.2.congr_assignment hxy⟩)) base (by
          intro i hi
          simp only [CoordinateDecisionTree.outsideAssignment, hi, dite_true])
      have hdepth : d' ≤ depth := by
        exact_mod_cast hd'.trans (Nat.le_ceil ((cap + 2) ^ E₀))
      exact ⟨tree.liftOutside K, hroot'.mono hdepth⟩
    · exact ⟨.leaf, .leaf ⟨Finset.subset_union_left,
        residuePrimeCoordinateStable_of_empty T.eval lo N M a q r δ K base hnonempty⟩⟩
  obtain ⟨tree, htree⟩ := CoordinateDecisionTree.exists_query_batch Good K depth ∅ (fun _ _ => 0)
    (by simp) (fun base _ => by simpa only [Finset.empty_union] using hbranches base)
  refine ⟨tree, K.card + depth, ?_, htree⟩
  have hceil : (depth : ℝ) ≤ (cap + 2) ^ E₀ + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ (cap + 2) ^ E₀ by positivity)).le
  rw [Nat.cast_add]
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_prescribed_slice_prime_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ), 0 < M → (M : ℝ) ≤ Real.exp p →
    (∀ j, Real.exp (-p) * (H j : ℝ) ≤ (N j : ℝ)) →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E₀, _, hstability⟩ := exists_residue_prime_stability.{u, v, w} s
  let P : Polynomial ℕ := Polynomial.X + (Polynomial.X + 2) ^ E₀
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hmodulus hwidth hlarge
  have hp0 : 0 ≤ p := by linarith
  have hpower : p + (p + 2) ^ E₀ ≤ (p + 2) ^ E := by
    simpa [P, Polynomial.eval₂_pow] using hpoly p hp0
  have hside : ∀ j, Real.exp ((p + 2) ^ E₀) ≤ (N j : ℝ) := by
    intro j
    have hparent := (Real.exp_le_exp.mpr hpower).trans (hlarge j)
    calc
      Real.exp ((p + 2) ^ E₀) = Real.exp (-p) * Real.exp (p + (p + 2) ^ E₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-p) * (H j : ℝ) := mul_le_mul_of_nonneg_left hparent (Real.exp_pos _).le
      _ ≤ (N j : ℝ) := hwidth j
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N M a hM hmodulus hside
  exact ⟨tree, depth, hdepth.trans (by linarith), htree⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_counted_slice_prime_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ), 0 < M → (∀ j, N j ≤ H j) →
    (∀ j, Real.exp (-p) * (H j : ℝ) ≤
      (residueIndexLength (lo j) (lo j + N j) M (a j) : ℝ)) →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  classical
  obtain ⟨E₀, _, hstability⟩ := exists_prescribed_slice_prime_stability.{u, v, w} s
  let P : Polynomial ℕ := (Polynomial.X + 4) ^ E₀ + Polynomial.X + 2
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hNH hcount hlarge
  have hp0 : 0 ≤ p := by linarith
  have hpower : (p + 4) ^ E₀ + p + 2 ≤ (p + 2) ^ E := by
    simpa [P, Polynomial.eval₂_pow] using hpoly p hp0
  have hnonneg : 0 ≤ (p + 4) ^ E₀ := by positivity
  rcases isEmpty_or_nonempty σ with hempty | hnonempty
  · let := hempty
    obtain ⟨tree, htree⟩ := exists_residue_stable_tree_of_isEmpty T.eval lo N M a
      (fun i => prime i ^ power i) r δ hδ.le mandatory
    exact ⟨tree, mandatory.card, hmandatory.trans (by linarith), htree⟩
  · let := hnonempty
    have hcost := fun j => residue_slice_counting_cost (lo j) (a j) (H j) (N j) M p hM (hNH j)
      ((Real.exp_le_exp.mpr (show p + 2 ≤ (p + 2) ^ E by linarith)).trans (hlarge j)) (hcount j)
    have hmodulus : (M : ℝ) ≤ Real.exp (p + 2) := (hcost (Classical.choice hnonempty)).1
    have hpinc : p ≤ p + 2 := by linarith
    have hwidth : ∀ j, Real.exp (-(p + 2)) * (H j : ℝ) ≤ (N j : ℝ) := by
      intro j
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Nat.cast_nonneg (H j))).trans (hcost j).2
    have hsize : ∀ j, Real.exp ((p + 2 + 2) ^ E₀) ≤ (H j : ℝ) := by
      intro j
      apply le_trans _ (hlarge j)
      apply Real.exp_le_exp.mpr
      have heq : p + 2 + 2 = p + 4 := by ring
      rw [heq]
      linarith
    obtain ⟨tree, depth, hdepth, htree⟩ := hstability D (p + 2) δ (hp.trans hpinc)
      (hσ.trans hpinc) hδ (hδinv.trans (Real.exp_le_exp.mpr hpinc))
      T hpositive (hcomplexity.mono hpinc) prime power hprime hinj
      (fun i => (hprimeBound i).trans (Real.exp_le_exp.mpr hpinc))
      mandatory r (hmandatory.trans hpinc) (hr.trans hpinc) H N lo a M hM hmodulus hwidth hsize
    refine ⟨tree, depth, ?_, htree⟩
    have heq : p + 2 + 2 = p + 4 := by ring
    rw [heq] at hdepth
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteRetainedCellMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

theorem residuePhysicalTruncation_cap (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (a : I → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) eta b) (x : I → ℤ) :
    |residuePhysicalTruncation lo N M a hne q b f x| ≤ residueTruncationCap ι b eta := by
  let := hne
  let p := FiniteProbabilityWeights.uniform
    (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a)
  let F := fun z : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a =>
    primeCoordinateObservation q (fun i => (z i).val)
  let w := fun z : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a => f (fun i => (z i).val)
  have hw (z) : 0 ≤ w z ∧ w z ≤ 1 := by
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro i
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1
  have hcap (S : Finset ι) (hS : S ∈ lowDegreeCoordinateSets ι b) :
      |productANOVA (primeCoordinateReference (σ := I) q) S
        (residuePrimeCoordinateDensity lo N M a hne q f) (primeCoordinateObservation q x)| ≤
      (2 : ℝ) ^ b * (1 + eta) := by
    have h := observedProductDensity_component_cap (primeCoordinateReference (σ := I) q) p F
      (primeCoordinateReference_weight_pos q) w zero_le_one heta hw hclose S
      ((mem_lowDegreeCoordinateSets ι b S).mp hS) (primeCoordinateObservation q x)
    simpa only [mul_one, residuePrimeCoordinateDensity, p, F, w] using h
  unfold residuePhysicalTruncation productANOVATruncation
  calc
    _ ≤ ∑ S ∈ lowDegreeCoordinateSets ι b,
        |productANOVA (primeCoordinateReference (σ := I) q) S
          (residuePrimeCoordinateDensity lo N M a hne q f) (primeCoordinateObservation q x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ lowDegreeCoordinateSets ι b, (2 : ℝ) ^ b * (1 + eta) :=
      Finset.sum_le_sum hcap
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, residueTruncationCap]; ring

theorem physicalBoxTruncation_cap (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (b : ℕ) (f : (I → ℤ) → ℝ) (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hclose : ∀ c : (∀ i, (P i).Label), ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c)
        q (fun _ => 1)) eta b) (x : I → ℤ) :
    |physicalBoxTruncation lo N P hpos q b f x| ≤ residueTruncationCap ι b eta := by
  by_cases hx : x ∈ translatedIntegerBox lo N
  · simp only [physicalBoxTruncation, dite_eq_left hx]
    apply residuePhysicalTruncation_cap _ _ _ _ _ q b f _ heta
      (hclose (physicalBoxCell lo N P ⟨x, hx⟩)) x
    intro z hz
    exact hf z (physicalBoxCell_subset lo N P hstep hpos _ hz)
  · simp only [physicalBoxTruncation, dite_eq_right hx, abs_zero]
    unfold residueTruncationCap
    positivity

theorem weighted_event_discard_error {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (bad : X → Prop) (v g : X → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) {C beta : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x, bad x → |g x| ≤ C) (hbad : p.eventProbability bad ≤ beta) :
    |p.mean (fun x => v x * g x) - p.mean (fun x => if bad x then 0 else v x * g x)| ≤ C * beta := by
  have heq : p.mean (fun x => v x * g x) - p.mean (fun x => if bad x then 0 else v x * g x) =
      p.mean (fun x => if bad x then v x * g x else 0) := by
    rw [← p.mean_sub]
    congr 1
    funext x
    split_ifs <;> simp
  rw [heq]
  apply (p.abs_mean_le_mean_abs _).trans
  calc
    _ ≤ p.mean (fun x => C * (if bad x then 1 else 0)) := by
      apply p.mean_mono
      intro x
      by_cases hx : bad x
      · simp only [ite_eq_left hx, abs_mul, abs_of_nonneg (hv x).1, mul_one]
        exact (mul_le_mul (hv x).2 (hg x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
      · simp only [ite_eq_right hx, abs_zero, mul_zero]
        rfl
    _ = C * p.eventProbability bad := p.mean_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbad hC

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem finite_mean_le_of_retained_cells {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FiniteProbabilityWeights X) (cell : X → A) (bad : X → Prop) (f : X → ℝ)
    (hsat : ∀ x y, cell x = cell y → (bad x ↔ bad y))
    {R C beta : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbad : p.eventProbability bad ≤ beta) (hcap : ∀ x, bad x → |f x| ≤ C)
    (hcell : ∀ x, ¬ bad x → finiteCellMean p cell f (cell x) ≤
      R * (finiteCellWeights p cell).weight (cell x)) :
    p.mean f ≤ R + C * beta := by
  let kept := fun x => if bad x then 0 else f x
  have hlocal (a : A) : finiteCellMean p cell kept a ≤ R * (finiteCellWeights p cell).weight a := by
    by_cases ha : ∃ x, cell x = a ∧ ¬ bad x
    · obtain ⟨x, hxa, hx⟩ := ha
      have he : finiteCellMean p cell kept a = finiteCellMean p cell f a := by
        unfold finiteCellMean
        congr 1
        funext y
        by_cases hy : cell y = a
        · have hn : ¬ bad y := fun h => hx ((hsat y x (hy.trans hxa.symm)).mp h)
          simp only [kept, ite_eq_left hy, ite_eq_right hn]
        · simp only [ite_eq_right hy]
      rw [he, ← hxa]
      exact hcell x hx
    · have he : finiteCellMean p cell kept a = 0 := by
        unfold finiteCellMean
        have hp (x : X) : (if cell x = a then kept x else 0) = 0 := by
          by_cases hx : cell x = a
          · have hb : bad x := by by_contra hn; exact ha ⟨x, hx, hn⟩
            simp only [kept, ite_eq_left hx, ite_eq_left hb]
          · exact ite_eq_right hx
        simp only [hp, p.mean_const]
      rw [he]
      exact mul_nonneg hR ((finiteCellWeights p cell).nonneg a)
  have hk : p.mean kept ≤ R := by
    rw [← finiteCellMean_sum p cell kept]
    calc
      _ ≤ ∑ a, R * (finiteCellWeights p cell).weight a := Finset.sum_le_sum (fun a _ => hlocal a)
      _ = R := by rw [← Finset.mul_sum, (finiteCellWeights p cell).total, mul_one]
  have he := weighted_event_discard_error p bad (fun _ => 1) f (fun _ => ⟨zero_le_one, le_rfl⟩)
    hC hcap hbad
  simp only [one_mul] at he
  have hu := (abs_le.mp he).2
  change p.mean f - p.mean kept ≤ C * beta at hu
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalZeroExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem physical_truncation_restore_difference
    {X I ι : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    (p : FiniteProbabilityWeights X) (location : X → I → ℤ) (w : X → ℝ)
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (b : ℕ) (h g : (I → ℤ) → ℝ)
    (hh : ∀ x ∉ translatedIntegerBox lo N, h x = 0)
    (hg : ∀ x ∉ translatedIntegerBox lo N, g x = 0)
    {r epsilon R : ℝ} (hr : 0 ≤ r)
    (heh : |p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b h (location x))| ≤ epsilon)
    (heg : |p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b g (location x))| ≤ epsilon)
    (hlow : p.mean (fun x => w x *
      (physicalBoxTruncation lo N P hpos q b h (location x) -
        r * physicalBoxTruncation lo N P hpos q b g (location x))) ≤ R) :
    p.mean (fun x => w x * (h (location x) - r * g (location x))) ≤ R + (1 + r) * epsilon := by
  have hid : p.mean (fun x => w x * (h (location x) - r * g (location x))) =
      p.mean (fun x => w x * (physicalBoxTruncation lo N P hpos q b h (location x) -
        r * physicalBoxTruncation lo N P hpos q b g (location x))) +
      p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b h (location x)) -
      r * p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b g (location x)) := by
    rw [← p.mean_add, ← p.mean_const_mul, ← p.mean_sub]
    congr 1
    funext x
    rw [physicalBoxResidual_eq_sub lo N P hpos q b h hh,
      physicalBoxResidual_eq_sub lo N P hpos q b g hg]
    ring
  rw [hid]
  have hhup := (abs_le.mp heh).2
  have hglow := mul_le_mul_of_nonneg_left (abs_le.mp heg).1 hr
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped Classical

variable {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

theorem physicalBoxTruncation_congr_on_box
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f g : (I → ℤ) → ℝ)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z) :
    physicalBoxTruncation lo N P hpos q b f = physicalBoxTruncation lo N P hpos q b g := by
  funext x
  unfold physicalBoxTruncation
  split_ifs with hx
  · exact congrFun (residuePhysicalTruncation_congr_on_box _ _ _ _ _ q b f g
      (fun z hz => hfg z (physicalBoxCell_subset lo N P hstep hpos _ hz))) x
  · rfl

theorem physicalBoxResidual_congr_on_box
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f g : (I → ℤ) → ℝ)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z) :
    physicalBoxResidual lo N P hpos q b f = physicalBoxResidual lo N P hpos q b g := by
  funext x
  unfold physicalBoxResidual
  rw [physicalBoxTruncation_congr_on_box lo N P hstep hpos q b f g hfg]
  split_ifs with hx
  · rw [hfg x hx]
  · rfl

theorem physicalBoxTruncation_zeroExtend
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ) :
    physicalBoxTruncation lo N P hpos q b (realZeroExtendFinset (translatedIntegerBox lo N) f) =
      physicalBoxTruncation lo N P hpos q b f :=
  physicalBoxTruncation_congr_on_box lo N P hstep hpos q b _ f
    (fun _ hx => realZeroExtendFinset_on _ f hx)

theorem physicalBoxResidual_zeroExtend
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ) :
    physicalBoxResidual lo N P hpos q b (realZeroExtendFinset (translatedIntegerBox lo N) f) =
      physicalBoxResidual lo N P hpos q b f :=
  physicalBoxResidual_congr_on_box lo N P hstep hpos q b _ f
    (fun _ hx => realZeroExtendFinset_on _ f hx)

theorem physical_zero_extension_restore_difference
    {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (location : X → I → ℤ) (w : X → ℝ)
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (h g : (I → ℤ) → ℝ)
    {r epsilon R : ℝ} (hr : 0 ≤ r)
    (heh : |p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b h (location x))| ≤ epsilon)
    (heg : |p.mean (fun x => w x * physicalBoxResidual lo N P hpos q b g (location x))| ≤ epsilon)
    (hlow : p.mean (fun x => w x *
      (physicalBoxTruncation lo N P hpos q b h (location x) -
        r * physicalBoxTruncation lo N P hpos q b g (location x))) ≤ R) :
    p.mean (fun x => w x *
      (realZeroExtendFinset (translatedIntegerBox lo N) h (location x) -
        r * realZeroExtendFinset (translatedIntegerBox lo N) g (location x))) ≤ R + (1 + r) * epsilon := by
  apply physical_truncation_restore_difference p location w lo N P hpos q b _ _
    (fun _ hx => realZeroExtendFinset_off _ h hx)
    (fun _ hx => realZeroExtendFinset_off _ g hx) hr
  · simpa only [physicalBoxResidual_zeroExtend lo N P hstep hpos q b h] using heh
  · simpa only [physicalBoxResidual_zeroExtend lo N P hstep hpos q b g] using heg
  · simpa only [physicalBoxTruncation_zeroExtend lo N P hstep hpos q b h,
      physicalBoxTruncation_zeroExtend lo N P hstep hpos q b g] using hlow

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalCellLogCost
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*}

theorem physicalBoxCell_subbox (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (c : ∀ i, (P i).Label) :
    PhysicalSubbox lo N (fun i => intervalCellLower (lo i) (P i) (c i)) (fun i => (P i).length (c i)) := by
  intro i
  have hend : ((P i).start (c i) : ℤ) + (P i).length (c i) ≤ N i := by
    exact_mod_cast (P i).end_le_of_step_one (hstep i) (c i) (hpos i (c i))
  have hstart : (0 : ℤ) ≤ (P i).start (c i) := Int.natCast_nonneg _
  dsimp only [intervalCellLower]
  constructor <;> omega

theorem physicalBoxCell_log_cost (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (c : ∀ i, (P i).Label) (budget : ℝ)
    (hwidth : ∀ i, Real.exp (-budget) * (N i : ℝ) ≤ ((P i).length (c i) : ℝ)) :
    ResidueSliceLogCostLE N (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) budget := by
  intro i
  simpa only [Nat.cast_one, residueIndexLength_one_zero] using hwidth i

theorem normalized_physical_cell_log_cost (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ)
    (rho A budget : ℝ) (hH : ∀ i, 0 ≤ H i)
    (hlarge : ∀ i, 4 ≤ rho * H i) (hwhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    (hratio : ∀ i, (N i : ℝ) ≤ A * H i) (hpay : 4 * A * Real.exp (-budget) ≤ rho)
    (c : ∀ i, (normalizedBoxPartitions N H rho hlarge hwhole i).Label) :
    ResidueSliceLogCostLE N
      (fun i => intervalCellLower (lo i) (normalizedBoxPartitions N H rho hlarge hwhole i) (c i))
      (fun i => (normalizedBoxPartitions N H rho hlarge hwhole i).length (c i)) 1 (fun _ => 0) budget := by
  apply physicalBoxCell_log_cost
  intro i
  have hc := (normalizedBoxPartitions_lengths N H rho hlarge hwhole i (c i)).1
  have hp := mul_le_mul_of_nonneg_right hpay (hH i)
  have hn := mul_le_mul_of_nonneg_left (hratio i) (Real.exp_nonneg (-budget))
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ConcreteAffineMeshBoundary
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def integerBoxMeshPoint (lo hi : I → ℤ) (z : ∀ i, Finset.Ico (lo i) (hi i)) :
    translatedIntegerBox lo (fun i => (hi i - lo i).toNat) := by
  refine ⟨fun i => (z i : ℤ), (mem_translatedIntegerBox _ _ _).mpr ?_⟩
  intro i
  have h := Finset.mem_Ico.mp (z i).property
  constructor
  · exact h.1
  · omega

noncomputable def integerBoxMesh (lo hi : I → ℤ)
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (z : ∀ i, Finset.Ico (lo i) (hi i)) : ∀ i, (P i).Label :=
  physicalBoxCell lo (fun i => (hi i - lo i).toNat) P (integerBoxMeshPoint lo hi z)

theorem integerBoxMesh_distance (lo hi : I → ℤ)
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1)
    (z w : ∀ i, Finset.Ico (lo i) (hi i))
    (hsame : integerBoxMesh lo hi P w = integerBoxMesh lo hi P z) (i : I) :
    |(z i : ℤ) - (w i : ℤ)| ≤ ((P i).length (integerBoxMesh lo hi P z i) : ℤ) := by
  have hz := (physicalBoxCell_eq_iff lo (fun i => (hi i - lo i).toNat) P hstep
    (integerBoxMeshPoint lo hi z) (integerBoxMesh lo hi P z)).mp rfl i
  have hw := (physicalBoxCell_eq_iff lo (fun i => (hi i - lo i).toNat) P hstep
    (integerBoxMeshPoint lo hi w) (integerBoxMesh lo hi P z)).mp hsame i
  change intervalCellLower (lo i) (P i) (integerBoxMesh lo hi P z i) ≤ (z i : ℤ) ∧
    (z i : ℤ) < intervalCellUpper (lo i) (P i) (integerBoxMesh lo hi P z i) at hz
  change intervalCellLower (lo i) (P i) (integerBoxMesh lo hi P z i) ≤ (w i : ℤ) ∧
    (w i : ℤ) < intervalCellUpper (lo i) (P i) (integerBoxMesh lo hi P z i) at hw
  dsimp only [intervalCellUpper, intervalCellLower] at hz hw
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem normalized_integerBoxMesh_distance (lo hi : I → ℤ) (H : I → ℝ) (delta : ℝ)
    (hlarge : ∀ i, 4 ≤ delta * H i)
    (hwhole : ∀ i, delta * H i ≤ 2 * ((hi i - lo i).toNat : ℝ))
    (z w : ∀ i, Finset.Ico (lo i) (hi i))
    (hsame : integerBoxMesh lo hi (normalizedBoxPartitions (fun i => (hi i - lo i).toNat) H delta hlarge hwhole) w =
      integerBoxMesh lo hi (normalizedBoxPartitions (fun i => (hi i - lo i).toNat) H delta hlarge hwhole) z)
    (i : I) : |((z i : ℤ) : ℝ) - ((w i : ℤ) : ℝ)| ≤ delta * H i := by
  let P := normalizedBoxPartitions (fun i => (hi i - lo i).toNat) H delta hlarge hwhole
  have h := integerBoxMesh_distance lo hi P (normalizedBoxPartitions_step _ _ _ _ _) z w hsame i
  have hreal : |((z i : ℤ) : ℝ) - ((w i : ℤ) : ℝ)| ≤
      ((P i).length (integerBoxMesh lo hi P z i) : ℝ) := by exact_mod_cast h
  exact hreal.trans (normalizedBoxPartitions_lengths _ _ _ _ _ i (integerBoxMesh lo hi P z i)).2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def integerBoxMeshPointEquiv (lo hi : I → ℤ) :
    (∀ i, Finset.Ico (lo i) (hi i)) ≃ translatedIntegerBox lo (fun i => (hi i - lo i).toNat) where
  toFun := integerBoxMeshPoint lo hi
  invFun x i := ⟨x.val i, by
    have h := (mem_translatedIntegerBox _ _ _).mp x.property i
    exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def integerBoxMeshCellEquiv (lo hi : I → ℤ)
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) :
    {z : (∀ i, Finset.Ico (lo i) (hi i)) // integerBoxMesh lo hi P z = c} ≃
      IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun _ => 1) (fun _ => 0) := by
  let e : {z : (∀ i, Finset.Ico (lo i) (hi i)) // integerBoxMesh lo hi P z = c} ≃
      {x : translatedIntegerBox lo (fun i => (hi i - lo i).toNat) //
        physicalBoxCell lo (fun i => (hi i - lo i).toNat) P x = c} :=
    (integerBoxMeshPointEquiv lo hi).subtypeEquiv (fun _ => Iff.rfl)
  exact e.trans (physicalBoxCellEquiv lo (fun i => (hi i - lo i).toNat) P hstep hpos c)

theorem integerBoxMeshCellEquiv_val (lo hi : I → ℤ)
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label)
    (z : {z : (∀ i, Finset.Ico (lo i) (hi i)) // integerBoxMesh lo hi P z = c}) (i : I) :
    (integerBoxMeshCellEquiv lo hi P hstep hpos c z i).val = (z.val i).val := rfl

theorem integerBoxMesh_cell_mean (lo hi : I → ℤ) [Nonempty (∀ i, Finset.Ico (lo i) (hi i))]
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) (f : (I → ℤ) → ℝ) :
    finiteCellMean (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)))
      (integerBoxMesh lo hi P) (fun z => f (fun i => (z i).val)) c =
      (finiteCellWeights (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)))
        (integerBoxMesh lo hi P)).weight c *
      (𝔼 z : IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun _ => 1) (fun _ => 0), f (fun i => (z i).val)) := by
  rw [finiteCellMean_uniform_weighted]
  congr 1
  exact Fintype.expect_equiv (integerBoxMeshCellEquiv lo hi P hstep hpos c)
    (fun z => f (fun i => (z.val i).val)) (fun z => f (fun i => (z i).val)) (fun _ => rfl)

theorem integerBoxMesh_mean_partition (lo hi : I → ℤ)
    [Nonempty (∀ i, Finset.Ico (lo i) (hi i))]
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (f : (I → ℤ) → ℝ) :
    (𝔼 z : (∀ i, Finset.Ico (lo i) (hi i)), f (fun i => (z i).val)) =
      ∑ c, (finiteCellWeights (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)))
        (integerBoxMesh lo hi P)).weight c *
      (𝔼 z : IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun _ => 1) (fun _ => 0), f (fun i => (z i).val)) := by
  rw [← FiniteProbabilityWeights.uniform_mean]
  rw [← finiteCellMean_sum _ (integerBoxMesh lo hi P)]
  exact Finset.sum_congr rfl (fun c _ => integerBoxMesh_cell_mean lo hi P hstep hpos c f)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerWindow_cell_endpoints {a b : ℤ} (hab : a < b)
    (P : FiniteProgressionPartition (b - a).toNat)
    (hstep : ∀ c, P.step c = 1) (c : P.Label) (hpos : 0 < P.length c) :
    a ≤ intervalCellLower a P c ∧
      intervalCellLower a P c + P.length c ≤ b ∧
      intervalCellLower a P c < intervalCellLower a P c + P.length c := by
  have hend := P.end_le_of_step_one hstep c hpos
  have hcount : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hend' : (P.start c : ℤ) + P.length c ≤ (b - a).toNat := by exact_mod_cast hend
  have hstart : (0 : ℤ) ≤ P.start c := Int.natCast_nonneg _
  have hlength : (0 : ℤ) < P.length c := by exact_mod_cast hpos
  dsimp only [intervalCellLower]
  omega

theorem integerWindow_cell_endpoint_abs {a b : ℤ} {B : ℝ} (hab : a < b)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B)
    (P : FiniteProgressionPartition (b - a).toNat)
    (hstep : ∀ c, P.step c = 1) (c : P.Label) (hpos : 0 < P.length c) :
    |(intervalCellLower a P c : ℝ)| ≤ B ∧
      |((intervalCellLower a P c + P.length c : ℤ) : ℝ)| ≤ B := by
  obtain ⟨hleft, hright, hlt⟩ := integerWindow_cell_endpoints hab P hstep c hpos
  have hleft' : (a : ℝ) ≤ intervalCellLower a P c := by exact_mod_cast hleft
  have hright' : ((intervalCellLower a P c + P.length c : ℤ) : ℝ) ≤ b := by exact_mod_cast hright
  have hle : (intervalCellLower a P c : ℝ) ≤ ((intervalCellLower a P c + P.length c : ℤ) : ℝ) := by exact_mod_cast hlt.le
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem integerWindow_cell_half_scale {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (S : I → ℝ) (c : ∀ i, (P i).Label)
    (hlength : ∀ i, ((P i).length (c i) : ℝ) ≤ S i / 2) :
    ∀ z ∈ Fintype.piFinset (fun i => Finset.Ico (intervalCellLower (lo i) (P i) (c i))
      (intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))), ∀ i,
      |(z i : ℝ) - (intervalCellLower (lo i) (P i) (c i) : ℝ)| ≤ S i / 2 := by
  intro z hz i
  have hz' := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hz) i)
  have hleft : (intervalCellLower (lo i) (P i) (c i) : ℝ) ≤ z i := by exact_mod_cast hz'.1
  have hright : (z i : ℝ) < intervalCellLower (lo i) (P i) (c i) + ((P i).length (c i) : ℝ) := by exact_mod_cast hz'.2
  rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
  linarith [hlength i]

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem affineIntegerInterval_endpoint_abs (D : ℕ) (anchor a b : ℤ) (hab : a < b)
    {F : ℝ} (hD : (D : ℝ) ≤ F)
    (hpoint : ∀ t ∈ Finset.Ico a b, |((anchor + (D : ℤ) * t : ℤ) : ℝ)| ≤ F) :
    |((anchor + (D : ℤ) * a : ℤ) : ℝ)| ≤ F ∧
      |((anchor + (D : ℤ) * b : ℤ) : ℝ)| ≤ 2 * F := by
  refine ⟨hpoint a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩), ?_⟩
  have hlast := hpoint (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have heq : ((anchor + (D : ℤ) * b : ℤ) : ℝ) =
      ((anchor + (D : ℤ) * (b - 1) : ℤ) : ℝ) + D := by push_cast; ring
  rw [heq]
  have htriangle := abs_add_le (((anchor + (D : ℤ) * (b - 1) : ℤ) : ℝ)) (D : ℝ)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (D : ℝ) from Nat.cast_nonneg D)] at htriangle
  linarith

theorem affineIntegerInterval_width_le (D : ℕ) (hD : 0 < D) (anchor a b : ℤ) (hab : a < b)
    {F : ℝ} (ha : |((anchor + (D : ℤ) * a : ℤ) : ℝ)| ≤ F)
    (hb : |((anchor + (D : ℤ) * b : ℤ) : ℝ)| ≤ F) :
    ((b - a : ℤ) : ℝ) ≤ 2 * F := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hwidth : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (sub_nonneg.mpr hab.le)
  have ha' := (abs_le.mp ha).1
  have hb' := (abs_le.mp hb).2
  push_cast at ha' hb' hwidth ⊢
  nlinarith

theorem exists_integerBox_width_bound {J : Type*} [Fintype J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) {R : ℝ} (hR : 0 ≤ R)
    (hwidth : ∀ j, ((hi j - lo j : ℤ) : ℝ) ≤ R) :
    ∃ M : ℕ, (∀ j, hi j - lo j ≤ (M : ℤ)) ∧ (M : ℝ) ≤ R := by
  let M := Finset.univ.sup (fun j => (hi j - lo j).toNat)
  have hcast j : (((hi j - lo j).toNat : ℕ) : ℝ) = ((hi j - lo j : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hlen j).le)
  refine ⟨M, ?_, ?_⟩
  · intro j
    have hle : (hi j - lo j).toNat ≤ M := Finset.le_sup (f := fun j => (hi j - lo j).toNat) (Finset.mem_univ j)
    have hc := Int.toNat_of_nonneg (sub_nonneg.mpr (hlen j).le)
    omega
  · have hle : M ≤ ⌊R⌋₊ := Finset.sup_le (fun j _ => (Nat.le_floor_iff hR).mpr (by rw [hcast]; exact hwidth j))
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hR)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerBoxUniformWeights_eq_uniform {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) [Nonempty (∀ i, Finset.Ico (lo i) (hi i))] :
    integerBoxUniformWeights lo hi hlen = FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)) := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro x
  change (∏ i, (Fintype.card (Finset.Ico (lo i) (hi i)) : ℝ)⁻¹) =
    (Fintype.card (∀ i, Finset.Ico (lo i) (hi i)) : ℝ)⁻¹
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

theorem integerBoxMesh_pair_cell_mean {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (lo hi : I → ℤ) [Nonempty (∀ i, Finset.Ico (lo i) (hi i))]
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hPstep : ∀ i c, (P i).step c = 1) (hPpos : ∀ i c, 0 < (P i).length c)
    (tlo thi : J → ℤ) [Nonempty (∀ j, Finset.Ico (tlo j) (thi j))]
    (T : ∀ j, FiniteProgressionPartition (thi j - tlo j).toNat)
    (hTstep : ∀ j c, (T j).step c = 1) (hTpos : ∀ j c, 0 < (T j).length c)
    (c : ∀ i, (P i).Label) (d : ∀ j, (T j).Label) (f : (I → ℤ) → (J → ℤ) → ℝ) :
    finiteCellMean ((FiniteProbabilityWeights.uniform (∀ j, Finset.Ico (tlo j) (thi j))).prod
        (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i))))
      (fun tx => (integerBoxMesh lo hi P tx.2, integerBoxMesh tlo thi T tx.1))
      (fun tx => f (fun i => (tx.2 i).val) (fun j => (tx.1 j).val)) (c,d) =
      (finiteCellWeights (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)))
        (integerBoxMesh lo hi P)).weight c *
      (finiteCellWeights (FiniteProbabilityWeights.uniform (∀ j, Finset.Ico (tlo j) (thi j)))
        (integerBoxMesh tlo thi T)).weight d *
      (𝔼 z : IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i)) (fun _ => 1) (fun _ => 0),
        𝔼 t : IntegerResidueBox (fun j => intervalCellLower (tlo j) (T j) (d j))
          (fun j => intervalCellLower (tlo j) (T j) (d j) + (T j).length (d j)) (fun _ => 1) (fun _ => 0),
          f (fun i => (z i).val) (fun j => (t j).val)) := by
  rw [finiteCellMean_product_uniform (integerBoxMesh lo hi P) (integerBoxMesh tlo thi T)
    (fun z t => f (fun i => (z i).val) (fun j => (t j).val)) c d]
  congr 1
  apply Fintype.expect_equiv (integerBoxMeshCellEquiv lo hi P hPstep hPpos c) _ _
  intro z
  exact Fintype.expect_equiv (integerBoxMeshCellEquiv tlo thi T hTstep hTpos d) _ _ (fun _ => rfl)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerUnitResidue_expect_eq {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (f : (I → ℤ) → ℝ) :
    (𝔼 z : IntegerResidueBox lo hi (fun _ => 1) (fun _ => 0), f (fun i => (z i).val)) =
      𝔼 z : (∀ i, Finset.Ico (lo i) (hi i)), f (fun i => (z i).val) := by
  let e : IntegerResidueBox lo hi (fun _ => 1) (fun _ => 0) ≃
      (∀ i, Finset.Ico (lo i) (hi i)) := {
    toFun := fun x i => ⟨(x i).val, (Finset.mem_filter.mp (x i).property).1⟩
    invFun := fun x i => ⟨(x i).val, Finset.mem_filter.mpr ⟨(x i).property, Int.modEq_one⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem integerBox_partition_eventProbability_le {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i)
    (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (E : (I → ℤ) → Prop) (bound : ℝ)
    (hcell : ∀ c : ∀ i, (P i).Label,
      (integerBoxUniformWeights (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun i => lt_add_of_pos_right _ (by exact_mod_cast hpos i (c i)))).eventProbability
        (fun z => E (fun i => (z i).val)) ≤ bound) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
      (fun z => E (fun i => (z i).val)) ≤ bound := by
  let : ∀ i, Nonempty (Finset.Ico (lo i) (hi i)) :=
    fun i => ⟨⟨lo i, Finset.mem_Ico.mpr ⟨le_rfl, hlen i⟩⟩⟩
  let weights := finiteCellWeights (FiniteProbabilityWeights.uniform (∀ i, Finset.Ico (lo i) (hi i)))
    (integerBoxMesh lo hi P)
  have hcell' (c : ∀ i, (P i).Label) :
      (𝔼 z : IntegerResidueBox (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
        (fun _ => 1) (fun _ => 0), if E (fun i => (z i).val) then (1 : ℝ) else 0) ≤ bound := by
    have he := integerUnitResidue_expect_eq
      (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => intervalCellLower (lo i) (P i) (c i) + (P i).length (c i))
      (fun z => if E z then (1 : ℝ) else 0)
    apply he.trans_le
    simpa only [FiniteProbabilityWeights.eventProbability, integerBoxUniformWeights_mean] using hcell c
  rw [FiniteProbabilityWeights.eventProbability, integerBoxUniformWeights_mean,
    integerBoxMesh_mean_partition lo hi P hstep hpos (fun z => if E z then (1 : ℝ) else 0)]
  calc
    _ ≤ ∑ c, weights.weight c * bound := Finset.sum_le_sum
      (fun c _ => mul_le_mul_of_nonneg_left (hcell' c) (weights.nonneg c))
    _ = bound := by rw [← Finset.sum_mul, weights.total, one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerBoxMesh_cell_realize {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (P : ∀ i, FiniteProgressionPartition (hi i - lo i).toNat)
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) (z : I → ℤ)
    (hz : z ∈ translatedIntegerBox (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i))) :
    ∃ x : (∀ i, Finset.Ico (lo i) (hi i)), integerBoxMesh lo hi P x = c ∧
      (fun i => (x i).val) = z := by
  let y := physicalBoxUnitResidueEquiv
    (fun i => intervalCellLower (lo i) (P i) (c i)) (fun i => (P i).length (c i)) ⟨z,hz⟩
  let e := integerBoxMeshCellEquiv lo hi P hstep hpos c
  let x := e.symm y
  refine ⟨x.val, x.property, ?_⟩
  funext i
  have he := congrArg (fun u => (u i).val) (e.apply_symm_apply y)
  change (x.val i).val = z i at he
  exact he

theorem retained_integer_mesh_boxes_classify
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (sourceLo sourceHi : Option J × I → ℤ)
    (S : ∀ i, FiniteProgressionPartition (sourceHi i - sourceLo i).toNat)
    (hSstep : ∀ i c, (S i).step c = 1) (hSpos : ∀ i c, 0 < (S i).length c)
    (paramLo paramHi : J → ℤ)
    (T : ∀ j, FiniteProgressionPartition (paramHi j - paramLo j).toNat)
    (hTstep : ∀ j c, (T j).step c = 1) (hTpos : ∀ j c, 0 < (T j).length c)
    (D : ℕ) (a : J → ℤ)
    (x : (∀ j, Finset.Ico (paramLo j) (paramHi j)) ×
      (∀ i, Finset.Ico (sourceLo i) (sourceHi i)))
    (hx : ¬ physicalMeshCrossing lo N P
      (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh paramLo paramHi T tz.1))
      (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val)) x) :
    ∀ z ∈ translatedIntegerBox
        (fun i => intervalCellLower (sourceLo i) (S i) (integerBoxMesh sourceLo sourceHi S x.2 i))
        (fun i => (S i).length (integerBoxMesh sourceLo sourceHi S x.2 i)),
      ∀ t ∈ translatedIntegerBox
        (fun j => intervalCellLower (paramLo j) (T j) (integerBoxMesh paramLo paramHi T x.1 j))
        (fun j => (T j).length (integerBoxMesh paramLo paramHi T x.1 j)),
        physicalBoxClassify lo N P (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z) =
          physicalBoxClassify lo N P
            (smoothAffineSample (fun j => a j + (D : ℤ) * (x.1 j).val) (fun i => (x.2 i).val)) := by
  intro z hz t ht
  obtain ⟨zs, hzs, hzv⟩ := integerBoxMesh_cell_realize sourceLo sourceHi S hSstep hSpos _ z hz
  obtain ⟨ts, hts, htv⟩ := integerBoxMesh_cell_realize paramLo paramHi T hTstep hTpos _ t ht
  have he := retained_mesh_cell_constant lo N P
    (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh paramLo paramHi T tz.1))
    (fun tz => smoothAffineSample (fun j => a j + (D : ℤ) * (tz.1 j).val) (fun i => (tz.2 i).val))
    x hx (ts,zs) (Prod.ext hzs hts)
  have htj (j : J) : (ts j).val = t j := congrFun htv j
  simpa only [hzv, htj] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_parameter_mesh_distance {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi anchor : J → ℤ) (D : ℕ) (hD : 0 < D) (L delta : ℝ)
    (hlarge : ∀ _j : J, 4 ≤ delta * (L / D))
    (hwhole : ∀ j, delta * (L / D) ≤ 2 * ((hi j - lo j).toNat : ℝ))
    (t u : ∀ j, Finset.Ico (lo j) (hi j))
    (hsame : integerBoxMesh lo hi (normalizedBoxPartitions (fun j => (hi j - lo j).toNat)
        (fun _ => L / D) delta hlarge hwhole) u =
      integerBoxMesh lo hi (normalizedBoxPartitions (fun j => (hi j - lo j).toNat)
        (fun _ => L / D) delta hlarge hwhole) t) (j : J) :
    |((anchor j + (D : ℤ) * (t j : ℤ) : ℤ) : ℝ) -
      ((anchor j + (D : ℤ) * (u j : ℤ) : ℤ) : ℝ)| ≤ delta * L := by
  have hd := normalized_integerBoxMesh_distance lo hi (fun _ => L / D) delta hlarge hwhole t u hsame j
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have he : ((anchor j + (D : ℤ) * (t j : ℤ) : ℤ) : ℝ) -
      ((anchor j + (D : ℤ) * (u j : ℤ) : ℤ) : ℝ) =
      (D : ℝ) * (((t j : ℤ) : ℝ) - ((u j : ℤ) : ℝ)) := by push_cast; ring
  rw [he, abs_mul, abs_of_nonneg hDr.le]
  calc
    _ ≤ (D : ℝ) * (delta * (L / D)) := mul_le_mul_of_nonneg_left hd hDr.le
    _ = _ := by field_simp

theorem concrete_affine_mesh_boundary_probability {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ z, sourceLo z < sourceHi z)
    (parLo parHi anchor : J → ℤ) (hpar : ∀ j, parLo j < parHi j) (D : ℕ) (hD : 0 < D)
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) {L C B A c rho delta margin : ℝ}
    (hL : 0 < L) (hH : ∀ i, 0 < H i) (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hc : 0 < c) (hrho : 0 < rho) (hmargin : 0 < margin)
    (hsiteLarge : ∀ i, 4 ≤ rho * H i) (hsiteWhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    (hsiteRatio : ∀ i, (N i : ℝ) ≤ A * H i)
    (hbaseWidth : ∀ i, c * H i ≤ ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ))
    (hround : ∀ i, 1 ≤ margin * H i)
    (hparamLo : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hparamHi : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (hsourceLo : ∀ j i, |(sourceLo (some j, i) : ℝ)| ≤ B * H i / L)
    (hsourceHi : ∀ j i, |(sourceHi (some j, i) : ℝ)| ≤ B * H i / L)
    (hsourceLarge : ∀ z : Option J × I, 4 ≤ delta * smoothPairCoefficientScale (H z.2) L z.1)
    (hsourceWhole : ∀ z : Option J × I, delta * smoothPairCoefficientScale (H z.2) L z.1 ≤
      2 * ((sourceHi z - sourceLo z).toNat : ℝ))
    (hparamLarge : ∀ _j : J, 4 ≤ delta * (L / D))
    (hparamWhole : ∀ j, delta * (L / D) ≤ 2 * ((parHi j - parLo j).toNat : ℝ))
    (hbudget : delta * (1 + (Fintype.card J : ℝ) * (C + B)) ≤ margin) :
    let P := normalizedBoxPartitions N H rho hsiteLarge hsiteWhole
    let S := fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1
    let sourceMesh := integerBoxMesh sourceLo sourceHi
      (normalizedBoxPartitions (fun z => (sourceHi z - sourceLo z).toNat) S delta hsourceLarge hsourceWhole)
    let parameterMesh := integerBoxMesh parLo parHi
      (normalizedBoxPartitions (fun j => (parHi j - parLo j).toNat) (fun _ => L / D) delta hparamLarge hparamWhole)
    let parameter := fun t : ∀ j, Finset.Ico (parLo j) (parHi j) => fun j => anchor j + (D : ℤ) * (t j : ℤ)
    ((integerBoxUniformWeights parLo parHi hpar).prod (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P (fun tz => (sourceMesh tz.2, parameterMesh tz.1))
        (fun tz => smoothAffineSample (parameter tz.1) (fun z => (tz.2 z : ℤ)))) ≤
      40 * (Fintype.card I : ℝ) * A * margin / (rho * c) := by
  intro P S sourceMesh parameterMesh parameter
  have ht (t : ∀ j, Finset.Ico (parLo j) (parHi j)) (j : J) : |(parameter t j : ℝ)| ≤ C * L := by
    have h := affineInterval_normalized_cap D (anchor j) (parLo j) (parHi j) (t j : ℤ)
      hL (t j).property (hparamLo j) (hparamHi j)
    exact (div_le_iff₀ hL).mp (by simpa only [abs_div, abs_of_pos hL] using h)
  have hv (z : ∀ j, Finset.Ico (sourceLo j) (sourceHi j)) (j : J) (i : I) :
      |((z (some j, i) : ℤ) : ℝ)| ≤ B * H i / L := by
    have hz := Finset.mem_Ico.mp (z (some j, i)).property
    have hlo : (sourceLo (some j, i) : ℝ) ≤ (z (some j, i) : ℤ) := by exact_mod_cast hz.1
    have hhi : ((z (some j, i) : ℤ) : ℝ) ≤ sourceHi (some j, i) := by exact_mod_cast hz.2.le
    exact abs_le.mpr ⟨(abs_le.mp (hsourceLo j i)).1.trans hlo, hhi.trans (abs_le.mp (hsourceHi j i)).2⟩
  have hb (z w : ∀ j, Finset.Ico (sourceLo j) (sourceHi j)) (h : sourceMesh w = sourceMesh z) (i : I) :
      |((z (none, i) : ℤ) : ℝ) - ((w (none, i) : ℤ) : ℝ)| ≤ delta * H i :=
    normalized_integerBoxMesh_distance sourceLo sourceHi S delta hsourceLarge hsourceWhole z w h (none, i)
  have hvd (z w : ∀ j, Finset.Ico (sourceLo j) (sourceHi j)) (h : sourceMesh w = sourceMesh z) (j : J) (i : I) :
      |((z (some j, i) : ℤ) : ℝ) - ((w (some j, i) : ℤ) : ℝ)| ≤ delta * H i / L := by
    have hh := normalized_integerBoxMesh_distance sourceLo sourceHi S delta hsourceLarge hsourceWhole z w h (some j, i)
    simpa only [S, smoothPairCoefficientScale, mul_div_assoc] using hh
  have hp (t u : ∀ j, Finset.Ico (parLo j) (parHi j)) (h : parameterMesh u = parameterMesh t) (j : J) :
      |(parameter t j : ℝ) - parameter u j| ≤ delta * L :=
    affine_parameter_mesh_distance parLo parHi anchor D hD L delta hparamLarge hparamWhole t u h j
  have hr (i : I) : delta * H i + (Fintype.card J : ℝ) *
      ((C * L) * (delta * H i / L) + (B * H i / L) * (delta * L)) ≤ (⌈margin * H i⌉₊ : ℝ) := by
    calc
      _ = (delta * (1 + (Fintype.card J : ℝ) * (C + B))) * H i := by field_simp
      _ ≤ margin * H i := mul_le_mul_of_nonneg_right hbudget (hH i).le
      _ ≤ _ := Nat.le_ceil _
  have hbad := affine_mesh_crossing_probability (integerBoxUniformWeights parLo parHi hpar) parameter
    sourceLo sourceHi hsource sourceMesh parameterMesh lo N P
    (normalizedBoxPartitions_step _ _ _ _ _) (normalizedBoxPartitions_positive _ _ _ _ _)
    (fun i => ⌈margin * H i⌉₊) (fun i => delta * H i) (fun i => delta * H i / L)
    (fun i => B * H i / L) (C * L) (delta * L) (mul_nonneg hC hL.le) (fun i => div_nonneg (mul_nonneg hB (hH i).le) hL.le)
    ht hv hb hvd hp hr
  exact hbad.trans (normalized_physical_boundary_budget_le N H
    (fun i => ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ)) rho hrho hH
    hsiteLarge hsiteWhole hA hc hmargin hsiteRatio hround hbaseWidth)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SecondaryMeshLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem secondaryMesh_geometry_inverse {boundary movement sourceRatio parameterRatio beta U : ℝ}
    (hb : 0 ≤ boundary) (hm : 0 ≤ movement) (hs : 0 ≤ sourceRatio) (hp : 0 ≤ parameterRatio)
    (hbeta : 0 < beta) (hU : 0 ≤ U)
    (hbU : boundary ≤ Real.exp U) (hmU : movement ≤ Real.exp U)
    (hsU : sourceRatio ≤ Real.exp U) (hpU : parameterRatio ≤ Real.exp U)
    (hbetaU : beta⁻¹ ≤ Real.exp U) :
    (secondaryBoundaryMargin boundary beta)⁻¹ ≤ Real.exp (2 * U + 8) ∧
    (secondaryMeshDelta boundary (secondaryMovementBudget movement sourceRatio parameterRatio) beta)⁻¹ ≤
      Real.exp (4 * U + 18) := by
  have he : Real.exp U ≤ Real.exp (U + 3) := Real.exp_le_exp.mpr (by linarith)
  have hM : 0 ≤ secondaryMovementBudget movement sourceRatio parameterRatio := by
    unfold secondaryMovementBudget; positivity
  have h := secondaryMeshAllocation_inverse_bounds hb hM hbeta (by linarith : 0 ≤ U + 3)
    (hbU.trans he) (secondaryMovementBudget_le_exp hmU hsU hpU) (hbetaU.trans he)
  simpa only [show 2 * (U + 3) + 2 = 2 * U + 8 by ring,
    show 4 * (U + 3) + 6 = 4 * U + 18 by ring] using h

theorem secondaryMesh_rounding_of_scale {boundary beta U lengthLog H : ℝ}
    (hmargin : 0 < secondaryBoundaryMargin boundary beta)
    (hinv : (secondaryBoundaryMargin boundary beta)⁻¹ ≤ Real.exp (2 * U + 8))
    (hU : 0 ≤ U) (hlen : 0 ≤ lengthLog)
    (hH : 4 * Real.exp (4 * U + 18 + lengthLog) ≤ H) :
    1 ≤ secondaryBoundaryMargin boundary beta * H := by
  have hexp : Real.exp (2 * U + 8) ≤ Real.exp (4 * U + 18 + lengthLog) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle : (secondaryBoundaryMargin boundary beta)⁻¹ ≤ H := by
    have hpos := Real.exp_pos (4 * U + 18 + lengthLog)
    linarith [hinv.trans hexp]
  have h := mul_le_mul_of_nonneg_left hle hmargin.le
  simpa only [mul_inv_cancel₀ hmargin.ne'] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BaselineNoIncrementTree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_baseline_marginal_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ), 0 < M → (∀ j, N j ≤ H j) →
    (∀ z ∈ translatedIntegerBox lo N, (T.eval z).im = 0 ∧ 0 ≤ (T.eval z).re ∧ (T.eval z).re ≤ 1) →
    (∀ j, Real.exp (-p) * (H j : ℝ) ≤
      (residueIndexLength (lo j) (lo j + N j) M (a j) : ℝ)) →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E, hE, hstability⟩ := exists_counted_slice_prime_stability.{u, v, w} s
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hNH hunit hcount hlarge
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv T.intervalClip
    T.intervalClip_unitInterval ((T.intervalClip_complexityLE p).mpr hcomplexity)
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hNH hcount hlarge
  refine ⟨tree, depth, hdepth, htree.map ?_⟩
  intro I x hx
  exact ⟨hx.1, hx.2.congr_on_box (fun z hz => T.intervalClip_eval z (hunit z hz))⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

universe u v w

theorem exists_baseline_stable_slice_costs (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ), 0 < M → (∀ j, N j ≤ H j) →
    (∀ z ∈ translatedIntegerBox lo N, (T.eval z).im = 0 ∧ 0 ≤ (T.eval z).re ∧ (T.eval z).re ≤ 1) →
    ResidueSliceLogCostLE H lo N M a p →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x ∧
          ∀ J : Finset ι, J.card ≤ r → ∀ u : σ → ℤ,
            ResidueSliceLogCostLE H lo N (M.lcm (∏ i ∈ I ∪ J, prime i ^ power i)) u ((p + 2) ^ E))
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E₀, _, hstability⟩ := exists_baseline_marginal_stability.{u, v, w} s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 2 + X * ((X + 2) ^ E₀ + X)) + 2
  let P := (X + 2) ^ E₀ + Q + X + 2
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hNH hunit hcount hlarge
  let B := (p + 2) ^ E₀
  let C := p + (p + 2 + p * (B + p)) + 2
  have hp0 : 0 ≤ p := by linarith
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hpower : B + C + p + 2 ≤ (p + 2) ^ E := by
    simpa [X, Q, P, B, C, Polynomial.eval₂_pow] using hpoly p hp0
  have hB : B ≤ (p + 2) ^ E := by linarith
  have hC : C ≤ (p + 2) ^ E := by linarith
  have hsmall : p + 2 ≤ (p + 2) ^ E := by linarith
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv T hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hNH hunit hcount
    (fun j => (Real.exp_le_exp.mpr hB).trans (hlarge j))
  have hwidth : ∀ j, Real.exp (-p) * (H j : ℝ) ≤ (N j : ℝ) := by
    intro j
    exact (hcount j).trans (by exact_mod_cast residueIndexLength_le_width (lo j) (a j) (N j) M hM)
  have hcardTree := htree.with_card_budget depth (by simp)
  refine ⟨tree, depth, hdepth.trans hB, hcardTree.map ?_⟩
  intro I x hx
  refine ⟨hx.1.1, hx.1.2, ?_⟩
  intro J hJ u j
  have hcard : ((I ∪ J).card : ℝ) ≤ B + p := by
    have hunion : ((I ∪ J).card : ℝ) ≤ (I.card : ℝ) + J.card := by
      exact_mod_cast Finset.card_union_le I J
    have hI : (I.card : ℝ) ≤ depth := by exact_mod_cast hx.2
    have hJR : (J.card : ℝ) ≤ r := by exact_mod_cast hJ
    linarith
  have hinitial := residue_slice_counting_cost (lo j) (a j) (H j) (N j) M p hM (hNH j)
    ((Real.exp_le_exp.mpr hsmall).trans (hlarge j)) (hcount j)
  have hcost := residuePrimeCell_log_cost H N lo u M hM
    (fun i => prime i ^ power i) (fun i => pow_pos (hprime i).pos _) (I ∪ J)
    (p + 2) p p (B + p) hp0 hinitial.1 hprimeBound hcard hwidth
    (fun k => (Real.exp_le_exp.mpr hC).trans (hlarge k))
  exact (hcost.mono hC) j

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

universe u v w

theorem exists_baseline_comparison_tree (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ g : D.Niltest (fun _ : σ => 1), g.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (parent : σ → ℤ) (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ), 0 < M →
    PhysicalSubbox parent H lo N →
    (∀ z ∈ translatedIntegerBox lo N, (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    ResidueSliceLogCostLE H lo N M a p →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∀ (h : (σ → ℤ) → ℂ) (level ε : ℝ), 0 ≤ level →
    ResidueSliceUpperComparison h g.eval parent H ((p + 2) ^ E) level ε →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable g.eval lo N M a (fun i => prime i ^ power i) r δ I x ∧
          PrimeRefinementUpperBound h g.eval lo N M a (fun i => prime i ^ power i) r level ε δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E, hE, hstability⟩ := exists_baseline_stable_slice_costs.{u, v, w} s
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv g hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr parent H N lo a M hM
    hbox hunit hcost hlarge h level ε hlevel hupper
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv g hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM
    hbox.length_le hunit hcost hlarge
  refine ⟨tree, depth, hdepth, ?_⟩
  exact htree.with_slice_upper_comparison hupper hbox hM
    (fun i => pow_pos (hprime i).pos _) (selectedPrimePowers_pairwise_coprime prime power hprime hinj) hlevel

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_baseline_no_increment_tree (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (H N : σ → ℕ) (parent lo a : σ → ℤ) (M : ℕ), 0 < M → PhysicalSubbox parent H lo N →
    (∀ z ∈ translatedIntegerBox lo N, (T.eval z).im = 0 ∧ 0 ≤ (T.eval z).re ∧ (T.eval z).re ≤ 1) →
    ResidueSliceLogCostLE H lo N M a p →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (H j : ℝ)) →
    ∀ (h : (σ → ℤ) → ℂ) (level ε : ℝ), 0 ≤ level →
    ResidueSliceUpperComparison h T.eval parent H ((p + 2) ^ E) level ε →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x ∧
          PrimeRefinementUpperBound h T.eval lo N M a (fun i => prime i ^ power i) r level ε δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E, hE, hstability⟩ := exists_baseline_stable_slice_costs.{u, v, w} s
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N parent lo a M hM hbox hunit hcost hlarge
    h level ε hlevel hupper
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv T hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr H N lo a M hM hbox.length_le hunit hcost hlarge
  exact ⟨tree, depth, hdepth, htree.with_slice_upper_comparison hupper hbox hM
    (fun i => pow_pos (hprime i).pos _) (selectedPrimePowers_pairwise_coprime prime power hprime hinj) hlevel⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OrdinaryMeshMarginals
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem ordinaryMesh_marginals_of_lengths {ι I : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (b : ℕ) (modLog dimLog accLog lengthLog eta : ℝ)
    (hmod : 0 ≤ modLog) (heta : eta ≤ 1) (hacc : Real.exp (-accLog) ≤ eta)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlog : modLog * (b : ℝ) + accLog + dimLog + 1 ≤ lengthLog)
    (hlength : ∀ i c, Real.exp lengthLog ≤ ((P i).length c : ℝ))
    (c : ∀ i, (P i).Label) :
    ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0)
        (physicalBoxCell_nonempty lo N P hpos c) q (fun _ => 1)) eta b := by
  apply residuePrimeDensity_close_of_lengths _ _ 1 _ _ q (by norm_num)
    (fun _ => by simp) hpair b modLog dimLog accLog eta hmod heta hacc hmoduli hdim
  intro i
  simp only [Nat.cast_one, residueIndexLength_one_zero]
  exact (Real.exp_le_exp.mpr hlog).trans (hlength i (c i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineNormalizedScales
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affinePhysicalScales_lower {H L Q : ℝ} {exponent : ℕ}
    (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hexponent : 1 ≤ exponent)
    (hH : Q * L ^ exponent ≤ H) : Q ≤ H ∧ Q ≤ H / L := by
  have hpower : L ≤ L ^ exponent := by
    simpa only [pow_one] using pow_le_pow_right₀ hL hexponent
  have hQL : Q * L ≤ H := (mul_le_mul_of_nonneg_left hpower hQ).trans hH
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨?_, (le_div_iff₀ hLpos).mpr hQL⟩
  exact (by nlinarith : Q ≤ Q * L).trans hQL

theorem affineParameterScale_lower {L Q P : ℝ} {D : ℕ}
    (hD : 0 < D) (hQ : 0 ≤ Q) (hDlog : (D : ℝ) ≤ Real.exp P)
    (hL : Q * Real.exp P ≤ L) : Q ≤ L / (D : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)).mpr
  exact (mul_le_mul_of_nonneg_left hDlog hQ).trans hL

theorem affineNormalizedScales_lower {I J : Type*} (H : I → ℝ)
    {L inverseLog lengthLog parameterLog : ℝ} {D exponent : ℕ}
    (hL : 1 ≤ L) (hD : 0 < D) (hexponent : 1 ≤ exponent)
    (hDlog : (D : ℝ) ≤ Real.exp parameterLog)
    (hparam : 4 * Real.exp (inverseLog + lengthLog + parameterLog) ≤ L)
    (hsite : ∀ i, 4 * Real.exp (inverseLog + lengthLog) * L ^ exponent ≤ H i) :
    (∀ i, 4 * Real.exp (inverseLog + lengthLog) ≤ H i) ∧
    (∀ z : Option J × I, 4 * Real.exp (inverseLog + lengthLog) ≤
      smoothPairCoefficientScale (H z.2) L z.1) ∧
    4 * Real.exp (inverseLog + lengthLog) ≤ L / (D : ℝ) := by
  have hQ : 0 ≤ 4 * Real.exp (inverseLog + lengthLog) := by positivity
  have hs (i) := affinePhysicalScales_lower hL hQ hexponent (hsite i)
  refine ⟨fun i => (hs i).1, ?_, ?_⟩
  · rintro ⟨j,i⟩
    cases j with
    | none => exact (hs i).1
    | some j => exact (hs i).2
  · apply affineParameterScale_lower hD hQ hDlog
    simpa only [Real.exp_add, mul_assoc] using hparam

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PhysicalGridCostFromLogs
noncomputable section
namespace OAI

section

namespace Erdos3

theorem physicalGridBudget_pay {rho A inverseLog ratioLog budget : ℝ}
    (hrho : 0 < rho) (hA : 0 ≤ A)
    (hinv : rho⁻¹ ≤ Real.exp inverseLog) (hratio : A ≤ Real.exp ratioLog)
    (hbudget : inverseLog + ratioLog + 2 ≤ budget) :
    4 * A * Real.exp (-budget) ≤ rho := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      4 = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hprod : 4 * A * rho⁻¹ ≤ Real.exp (inverseLog + ratioLog + 2) := by
    calc
      _ ≤ Real.exp 2 * Real.exp ratioLog * Real.exp inverseLog :=
        mul_le_mul (mul_le_mul h4 hratio hA (Real.exp_nonneg _)) hinv
          (inv_nonneg.mpr hrho.le) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (inverseLog + ratioLog + 2) * Real.exp (-budget) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hpaid := (mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-budget))).trans he
  have h := mul_le_mul_of_nonneg_right hpaid hrho.le
  calc
    4 * A * Real.exp (-budget) = (4 * A * rho⁻¹ * Real.exp (-budget)) * rho := by
      field_simp
    _ ≤ 1 * rho := h
    _ = rho := one_mul _

theorem normalized_physical_cell_width_log_budget {I : Type*}
    (N : I → ℕ) (H : I → ℝ) (rho A inverseLog ratioLog budget : ℝ)
    (hH : ∀ i, 0 ≤ H i) (hrho : 0 < rho) (hA : 0 ≤ A)
    (hlarge : ∀ i, 4 ≤ rho * H i) (hwhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    (hsize : ∀ i, (N i : ℝ) ≤ A * H i)
    (hinv : rho⁻¹ ≤ Real.exp inverseLog) (hratio : A ≤ Real.exp ratioLog)
    (hbudget : inverseLog + ratioLog + 2 ≤ budget)
    (i : I) (c : (normalizedBoxPartitions N H rho hlarge hwhole i).Label) :
    Real.exp (-budget) * (N i : ℝ) ≤
      ((normalizedBoxPartitions N H rho hlarge hwhole i).length c : ℝ) := by
  have hp := physicalGridBudget_pay hrho hA hinv hratio hbudget
  have hcost := mul_le_mul_of_nonneg_right hp (hH i)
  have hn := mul_le_mul_of_nonneg_left (hsize i) (Real.exp_nonneg (-budget))
  have hc := (normalizedBoxPartitions_lengths N H rho hlarge hwhole i c).1
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarBoxGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem scalarTransfer_parameter_geometry {J : Type*} [Fintype J]
    (D : ℕ) (hD : 0 < D) (anchor lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    {p L : ℝ} (hp : 2 ≤ p) (hL : 1 ≤ L) (hDlog : (D : ℝ) ≤ Real.exp p)
    (hpoint : ∀ j t, t ∈ Finset.Ico (lo j) (hi j) →
      |((anchor j + (D : ℤ) * t : ℤ) : ℝ)| ≤ Real.exp p * L) :
    ∃ R : ℕ, (∀ j, hi j - lo j ≤ (R : ℤ)) ∧
      (R : ℝ) ≤ Real.exp (5 * p) * (L * Real.exp (-(2 * p))) ∧
      (∀ j, |((anchor j + (D : ℤ) * lo j : ℤ) : ℝ) / L| ≤ Real.exp (2 * p)) ∧
      (∀ j, |((anchor j + (D : ℤ) * hi j : ℤ) : ℝ) / L| ≤ Real.exp (2 * p)) := by
  have hLpos : 0 < L := by linarith
  have hep : 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hDF : (D : ℝ) ≤ Real.exp p * L := hDlog.trans (le_mul_of_one_le_right (Real.exp_pos p).le hL)
  have he2 : Real.exp (2 * p) = Real.exp p * Real.exp p := by rw [← Real.exp_add]; congr 1; ring
  have hdouble : 2 * (Real.exp p * L) ≤ Real.exp (2 * p) * L := by
    rw [he2]
    nlinarith [mul_le_mul_of_nonneg_right hep (mul_nonneg (Real.exp_pos p).le hLpos.le)]
  have hend j := affineIntegerInterval_endpoint_abs D (anchor j) (lo j) (hi j) (hlen j) hDF (hpoint j)
  have hlo j : |((anchor j + (D : ℤ) * lo j : ℤ) : ℝ)| ≤ Real.exp (2 * p) * L := by
    have hf : 0 ≤ Real.exp p * L := mul_nonneg (Real.exp_pos p).le hLpos.le
    exact (hend j).1.trans ((by linarith : Real.exp p * L ≤ 2 * (Real.exp p * L)).trans hdouble)
  have hhi j : |((anchor j + (D : ℤ) * hi j : ℤ) : ℝ)| ≤ Real.exp (2 * p) * L := (hend j).2.trans hdouble
  obtain ⟨R, hR, hRbound⟩ := exists_integerBox_width_bound lo hi hlen
    (by positivity : 0 ≤ 2 * (Real.exp (2 * p) * L))
    (fun j => affineIntegerInterval_width_le D hD (anchor j) (lo j) (hi j) (hlen j) (hlo j) (hhi j))
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · have hmul : Real.exp (5 * p) * (L * Real.exp (-(2 * p))) = Real.exp (3 * p) * L := by
      calc
        _ = (Real.exp (5 * p) * Real.exp (-(2 * p))) * L := by ring
        _ = _ := by rw [← Real.exp_add, show 5 * p + -(2 * p) = 3 * p by ring]
    rw [hmul]
    have hthree : Real.exp (3 * p) = Real.exp (2 * p) * Real.exp p := by
      rw [← Real.exp_add]; congr 1; ring
    apply hRbound.trans
    rw [hthree]
    have hm := mul_le_mul_of_nonneg_right hep (mul_nonneg (Real.exp_pos (2 * p)).le hLpos.le)
    nlinarith
  · intro j
    rw [abs_div, abs_of_pos hLpos]
    exact (div_le_iff₀ hLpos).mpr (hlo j)
  · intro j
    rw [abs_div, abs_of_pos hLpos]
    exact (div_le_iff₀ hLpos).mpr (hhi j)

theorem scalarTransfer_source_endpoints (a b : ℤ) (hab : a < b)
    {p q S : ℝ} (hp : 2 ≤ p) (hq : 0 ≤ q) (hS : 1 ≤ S)
    (hpoint : ∀ t ∈ Finset.Ico a b, |(t : ℝ)| ≤ Real.exp q * S) :
    |(a : ℝ)| ≤ Real.exp (q + p) * S ∧ |(b : ℝ)| ≤ Real.exp (q + p) * S := by
  have heq : 1 ≤ Real.exp q := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hq
  have hep : 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hF : (1 : ℝ) ≤ Real.exp q * S := by
    simpa only [one_mul] using mul_le_mul heq hS zero_le_one (Real.exp_pos q).le
  have hend := affineIntegerInterval_endpoint_abs 1 0 a b hab (by simpa only [Nat.cast_one] using hF) (by simpa only [Nat.cast_one, Int.cast_zero, one_mul, zero_add] using hpoint)
  simp only [Nat.cast_one, one_mul, zero_add] at hend
  have htwo : 2 * (Real.exp q * S) ≤ Real.exp (q + p) * S := by
    rw [Real.exp_add]
    have hm := mul_le_mul_of_nonneg_right hep (by positivity : 0 ≤ Real.exp q * S)
    nlinarith
  exact ⟨hend.1.trans ((by linarith : Real.exp q * S ≤ 2 * (Real.exp q * S)).trans htwo), hend.2.trans htwo⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineSecondaryMesh
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem exists_allocated_affine_secondary_mesh {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ z, sourceLo z < sourceHi z)
    (parLo parHi anchor : J → ℤ) (hpar : ∀ j, parLo j < parHi j) (D : ℕ) (hD : 0 < D)
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) {L C B A c rho sourceRatio parameterRatio U lengthLog beta : ℝ}
    (hL : 0 < L) (hH : ∀ i, 0 < H i) (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hc : 0 < c) (hrho : 0 < rho) (hsRatio : 0 ≤ sourceRatio) (hpRatio : 0 ≤ parameterRatio)
    (hU : 0 ≤ U) (hlength : 0 ≤ lengthLog) (hbeta : 0 < beta)
    (hsiteLarge : ∀ i, 4 ≤ rho * H i) (hsiteWhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    (hsiteRatio : ∀ i, (N i : ℝ) ≤ A * H i)
    (hbaseWidth : ∀ i, c * H i ≤ ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ))
    (hparamLo : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hparamHi : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (hsourceLo : ∀ j i, |(sourceLo (some j, i) : ℝ)| ≤ B * H i / L)
    (hsourceHi : ∀ j i, |(sourceHi (some j, i) : ℝ)| ≤ B * H i / L)
    (hboundaryU : 40 * (Fintype.card I : ℝ) * A / (rho * c) ≤ Real.exp U)
    (hmovementU : 1 + (Fintype.card J : ℝ) * (C + B) ≤ Real.exp U)
    (hsourceU : sourceRatio ≤ Real.exp U) (hparameterU : parameterRatio ≤ Real.exp U)
    (hbetaU : beta⁻¹ ≤ Real.exp U)
    (hsourceWidth : ∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      sourceRatio * ((sourceHi z - sourceLo z).toNat : ℝ))
    (hparameterWidth : ∀ j, L / (D : ℝ) ≤ parameterRatio * ((parHi j - parLo j).toNat : ℝ))
    (hsourceScale : ∀ z : Option J × I, 4 * Real.exp (4 * U + 18 + lengthLog) ≤
      smoothPairCoefficientScale (H z.2) L z.1)
    (hparameterScale : 4 * Real.exp (4 * U + 18 + lengthLog) ≤ L / (D : ℝ)) :
    let P := normalizedBoxPartitions N H rho hsiteLarge hsiteWhole
    ∃ (S : ∀ z, FiniteProgressionPartition (sourceHi z - sourceLo z).toNat)
      (T : ∀ j, FiniteProgressionPartition (parHi j - parLo j).toNat),
    (∀ z cs, (S z).step cs = 1) ∧ (∀ z cs, 0 < (S z).length cs) ∧
    (∀ j ct, (T j).step ct = 1) ∧ (∀ j ct, 0 < (T j).length ct) ∧
    (∀ z cs, Real.exp lengthLog ≤ ((S z).length cs : ℝ)) ∧
    (∀ j ct, Real.exp lengthLog ≤ ((T j).length ct : ℝ)) ∧
    ((integerBoxUniformWeights parLo parHi hpar).prod
      (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P
        (fun tz => (integerBoxMesh sourceLo sourceHi S tz.2, integerBoxMesh parLo parHi T tz.1))
        (fun tz => smoothAffineSample (fun j => anchor j + (D : ℤ) * (tz.1 j).val)
          (fun i => (tz.2 i).val))) ≤ beta := by
  intro P
  let boundary := 40 * (Fintype.card I : ℝ) * A / (rho * c)
  let movement := 1 + (Fintype.card J : ℝ) * (C + B)
  let M := secondaryMovementBudget movement sourceRatio parameterRatio
  let margin := secondaryBoundaryMargin boundary beta
  let delta := secondaryMeshDelta boundary M beta
  have hb : 0 ≤ boundary := by dsimp only [boundary]; positivity
  have hm : 0 ≤ movement := by dsimp only [movement]; positivity
  obtain ⟨hmargin, _, hpay, hdelta, _, hmove, hsw, hpw⟩ :=
    secondaryMesh_geometry hb hm hsRatio hpRatio hbeta
  have hinv := secondaryMesh_geometry_inverse hb hm hsRatio hpRatio hbeta hU
    hboundaryU hmovementU hsourceU hparameterU hbetaU
  change 0 < margin at hmargin
  change 0 < delta at hdelta
  change delta * movement ≤ margin at hmove
  change delta * sourceRatio ≤ 1 at hsw
  change delta * parameterRatio ≤ 1 at hpw
  have hsLarge (z : Option J × I) : 4 ≤ delta * smoothPairCoefficientScale (H z.2) L z.1 :=
    normalizedMesh_scale_large hdelta hinv.2 hlength (hsourceScale z)
  have hsWhole (z : Option J × I) : delta * smoothPairCoefficientScale (H z.2) L z.1 ≤
      2 * ((sourceHi z - sourceLo z).toNat : ℝ) :=
    normalizedMesh_upper_of_ratio _ hdelta.le hsw (hsourceWidth z)
  have htLarge (_j : J) : 4 ≤ delta * (L / (D : ℝ)) :=
    normalizedMesh_scale_large hdelta hinv.2 hlength hparameterScale
  have htWhole (j : J) : delta * (L / (D : ℝ)) ≤ 2 * ((parHi j - parLo j).toNat : ℝ) :=
    normalizedMesh_upper_of_ratio _ hdelta.le hpw (hparameterWidth j)
  let S := normalizedBoxPartitions (fun z => (sourceHi z - sourceLo z).toNat)
    (fun z => smoothPairCoefficientScale (H z.2) L z.1) delta hsLarge hsWhole
  let T := normalizedBoxPartitions (fun j => (parHi j - parLo j).toNat)
    (fun _ => L / (D : ℝ)) delta htLarge htWhole
  refine ⟨S, T, normalizedBoxPartitions_step _ _ _ _ _, normalizedBoxPartitions_positive _ _ _ _ _,
    normalizedBoxPartitions_step _ _ _ _ _, normalizedBoxPartitions_positive _ _ _ _ _, ?_, ?_, ?_⟩
  · exact normalizedBoxPartitions_exp_lengths _ _ delta (4 * U + 18) lengthLog hdelta hinv.2
      hsourceScale hsLarge hsWhole
  · exact normalizedBoxPartitions_exp_lengths _ _ delta (4 * U + 18) lengthLog hdelta hinv.2
      (fun _ => hparameterScale) htLarge htWhole
  · have hround (i : I) : 1 ≤ margin * H i :=
      secondaryMesh_rounding_of_scale hmargin hinv.1 hU hlength (hsourceScale (none,i))
    have hbad := concrete_affine_mesh_boundary_probability sourceLo sourceHi hsource
      parLo parHi anchor hpar D hD lo N H hL hH hC hB hA hc hrho hmargin
      hsiteLarge hsiteWhole hsiteRatio hbaseWidth hround hparamLo hparamHi hsourceLo hsourceHi
      hsLarge hsWhole htLarge htWhole hmove
    apply hbad.trans
    change 40 * (Fintype.card I : ℝ) * A * margin / (rho * c) ≤ beta
    calc
      _ = boundary * margin := by dsimp only [boundary]; ring
      _ ≤ beta := hpay

end Erdos3

end

end OAI
end

