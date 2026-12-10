import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ProductFrequencies
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefreeInversionPairing

section

open scoped BigOperators
open Matrix OnePoint

namespace BlomerPascadiResearch

noncomputable section

local instance {F : Type*} : DecidableEq (OnePoint F) := Classical.decEq _

noncomputable def projectiveBox (F : Type*) [Field F] [DecidableEq F] [Fintype F] (H : ℕ) :
    Matrix (OnePoint F) (OnePoint F) ℂ := translationMatrixSum (integerTranslation F) H

noncomputable def inversionSandwich (F : Type*) [Field F] [DecidableEq F] [Fintype F] (H : ℕ) :
    Matrix (OnePoint F) (OnePoint F) ℂ :=
  (projectiveBox F H).conjTranspose * projectiveR (primeInversion F) * (projectiveBox F H).conjTranspose

noncomputable def normalizedBoxWeight (H : ℕ) (i : ℤ) : ℂ := (shiftPairCount H i : ℂ) / (H : ℂ)

theorem box_weight_le_one {H : ℕ} (hH : 0 < H) (i : ℤ) : ‖normalizedBoxWeight H i‖ ≤ 1 := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  rw [normalizedBoxWeight, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hp]
  exact_mod_cast shift_pair_count_le H i

noncomputable def projectiveShiftMoment (F : Type*) [Field F] [DecidableEq F] [Fintype F] (H : ℕ) : ℂ :=
  ∑ i ∈ symmetricInterval H, ∑ j ∈ symmetricInterval H, ∑ k ∈ symmetricInterval H, ∑ r ∈ symmetricInterval H,
    (normalizedBoxWeight H i * normalizedBoxWeight H j * normalizedBoxWeight H k * normalizedBoxWeight H r) *
    (projectiveReducedTrace (fourProjectiveSteps (F := F) i j k r) : ℂ)

/-- Exact fourth-moment amplification, with no smoothing or remainder term. -/
theorem projective_sandwich_fourth (F : Type*) [Field F] [DecidableEq F] [Fintype F] (H : ℕ) (hH : 0 < H) :
    (((inversionSandwich F H).conjTranspose * inversionSandwich F H) ^ 2).trace =
      (H : ℂ) ^ 4 * projectiveShiftMoment F H := by
  classical
  let A := projectiveBox F H
  let V := projectiveR (primeInversion F)
  let U := integerTranslation F
  let M (k : ℤ) := V * U k
  let w := normalizedBoxWeight H
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnormal : A * A.conjTranspose = A.conjTranspose * A :=
    translation_sum_normal U H integer_translation_adjoint integer_translation_add
  have hnormal' : A.conjTranspose * A.conjTranspose.conjTranspose =
      A.conjTranspose.conjTranspose * A.conjTranspose := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hnormal.symm
  have hgram : A.conjTranspose * A = ∑ k ∈ symmetricInterval H, shiftPairCount H k • U k :=
    translation_sum_gram U H integer_translation_adjoint integer_translation_add
  have hVD : V * (A.conjTranspose * A) = (H : ℂ) • ∑ k ∈ symmetricInterval H, w k • M k := by
    rw [hgram, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, smul_smul]
    change shiftPairCount H k • M k = ((H : ℂ) * ((shiftPairCount H k : ℂ) / H)) • M k
    rw [show (H : ℂ) * ((shiftPairCount H k : ℂ) / H) = (shiftPairCount H k : ℂ) by field_simp,
      Nat.cast_smul_eq_nsmul]
  have hs : ∀ i j k r, (M r * M k * M j * M i).trace =
      (projectiveReducedTrace (fourProjectiveSteps (F := F) i j k r) : ℂ) :=
    fun i j k r => inversion_translation_word i j k r
  change (((A.conjTranspose * V * A.conjTranspose).conjTranspose *
    (A.conjTranspose * V * A.conjTranspose)) ^ 2).trace = _
  rw [trace_amplified_fourth _ _ inversion_self_adjoint hnormal', Matrix.conjTranspose_conjTranspose,
    hnormal, hVD, smul_pow, Matrix.trace_smul, smul_eq_mul, trace_four_weighted]
  simp only [hs, projectiveShiftMoment, w]

end

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

noncomputable def squarefreeBox (q H : ℕ) : Matrix (ProductLine q) (ProductLine q) ℂ :=
  translationMatrixSum (simultaneousTranslation q) H

noncomputable def squarefreeSandwich (q H : ℕ) : Matrix (ProductLine q) (ProductLine q) ℂ :=
  (squarefreeBox q H).conjTranspose * simultaneousInversion q * (squarefreeBox q H).conjTranspose

noncomputable def productWordTrace (q : ℕ) (i j k r : ℤ) : ℂ :=
  ∏ p : q.primeFactors, (projectiveReducedTrace (fourProjectiveSteps (F := ZMod (p : ℕ)) i j k r) : ℂ)

noncomputable def productShiftMoment (q H : ℕ) : ℂ :=
  ∑ i ∈ symmetricInterval H, ∑ j ∈ symmetricInterval H, ∑ k ∈ symmetricInterval H, ∑ r ∈ symmetricInterval H,
    (normalizedBoxWeight H i * normalizedBoxWeight H j * normalizedBoxWeight H k * normalizedBoxWeight H r) *
      productWordTrace q i j k r

theorem product_inversion_word (q : ℕ) (i j k r : ℤ) :
    let M (h : ℤ) := simultaneousInversion q * simultaneousTranslation q h
    (M r * M k * M j * M i).trace = productWordTrace q i j k r := by
  dsimp only
  simp only [simultaneousInversion, simultaneousTranslation, productR_mul, productR_trace,
    productWordTrace, fourProjectiveSteps, mul_assoc]

/-- Exact fourth-moment amplification, with no smoothing or remainder term. -/
theorem product_sandwich_fourth (q H : ℕ) (hH : 0 < H) :
    (((squarefreeSandwich q H).conjTranspose * squarefreeSandwich q H) ^ 2).trace =
      (H : ℂ) ^ 4 * productShiftMoment q H := by
  classical
  let A := squarefreeBox q H
  let V := simultaneousInversion q
  let U := simultaneousTranslation q
  let M (k : ℤ) := V * U k
  let w := normalizedBoxWeight H
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnormal : A * A.conjTranspose = A.conjTranspose * A :=
    translation_sum_normal U H (simultaneous_translation_adjoint q) (simultaneous_translation_add q)
  have hnormal' : A.conjTranspose * A.conjTranspose.conjTranspose =
      A.conjTranspose.conjTranspose * A.conjTranspose := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hnormal.symm
  have hgram : A.conjTranspose * A = ∑ k ∈ symmetricInterval H, shiftPairCount H k • U k :=
    translation_sum_gram U H (simultaneous_translation_adjoint q) (simultaneous_translation_add q)
  have hVD : V * (A.conjTranspose * A) = (H : ℂ) • ∑ k ∈ symmetricInterval H, w k • M k := by
    rw [hgram, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, smul_smul]
    change shiftPairCount H k • M k = ((H : ℂ) * ((shiftPairCount H k : ℂ) / H)) • M k
    rw [show (H : ℂ) * ((shiftPairCount H k : ℂ) / H) = (shiftPairCount H k : ℂ) by field_simp,
      Nat.cast_smul_eq_nsmul]
  have hs : ∀ i j k r, (M r * M k * M j * M i).trace =
      productWordTrace q i j k r :=
    fun i j k r => product_inversion_word q i j k r
  change (((A.conjTranspose * V * A.conjTranspose).conjTranspose *
    (A.conjTranspose * V * A.conjTranspose)) ^ 2).trace = _
  rw [trace_amplified_fourth _ _ (simultaneous_inversion_adjoint q) hnormal', Matrix.conjTranspose_conjTranspose,
    hnormal, hVD, smul_pow, Matrix.trace_smul, smul_eq_mul, trace_four_weighted]
  simp only [hs, productShiftMoment, w]


end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

private theorem sum_multiplier {q H : ℕ} [NeZero q] (hH : 0 < H) (m : ℕ) :
    (∑ h ∈ Finset.range H, ZMod.stdAddChar ((m : ZMod q) * (h : ZMod q))) =
      (H : ℂ) * shortMultiplier q H m := by
  unfold shortMultiplier
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  field_simp

theorem squarefree_box_modes {q H : ℕ} [NeZero q] (hq : Squarefree q) (hH : 0 < H)
    (m : ℕ) (hm : IsUnit (m : ZMod q)) :
    squarefreeBox q H *ᵥ productBasis hq (m : ZMod q) =
      ((H : ℂ) * shortMultiplier q H m) • productBasis hq (m : ZMod q) ∧
    (squarefreeBox q H).conjTranspose *ᵥ productBasis hq (-(m : ZMod q)) =
      ((H : ℂ) * shortMultiplier q H m) • productBasis hq (-(m : ZMod q)) := by
  unfold squarefreeBox translationMatrixSum
  constructor
  · rw [Matrix.sum_mulVec, ← sum_multiplier hH, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Int.cast_natCast] using product_translation_basis hq (i : ℤ) (m : ZMod q) hm
  · rw [Matrix.conjTranspose_sum, Matrix.sum_mulVec, ← sum_multiplier hH, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [simultaneous_translation_adjoint, product_translation_basis hq _ _ hm.neg,
      Int.cast_neg, Int.cast_natCast, neg_mul_neg]

theorem squarefree_box_real (q H : ℕ) : (squarefreeBox q H).transpose = (squarefreeBox q H).conjTranspose := by
  unfold squarefreeBox translationMatrixSum
  rw [Matrix.transpose_sum, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => productR_real _)

private theorem scale_modes {X : Type*} [Fintype X] (M : Matrix X X ℂ) (s : Finset ℕ)
    (F : ℕ → X → ℂ) (a μ : ℕ → ℂ) (H : ℂ) (he : ∀ m ∈ s, M *ᵥ F m = (H * μ m) • F m)
    (hn : ∀ m ∈ s, μ m ≠ 0) :
    M *ᵥ (∑ m ∈ s, (a m / μ m) • F m) = H • ∑ m ∈ s, a m • F m := by
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mulVec_smul, he m hm, smul_smul, smul_smul]
  congr 1
  field_simp [hn m hm]

private theorem squarefree_box_recovers {q H L : ℕ} [NeZero q] (hq : Squarefree q) (hH : 0 < H)
    (hphase : 6 * L * (H - 1) ≤ q) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L)
    (hunit : ∀ m ∈ s, IsUnit (m : ZMod q)) (a : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) :
    ∃ b : ℕ → ℂ, (∀ m ∈ s, ‖b m‖ ≤ 2) ∧
      squarefreeBox q H *ᵥ productPacket hq s (fun m => (m : ZMod q)) b =
        (H : ℂ) • productPacket hq s (fun m => (m : ZMod q)) a ∧
      (squarefreeBox q H).conjTranspose *ᵥ productPacket hq s (fun m => -(m : ZMod q)) b =
        (H : ℂ) • productPacket hq s (fun m => -(m : ZMod q)) a := by
  let μ (m : ℕ) : ℂ := shortMultiplier q H m
  have hlow (m : ℕ) (hm : m ∈ s) : (1 / 2 : ℝ) ≤ ‖μ m‖ :=
    short_multiplier_lower hH ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (hs m hm))).trans hphase)
  have hn (m : ℕ) (hm : m ∈ s) : μ m ≠ 0 := norm_pos_iff.mp (by linarith [hlow m hm])
  refine ⟨fun m => a m / μ m, ?_, ?_⟩
  · intro m hm
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn m hm))]
    linarith [hlow m hm, ha m hm]
  · simp only [product_packet_as_vector]
    exact ⟨scale_modes (squarefreeBox q H) s (fun m => productBasis hq (m : ZMod q)) a μ (H : ℂ)
      (fun m hm => (squarefree_box_modes hq hH m (hunit m hm)).1) hn,
      scale_modes (squarefreeBox q H).conjTranspose s (fun m => productBasis hq (-(m : ZMod q))) a μ (H : ℂ)
        (fun m hm => (squarefree_box_modes hq hH m (hunit m hm)).2) hn⟩

theorem squarefree_bilinear_sandwich {q H L : ℕ} [NeZero q] (hq : Squarefree q) (hH : 0 < H)
    (hphase : 6 * L * (H - 1) ≤ q) (s t : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L)
    (ht : ∀ n ∈ t, n ≤ L) (hs0 : ∀ m ∈ s, IsUnit (m : ZMod q)) (ht0 : ∀ n ∈ t, IsUnit (n : ZMod q))
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1) :
    ∃ a' b' : ℕ → ℂ, (∀ m ∈ s, ‖a' m‖ ≤ 2) ∧ (∀ n ∈ t, ‖b' n‖ ≤ 2) ∧
      (H : ℂ) ^ 2 * (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel q m n) =
        productPacket hq s (fun m => (m : ZMod q)) a' ⬝ᵥ
          (squarefreeSandwich q H *ᵥ productPacket hq t (fun n => -(n : ZMod q)) b') := by
  obtain ⟨a', ha', hf, _⟩ := squarefree_box_recovers hq hH hphase s hs hs0 a ha
  obtain ⟨b', hb', _, hg⟩ := squarefree_box_recovers hq hH hphase t ht ht0 b hb
  refine ⟨a', b', ha', hb', ?_⟩
  let A := squarefreeBox q H
  let V := simultaneousInversion q
  let f := productPacket hq s (fun m => (m : ZMod q)) a
  let g := productPacket hq t (fun n => -(n : ZMod q)) b
  let F := productPacket hq s (fun m => (m : ZMod q)) a'
  let G := productPacket hq t (fun n => -(n : ZMod q)) b'
  change A *ᵥ F = (H : ℂ) • f at hf
  change A.conjTranspose *ᵥ G = (H : ℂ) • g at hg
  rw [squarefree_frozen_projective hq s t a b ht0]
  change (H : ℂ) ^ 2 * (f ⬝ᵥ (V *ᵥ g)) = F ⬝ᵥ ((A.conjTranspose * V * A.conjTranspose) *ᵥ G)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, ← squarefree_box_real q H, Matrix.dotProduct_transpose_mulVec, hf,
    dotProduct_smul, dotProduct_comm (V *ᵥ g) f]
  simp only [smul_eq_mul]; ring

end BlomerPascadiResearch

end
