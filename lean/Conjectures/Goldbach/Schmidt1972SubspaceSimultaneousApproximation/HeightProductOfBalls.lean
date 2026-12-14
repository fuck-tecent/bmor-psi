import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSliceBound

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.ProductOfBalls
section

open MeasureTheory Measure Set ENNReal
open scoped Real

noncomputable def gaussPi {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ∑ i, (x i) ^ 2))

theorem measurable_gaussPi {ι : Type*} [Fintype ι] : Measurable (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  unfold gaussPi; fun_prop

theorem gaussPi_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi x ≤ 1 := by
  rw [gaussPi, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  have h : (0 : ℝ) ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.pi_pos]

theorem gaussPi_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi (-x) = gaussPi x := by
  have h : ∑ i, ((-x) i) ^ 2 = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
  rw [gaussPi, gaussPi, h]

theorem gaussPi_eq_gaussDensity {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    gaussPi x = gaussDensity (WithLp.toLp 2 x : EuclideanSpace ℝ ι) := by
  rw [gaussPi, gaussDensity_def, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem logConcave_gaussPi {ι : Type*} [Fintype ι] : LogConcave (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  intro a b ha hb hab x y
  have hkey : ∑ i, ((a • x + b • y) i) ^ 2 ≤ a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x i - y i), mul_nonneg ha.le hb.le]
  rw [gaussPi, gaussPi, gaussPi, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

noncomputable def ballRadius (n : ℕ) : ℝ := unitVolumeRadius (EuclideanSpace ℝ (Fin n))

theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := unitVolumeRadius_pos

theorem volume_ball_euclideanSpace_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    volume (Metric.ball (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ β) 1) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hpre : f ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ β) 1)
      = Metric.ball (0 : EuclideanSpace ℝ α) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  rw [← hpre, f.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]

theorem unitVolumeRadius_euclideanSpace (α : Type*) [Fintype α] :
    unitVolumeRadius (EuclideanSpace ℝ α) = ballRadius (Fintype.card α) := by
  rw [ballRadius, unitVolumeRadius, unitVolumeRadius,
    volume_ball_euclideanSpace_congr (Fintype.equivFin α)]
  simp

theorem hasSliceBound_ballPi (α : Type*) [Fintype α] :
    HasSliceBound (volume : Measure (α → ℝ)) gaussPi
      {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    measurable_gaussDensity measurableSet_closedBall
    (hasSliceBound_unitVolumeBall (E := EuclideanSpace ℝ α))
  have hdens : (fun x : α → ℝ =>
      gaussDensity ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm x)) = gaussPi :=
    funext fun x => (gaussPi_eq_gaussDensity x).symm
  have hset : (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ α) (unitVolumeRadius (EuclideanSpace ℝ α))
      = {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      unitVolumeRadius_euclideanSpace,
      Real.sqrt_le_left (unitVolumeRadius_euclideanSpace α ▸
        (unitVolumeRadius_pos (E := EuclideanSpace ℝ α)).le)]
    simp
  rw [hdens, hset] at h
  exact h

theorem hasSliceBound_univ_of_le_one {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} {g : E → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) {Q : Set E} (hQ : ∀ x, x ∈ Q) :
    HasSliceBound μ g Q := by
  intro A _ _ _
  calc ∫⁻ x in A, g x ∂μ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => hg x
    _ = μ A := setLIntegral_one A
    _ = μ (A ∩ Q) := by rw [Set.inter_eq_self_of_subset_left fun x _ => hQ x]

theorem convex_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hpt : ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x (f j) - y (f j)), mul_nonneg ha hb]
  calc ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := hpt
    _ ≤ a * c + b * c := by gcongr <;> [exact hx; exact hy]
    _ = c := by rw [← add_mul, hab, one_mul]

theorem measurableSet_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    MeasurableSet {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} :=
  measurableSet_le (by fun_prop) measurable_const

theorem neg_mem_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ)
    {x : ι → ℝ} (hx : x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c}) :
    -x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  have h : ∑ j : S, ((-x) (f j)) ^ 2 = ∑ j : S, (x (f j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp
  change ∑ j : S, ((-x) (f j)) ^ 2 ≤ c
  rw [h]; exact hx

def prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (ι → ℝ) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBallPi_eq_iInter {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBallPi blk = ⋂ k : κ, {x : ι → ℝ | ∑ j : {j : ι // blk j = k}, (x (Subtype.val j)) ^ 2
      ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2} := by
  ext x; simp [prodBallPi]

theorem measurableSet_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact MeasurableSet.iInter fun k => measurableSet_setOf_sum_sq_le _ _

theorem convex_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact convex_iInter fun k => convex_setOf_sum_sq_le _ _

theorem neg_mem_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : ι → ℝ} (hx : x ∈ prodBallPi blk) :
    -x ∈ prodBallPi blk := by
  rw [prodBallPi_eq_iInter] at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  exact fun k => neg_mem_setOf_sum_sq_le _ _ (hx k)

theorem hasPrekopaLeindler_euclideanSpace' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ α)) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card α)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin α)
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

theorem hasPrekopaLeindler_pi' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (α → ℝ)) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    (hasPrekopaLeindler_euclideanSpace' α)

theorem hasPrekopaLeindler_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasPrekopaLeindler (volume : Measure E) := by
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

private theorem hasSliceBound_prodBallPi_aux.{u} {κ : Type*} [DecidableEq κ] [Countable κ]
    (n : ℕ) :
    ∀ (α : Type u) [Fintype α] (blk : α → κ),
      Fintype.card α ≤ n →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
  have hempty : ∀ (α : Type u) [Fintype α] (blk : α → κ), IsEmpty α →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
    intro α _ blk hα
    refine hasSliceBound_univ_of_le_one gaussPi_le_one fun x k => ?_
    have h : (Finset.univ : Finset {j : α // blk j = k}) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ => hα.elim j.1
    change ∑ j : {j : α // blk j = k}, (x j) ^ 2 ≤ _
    rw [h, Finset.sum_empty]
    exact sq_nonneg _
  induction n with
  | zero =>
    intro α _ blk hcard
    exact hempty α blk (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro α _ blk hcard
    rcases isEmpty_or_nonempty α with hα | hα
    · exact hempty α blk hα
    obtain ⟨j₀⟩ := hα
    have hcards : 0 < Fintype.card {j : α // blk j = blk j₀} :=
      Fintype.card_pos_iff.mpr ⟨⟨j₀, rfl⟩⟩
    have hcardt : Fintype.card {j : α // ¬ (blk j = blk j₀)} ≤ n := by
      have h := Fintype.card_subtype_compl (fun j : α => blk j = blk j₀)
      omega
    let L : (α → ℝ) ≃ₗ[ℝ]
        (({j : α // blk j = blk j₀} → ℝ) × ({j : α // ¬ (blk j = blk j₀)} → ℝ)) :=
      { Equiv.piEquivPiSubtypeProd (fun j : α => blk j = blk j₀) (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let blkt : {j : α // ¬ (blk j = blk j₀)} → κ := fun j => blk j.val
    have hMP : MeasurePreserving L (volume : Measure (α → ℝ))
        (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
          × (({j : α // ¬ (blk j = blk j₀)}) → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : α => (volume : Measure ℝ))
        (fun j : α => blk j = blk j₀)
    have hsymm : Measurable L.symm :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ)
        (fun j : α => blk j = blk j₀)).symm.measurable
    have hprod : HasSliceBound (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ)))
        (fun q => gaussPi q.1 * gaussPi q.2)
        ({y : {j : α // blk j = blk j₀} → ℝ |
            ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
          ×ˢ prodBallPi blkt) := by
      rw [Measure.volume_eq_prod]
      exact HasSliceBound.prod measurable_gaussPi gaussPi_neg logConcave_gaussPi
        measurable_gaussPi (measurableSet_prodBallPi blkt) (convex_prodBallPi blkt)
        (fun _ hz => neg_mem_prodBallPi blkt hz)
        (hasPrekopaLeindler_pi' _) (hasPrekopaLeindler_pi' _)
        (hasSliceBound_ballPi _) (ih _ blkt hcardt)
    have hdens : (fun x : α → ℝ => gaussPi (L x).1 * gaussPi (L x).2) = gaussPi := by
      funext x
      have h1 : ∑ j : {j : α // blk j = blk j₀}, ((L x).1 j) ^ 2
          = ∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2 := rfl
      have h2 : ∑ j : {j : α // ¬ (blk j = blk j₀)}, ((L x).2 j) ^ 2
          = ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 := rfl
      have hsum : ∑ i, (x i) ^ 2
          = (∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2)
            + ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      rw [gaussPi, gaussPi, gaussPi, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        h1, h2, hsum]
      congr 2
      ring
    have hiff : ∀ (x : α → ℝ) (k : κ), k ≠ blk j₀ →
        ((∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}, (x j.1.1) ^ 2
            ≤ ballRadius (Fintype.card {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}) ^ 2)
          ↔ (∑ j : {j : α // blk j = k}, (x j.1) ^ 2
            ≤ ballRadius (Fintype.card {j : α // blk j = k}) ^ 2)) := by
      intro x k hk
      let e : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k} ≃ {j : α // blk j = k} :=
        { toFun := fun j => ⟨j.1.1, j.2⟩
          invFun := fun j => ⟨⟨j.1, fun hcon => hk (by rw [← j.2, hcon])⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun j => (x j.1.1) ^ 2) (fun j => (x j.1) ^ 2)
        (fun _ => rfl), Fintype.card_congr e]
    have hset : (L : (α → ℝ) → _) ⁻¹' ({y : {j : α // blk j = blk j₀} → ℝ |
          ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
        ×ˢ prodBallPi blkt) = prodBallPi blk := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ k
        by_cases hk : k = blk j₀
        · subst hk; exact h1
        · exact (hiff x k hk).mp (h2 k)
      · intro h
        exact ⟨h (blk j₀), fun k => by
          by_cases hk : k = blk j₀
          · subst hk
            have hz : (Finset.univ :
                Finset {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀}) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun j _ => j.1.2 j.2
            change ∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀},
              ((L x).2 j) ^ 2 ≤ _
            rw [hz, Finset.sum_empty]
            exact sq_nonneg _
          · exact (hiff x k hk).mpr (h k)⟩
    have hmeasg : Measurable (fun q : (({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ) => gaussPi q.1 * gaussPi q.2) :=
      (measurable_gaussPi.comp measurable_fst).mul (measurable_gaussPi.comp measurable_snd)
    have hfin := HasSliceBound.of_measurePreserving L hMP hsymm hmeasg
      ((measurableSet_setOf_sum_sq_le (fun j : {j : α // blk j = blk j₀} => j) _).prod
        (measurableSet_prodBallPi blkt)) hprod
    rw [hdens, hset] at hfin
    exact hfin

theorem hasSliceBound_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (ι → ℝ)) gaussPi (prodBallPi blk) :=
  hasSliceBound_prodBallPi_aux (Fintype.card ι) ι blk le_rfl

def prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBall_eq_preimage {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBall blk = (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk := rfl

theorem measurableSet_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (PiLp.volume_preserving_ofLp ι).measurable (measurableSet_prodBallPi blk)

theorem convex_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (convex_prodBallPi blk).linear_preimage
    (WithLp.linearEquiv 2 ℝ (ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ))

theorem neg_mem_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ prodBall blk) : -x ∈ prodBall blk := by
  rw [prodBall_eq_preimage] at hx ⊢
  have hneg : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) (-x) = -((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x) :=
    map_neg _ _
  simpa [Set.mem_preimage, hneg] using neg_mem_prodBallPi blk hx

theorem hasSliceBound_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (EuclideanSpace ℝ ι)) gaussDensity (prodBall blk) := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (ι → ℝ))
    (PiLp.volume_preserving_ofLp ι) (PiLp.volume_preserving_toLp ι).measurable
    measurable_gaussPi (measurableSet_prodBallPi blk) (hasSliceBound_prodBallPi blk)
  have hdens : (fun x : EuclideanSpace ℝ ι =>
      gaussPi ((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x)) = gaussDensity := by
    funext x
    rw [gaussPi_eq_gaussDensity]
    rfl
  have hset : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk = prodBall blk := rfl
  rw [hdens, hset] at h
  exact h
