import Mathlib
import Conjectures.Erdos.P1101.LatticeDet

noncomputable section

open scoped Classical InnerProductSpace
open Module Finset

namespace Conjectures.Erdos.P1101

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type} {L H : Grid E} {f : E} {p q : ℕ} {X D R : ℝ}

def exclusionRate (r : ℕ) : ℝ := 1 / (1000 * ((r : ℝ) + 1) ^ 2)

def outerOp (x y : E) : E →ₗ[ℝ] E := (innerSL ℝ y).toLinearMap.smulRight x

def symOuter (x y : E) : E →ₗ[ℝ] E := outerOp x y + outerOp y x

theorem outerOp_apply (x y z : E) : outerOp x y z = inner ℝ y z • x := rfl

theorem outerOp_norm (x y z : E) : ‖outerOp x y z‖ = |inner ℝ y z| * ‖x‖ := by
  rw [outerOp_apply, norm_smul, Real.norm_eq_abs]

theorem symOuter_symmetric (x y : E) : (symOuter x y).IsSymmetric := by
  intro left right
  simp only [symOuter, LinearMap.add_apply, outerOp_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm left x, real_inner_comm left y]
  ring

theorem symOuter_mem (x y z : E) : symOuter x y z ∈ Submodule.span ℝ ({x, y} : Set E) := by
  let plane := Submodule.span ℝ ({x, y} : Set E)
  exact plane.add_mem (plane.smul_mem _ (Submodule.subset_span (by simp : x ∈ ({x,y} : Set E))))
    (plane.smul_mem _ (Submodule.subset_span (by simp : y ∈ ({x,y} : Set E))))

def frameStep (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 4 * q + ((k : ℝ) + 1) * frameStep q k

def frameBound (q : ℕ) : ℝ := frameStep q q

theorem frameStep_nonneg (q k : ℕ) : 0 ≤ frameStep q k := by
  induction k with
  | zero => simp [frameStep]
  | succ k ih => rw [frameStep]; positivity

private theorem round_in_frame {k : ℕ} {vec : Fin k → E} {bound : ℝ}
    (hvec : ∀ idx, vec idx ∈ H) (hb : ∀ idx, ‖vec idx‖ ≤ bound)
    {point : E} (hp : point ∈ Submodule.span ℝ (Set.range vec)) :
    ∃ member ∈ Submodule.span ℤ (Set.range vec), member ∈ H ∧ ‖point - member‖ ≤ k * bound := by
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  let member := ∑ idx, ⌊coeff idx⌋ • vec idx
  have hm : member ∈ Submodule.span ℤ (Set.range vec) :=
    Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self idx))
  refine ⟨member, hm, H.sum_mem fun idx _ => H.smul_mem _ (hvec idx), ?_⟩
  unfold member
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (k : ℝ) * bound = ∑ _idx : Fin k, bound := by simp
  rw [he]
  apply sum_le_sum
  intro idx _
  rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs,
    ← Int.fract, abs_of_nonneg (Int.fract_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hb idx)

variable [FiniteDimensional ℝ E]

def residuePlane (L : Grid E) (f : E) (r : ℕ) (X : ℝ) (b : ℕ) : Prop :=
  ∃ H ≤ L, gridRank H ≤ r ∧ covol H ≤ X ∧ ∃ z ∈ L, f + (b : ℝ) • z ∈ realHull H

private theorem frame_next (hL : locallyFiniteGrid L) (hs : isStable L) (hle : H ≤ L)
    (hr : gridRank H ≤ q) (hc : covol H ≤ X) (hx : 1 ≤ X) {k : ℕ} (hk : k < gridRank H)
    {vec : Fin k → E} (hi : LinearIndependent ℝ vec) (hm : ∀ idx, vec idx ∈ H)
    (hb : ∀ idx, ‖vec idx‖ ≤ frameStep q k * X) :
    ∃ point ∈ H, point ∉ Submodule.span ℝ (Set.range vec) ∧ ‖point‖ ≤ frameStep q (k + 1) * X := by
  let prev := Submodule.span ℤ (Set.range vec)
  have hprev : prev ≤ H := Submodule.span_le.mpr (Set.range_subset_iff.mpr hm)
  have he : realHull prev = Submodule.span ℝ (Set.range vec) := Submodule.span_span_of_tower ℤ ℝ _
  have hdim : gridRank prev = k := by rw [gridRank, he, finrank_span_eq_card hi, Fintype.card_fin]
  have hH := grid_down hL hle
  have hsplit := grid_rank_drop hH hprev
  obtain ⟨hfin, hvol⟩ := grid_drop hH hprev
  let projected := gridImage (offHull prev) H
  have hlow := (grid_stable_iff hL).mp hs (insideSat H prev) (le_trans inf_le_left hle)
  have hcap : covol projected ≤ X := by
    refine le_trans ?_ hc
    rw [hvol]
    exact le_mul_of_one_le_left (grid_pos hfin).le hlow
  obtain ⟨image, ⟨point, hp, heq⟩, hn, hnorm⟩ := grid_short_vector hfin (by omega)
  change offHull prev point = image at heq
  subst image
  have hshort : ‖offHull prev point‖ ≤ 4 * (q : ℝ) * X := by
    apply hnorm.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (grid_image_rank_le _ H).trans hr)
      (by norm_num)) (max_le hx hcap) (by positivity) (by positivity)
  let shadow := (realHull prev).starProjection point
  have hshadow : shadow ∈ Submodule.span ℝ (Set.range vec) := he ▸
    ((realHull prev).starProjection_apply_mem point)
  obtain ⟨member, hm', hin, hd⟩ := round_in_frame hm hb hshadow
  refine ⟨point - member, H.sub_mem hp hin, ?_, ?_⟩
  · rw [← he, ← grid_off_eq_zero, map_sub, (grid_off_eq_zero prev).mpr (grid_le_hull prev hm'), sub_zero]
    exact hn
  · have hsum : point - member = offHull prev point + (shadow - member) := by
      rw [grid_off_apply]; unfold shadow; abel
    rw [hsum, frameStep]
    refine (norm_add_le _ _).trans ((add_le_add hshort hd).trans ?_)
    nlinarith only [mul_nonneg (frameStep_nonneg q k) (by linarith : 0 ≤ X)]

theorem short_spanning_frame (hL : locallyFiniteGrid L) (hs : isStable L) (hle : H ≤ L)
    (hr : gridRank H ≤ q) (hc : covol H ≤ X) (hx : 1 ≤ X) :
    ∃ vec : Fin q → E, (∀ idx, vec idx ∈ H) ∧ realHull H ≤ Submodule.span ℝ (Set.range vec) ∧
      ∀ idx, ‖vec idx‖ ≤ frameBound q * X := by
  have step (k : ℕ) : ∃ vec : Fin k → E, (∀ idx, vec idx ∈ H) ∧
      (∀ idx, ‖vec idx‖ ≤ frameStep q k * X) ∧
      (LinearIndependent ℝ vec ∨ realHull H ≤ Submodule.span ℝ (Set.range vec)) := by
    induction k with
    | zero => exact ⟨0, fun idx => idx.elim0, fun idx => idx.elim0, Or.inl linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨vec, hm, hb, hi⟩ := ih
      have hspan : Submodule.span ℝ (Set.range vec) ≤ realHull H :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr fun idx => grid_le_hull _ (hm idx))
      have hkeep (idx) : ‖vec idx‖ ≤ frameStep q (k + 1) * X := by
        apply (hb idx).trans
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [frameStep]
        nlinarith [frameStep_nonneg q k, Nat.cast_nonneg (α := ℝ) q,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (frameStep_nonneg q k)]
      by_cases hdone : realHull H ≤ Submodule.span ℝ (Set.range vec)
      · refine ⟨Fin.cons 0 vec, Fin.cases H.zero_mem hm,
          Fin.cases (by simpa using mul_nonneg (frameStep_nonneg q (k + 1)) (by linarith : 0 ≤ X)) hkeep,
          Or.inr (hdone.trans (Submodule.span_mono ?_))⟩
        rintro _ ⟨idx, rfl⟩
        exact ⟨idx.succ, Fin.cons_succ _ _ _⟩
      · have hind := hi.resolve_right hdone
        have hk : k < gridRank H := by
          have ht := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hspan hdone)
          rwa [finrank_span_eq_card hind, Fintype.card_fin] at ht
        obtain ⟨point, hp, hout, hnorm⟩ := frame_next hL hs hle hr hc hx hk hind hm hb
        exact ⟨Fin.cons point vec, Fin.cases hp hm, Fin.cases hnorm hkeep, Or.inl (hind.finCons hout)⟩
  obtain ⟨vec, hm, hb, hi⟩ := step q
  refine ⟨vec, hm, ?_, hb⟩
  rcases hi with hind | hdone
  · have hspan : Submodule.span ℝ (Set.range vec) ≤ realHull H :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun idx => grid_le_hull _ (hm idx))
    exact (Submodule.eq_of_le_of_finrank_le hspan (by
      rw [finrank_span_eq_card hind, Fintype.card_fin]; exact hr)).ge
  · exact hdone

theorem residue_frame (hL : locallyFiniteGrid L) (hs : isStable L) {b : ℕ}
    (hp : residuePlane L f q X b) (hx : 1 ≤ X) :
    ∃ vec : Fin q → E, (∀ idx, vec idx ∈ L) ∧ (∀ idx, ‖vec idx‖ ≤ frameBound q * X) ∧
      ∃ z ∈ L, f + (b : ℝ) • z ∈ Submodule.span ℝ (Set.range vec) := by
  obtain ⟨sub, hle, hr, hc, point, hm, hin⟩ := hp
  obtain ⟨vec, hv, hspan, hb⟩ := short_spanning_frame hL hs hle hr hc hx
  exact ⟨vec, fun idx => hle (hv idx), hb, point, hm, hspan hin⟩

private theorem joined_basis {Rows Cols : Type} [Fintype Rows] [Fintype Cols]
    (plane : Submodule ℝ E) (base : OrthonormalBasis Rows ℝ plane)
    (extra : OrthonormalBasis Cols ℝ planeᗮ) :
    ∃ basis : OrthonormalBasis (Rows ⊕ Cols) ℝ E,
      (∀ idx, basis (.inl idx) = (base idx : E)) ∧ (∀ idx, basis (.inr idx) = (extra idx : E)) := by
  let both := Sum.elim (fun idx => (base idx : E)) (fun idx => (extra idx : E))
  have ho : Orthonormal ℝ both := by
    apply orthonormal_iff_ite.mpr
    rintro (left | left) (right | right)
    · simp only [Sum.inl.injEq]
      exact orthonormal_iff_ite.mp base.orthonormal left right
    · simp only [reduceCtorEq, ite_false]
      exact Submodule.inner_right_of_mem_orthogonal (base left).property (extra right).property
    · rw [real_inner_comm]
      simp only [reduceCtorEq, ite_false]
      exact Submodule.inner_right_of_mem_orthogonal (base right).property (extra left).property
    · simp only [Sum.inr.injEq]
      exact orthonormal_iff_ite.mp extra.orthonormal left right
  have hdim : Fintype.card (Rows ⊕ Cols) = finrank ℝ E := by
    rw [Fintype.card_sum, ← finrank_eq_card_basis base.toBasis, ← finrank_eq_card_basis extra.toBasis,
      Submodule.finrank_add_finrank_orthogonal]
  have hspan := ho.linearIndependent.span_eq_top_of_card_eq_finrank' hdim
  refine ⟨OrthonormalBasis.mk ho hspan.ge, ?_, ?_⟩ <;> rw [OrthonormalBasis.coe_mk] <;> intro idx <;> rfl

variable {T : E →ₗ[ℝ] E}

set_option maxHeartbeats 800000 in
theorem contraction_restriction (T : E →ₗ[ℝ] E) (hi : Function.Injective T)
    (hs : smallMap T 1) (plane : Submodule ℝ E) :
    |T.det| ≤ (T.domRestrict plane).normDet := by
  let restricted := T.domRestrict plane
  let target := restricted.range
  have inj : Function.Injective restricted := fun _ _ he => Subtype.ext (hi he)
  have hdim : finrank ℝ target = finrank ℝ plane := LinearMap.finrank_range_of_inj inj
  have hperp : finrank ℝ targetᗮ = finrank ℝ planeᗮ := by
    have := plane.finrank_add_finrank_orthogonal
    have := target.finrank_add_finrank_orthogonal
    omega
  let base := stdOrthonormalBasis ℝ plane
  let extra := stdOrthonormalBasis ℝ planeᗮ
  let base' := (stdOrthonormalBasis ℝ target).reindex (finCongr hdim)
  let extra' := (stdOrthonormalBasis ℝ targetᗮ).reindex (finCongr hperp)
  obtain ⟨src, hsrc, hsrc'⟩ := joined_basis plane base extra
  obtain ⟨dst, hdst, hdst'⟩ := joined_basis target base' extra'
  let tail := targetᗮ.orthogonalProjectionOnto.toLinearMap.comp (T.domRestrict planeᗮ)
  have htail : tail.normDet ≤ 1 := by
    have hsmall : smallMap tail 1 := fun vec =>
      (Submodule.norm_orthogonalProjectionOnto_apply_le targetᗮ (T vec)).trans (hs vec)
    simpa only [one_pow] using grid_normDet_le tail hsmall
  let block := Matrix.of fun row col => inner ℝ (base' row : E) (T (extra col))
  have hmat : T.toMatrix src.toBasis dst.toBasis = Matrix.fromBlocks
      (restricted.rangeRestrict.toMatrix base.toBasis base'.toBasis) block 0
      (tail.toMatrix extra.toBasis extra'.toBasis) := by
    ext row col
    cases row <;> cases col <;>
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hsrc, hsrc',
        hdst, hdst', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · rfl
    · rfl
    · rename_i row col
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (show T (base col) ∈ target from ⟨base col, rfl⟩)
        (extra' row).property
    · rename_i row col
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (extra' row) (T (extra col))).symm
  rw [← LinearMap.normDet_eq_abs_det, T.normDet_eq_norm_det_toMatrix src dst, hmat,
    Matrix.det_fromBlocks_zero₂₁, norm_mul, ← tail.normDet_eq_norm_det_toMatrix extra extra',
    ← restricted.normDet_eq_norm_det_toMatrix_rangeRestrict base base']
  exact mul_le_of_le_one_right restricted.normDet_nonneg htail

theorem contraction_grid_finite (hL : locallyFiniteGrid L) (hi : Function.Injective T)
    (hs : smallMap T 1) : locallyFiniteGrid (gridImage T L) := by
  have hd : 0 < T.normDet := T.normDet_nonneg.lt_of_ne (Ne.symm fun hz =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hi))
  intro radius
  refine ((hL (radius / T.normDet)).image T).subset ?_
  rintro _ ⟨⟨point, hp, rfl⟩, hb⟩
  refine ⟨point, ⟨hp, (le_div_iff₀ hd).mpr ?_⟩, rfl⟩
  rw [mul_comm]
  exact (grid_normDet_lower T hs point).trans hb

theorem contraction_volume (hH : locallyFiniteGrid H) (hi : Function.Injective T)
    (hs : smallMap T 1) : |T.det| * covol H ≤ covol (gridImage T H) := by
  rw [grid_image_normDet T hH (contraction_grid_finite hH hi hs) (fun _ _ he => hi (he.trans (map_zero T).symm))]
  exact mul_le_mul_of_nonneg_right (contraction_restriction T hi hs _) (grid_pos hH).le

theorem contraction_cost (hL : locallyFiniteGrid L) (hi : Function.Injective T)
    (hs : smallMap T 1) (hc : throughCost L f R) :
    throughCost (gridImage T L) (T f) (|T.det| * R) := by
  intro sub hsub hmem
  let pre := L ⊓ sub.comap (T.restrictScalars ℤ)
  have hle : pre ≤ L := inf_le_left
  have he : gridImage T pre = sub := by
    refine le_antisymm (fun _ hm => ?_) ?_
    · obtain ⟨point, hp, rfl⟩ := hm
      exact hp.2
    · intro point hp
      obtain ⟨vec, hv, rfl⟩ := hsub hp
      exact ⟨vec, ⟨hv, hp⟩, rfl⟩
  rw [← he, grid_hull_image] at hmem
  obtain ⟨vec, hv, heq⟩ := hmem
  have hin : f ∈ realHull pre := hi heq ▸ hv
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (hc _ hle hin) (abs_nonneg _)).trans
    (contraction_volume (grid_down hL hle) hi hs)

theorem det_add_outer (vec dir : E) :
    LinearMap.det (LinearMap.id + outerOp vec dir) = 1 + inner ℝ dir vec := by
  let basis := stdOrthonormalBasis ℝ E
  let col := fun idx => inner ℝ (basis idx) vec
  let row := fun idx => inner ℝ dir (basis idx)
  have hmat : (outerOp vec dir).toMatrix basis.toBasis basis.toBasis =
      Matrix.replicateCol Unit col * Matrix.replicateRow Unit row := by
    ext left right
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, outerOp_apply,
      real_inner_smul_right, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, row, col, mul_comm]
  rw [← LinearMap.det_toMatrix basis.toBasis, map_add, LinearMap.toMatrix_id, hmat,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  exact congrArg (1 + ·) (basis.sum_inner_mul_inner dir vec)

def halveAlong (dir : E) : E →ₗ[ℝ] E := LinearMap.id + outerOp ((-(1 / 2 : ℝ)) • dir) dir

theorem halveAlong_det {dir : E} (hu : ‖dir‖ = 1) : (halveAlong dir).det = 1 / 2 := by
  rw [halveAlong, det_add_outer, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem halveAlong_norm {dir : E} (hu : ‖dir‖ = 1) (vec : E) :
    ‖halveAlong dir vec‖ ^ 2 = ‖vec‖ ^ 2 - 3 / 4 * (inner ℝ vec dir) ^ 2 := by
  rw [halveAlong, LinearMap.add_apply, LinearMap.id_apply, outerOp_apply, smul_smul,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, real_inner_comm dir vec]
  ring

omit [FiniteDimensional ℝ E] in
theorem halveAlong_small {dir : E} (hu : ‖dir‖ = 1) : smallMap (halveAlong dir) 1 := by
  intro vec
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [halveAlong_norm hu]
  exact sub_le_self _ (by positivity)

section Energy

variable [Fintype I]

def frameMass (vec : I → Fin p → E) := ∑ idx, ∑ col, ‖vec idx col‖ ^ 2

def frameEnergy (vec : I → Fin p → E) (point : E) :=
  ∑ idx, ∑ col, (inner ℝ (vec idx col) point) ^ 2

def energyBound (vec : I → Fin p → E) (D : ℝ) : Prop :=
  ∀ point, frameEnergy vec point ≤ D * ‖point‖ ^ 2

omit [FiniteDimensional ℝ E] in
private theorem energy_of_unit (vec : I → Fin p → E)
    (hunit : ∀ point : E, ‖point‖ = 1 → frameEnergy vec point ≤ D) : energyBound vec D := by
  intro point
  by_cases hp : point = 0
  · simp [hp, frameEnergy]
  have hnorm := norm_pos_iff.mpr hp
  let dir := ‖point‖⁻¹ • point
  have hdir : ‖dir‖ = 1 := by
    unfold dir
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hnorm.ne']
  have he : frameEnergy vec point = frameEnergy vec dir * ‖point‖ ^ 2 := by
    unfold frameEnergy
    simp only [sum_mul]
    refine sum_congr rfl fun idx _ => sum_congr rfl fun col _ => ?_
    rw [← mul_pow, mul_comm _ ‖point‖, ← real_inner_smul_right, show ‖point‖ • dir = point from smul_inv_smul₀ hnorm.ne' _]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hunit dir hdir) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem halveAlong_mass (vec : I → Fin p → E) {dir : E} (hu : ‖dir‖ = 1) :
    frameMass (fun idx col => halveAlong dir (vec idx col)) =
      frameMass vec - 3 / 4 * frameEnergy vec dir := by
  simp only [frameMass, frameEnergy, halveAlong_norm hu, sum_sub_distrib, mul_sum]

private theorem balance_aux (fuel : ℕ) (vec : I → Fin p → E)
    (hf : 4 * frameMass vec < 3 * D * (fuel + 1 : ℝ)) :
    ∃ trans : E →ₗ[ℝ] E, Function.Injective trans ∧ smallMap trans 1 ∧
      (∃ steps : ℕ, 3 * D * steps ≤ 4 * frameMass vec ∧ trans.det = (2 : ℝ) ^ (-(steps : ℤ))) ∧
      energyBound (fun idx col => trans (vec idx col)) D := by
  induction fuel generalizing vec with
  | zero =>
    refine ⟨LinearMap.id, Function.injective_id, fun point => by simp, ⟨0, by
      simp only [Nat.cast_zero, mul_zero, frameMass]; positivity, by simp⟩, ?_⟩
    apply energy_of_unit
    intro dir hu
    have hh : 0 ≤ frameMass (fun idx col => halveAlong dir (vec idx col)) := by
      unfold frameMass; positivity
    rw [halveAlong_mass vec hu] at hh
    change frameEnergy vec dir ≤ D
    push_cast at hf
    linarith
  | succ fuel ih =>
    by_cases hok : ∀ point : E, ‖point‖ = 1 → frameEnergy vec point ≤ D
    · exact ⟨LinearMap.id, Function.injective_id, fun point => by simp, ⟨0, by
        simp only [Nat.cast_zero, mul_zero, frameMass]; positivity, by simp⟩, energy_of_unit vec hok⟩
    push Not at hok
    obtain ⟨dir, hu, hbad⟩ := hok
    let next := fun idx col => halveAlong dir (vec idx col)
    have hdecrease : 4 * frameMass next + 3 * D < 4 * frameMass vec := by
      unfold next
      rw [halveAlong_mass vec hu]
      linarith
    have hn : 4 * frameMass next < 3 * D * (fuel + 1 : ℝ) := by push_cast at hf; linarith
    obtain ⟨trans, hinj, hsmall, ⟨steps, hsteps, hdet⟩, he⟩ := ih next hn
    have hdir : Function.Injective (halveAlong dir) := by
      apply LinearMap.ker_eq_bot.mp
      by_contra hne
      have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne
      rw [halveAlong_det hu] at hz
      norm_num at hz
    refine ⟨trans.comp (halveAlong dir), hinj.comp hdir, ?_, ⟨steps + 1, ?_, ?_⟩, he⟩
    · intro point
      exact (hsmall _).trans (by rw [one_mul]; exact halveAlong_small hu point)
    · push_cast; linarith
    · rw [LinearMap.det_comp, hdet, halveAlong_det hu, Nat.cast_add, Nat.cast_one, neg_add,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, one_div]

theorem balance_frames (vec : I → Fin q → E) (hd : 0 < D) :
    ∃ trans : E →ₗ[ℝ] E, Function.Injective trans ∧ smallMap trans 1 ∧
      (∃ steps : ℕ, 3 * D * steps ≤ 4 * frameMass vec ∧ trans.det = (2 : ℝ) ^ (-(steps : ℤ))) ∧
      energyBound (fun idx col => trans (vec idx col)) D := by
  apply balance_aux ⌊4 * frameMass vec / (3 * D)⌋₊ vec
  rw [mul_comm (3 * D)]
  exact (div_lt_iff₀ (by positivity : 0 < 3 * D)).mp (Nat.lt_floor_add_one _)

theorem energy_contraction {vec : I → Fin p → E} (he : energyBound vec D) (hd : 0 ≤ D)
    (hs : smallMap T 1) : energyBound (fun idx col => T (vec idx col)) D := by
  intro point
  have hnorm : ‖T.adjoint point‖ ≤ ‖point‖ := by
    by_cases hz : T.adjoint point = 0
    · rw [hz, norm_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    rw [← sq, ← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]
    apply (real_inner_le_norm _ _).trans
    have hh := hs (T.adjoint point)
    rw [one_mul] at hh
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have hh := he (T.adjoint point)
  unfold frameEnergy at *
  simp only [LinearMap.adjoint_inner_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hd)

end Energy

theorem throughCost_nonzero (hc : throughCost L f R) (hr : 1 < R) : f ≠ 0 := by
  intro he
  have hh := hc ⊥ bot_le (by rw [he]; exact Submodule.zero_mem _)
  rw [grid_empty] at hh
  exact hr.not_ge hh

omit [FiniteDimensional ℝ E] in
theorem map_frame_span (T : E →ₗ[ℝ] E) {vec : Fin p → E}
    (hf : f ∈ Submodule.span ℝ (Set.range vec)) : T f ∈ Submodule.span ℝ (Set.range (T ∘ vec)) := by
  rw [Set.range_comp, ← Submodule.map_span]
  exact ⟨f, hf, rfl⟩

def cleanedMap (L : Grid E) (T : E →ₗ[ℝ] E) := (cleanMap (gridImage T L)).comp T

theorem cleanedMap_small (L : Grid E) (hs : smallMap T 1) : smallMap (cleanedMap L T) 1 := by
  intro point
  exact (grid_clean_small (gridImage T L) (T point)).trans (by rw [one_mul]; exact hs point)

private theorem energy_after_clean [Fintype I] (L : Grid E) (T : E →ₗ[ℝ] E) (vec : I → Fin p → E)
    (hd : 0 ≤ D) (he : energyBound (fun idx col => T (vec idx col)) D) :
    energyBound (fun idx col => cleanedMap L T (vec idx col)) D := by
  unfold cleanedMap
  simp only [LinearMap.comp_apply]
  exact energy_contraction (vec := fun idx col => T (vec idx col)) (T := cleanMap (gridImage T L))
    he hd (grid_clean_small (gridImage T L))

set_option maxHeartbeats 400000 in
theorem clean_contraction [Fintype I] (hL : locallyFiniteGrid L) (hf : f ∈ L)
    (hc : throughCost L f R) (hi : Function.Injective T) (hs : smallMap T 1)
    (vec : I → Fin p → E) (moduli : I → ℕ) (lift : I → E) (hv : ∀ idx col, vec idx col ∈ L)
    (hl : ∀ idx, lift idx ∈ L)
    (hspan : ∀ idx, f + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (vec idx)))
    (hd : 0 ≤ D) (he : energyBound (fun idx col => T (vec idx col)) D) :
    let grid := cleanGrid (gridImage T L)
    let trans := cleanedMap L T
    locallyFiniteGrid grid ∧ isStable grid ∧ trans f ∈ grid ∧ ‖trans f‖ ≤ ‖f‖ ∧
      throughCost grid (trans f) (|T.det| * R) ∧ (1 < |T.det| * R → trans f ≠ 0) ∧
      (∀ idx col, trans (vec idx col) ∈ grid) ∧ (∀ idx, trans (lift idx) ∈ grid) ∧
      (∀ idx, trans f + (moduli idx : ℝ) • trans (lift idx) ∈
        Submodule.span ℝ (Set.range (trans ∘ vec idx))) ∧
      energyBound (fun idx col => trans (vec idx col)) D := by
  have hfinite := contraction_grid_finite hL hi hs
  have hnew : throughCost (cleanGrid (gridImage T L)) (cleanedMap L T f) (|T.det| * R) := by
    unfold cleanedMap
    rw [LinearMap.comp_apply]
    exact grid_clean_cost hfinite (contraction_cost hL hi hs hc)
  have hmem (point) (hm : point ∈ L) : cleanedMap L T point ∈ cleanGrid (gridImage T L) :=
    ⟨T point, ⟨point, hm, rfl⟩, rfl⟩
  obtain ⟨hfin, hstable⟩ := grid_clean hfinite
  refine ⟨hfin, hstable, hmem _ hf, ?_, hnew, throughCost_nonzero hnew,
    fun idx col => hmem _ (hv idx col), fun idx => hmem _ (hl idx), ?_,
    energy_after_clean L T vec hd he⟩
  · simpa only [one_mul] using cleanedMap_small L hs f
  · intro idx
    have hh := map_frame_span (cleanedMap L T) (hspan idx)
    rw [map_add, map_smul] at hh
    exact hh

theorem stable_frame_sq {vec : Fin p → E} (hL : locallyFiniteGrid L) (hs : isStable L)
    (hv : ∀ idx, vec idx ∈ L) (hi : LinearIndependent ℝ vec) : 1 ≤ frameSq vec := by
  have hle : Submodule.span ℤ (Set.range vec) ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  have hvol := (grid_stable_iff hL).mp hs _ hle
  have heq := grid_covol_sq (Basis.span (hi.restrict_scalars' ℤ)) (grid_down hL hle)
  simp only [Basis.span_apply] at heq
  exact (show 1 ≤ covol (Submodule.span ℤ (Set.range vec)) ^ 2 by nlinarith).trans heq.le

def integralOps (L : Grid E) : Submodule ℤ (E →ₗ[ℝ] E) :=
  Submodule.span ℤ {op | ∃ left ∈ L, ∃ right ∈ L, op = outerOp left right}

omit [FiniteDimensional ℝ E] in
theorem outerOp_integral {left right : E} (hl : left ∈ L) (hr : right ∈ L) :
    outerOp left right ∈ integralOps L := Submodule.subset_span ⟨_, hl, _, hr, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem symOuter_integral {left right : E} (hl : left ∈ L) (hr : right ∈ L) :
    symOuter left right ∈ integralOps L := (integralOps L).add_mem (outerOp_integral hl hr)
      (outerOp_integral hr hl)

private theorem basis_independent (hL : locallyFiniteGrid L) (basis : GridBasis L) :
    LinearIndependent ℝ (fun idx => (basis idx : E)) := by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [← grid_covol_sq basis hL]
  exact pow_ne_zero _ (grid_pos hL).ne'

omit [FiniteDimensional ℝ E] in
private theorem basis_expand (basis : GridBasis L) {point : E} (hp : point ∈ L) :
    ∃ coeff : Fin (gridRank L) → ℤ, ∑ idx, (coeff idx : ℝ) • (basis idx : E) = point := by
  let vec : L := ⟨point, hp⟩
  refine ⟨fun idx => basis.repr vec idx, ?_⟩
  have he := congrArg L.subtype (basis.sum_repr vec)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at he
  simp only [Int.cast_smul_eq_zsmul]
  exact he

omit [FiniteDimensional ℝ E] in
private theorem integral_columns (basis : GridBasis L) (ht : T ∈ integralOps L) :
    ∃ vec : Fin (gridRank L) → E, (∀ idx, vec idx ∈ L) ∧
      ∀ point, T point = ∑ idx, inner ℝ (basis idx : E) point • vec idx := by
  induction ht using Submodule.span_induction with
  | mem op hm =>
    obtain ⟨left, hl, right, hr, rfl⟩ := hm
    obtain ⟨coeff, he⟩ := basis_expand basis hr
    refine ⟨fun idx => (coeff idx : ℝ) • left, fun idx => ?_, fun point => ?_⟩
    · simp only [Int.cast_smul_eq_zsmul]; exact L.smul_mem _ hl
    · rw [outerOp_apply, ← he, sum_inner, sum_smul]
      exact sum_congr rfl fun idx _ => by rw [real_inner_smul_left, smul_smul, mul_comm]
  | zero => exact ⟨0, fun _ => L.zero_mem, fun point => by simp⟩
  | add left right _ _ ihl ihr =>
    obtain ⟨vec, hv, he⟩ := ihl
    obtain ⟨other, hw, he'⟩ := ihr
    refine ⟨fun idx => vec idx + other idx, fun idx => L.add_mem (hv idx) (hw idx), fun point => ?_⟩
    simp only [LinearMap.add_apply, he, he', smul_add, sum_add_distrib]
  | smul coeff op _ ih =>
    obtain ⟨vec, hv, he⟩ := ih
    refine ⟨fun idx => coeff • vec idx, fun idx => L.smul_mem _ (hv idx), fun point => ?_⟩
    rw [LinearMap.smul_apply, he, smul_sum]
    exact sum_congr rfl fun idx _ => smul_comm _ _ _

omit [FiniteDimensional ℝ E] in
private theorem independent_rows {base vec : Fin p → E} {cols : Fin q → E}
    (hb : LinearIndependent ℝ base) (hc : LinearIndependent ℝ cols)
    (hspan : ∀ col, cols col ∈ Submodule.span ℝ (Set.range vec))
    (coeff : Fin p → Fin q → ℝ) (he : ∀ idx, ∑ col, coeff idx col • cols col = vec idx) :
    LinearIndependent ℝ (fun col => ∑ idx, coeff idx col • base idx) := by
  apply Fintype.linearIndependent_iff.mpr
  intro mult hm col
  have hrel (idx) : ∑ row, mult row * coeff idx row = 0 := by
    simp only [smul_sum, smul_smul] at hm
    rw [sum_comm] at hm
    simp only [← sum_smul] at hm
    exact Fintype.linearIndependent_iff.mp hb _ hm idx
  obtain ⟨comb, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan col)
  have hdelta (row) : ∑ idx, comb idx * coeff idx row = if row = col then 1 else 0 := by
    apply Fintype.linearIndependent_iffₛ.mp hc (fun row => ∑ idx, comb idx * coeff idx row)
      (fun row => if row = col then 1 else 0) _ row
    simp only [sum_smul, mul_smul, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm]
    simp only [← smul_sum, he, hc']
  calc
    mult col = ∑ row, mult row * (∑ idx, comb idx * coeff idx row) := by simp [hdelta]
    _ = ∑ idx, comb idx * (∑ row, mult row * coeff idx row) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hrel]

theorem integral_factorization (hL : locallyFiniteGrid L) (ht : T ∈ integralOps L) :
    ∃ rank : ℕ, ∃ left right : Fin rank → E,
      (∀ idx, left idx ∈ L) ∧ (∀ idx, right idx ∈ L) ∧ LinearIndependent ℝ left ∧
      LinearIndependent ℝ right ∧ ∀ point, T point = ∑ idx, inner ℝ (right idx) point • left idx := by
  obtain ⟨basis⟩ := grid_basis hL
  obtain ⟨vec, hv, he⟩ := integral_columns basis ht
  let sub := Submodule.span ℤ (Set.range vec)
  have hle : sub ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  have hsub := grid_down hL hle
  obtain ⟨cols⟩ := grid_basis hsub
  choose coeff hc using fun idx => basis_expand cols (show vec idx ∈ sub from
    Submodule.subset_span (Set.mem_range_self idx))
  let left := fun col => (cols col : E)
  let right := fun col => ∑ idx, (coeff idx col : ℝ) • (basis idx : E)
  have hspan (col) : left col ∈ Submodule.span ℝ (Set.range vec) := by
    rw [← Submodule.span_span_of_tower ℤ]
    exact Submodule.subset_span (cols col).property
  have hleft : LinearIndependent ℝ left := basis_independent hsub cols
  refine ⟨gridRank sub, left, right, fun col => hle (cols col).property, ?_, hleft,
    independent_rows (basis_independent hL basis) hleft hspan (fun idx col => coeff idx col) hc, ?_⟩
  · intro col
    apply L.sum_mem
    intro idx _
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (basis idx).property
  · intro point
    rw [he]
    simp only [right, sum_inner, real_inner_smul_left, sum_smul]
    rw [sum_comm (s := univ) (t := univ) (f := fun col idx =>
      ((coeff idx col : ℝ) * inner ℝ (basis idx : E) point) • left col)]
    refine sum_congr rfl fun idx _ => ?_
    rw [← hc idx, smul_sum]
    exact sum_congr rfl fun col _ => by rw [smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem tensor_frame_sq (left right : Fin q → E)
    (he : ∀ point, T point = ∑ idx, inner ℝ (right idx) point • left idx) :
    frameSq (T ∘ right) = frameSq right ^ 2 * frameSq left := by
  have hmat : Matrix.gram ℝ (T ∘ right) =
      (Matrix.gram ℝ right).transpose * (Matrix.gram ℝ left * Matrix.gram ℝ right) := by
    ext row col
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply, Function.comp_apply,
      he, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold frameSq
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem integral_small_zero (hL : locallyFiniteGrid L) (hs : isStable L)
    (ht : T ∈ integralOps L) {rate : ℝ} (hr : rate < 1) (hb : smallMap T rate) : T = 0 := by
  obtain ⟨rank, left, right, hl, hw, hil, hiw, he⟩ := integral_factorization hL ht
  by_cases hz : rank = 0
  · subst rank
    ext point
    simp [he]
  have hleft := stable_frame_sq hL hs hl hil
  have hright := stable_frame_sq hL hs hw hiw
  have hsmall : smallMap T (max rate 0) := fun point => (hb point).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hvol := grid_frame_bound T hsmall right
  have hlt := pow_lt_one₀ (le_max_right rate 0) (max_lt hr zero_lt_one) hz
  have hstrict := hvol.trans_lt (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr (by linarith)) hlt)
  rw [tensor_frame_sq left right he] at hstrict
  have hle : frameSq right ≤ frameSq right ^ 2 * frameSq left := by
    exact le_trans (by nlinarith : frameSq right ≤ frameSq right ^ 2)
      (le_mul_of_one_le_right (sq_nonneg _) hleft)
  exact False.elim (hstrict.not_ge (Real.sqrt_le_sqrt hle))

theorem integral_op_separation {ι : Type} (hH : locallyFiniteGrid H) (hs : isStable H)
    (terms : Finset ι) (coeff : ι → ℤ) (left right : ι → E)
    (hl : ∀ idx ∈ terms, left idx ∈ H) (hr : ∀ idx ∈ terms, right idx ∈ H)
    {rate : ℝ} (hlt : rate < 1)
    (hb : smallMap (∑ idx ∈ terms, (coeff idx : ℝ) • outerOp (left idx) (right idx)) rate) :
    (∑ idx ∈ terms, (coeff idx : ℝ) • outerOp (left idx) (right idx)) = 0 := by
  refine integral_small_zero hH hs ?_ hlt hb
  apply (integralOps H).sum_mem
  intro idx hm
  rw [Int.cast_smul_eq_zsmul]
  exact (integralOps H).smul_mem _ (outerOp_integral (hl idx hm) (hr idx hm))

def tensorPlane (vec : Fin p → E) : Submodule ℝ (E →ₗ[ℝ] E) :=
  Submodule.span ℝ (Set.range fun pair : Fin p × Fin p => symOuter (vec pair.1) (vec pair.2))

def tensorSpan (vec : I → Fin p → E) (chosen : Finset I) : Submodule ℝ (E →ₗ[ℝ] E) :=
  ⨆ idx ∈ chosen, tensorPlane (vec idx)

namespace TensorRecord

variable {a b power : ℕ}

def bin (bins : ℕ) (hb : 0 < bins) (val : ℝ) : Fin bins :=
  ⟨⌊(bins : ℝ) * Int.fract val⌋₊, by
    have hp : (0 : ℝ) < bins := by exact_mod_cast hb
    rw [Nat.floor_lt (mul_nonneg hp.le (Int.fract_nonneg _))]
    exact mul_lt_of_lt_one_right hp (Int.fract_lt_one _)⟩

theorem bin_close {left right : ℝ} (hb : 0 < b) (he : bin b hb left = bin b hb right) :
    |Int.fract left - Int.fract right| ≤ 1 / (b : ℝ) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hh := congrArg (fun pos : Fin b => (pos.val : ℝ)) he
  change (⌊(b : ℝ) * Int.fract left⌋₊ : ℝ) = (⌊(b : ℝ) * Int.fract right⌋₊ : ℝ) at hh
  have hlo (val : ℝ) := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg val))
  have hhi (val : ℝ) := Nat.lt_floor_add_one ((b : ℝ) * Int.fract val)
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor <;> linarith [hlo left, hlo right, hhi left, hhi right]

variable [Fintype I] {moduli : I → ℕ}

abbrev Digits (moduli : I → ℕ) := (idx : I) → Fin (moduli idx)

def weight (digits : Digits moduli) (idx : I) : ℝ := (digits idx).val / (moduli idx : ℝ)

def angle (digits : Digits moduli) : ℝ := Int.fract (∑ idx, weight digits idx)

def complement (moduli : I → ℕ) (idx : I) : ℕ := ∏ other ∈ univ.erase idx, moduli other

def numerator (digits : Digits moduli) : ℕ := ∑ idx, (digits idx).val * complement moduli idx

private theorem numerator_eq (digits : Digits moduli) :
    (numerator digits : ℝ) = (∑ idx, weight digits idx) * ((∏ idx, moduli idx : ℕ) : ℝ) := by
  rw [numerator, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro idx _
  have hp : (0 : ℝ) < moduli idx := by exact_mod_cast Nat.zero_lt_of_lt (digits idx).isLt
  have he : (∏ other, moduli other) = complement moduli idx * moduli idx :=
    (prod_erase_mul _ moduli (mem_univ idx)).symm
  rw [he, Nat.cast_mul, Nat.cast_mul, weight]
  field_simp

private theorem numerator_mod (digits : Digits moduli) (idx : I) :
    numerator digits ≡ (digits idx).val * complement moduli idx [MOD moduli idx] := by
  unfold numerator
  rw [← sum_erase_add _ _ (mem_univ idx)]
  have hd : moduli idx ∣ ∑ other ∈ univ.erase idx, (digits other).val * complement moduli other := by
    apply dvd_sum
    intro other hm
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem moduli
      (mem_erase.mpr ⟨(mem_erase.mp hm).1.symm, mem_univ _⟩)) _
  simpa only [zero_add, add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right
    ((digits idx).val * complement moduli idx)

theorem angle_injective (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right))) :
    Function.Injective (angle (moduli := moduli)) := by
  intro left right he
  let total := ∏ idx, moduli idx
  have heq : ((numerator right : ℕ) : ℤ) - numerator left = (total : ℤ) *
      (⌊∑ idx, weight right idx⌋ - ⌊∑ idx, weight left idx⌋) := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [numerator_eq, numerator_eq]
    unfold angle Int.fract at he
    unfold total
    linear_combination -((∏ idx, moduli idx : ℕ) : ℝ) * he
  have hm : numerator left ≡ numerator right [MOD total] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    exact ⟨_, heq⟩
  funext idx
  have hmod := (numerator_mod left idx).symm.trans ((hm.of_dvd
    (dvd_prod_of_mem moduli (mem_univ idx))).trans (numerator_mod right idx))
  have hc : Nat.Coprime (moduli idx) (complement moduli idx) :=
    Nat.coprime_prod_right_iff.mpr fun other ho => hcop (mem_erase.mp ho).1.symm
  exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one hmod).eq_of_lt_of_lt
    (left idx).isLt (right idx).isLt)

section Mix

omit [FiniteDimensional ℝ E]

def mix (vec : Fin p → E) (data : Fin p → Fin p → ℝ) : E →ₗ[ℝ] E :=
  ∑ row, ∑ col, data row col • symOuter (vec row) (vec col)

def entries (scale : ℝ) (coeff : Fin p → ℝ) (row col : Fin p) :=
  scale * coeff row * coeff col / 2

def rounded (scale : ℝ) (coeff : Fin p → ℝ) (row col : Fin p) :=
  Int.fract (entries scale coeff row col)

theorem mix_mem (vec : Fin p → E) (data : Fin p → Fin p → ℝ) : mix vec data ∈ tensorPlane vec := by
  apply Submodule.sum_mem
  intro row _
  apply Submodule.sum_mem
  intro col _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(row, col), rfl⟩)

theorem mix_sub (vec : Fin p → E) (left right : Fin p → Fin p → ℝ) :
    mix vec left - mix vec right = mix vec (fun row col => left row col - right row col) := by
  simp only [mix, sub_smul, sum_sub_distrib]

theorem mix_square (vec : Fin p → E) (coeff : Fin p → ℝ) (scale : ℝ) :
    mix vec (entries scale coeff) =
      scale • outerOp (∑ idx, coeff idx • vec idx) (∑ idx, coeff idx • vec idx) := by
  have hswap : (∑ row, ∑ col, entries scale coeff row col • outerOp (vec col) (vec row)) =
      ∑ row, ∑ col, entries scale coeff row col • outerOp (vec row) (vec col) := by
    rw [sum_comm]
    refine sum_congr rfl fun row _ => sum_congr rfl fun col _ => ?_
    rw [show entries scale coeff col row = entries scale coeff row col by unfold entries; ring]
  simp only [mix, symOuter, smul_add, sum_add_distrib, hswap]
  rw [← sum_add_distrib]
  ext point
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, outerOp_apply,
    sum_inner, real_inner_smul_left, smul_sum, smul_smul, ← add_smul, ← sum_add_distrib]
  apply sum_congr rfl
  intro row _
  rw [sum_mul, mul_sum, sum_smul]
  refine sum_congr rfl fun col _ => ?_
  unfold entries
  congr 1
  ring

theorem mix_round (vec : Fin p → E) (hv : ∀ idx, vec idx ∈ L) (scale : ℝ) (coeff : Fin p → ℝ) :
    mix vec (entries scale coeff) - mix vec (rounded scale coeff) ∈ integralOps L := by
  rw [mix_sub]
  apply Submodule.sum_mem
  intro row _
  apply Submodule.sum_mem
  intro col _
  simp only [rounded, Int.fract, sub_sub_cancel, Int.cast_smul_eq_zsmul]
  exact (integralOps L).smul_mem _ (symOuter_integral (hv row) (hv col))

private theorem square_lift (f point : E) (scale : ℝ) :
    outerOp (f + scale • point) (f + scale • point) = outerOp f f +
      scale • (symOuter f point + scale • outerOp point point) := by
  ext vec
  simp only [symOuter, LinearMap.add_apply, LinearMap.smul_apply, outerOp_apply, inner_add_left,
    real_inner_smul_left, add_smul, smul_add, smul_smul]
  rw [add_mul, add_smul, mul_comm (inner ℝ f vec) scale, mul_comm (scale * inner ℝ point vec) scale,
    ← mul_assoc]
  abel

private theorem square_integral (hf : f ∈ L) {point : E} (hp : point ∈ L) {den : ℕ} (digit : Fin den) :
    let scale := (digit.val : ℝ) / den
    scale • outerOp (f + (den : ℝ) • point) (f + (den : ℝ) • point) - scale • outerOp f f ∈ integralOps L := by
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt digit.isLt).ne'
  dsimp only
  rw [square_lift, smul_add, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hd,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact (integralOps L).nsmul_mem ((integralOps L).add_mem (symOuter_integral hf hp)
    ((integralOps L).nsmul_mem (outerOp_integral hp hp) _)) _

def value (vec : I → Fin p → E) (coeff : I → Fin p → ℝ) (digits : Digits moduli) : E →ₗ[ℝ] E :=
  ∑ idx, mix (vec idx) (rounded (weight digits idx) (coeff idx))

theorem value_integral (hf : f ∈ L) (vec : I → Fin p → E) (hv : ∀ idx col, vec idx col ∈ L)
    (lift : I → E) (hl : ∀ idx, lift idx ∈ L) (coeff : I → Fin p → ℝ)
    (hrep : ∀ idx, ∑ col, coeff idx col • vec idx col = f + (moduli idx : ℝ) • lift idx)
    (digits : Digits moduli) : value vec coeff digits - angle digits • outerOp f f ∈ integralOps L := by
  have hterm (idx) : mix (vec idx) (rounded (weight digits idx) (coeff idx)) -
      weight digits idx • outerOp f f ∈ integralOps L := by
    have hround := mix_round (vec idx) (hv idx) (weight digits idx) (coeff idx)
    rw [mix_square, hrep] at hround
    have hh := (integralOps L).sub_mem (square_integral hf (hl idx) (digits idx)) hround
    unfold weight at hh
    rw [sub_sub_sub_cancel_left] at hh
    exact hh
  have hsum := (integralOps L).sum_mem (t := univ) (fun idx _ => hterm idx)
  rw [sum_sub_distrib, ← sum_smul] at hsum
  rw [angle, Int.fract, sub_smul, sub_sub_eq_add_sub, add_sub_right_comm, Int.cast_smul_eq_zsmul]
  exact (integralOps L).add_mem hsum ((integralOps L).smul_mem _ (outerOp_integral hf hf))

private theorem product_test {mult bound : ℝ} (hm : |mult| ≤ bound) (left right : ℝ) :
    mult * (left * right) ≤ bound / 2 * (left ^ 2 + right ^ 2) := by
  have hp := (abs_nonneg _).trans hm
  calc
    _ ≤ |mult * (left * right)| := le_abs_self _
    _ ≤ bound * (|left| * |right|) := by rw [abs_mul, abs_mul]; gcongr
    _ ≤ _ := by
      have hh : 2 * (|left| * |right|) ≤ left ^ 2 + right ^ 2 := by
        nlinarith [sq_nonneg (|left| - |right|), sq_abs left, sq_abs right]
      nlinarith only [mul_le_mul_of_nonneg_left hh hp]

private theorem pair_test {mult bound : ℝ} (hm : |mult| ≤ bound) (left right src dst : E) :
    inner ℝ ((mult • symOuter left right) src) dst ≤ bound / 2 *
      ((inner ℝ right src) ^ 2 + (inner ℝ left dst) ^ 2 +
        ((inner ℝ left src) ^ 2 + (inner ℝ right dst) ^ 2)) := by
  simp only [LinearMap.smul_apply, symOuter, LinearMap.add_apply, outerOp_apply,
    real_inner_smul_left, inner_add_left]
  rw [mul_add, mul_add (bound / 2)]
  exact add_le_add (product_test hm _ _) (product_test hm _ _)

private theorem mix_test (vec : Fin p → E) (data : Fin p → Fin p → ℝ) {bound : ℝ}
    (hdata : ∀ row col, |data row col| ≤ bound) (src dst : E) :
    inner ℝ (mix vec data src) dst ≤ (p : ℝ) * bound *
      ((∑ idx, (inner ℝ (vec idx) src) ^ 2) + ∑ idx, (inner ℝ (vec idx) dst) ^ 2) := by
  simp only [mix, LinearMap.sum_apply, sum_inner]
  refine (sum_le_sum (s := univ) fun row _ => sum_le_sum (s := univ) fun col _ =>
    pair_test (hdata row col) (vec row) (vec col) src dst).trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_rfl

private theorem value_test (vec : I → Fin p → E) (coeff : I → Fin p → ℝ)
    (left right : Digits moduli) (hb : 0 < b)
    (hdata : ∀ idx row col, bin b hb (entries (weight left idx) (coeff idx) row col) =
      bin b hb (entries (weight right idx) (coeff idx) row col)) (src dst : E) :
    inner ℝ ((value vec coeff left - value vec coeff right) src) dst ≤
      (p : ℝ) * (1 / b) * (frameEnergy vec src + frameEnergy vec dst) := by
  rw [value, value, ← sum_sub_distrib]
  simp only [mix_sub, LinearMap.sum_apply, sum_inner, frameEnergy]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun idx _ => mix_test (vec idx) _ (fun row col => bin_close hb (hdata idx row col)) src dst

private theorem value_small (vec : I → Fin p → E) (coeff : I → Fin p → ℝ)
    (left right : Digits moduli) (hb : 0 < b) (he : energyBound vec D)
    (hsize : 8 * (p : ℝ) * D ≤ b)
    (hdata : ∀ idx row col, bin b hb (entries (weight left idx) (coeff idx) row col) =
      bin b hb (entries (weight right idx) (coeff idx) row col)) (src dst : E) :
    inner ℝ ((value vec coeff left - value vec coeff right) src) dst ≤
      (‖src‖ ^ 2 + ‖dst‖ ^ 2) / 8 := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  refine (value_test vec coeff left right hb hdata src dst).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (he src) (he dst)) (by positivity :
    0 ≤ (p : ℝ) * (1 / b))).trans ?_
  rw [← mul_add, ← mul_assoc]
  have hh : (p : ℝ) * (1 / b) * D ≤ 1 / 8 := by
    field_simp
    linarith
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ‖src‖ ^ 2 + ‖dst‖ ^ 2)]

private theorem axis_test {mult : ℝ} (hpow : 0 < power) (hf : 4 * ‖f‖ ^ 2 ≤ (power : ℝ))
    (hm : |mult| ≤ 1 / (power : ℝ)) (src dst : E) :
    -inner ℝ ((mult • outerOp f f) src) dst ≤ (‖src‖ ^ 2 + ‖dst‖ ^ 2) / 8 := by
  have hp : (0 : ℝ) < power := by exact_mod_cast hpow
  have hineq (point : E) : inner ℝ f point ^ 2 ≤ ‖f‖ ^ 2 * ‖point‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs (inner ℝ f point)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [LinearMap.smul_apply, real_inner_smul_left, outerOp_apply, real_inner_smul_left, ← neg_mul]
  refine (product_test (show |-mult| ≤ 1 / (power : ℝ) by rwa [abs_neg]) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hineq src) (hineq dst))
    (by positivity : 0 ≤ 1 / (power : ℝ) / 2)).trans ?_
  rw [← mul_add, ← mul_assoc]
  have hh : 1 / (power : ℝ) / 2 * ‖f‖ ^ 2 ≤ 1 / 8 := by field_simp; linarith
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ‖src‖ ^ 2 + ‖dst‖ ^ 2)]

private theorem small_of_test (op : E →ₗ[ℝ] E) (h : ∀ src dst,
    inner ℝ (op src) dst ≤ (‖src‖ ^ 2 + ‖dst‖ ^ 2) / 4) : smallMap op (1 / 2) := by
  intro src
  have hh := h src ((2 : ℝ) • op src)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hh
  exact le_of_sq_le_sq (by nlinarith only [hh]) (by positivity)

abbrev Code (I : Type) (p b power : ℕ) := (I → Fin p → Fin p → Fin b) × Fin power

def encode (hb : 0 < b) (hp : 0 < power) (coeff : I → Fin p → ℝ) (digits : Digits moduli) :
    Code I p b power :=
  (fun idx row col => bin b hb (entries (weight digits idx) (coeff idx) row col),
    bin power hp (∑ idx, weight digits idx))

theorem collision_small (vec : I → Fin p → E) (coeff : I → Fin p → ℝ) (left right : Digits moduli)
    (hb : 0 < b) (hp : 0 < power) (he : energyBound vec D) (hsize : 8 * (p : ℝ) * D ≤ b)
    (hf : 4 * ‖f‖ ^ 2 ≤ (power : ℝ)) (heq : encode hb hp coeff left = encode hb hp coeff right) :
    smallMap ((value vec coeff left - value vec coeff right) -
      (angle left - angle right) • outerOp f f) (1 / 2) := by
  apply small_of_test
  intro src dst
  have hv := value_small vec coeff left right hb he hsize
    (fun idx row col => congrFun (congrFun (congrFun (congrArg Prod.fst heq) idx) row) col) src dst
  have ha : |angle left - angle right| ≤ 1 / (power : ℝ) := bin_close hp (congrArg Prod.snd heq)
  have hh := axis_test hp hf ha src dst
  rw [LinearMap.sub_apply, inner_sub_left]
  linarith only [hv, hh]

end Mix

set_option maxHeartbeats 500000 in
theorem encode_injective (hL : locallyFiniteGrid L) (hs : isStable L) (hf : f ∈ L)
    (vec : I → Fin p → E) (hv : ∀ idx col, vec idx col ∈ L) (lift : I → E) (hl : ∀ idx, lift idx ∈ L)
    (coeff : I → Fin p → ℝ)
    (hrep : ∀ idx, ∑ col, coeff idx col • vec idx col = f + (moduli idx : ℝ) • lift idx)
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (hb : 0 < b) (hp : 0 < power) (he : energyBound vec D) (hsize : 8 * (p : ℝ) * D ≤ b)
    (hheight : 4 * ‖f‖ ^ 2 ≤ (power : ℝ)) {space : Submodule ℝ (E →ₗ[ℝ] E)}
    (hle : ∀ idx, tensorPlane (vec idx) ≤ space) (hout : outerOp f f ∉ space) :
    Function.Injective (encode (moduli := moduli) hb hp coeff) := by
  intro left right heq
  have hdiff := (integralOps L).sub_mem (value_integral hf vec hv lift hl coeff hrep left)
    (value_integral hf vec hv lift hl coeff hrep right)
  rw [sub_sub_sub_comm, ← sub_smul] at hdiff
  have hsmall := collision_small vec coeff left right hb hp he hsize hheight heq
  have hzero := integral_small_zero hL hs hdiff (by norm_num : (1 / 2 : ℝ) < 1) hsmall
  have hvalue (digits : Digits moduli) : value vec coeff digits ∈ space :=
    space.sum_mem fun idx _ => hle idx (mix_mem _ _)
  apply angle_injective hcop
  by_contra hne
  have hmem := space.sub_mem (hvalue left) (hvalue right)
  rw [sub_eq_zero.mp hzero] at hmem
  apply hout
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using
    space.smul_mem (angle left - angle right)⁻¹ hmem

theorem code_card {expo : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hmod : ∀ idx, a * b ^ (p ^ 2) ≤ moduli idx)
    (code : Digits moduli → Code I p b (a ^ expo)) (hinj : Function.Injective code) :
    Fintype.card I ≤ expo := by
  have hbound := Fintype.card_le_of_injective code hinj
  simp only [Digits, Code, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    prod_const, card_univ] at hbound
  have hlo : (a * b ^ (p ^ 2)) ^ Fintype.card I ≤ ∏ idx, moduli idx := by
    simpa only [prod_const, card_univ] using Finset.prod_le_prod (s := univ) (fun idx _ => hmod idx)
  have hle := hlo.trans hbound
  rw [mul_pow, sq, pow_mul, mul_comm _ (a ^ expo)] at hle
  exact (Nat.pow_le_pow_iff_right ha).mp (le_of_mul_le_mul_right hle (by positivity))

end TensorRecord

variable [Fintype I] {a b expo : ℕ} {moduli : I → ℕ} {vec : I → Fin p → E} {lift : I → E}

omit [FiniteDimensional ℝ E] in
theorem energy_subfamily (he : energyBound vec D) (chosen : Finset I) :
    energyBound (fun idx : ↥chosen => vec idx) D := by
  intro point
  unfold frameEnergy
  rw [sum_coe_sort chosen (fun idx => ∑ col, (inner ℝ (vec idx col) point) ^ 2)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans (he point)

set_option maxHeartbeats 500000 in
theorem excluded_card_le (hL : locallyFiniteGrid L) (hs : isStable L) (hf : f ∈ L) (hne : f ≠ 0)
    (hv : ∀ idx col, vec idx col ∈ L) (hl : ∀ idx, lift idx ∈ L)
    (hspan : ∀ idx, f + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (vec idx)))
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (he : energyBound vec D) (ha : 0 < a) (hb : 0 < b)
    (hmod : ∀ idx, a * b ^ (p ^ 2) ≤ moduli idx)
    (hheight : 4 * ‖f‖ ^ 2 ≤ (a : ℝ) ^ expo) (hsize : 8 * (p : ℝ) * D ≤ b)
    (chosen : Finset I) (hout : outerOp f f ∉ tensorSpan vec chosen) : chosen.card ≤ expo := by
  have hgt : 1 < a := by
    by_contra! hle
    rw [show a = 1 by omega, Nat.cast_one, one_pow] at hheight
    nlinarith [grid_stable_norm hL hs hf hne]
  choose coeff hrep using fun idx => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan idx)
  let restricted := fun idx : ↥chosen => moduli idx.val
  have hc : Pairwise (fun left right => Nat.Coprime (restricted left) (restricted right)) :=
    fun _ _ hdiff => hcop (fun heq => hdiff (Subtype.ext heq))
  have hle (idx : ↥chosen) : tensorPlane (vec idx) ≤ tensorSpan vec chosen :=
    le_iSup₂_of_le idx.val idx.property le_rfl
  have hp : 0 < a ^ expo := by positivity
  have hinj := TensorRecord.encode_injective hL hs hf (fun idx : ↥chosen => vec idx)
    (fun idx col => hv idx col) (fun idx => lift idx) (fun idx => hl idx) (fun idx => coeff idx)
    (fun idx => hrep idx) hc hb hp (energy_subfamily he chosen) hsize (by exact_mod_cast hheight) hle hout
  rw [← Fintype.card_coe]
  exact TensorRecord.code_card hgt hb (fun idx : ↥chosen => hmod idx) _ hinj

omit [FiniteDimensional ℝ E] in
theorem outerOp_self_ne_zero (hne : f ≠ 0) : outerOp f f ≠ 0 := by
  intro heq
  have hh := LinearMap.congr_fun heq f
  rw [outerOp_apply, real_inner_self_eq_norm_sq, LinearMap.zero_apply] at hh
  exact (smul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hne)) hne) hh

omit [FiniteDimensional ℝ E] in
theorem tensorPlane_empty (frame : Fin 0 → E) : tensorPlane frame = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨pair, rfl⟩
  exact pair.1.elim0

theorem excluded_card_zero {empty : I → Fin 0 → E} (hL : locallyFiniteGrid L) (hs : isStable L)
    (hf : f ∈ L) (hne : f ≠ 0) (hl : ∀ idx, lift idx ∈ L)
    (hspan : ∀ idx, f + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (empty idx)))
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (ha : 0 < a) (hmod : ∀ idx, a ≤ moduli idx) (hheight : 4 * ‖f‖ ^ 2 ≤ (a : ℝ) ^ expo) :
    Fintype.card I ≤ expo := by
  have he : energyBound empty 0 := fun point => by simp [frameEnergy]
  rw [← card_univ]
  refine excluded_card_le hL hs hf hne (fun _ col => col.elim0) hl hspan hcop he ha
    (by decide : 0 < 1) (by simpa using hmod) hheight (by norm_num) univ ?_
  simp only [tensorSpan, tensorPlane_empty, iSup_bot, Submodule.mem_bot]
  exact outerOp_self_ne_zero hne

omit [FiniteDimensional ℝ E] in
theorem tensorPlane_supported {frame : Fin p → E} (ht : T ∈ tensorPlane frame) :
    T.IsSymmetric ∧ ∀ point, T point ∈ Submodule.span ℝ (Set.range frame) := by
  let plane := Submodule.span ℝ (Set.range frame)
  induction ht using Submodule.span_induction with
  | mem op hm =>
    obtain ⟨⟨row, col⟩, rfl⟩ := hm
    refine ⟨symOuter_symmetric _ _, fun point => ?_⟩
    have hin (idx) : frame idx ∈ plane := Submodule.subset_span (Set.mem_range_self idx)
    exact plane.add_mem (plane.smul_mem _ (hin row)) (plane.smul_mem _ (hin col))
  | zero => exact ⟨by intro left right; simp, fun _ => plane.zero_mem⟩
  | add left right _ _ ihl ihr =>
    exact ⟨ihl.1.add ihr.1, fun point => plane.add_mem (ihl.2 point) (ihr.2 point)⟩
  | smul coeff op _ ih =>
    exact ⟨ih.1.smul (by simp), fun point => plane.smul_mem coeff (ih.2 point)⟩

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem tensorSpan_empty (vec : I → Fin p → E) : tensorSpan vec ∅ = ⊥ :=
  le_bot_iff.mp (iSup₂_le fun idx hm => False.elim (notMem_empty idx hm))

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem tensorSpan_insert (vec : I → Fin p → E) (chosen : Finset I) (idx : I) :
    tensorSpan vec (insert idx chosen) = tensorPlane (vec idx) ⊔ tensorSpan vec chosen := by
  apply le_antisymm
  · refine iSup₂_le fun other hm => ?_
    rcases mem_insert.mp hm with rfl | hin
    · exact le_sup_left
    · exact le_trans (le_iSup₂_of_le other hin le_rfl : tensorPlane (vec other) ≤ tensorSpan vec chosen)
        le_sup_right
  · exact sup_le (le_iSup₂_of_le idx (mem_insert_self _ _) le_rfl)
      (iSup₂_le fun other hm => le_iSup₂_of_le other (mem_insert_of_mem hm) le_rfl)

omit [FiniteDimensional ℝ E] in
theorem tensorPlane_finrank (frame : Fin p → E) : finrank ℝ (tensorPlane frame) ≤ p ^ 2 := by
  have hh := finrank_range_le_card (R := ℝ)
    (fun pair : Fin p × Fin p => symOuter (frame pair.1) (frame pair.2))
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hh
  exact hh

omit [Fintype I] in
theorem tensorSpan_finrank (vec : I → Fin p → E) (chosen : Finset I) :
    finrank ℝ (tensorSpan vec chosen) ≤ chosen.card * p ^ 2 := by
  induction chosen using Finset.induction_on with
  | empty => rw [tensorSpan_empty, finrank_bot]; exact Nat.zero_le _
  | @insert idx chosen hnot ih =>
    rw [tensorSpan_insert, card_insert_of_notMem hnot, add_mul, one_mul, add_comm]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (tensorPlane_finrank _) ih)

theorem tensor_supply_of_excluded (vec : I → Fin p → E) (hne : f ≠ 0)
    (hbound : ∀ chosen : Finset I, outerOp f f ∉ tensorSpan vec chosen → chosen.card ≤ expo) :
    ∃ marked : Finset I, marked.card ≤ expo ∧ ∃ space : Submodule ℝ (E →ₗ[ℝ] E),
      finrank ℝ space ≤ 1 + expo * p ^ 2 ∧
      ∀ idx ∉ marked, ∃ op ∈ space, op ≠ 0 ∧ op.IsSymmetric ∧
        ∀ point, op point ∈ Submodule.span ℝ (Set.range (vec idx)) := by
  let family := univ.filter fun chosen : Finset I => outerOp f f ∉ tensorSpan vec chosen
  have hex : family.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [tensorSpan_empty, Submodule.mem_bot]
    exact outerOp_self_ne_zero hne
  obtain ⟨marked, hm, hmax⟩ := exists_max_image family Finset.card hex
  have hout := (mem_filter.mp hm).2
  have hcard := hbound marked hout
  let axis := Submodule.span ℝ ({outerOp f f} : Set (E →ₗ[ℝ] E))
  let space := axis ⊔ tensorSpan vec marked
  have haxis : finrank ℝ axis = 1 := finrank_span_singleton (outerOp_self_ne_zero hne)
  refine ⟨marked, hcard, space, ?_, ?_⟩
  · refine (Submodule.finrank_add_le_finrank_add_finrank axis (tensorSpan vec marked)).trans ?_
    rw [haxis]
    exact Nat.add_le_add_left ((tensorSpan_finrank _ _).trans (Nat.mul_le_mul_right _ hcard)) _
  · intro idx hi
    have hin : outerOp f f ∈ tensorSpan vec (insert idx marked) := by
      by_contra hno
      have hle := hmax (insert idx marked) (mem_filter.mpr ⟨mem_univ _, hno⟩)
      rw [card_insert_of_notMem hi] at hle
      omega
    rw [tensorSpan_insert] at hin
    obtain ⟨op, hop, rest, hr, heq⟩ := Submodule.mem_sup.mp hin
    refine ⟨op, ?_, ?_, tensorPlane_supported hop⟩
    · refine Submodule.mem_sup.mpr ⟨outerOp f f, Submodule.subset_span (Set.mem_singleton _),
        -rest, (tensorSpan vec marked).neg_mem hr, ?_⟩
      rw [← heq, add_neg_cancel_right]
    · intro hz
      rw [hz, zero_add] at heq
      exact hout (heq ▸ hr)

theorem exists_tensor_supply (hL : locallyFiniteGrid L) (hs : isStable L) (hf : f ∈ L) (hne : f ≠ 0)
    (hv : ∀ idx col, vec idx col ∈ L) (hl : ∀ idx, lift idx ∈ L)
    (hspan : ∀ idx, f + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (vec idx)))
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (he : energyBound vec D) (ha : 0 < a) (hb : 0 < b)
    (hmod : ∀ idx, a * b ^ (p ^ 2) ≤ moduli idx)
    (hheight : 4 * ‖f‖ ^ 2 ≤ (a : ℝ) ^ expo) (hsize : 8 * (p : ℝ) * D ≤ b) :
    ∃ marked : Finset I, marked.card ≤ expo ∧ ∃ space : Submodule ℝ (E →ₗ[ℝ] E),
      finrank ℝ space ≤ 1 + expo * p ^ 2 ∧
      ∀ idx ∉ marked, ∃ op ∈ space, op ≠ 0 ∧ op.IsSymmetric ∧
        ∀ point, op point ∈ Submodule.span ℝ (Set.range (vec idx)) :=
  tensor_supply_of_excluded vec hne
    (excluded_card_le hL hs hf hne hv hl hspan hcop he ha hb hmod hheight hsize)

end Conjectures.Erdos.P1101
