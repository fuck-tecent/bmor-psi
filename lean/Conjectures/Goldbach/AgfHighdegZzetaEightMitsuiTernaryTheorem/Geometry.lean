import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ArchLattice

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


/- A single constant controls both directions of change of coordinates
as well as multiplication in the integral basis. -/
private def coordBound (K : Type) [Field K] [NumberField K] : ℝ :=
  1 + ‖(mixedCoord K).toContinuousLinearMap‖ + ‖(mixedCoord K).symm.toContinuousLinearMap‖

def geoConst (K : Type) [Field K] [NumberField K] : ℝ := coordBound K ^ 3

private lemma one_le_coordBound (K : Type) [Field K] [NumberField K] : 1 ≤ coordBound K := by
  unfold coordBound
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma coordBound_le_geoConst (K : Type) [Field K] [NumberField K] :
    coordBound K ≤ geoConst K := by
  simpa only [pow_one,geoConst] using pow_le_pow_right₀ (one_le_coordBound K) (by decide : 1 ≤ 3)

lemma one_le_geoConst (K : Type) [Field K] [NumberField K] : 1 ≤ geoConst K :=
  (one_le_coordBound K).trans (coordBound_le_geoConst K)

lemma geoConst_pos (K : Type) [Field K] [NumberField K] : 0 < geoConst K :=
  lt_of_lt_of_le zero_lt_one (one_le_geoConst K)

private lemma ht_bound_aux (x : 𝓞 K) : ht x ≤ coordBound K * ‖emb x‖ := by
  have h := (mixedCoord K).toContinuousLinearMap.le_opNorm (mixedEmbedding K (x:K))
  change ‖mixedCoord K (mixedEmbedding K (x:K))‖ ≤ _ at h
  rw [mixedCoord_apply,norm_mixedEmbedding_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold coordBound
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma emb_bound_aux (x : 𝓞 K) : ‖emb x‖ ≤ coordBound K * ht x := by
  have h := (mixedCoord K).symm.toContinuousLinearMap.le_opNorm
    (mixedCoord K (mixedEmbedding K (x:K)))
  change ‖(mixedCoord K).symm (mixedCoord K (mixedEmbedding K (x:K)))‖ ≤ _ at h
  rw [ContinuousLinearEquiv.symm_apply_apply,norm_mixedEmbedding_eq,mixedCoord_apply] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (ht_nonneg _)
  unfold coordBound
  exact le_add_of_nonneg_left (by positivity)

lemma ht_le_norm_emb (x : 𝓞 K) : ht x ≤ geoConst K * ‖emb x‖ :=
  (ht_bound_aux x).trans (mul_le_mul_of_nonneg_right (coordBound_le_geoConst K) (norm_nonneg _))

lemma norm_emb_le (x : 𝓞 K) : ‖emb x‖ ≤ geoConst K * ht x :=
  (emb_bound_aux x).trans (mul_le_mul_of_nonneg_right (coordBound_le_geoConst K) (ht_nonneg _))

lemma norm_emb_apply_le (x : 𝓞 K) (v : InfinitePlace K) : ‖emb x v‖ ≤ geoConst K * ht x :=
  (norm_le_pi_norm (emb x) v).trans (norm_emb_le x)

lemma ht_mul_le (x y : 𝓞 K) : ht (x*y) ≤ geoConst K * ht x * ht y := by
  have hb : 0 ≤ coordBound K := zero_le_one.trans (one_le_coordBound K)
  calc
    _ ≤ coordBound K * ‖emb (x*y)‖ := ht_bound_aux _
    _ ≤ coordBound K * (‖emb x‖ * ‖emb y‖) := by
      rw [emb_mul]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hb
    _ ≤ coordBound K * ((coordBound K * ht x) * (coordBound K * ht y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (emb_bound_aux x) (emb_bound_aux y) (norm_nonneg _)
        (mul_nonneg hb (ht_nonneg _))) hb
    _ = _ := by unfold geoConst; ring

lemma nrm_le_ht (x : 𝓞 K) : (nrm x : ℝ) ≤ (geoConst K * ht x)^deg K :=
  nrm_upper_of_emb_le (mul_nonneg (geoConst_pos K).le (ht_nonneg x)) (norm_emb_apply_le x)

lemma nrm_le_norm_emb (x : 𝓞 K) : (nrm x : ℝ) ≤ ‖emb x‖^deg K :=
  nrm_upper_of_emb_le (norm_nonneg _) (norm_le_pi_norm (emb x))

lemma norm_emb_box_bounds {x : 𝓞 K} {c : ℤ} {X : ℕ} (hx : x ∈ box K c X)
    (v : InfinitePlace K) :
    (|(c:ℝ)| - geoConst K) * X ≤ ‖emb x v‖ ∧ ‖emb x v‖ ≤ (|(c:ℝ)| + geoConst K) * X := by
  have h := (norm_emb_apply_le (x - center K c X) v).trans
    (mul_le_mul_of_nonneg_left (mem_box.mp hx) (geoConst_pos K).le)
  rw [emb_sub,Pi.sub_apply] at h
  have h' := (abs_norm_sub_norm_le _ _).trans h
  rw [norm_emb_center,abs_le] at h'
  constructor <;> linarith

lemma nrm_box_bounds {x : 𝓞 K} {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hx : x ∈ box K c X) :
    (X:ℝ)^deg K ≤ (nrm x : ℝ) ∧ (nrm x : ℝ) ≤ ((|(c:ℝ)| + geoConst K) * X)^deg K := by
  refine ⟨nrm_lower_of_le_emb (Nat.cast_nonneg X) ?_,
    nrm_upper_of_emb_le (mul_nonneg (add_nonneg (abs_nonneg _) (geoConst_pos K).le)
      (Nat.cast_nonneg _)) (fun v => (norm_emb_box_bounds hx v).2)⟩
  intro v
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ |(c:ℝ)| - geoConst K)).trans
    (norm_emb_box_bounds hx v).1

lemma ne_zero_of_mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) (hx : x ∈ box K c X) : x ≠ 0 := by
  have h : (0:ℝ) < nrm x := lt_of_lt_of_le (by positivity) (nrm_box_bounds hc hx).1
  exact nrm_eq_zero.not.mp (Nat.cast_pos.mp h).ne'

lemma ht_mul_inverse {x y : 𝓞 K} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ v, r ≤ ‖emb x v‖) :
    r * ht y ≤ (geoConst K)^2 * ht (x*y) := by
  have he : r * ‖emb y‖ ≤ ‖emb (x*y)‖ := by
    rw [←abs_of_nonneg hr,←Real.norm_eq_abs,←norm_smul,emb_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    refine le_trans ?_ (norm_le_pi_norm (emb x * emb y) v)
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hx v) (norm_nonneg _)
  calc
    _ ≤ r * (geoConst K * ‖emb y‖) := mul_le_mul_of_nonneg_left (ht_le_norm_emb y) hr
    _ = geoConst K * (r * ‖emb y‖) := mul_left_comm _ _ _
    _ ≤ geoConst K * (geoConst K * ht (x*y)) :=
      mul_le_mul_of_nonneg_left (he.trans (norm_emb_le _)) (geoConst_pos K).le
    _ = _ := by ring

end CMGold
end
