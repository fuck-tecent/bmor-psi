import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.RealArch
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary

/-! 3D embedding boxes `embBox L U` in `𝓞 K7`:
- Zero unit multiplicity (`spanI_injOn_embBox`) whenever `0 < L v` and `U v < 2 * L v`.
- Exact Vandermonde determinant `|det V_7| = √49 = 7` and 3D unit-cube packing (`card_embBox_approx`).
- Primary congruence counting (`card_embBox_cong_approx`) by positive embedding rescaling.
- Pairwise-disjoint half-open sub-box grid partition (`gridSubBox`) for uniform log-weight removal.
- Thin symmetric target box `boxW w` (`0.4999 w_v ≤ x_v ≤ 0.5001 w_v`) and rescaled boxes `rescaledBoxW w d`. -/

open NumberField Finset Set MeasureTheory CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: General 3D embedding boxes `embBox L U` and unit injectivity -/

/-- Coordinate cube radius enclosing all `x : 𝓞 K7` with `L v ≤ realVal x v ≤ U v`. -/
def embBoxRadius (L U : InfinitePlace K7 → ℝ) : ℕ :=
  ⌈CMGold.geoConst K7 * ∑ v : InfinitePlace K7, max |L v| |U v|⌉₊

/-- Finite set of all `x : 𝓞 K7` whose three real embeddings satisfy `L v ≤ realVal x v ≤ U v`. -/
def embBox (L U : InfinitePlace K7 → ℝ) : Finset (𝓞 K7) :=
  (CMGold.cube K7 (embBoxRadius L U)).filter (fun x => ∀ v, L v ≤ realVal x v ∧ realVal x v ≤ U v)

lemma mem_embBox {L U : InfinitePlace K7 → ℝ} {x : 𝓞 K7} :
    x ∈ embBox L U ↔ ∀ v, L v ≤ realVal x v ∧ realVal x v ≤ U v := by
  unfold embBox
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨CMGold.mem_cube.mpr ?_, h⟩⟩
  have hemb : ‖CMGold.emb x‖ ≤ ∑ v : InfinitePlace K7, max |L v| |U v| := by
    refine (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun v => ?_
    rw [norm_emb_eq_abs_realVal]
    have hv : |realVal x v| ≤ max |L v| |U v| := by
      rw [abs_le]
      exact ⟨by linarith [(h v).1, neg_abs_le (L v), le_max_left |L v| |U v|],
        by linarith [(h v).2, le_abs_self (U v), le_max_right |L v| |U v|]⟩
    exact hv.trans (Finset.single_le_sum (f := fun w => max |L w| |U w|)
      (fun _ _ => le_trans (abs_nonneg _) (le_max_left _ _)) (Finset.mem_univ v))
  exact (CMGold.ht_le_norm_emb x).trans
    ((mul_le_mul_of_nonneg_left hemb (CMGold.geoConst_pos K7).le).trans (Nat.le_ceil _))

lemma embBox_subset_of_le {L1 U1 L2 U2 : InfinitePlace K7 → ℝ}
    (hL : ∀ v, L2 v ≤ L1 v) (hU : ∀ v, U1 v ≤ U2 v) :
    embBox L1 U1 ⊆ embBox L2 U2 := by
  intro x hx
  rw [mem_embBox] at hx ⊢
  exact fun v => ⟨(hL v).trans (hx v).1, (hx v).2.trans (hU v)⟩

lemma embBox_eq_empty_of_lt {L U : InfinitePlace K7 → ℝ} {v : InfinitePlace K7}
    (h : U v < L v) : embBox L U = ∅ := by
  ext x
  simp only [mem_embBox, Finset.notMem_empty, iff_false]
  intro hx
  linarith [(hx v).1, (hx v).2, h]

lemma embBox_pos {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {x : 𝓞 K7} (hx : x ∈ embBox L U) (v : InfinitePlace K7) : 0 < realVal x v :=
  (hL v).trans_le ((mem_embBox.1 hx) v).1

lemma embBox_ne_zero {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {x : 𝓞 K7} (hx : x ∈ embBox L U) : x ≠ 0 := by
  intro h0; subst h0
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
  have := embBox_pos hL hx v0
  simp at this

lemma embBox_nrm_bounds {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {x : 𝓞 K7} (hx : x ∈ embBox L U) :
    ∏ v : InfinitePlace K7, L v ≤ (CMGold.nrm x : ℝ) ∧
      (CMGold.nrm x : ℝ) ≤ ∏ v : InfinitePlace K7, U v := by
  rw [← prod_realVal_of_pos (embBox_pos hL hx)]
  exact ⟨Finset.prod_le_prod₀ (fun v _ => (hL v).le) (fun v _ => ((mem_embBox.1 hx) v).1),
    Finset.prod_le_prod₀ (fun v _ => (embBox_pos hL hx v).le) (fun v _ => ((mem_embBox.1 hx) v).2)⟩

/-- Zero unit multiplicity: in any 3D embedding box with `0 < L v` and `U v < 2 * L v`,
no two distinct elements can be associates (every ideal has at most ONE generator in `embBox L U`)! -/
theorem spanI_injOn_embBox {L U : InfinitePlace K7 → ℝ}
    (hL : ∀ v, 0 < L v) (hU : ∀ v, U v < 2 * L v) :
    Set.InjOn CMGold.spanI (embBox L U : Set (𝓞 K7)) := by
  intro x hx y hy hspan
  rw [Finset.mem_coe, mem_embBox] at hx hy
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hdiff_lt : ∀ v : InfinitePlace K7, |realVal ((u : 𝓞 K7) - 1) v| < 1 := by
    intro v
    have hxv_pos : 0 < realVal x v := (hL v).trans_le (hx v).1
    have hyv_eq : realVal y v = realVal x v * realVal (u : 𝓞 K7) v := by
      rw [← hu, realVal_mul]
    have hu_pos : 0 < realVal (u : 𝓞 K7) v := by
      have hyv_pos : 0 < realVal y v := (hL v).trans_le (hy v).1
      rw [hyv_eq] at hyv_pos
      exact pos_of_mul_pos_right hyv_pos hxv_pos.le
    have hu_lt2 : realVal (u : 𝓞 K7) v < 2 := by
      have h1 : realVal x v * realVal (u : 𝓞 K7) v < 2 * L v := by
        rw [← hyv_eq]; exact (hy v).2.trans_lt (hU v)
      have h2 : L v * realVal (u : 𝓞 K7) v ≤ realVal x v * realVal (u : 𝓞 K7) v :=
        mul_le_mul_of_nonneg_right (hx v).1 hu_pos.le
      rw [mul_comm (2 : ℝ) (L v)] at h1
      exact lt_of_mul_lt_mul_left (h2.trans_lt h1) (hL v).le
    rw [realVal_sub, realVal_one, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hu1 : (u : 𝓞 K7) = 1 := by
    by_contra hne
    have hsub_ne : (u : 𝓞 K7) - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hnrm_ge : (1 : ℝ) ≤ (CMGold.nrm ((u : 𝓞 K7) - 1) : ℝ) := by
      exact_mod_cast (nrm_pos_iff ((u : 𝓞 K7) - 1)).2 hsub_ne
    have hnrm_lt : (CMGold.nrm ((u : 𝓞 K7) - 1) : ℝ) < 1 := by
      rw [← prod_abs_realVal]
      have h1 : (∏ v : InfinitePlace K7, |realVal ((u : 𝓞 K7) - 1) v|) <
          ∏ _v : InfinitePlace K7, (1 : ℝ) :=
        Finset.prod_lt_prod_of_nonempty₀
          (fun v _ => abs_pos.mpr (realVal_ne_zero hsub_ne v))
          (fun v _ => hdiff_lt v) Finset.univ_nonempty
      simpa using h1
    linarith
  rw [← hu, hu1, mul_one]

lemma primary_injOn_embBox {L U : InfinitePlace K7 → ℝ}
    (hL : ∀ v, 0 < L v) (hU : ∀ v, U v < 2 * L v) :
    Set.InjOn primary (embBox L U : Set (𝓞 K7)) := by
  intro x hx y hy hp
  refine spanI_injOn_embBox hL hU hx hy ?_
  rw [← spanI_primary x, ← spanI_primary y, hp]

/-! ### Part 2: Vandermonde covolume `7` and 3D unit-cube lattice counting -/

/-- The 3x3 real Vandermonde matrix `(embR i θ7)^j` mapping `(a, b, c)` to `(embR i (mkO7 a b c))`. -/
def vandMat7 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (embR i θ7) ^ (j : ℕ)

lemma vandMat7_det_eq : vandMat7.det = (r2 - r1) * (r3 - r1) * (r3 - r2) := by
  rw [Matrix.det_fin_three]
  simp only [vandMat7, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    embR_θ7_0, embR_θ7_1, embR_θ7_2, pow_zero, pow_one]
  ring

lemma vandMat7_det_sq : vandMat7.det ^ 2 = 49 := by
  rw [vandMat7_det_eq]
  have h1 := vieta_sum
  have h2 := vieta_s2
  have h3 := vieta_prod
  have hpoly : ((r2 - r1) * (r3 - r1) * (r3 - r2)) ^ 2 =
      -4 * (r1 + r2 + r3) ^ 3 * (r1 * r2 * r3) +
      (r1 + r2 + r3) ^ 2 * (r1 * r2 + r2 * r3 + r3 * r1) ^ 2 +
      18 * (r1 + r2 + r3) * (r1 * r2 + r2 * r3 + r3 * r1) * (r1 * r2 * r3) -
      4 * (r1 * r2 + r2 * r3 + r3 * r1) ^ 3 -
      27 * (r1 * r2 * r3) ^ 2 := by ring
  rw [hpoly, h1, h2, h3]
  norm_num

lemma vandMat7_det : vandMat7.det = -7 := by
  have hneg : vandMat7.det < 0 := by
    rw [vandMat7_det_eq]
    have h21 : r2 - r1 < 0 := by linarith [r1_bounds.1, r2_bounds.2]
    have h31 : r3 - r1 < 0 := by linarith [r1_bounds.1, r3_bounds.2]
    have h32 : r3 - r2 < 0 := by linarith [r2_bounds.1, r3_bounds.2]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h21 h31) h32
  have hsq : (vandMat7.det + 7) * (vandMat7.det - 7) = 0 := by
    linear_combination vandMat7_det_sq
  rcases mul_eq_zero.mp hsq with h1 | h2
  · linarith
  · linarith

lemma abs_vandMat7_det : |vandMat7.det| = 7 := by
  rw [vandMat7_det]; norm_num

lemma vandMat7_isUnit_det : IsUnit vandMat7.det :=
  isUnit_iff_ne_zero.mpr (by rw [vandMat7_det]; norm_num)

/-- Continuous linear equivalence `(Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)` given by `vandMat7`. -/
def vandEquiv7 : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  letI : Invertible vandMat7 := Matrix.invertibleOfIsUnitDet vandMat7 vandMat7_isUnit_det
  (vandMat7.toLinearEquiv' inferInstance).toContinuousLinearEquiv

lemma vandEquiv7_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    vandEquiv7 u i = u 0 + u 1 * embR i θ7 + u 2 * (embR i θ7) ^ 2 := by
  change (Matrix.toLin' vandMat7 u) i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [vandMat7, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one]
  ring

lemma abs_det_vandEquiv7 : |LinearMap.det (vandEquiv7 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| = 7 := by
  have hcoe : (vandEquiv7 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.toLin' vandMat7 := rfl
  rw [hcoe, LinearMap.det_toLin', abs_vandMat7_det]

lemma vandEquiv7_perturbation {u v : Fin 3 → ℝ} (h : ∀ j : Fin 3, |u j - v j| ≤ 1)
    (i : Fin 3) : |vandEquiv7 u i - vandEquiv7 v i| ≤ 7 := by
  have heq : vandEquiv7 u i - vandEquiv7 v i =
      (u 0 - v 0) + (u 1 - v 1) * embR i θ7 + (u 2 - v 2) * (embR i θ7) ^ 2 := by
    rw [vandEquiv7_apply, vandEquiv7_apply]; ring
  have hr : |embR i θ7| ≤ 2 := by
    fin_cases i
    · change |embR 0 θ7| ≤ 2; rw [embR_θ7_0, abs_le]; exact ⟨by linarith [r1_bounds.1], r1_bounds.2.le⟩
    · change |embR 1 θ7| ≤ 2; rw [embR_θ7_1, abs_le]; exact ⟨by linarith [r2_bounds.1], by linarith [r2_bounds.2]⟩
    · change |embR 2 θ7| ≤ 2; rw [embR_θ7_2, abs_le]; exact ⟨r3_bounds.1.le, by linarith [r3_bounds.2]⟩
  have hr2 : |(embR i θ7) ^ 2| ≤ 4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq (by norm_num)
  rw [heq]
  have h1 : |(u 1 - v 1) * embR i θ7| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul (h 1) hr (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have h2 : |(u 2 - v 2) * (embR i θ7) ^ 2| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul (h 2) hr2 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have ha := abs_add_le ((u 0 - v 0) + (u 1 - v 1) * embR i θ7) ((u 2 - v 2) * (embR i θ7) ^ 2)
  have hb := abs_add_le (u 0 - v 0) ((u 1 - v 1) * embR i θ7)
  linarith [h 0, h1, h2, ha, hb]

/-- Extract `(a, b, c) : Fin 3 → ℤ` from `x : 𝓞 K7` via `mkO7`. -/
def vecOfO7 (x : 𝓞 K7) : Fin 3 → ℤ :=
  let a := Classical.choose (discr_K7_and_basis.2 x)
  let h1 := Classical.choose_spec (discr_K7_and_basis.2 x)
  let b := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let c := Classical.choose h2
  ![a, b, c]

lemma mkO7_vecOfO7 (x : 𝓞 K7) : mkO7 (vecOfO7 x 0) (vecOfO7 x 1) (vecOfO7 x 2) = x := by
  let h1 := Classical.choose_spec (discr_K7_and_basis.2 x)
  let h2 := Classical.choose_spec h1
  exact (Classical.choose_spec h2).symm

lemma vecOfO7_mkO7 (n : Fin 3 → ℤ) : vecOfO7 (mkO7 (n 0) (n 1) (n 2)) = n := by
  have h := mkO7_vecOfO7 (mkO7 (n 0) (n 1) (n 2))
  obtain ⟨h0, h1, h2⟩ := mkO7_injective h
  ext j; fin_cases j <;> assumption

lemma vecOfO7_injective : Function.Injective vecOfO7 := by
  intro x y h
  rw [← mkO7_vecOfO7 x, ← mkO7_vecOfO7 y, h]

lemma vandEquiv7_vecOfO7 (x : 𝓞 K7) (i : Fin 3) :
    vandEquiv7 (fun j => (vecOfO7 x j : ℝ)) i = realVal x (placeOfFin i) := by
  conv_rhs => rw [← mkO7_vecOfO7 x, realVal_placeOfFin, embR_mkO7]
  rw [vandEquiv7_apply]

private def unitCube3 (n : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun j : Fin 3 => Set.Ico (n j : ℝ) ((n j : ℝ) + 1))

private lemma measurableSet_vand_unitCube3 (n : Fin 3 → ℤ) :
    MeasurableSet (vandEquiv7 '' unitCube3 n) := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  exact vandEquiv7.symm.continuous.measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

private lemma volume_vand_unitCube3 (n : Fin 3 → ℤ) :
    MeasureTheory.volume (vandEquiv7 '' unitCube3 n) = ENNReal.ofReal 7 := by
  rw [MeasureTheory.Measure.addHaar_image_continuousLinearEquiv, abs_det_vandEquiv7]
  have hcube : MeasureTheory.volume (unitCube3 n) = 1 := by
    unfold unitCube3
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
  rw [hcube, mul_one]

private lemma disjoint_unitCube3 {n1 n2 : Fin 3 → ℤ} (hne : n1 ≠ n2) :
    Disjoint (vandEquiv7 '' unitCube3 n1) (vandEquiv7 '' unitCube3 n2) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro y ⟨⟨u1, hu1, rfl⟩, ⟨u2, hu2, heq⟩⟩
  have hu_eq : u1 = u2 := vandEquiv7.injective heq.symm
  subst hu_eq
  apply hne
  ext j
  have h1 := hu1 j (Set.mem_univ j)
  have h2 := hu2 j (Set.mem_univ j)
  have hfl1 : ⌊u1 j⌋ = n1 j := Int.floor_eq_iff.mpr h1
  have hfl2 : ⌊u1 j⌋ = n2 j := Int.floor_eq_iff.mpr h2
  exact hfl1.symm.trans hfl2

/-- Covolume of `𝓞 K7` in `ArchR K7`: `√|disc(K7)| = √49 = 7`. -/
def covolK7 : ℝ := 7

lemma covolK7_pos : 0 < covolK7 := by unfold covolK7; norm_num

/-- Sharp 3D lattice-point count in any axis-aligned embedding box `embBox L U`
with side lengths `0 ≤ U v - L v ≤ S`. -/
theorem card_embBox_approx {L U : InfinitePlace K7 → ℝ} {S : ℝ}
    (_hS : 0 ≤ S) (hLU : ∀ v, L v ≤ U v ∧ U v - L v ≤ S) :
    |((embBox L U).card : ℝ) - (∏ v : InfinitePlace K7, (U v - L v)) / 7| ≤
      500 * (1 + S ^ 2) := by
  let L' : Fin 3 → ℝ := fun i => L (placeOfFin i)
  let U' : Fin 3 → ℝ := fun i => U (placeOfFin i)
  have hprod_eq : (∏ v : InfinitePlace K7, (U v - L v)) = ∏ i : Fin 3, (U' i - L' i) :=
    (Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun _ => rfl).symm
  rw [hprod_eq]
  have hd_nn : ∀ i : Fin 3, 0 ≤ U' i - L' i := fun i => sub_nonneg.mpr (hLU (placeOfFin i)).1
  have hd_le : ∀ i : Fin 3, U' i - L' i ≤ S := fun i => (hLU (placeOfFin i)).2
  have h2S : 2 * S ≤ 1 + S ^ 2 := by nlinarith [sq_nonneg (S - 1)]
  -- Upper bound via disjoint unit cells inside Outer = ∏ [L' i - 7, U' i + 7]
  let Outer : Set (Fin 3 → ℝ) := Set.univ.pi (fun i : Fin 3 => Set.Icc (L' i - 7) (U' i + 7))
  have hvol_outer : MeasureTheory.volume Outer =
      ENNReal.ofReal (∏ i : Fin 3, (U' i - L' i + 14)) := by
    unfold Outer
    rw [MeasureTheory.volume_pi_pi]
    simp_rw [Real.volume_Icc, show ∀ i, (U' i + 7) - (L' i - 7) = U' i - L' i + 14 by
      intro i; ring]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hd_nn i])]
  have hsub_outer : (⋃ x ∈ embBox L U, vandEquiv7 '' unitCube3 (vecOfO7 x)) ⊆ Outer := by
    intro y hy
    rcases Set.mem_iUnion₂.1 hy with ⟨x, hx, u, hu, rfl⟩
    intro i _
    have hx_i := (mem_embBox.1 hx) (placeOfFin i)
    have hpert : |vandEquiv7 u i - realVal x (placeOfFin i)| ≤ 7 := by
      rw [← vandEquiv7_vecOfO7]
      refine vandEquiv7_perturbation (fun j => ?_) i
      have hj := hu j (Set.mem_univ j)
      rw [abs_le]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    rw [abs_le] at hpert
    exact ⟨by linarith [hx_i.1, hpert.1], by linarith [hx_i.2, hpert.2]⟩
  have hdisj_cells : Set.PairwiseDisjoint (↑(embBox L U) : Set (𝓞 K7))
      (fun x => vandEquiv7 '' unitCube3 (vecOfO7 x)) :=
    fun x _ y _ hxy => disjoint_unitCube3 (fun h => hxy (vecOfO7_injective h))
  have hup_enn : ∑ x ∈ embBox L U, MeasureTheory.volume (vandEquiv7 '' unitCube3 (vecOfO7 x)) ≤
      MeasureTheory.volume Outer := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj_cells
      (fun x _ => measurableSet_vand_unitCube3 (vecOfO7 x))]
    exact MeasureTheory.measure_mono hsub_outer
  simp_rw [volume_vand_unitCube3, Finset.sum_const, nsmul_eq_mul, hvol_outer] at hup_enn
  have hup_real : 7 * ((embBox L U).card : ℝ) ≤ ∏ i : Fin 3, (U' i - L' i + 14) := by
    have h1 : ENNReal.ofReal (7 * ((embBox L U).card : ℝ)) ≤
        ENNReal.ofReal (∏ i : Fin 3, (U' i - L' i + 14)) := by
      have hlhs : ((embBox L U).card : ENNReal) * ENNReal.ofReal 7 =
          ENNReal.ofReal (7 * ((embBox L U).card : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm]
      rwa [← hlhs]
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.prod_nonneg fun i _ => by linarith [hd_nn i])).1 h1
  -- Lower bound: either all U' i - L' i ≥ 14 (cover Inner) or some U' i - L' i < 14
  have hlo_real : (∏ i : Fin 3, (U' i - L' i)) - 3100 * (1 + S ^ 2) ≤
      7 * ((embBox L U).card : ℝ) := by
    by_cases hbig : ∀ i : Fin 3, 14 ≤ U' i - L' i
    · let Inner : Set (Fin 3 → ℝ) :=
        Set.univ.pi (fun i : Fin 3 => Set.Icc (L' i + 7) (U' i - 7))
      have hvol_inner : MeasureTheory.volume Inner =
          ENNReal.ofReal (∏ i : Fin 3, (U' i - L' i - 14)) := by
        unfold Inner
        rw [MeasureTheory.volume_pi_pi]
        simp_rw [Real.volume_Icc, show ∀ i, (U' i - 7) - (L' i + 7) = U' i - L' i - 14 by
          intro i; ring]
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hbig i])]
      have hsub_inner : Inner ⊆ ⋃ x ∈ embBox L U, vandEquiv7 '' unitCube3 (vecOfO7 x) := by
        intro y hy
        let u := vandEquiv7.symm y
        let n : Fin 3 → ℤ := fun j => ⌊u j⌋
        let x : 𝓞 K7 := mkO7 (n 0) (n 1) (n 2)
        have hvec : vecOfO7 x = n := vecOfO7_mkO7 n
        have hu_mem : u ∈ unitCube3 n := fun j _ =>
          ⟨Int.floor_le (u j), Int.lt_floor_add_one (u j)⟩
        have hy_eq : vandEquiv7 u = y := vandEquiv7.apply_symm_apply y
        have hx_mem : x ∈ embBox L U := by
          rw [mem_embBox]
          intro v
          obtain ⟨i, rfl⟩ := placeOfFin_bijective.2 v
          have hy_i := hy i (Set.mem_univ i)
          have hpert : |y i - realVal x (placeOfFin i)| ≤ 7 := by
            rw [← hy_eq, ← vandEquiv7_vecOfO7, hvec]
            refine vandEquiv7_perturbation (fun j => ?_) i
            have hj := hu_mem j (Set.mem_univ j)
            rw [abs_le]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
          rw [abs_le] at hpert
          exact ⟨by linarith [hy_i.1, hpert.2], by linarith [hy_i.2, hpert.1]⟩
        exact Set.mem_iUnion₂.2 ⟨x, hx_mem, hvec ▸ ⟨u, hu_mem, hy_eq⟩⟩
      have hlo_enn : MeasureTheory.volume Inner ≤
          ∑ x ∈ embBox L U, MeasureTheory.volume (vandEquiv7 '' unitCube3 (vecOfO7 x)) :=
        (MeasureTheory.measure_mono hsub_inner).trans (MeasureTheory.measure_biUnion_finset_le _ _)
      simp_rw [volume_vand_unitCube3, Finset.sum_const, nsmul_eq_mul, hvol_inner] at hlo_enn
      have hlo1 : ∏ i : Fin 3, (U' i - L' i - 14) ≤ 7 * ((embBox L U).card : ℝ) := by
        have h1 : ENNReal.ofReal (∏ i : Fin 3, (U' i - L' i - 14)) ≤
            ENNReal.ofReal (7 * ((embBox L U).card : ℝ)) := by
          have hrhs : ((embBox L U).card : ENNReal) * ENNReal.ofReal 7 =
              ENNReal.ofReal (7 * ((embBox L U).card : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm]
          rwa [← hrhs]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      rw [Fin.prod_univ_three] at hlo1 ⊢
      set d0 := U' 0 - L' 0
      set d1 := U' 1 - L' 1
      set d2 := U' 2 - L' 2
      have hd0 : 0 ≤ d0 ∧ d0 ≤ S := ⟨hd_nn 0, hd_le 0⟩
      have hd1 : 0 ≤ d1 ∧ d1 ≤ S := ⟨hd_nn 1, hd_le 1⟩
      have hd2 : 0 ≤ d2 ∧ d2 ≤ S := ⟨hd_nn 2, hd_le 2⟩
      have hpoly : d0 * d1 * d2 - (d0 - 14) * (d1 - 14) * (d2 - 14) ≤ 3100 * (1 + S ^ 2) := by
        have hexp : d0 * d1 * d2 - (d0 - 14) * (d1 - 14) * (d2 - 14) =
            14 * (d0 * d1 + d1 * d2 + d2 * d0) - 196 * (d0 + d1 + d2) + 2744 := by ring
        have hp01 : d0 * d1 ≤ S ^ 2 := by nlinarith
        have hp12 : d1 * d2 ≤ S ^ 2 := by nlinarith
        have hp20 : d2 * d0 ≤ S ^ 2 := by nlinarith
        linarith [sq_nonneg S]
      linarith
    · push Not at hbig
      obtain ⟨i0, hi0⟩ := hbig
      have hprod_sm : ∏ i : Fin 3, (U' i - L' i) ≤ 14 * S ^ 2 := by
        rw [Fin.prod_univ_three]
        have h0 := hd_nn 0; have h1 := hd_nn 1; have h2 := hd_nn 2
        have u0 := hd_le 0; have u1 := hd_le 1; have u2 := hd_le 2
        fin_cases i0
        · change U' 0 - L' 0 < 14 at hi0
          calc (U' 0 - L' 0) * (U' 1 - L' 1) * (U' 2 - L' 2)
              = (U' 0 - L' 0) * ((U' 1 - L' 1) * (U' 2 - L' 2)) := by ring
            _ ≤ 14 * (S * S) :=
                mul_le_mul hi0.le (mul_le_mul u1 u2 h2 (h0.trans u0)) (mul_nonneg h1 h2) (by norm_num)
            _ = 14 * S ^ 2 := by ring
        · change U' 1 - L' 1 < 14 at hi0
          calc (U' 0 - L' 0) * (U' 1 - L' 1) * (U' 2 - L' 2)
              = (U' 1 - L' 1) * ((U' 0 - L' 0) * (U' 2 - L' 2)) := by ring
            _ ≤ 14 * (S * S) :=
                mul_le_mul hi0.le (mul_le_mul u0 u2 h2 (h0.trans u0)) (mul_nonneg h0 h2) (by norm_num)
            _ = 14 * S ^ 2 := by ring
        · change U' 2 - L' 2 < 14 at hi0
          calc (U' 0 - L' 0) * (U' 1 - L' 1) * (U' 2 - L' 2)
              = (U' 2 - L' 2) * ((U' 0 - L' 0) * (U' 1 - L' 1)) := by ring
            _ ≤ 14 * (S * S) :=
                mul_le_mul hi0.le (mul_le_mul u0 u1 h1 (h0.trans u0)) (mul_nonneg h0 h1) (by norm_num)
            _ = 14 * S ^ 2 := by ring
      have hcard_nn : 0 ≤ 7 * ((embBox L U).card : ℝ) := by positivity
      nlinarith [sq_nonneg S]
  have hup_diff : (∏ i : Fin 3, (U' i - L' i + 14)) - (∏ i : Fin 3, (U' i - L' i)) ≤
      3100 * (1 + S ^ 2) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    set d0 := U' 0 - L' 0
    set d1 := U' 1 - L' 1
    set d2 := U' 2 - L' 2
    have hd0 : 0 ≤ d0 ∧ d0 ≤ S := ⟨hd_nn 0, hd_le 0⟩
    have hd1 : 0 ≤ d1 ∧ d1 ≤ S := ⟨hd_nn 1, hd_le 1⟩
    have hd2 : 0 ≤ d2 ∧ d2 ≤ S := ⟨hd_nn 2, hd_le 2⟩
    have hexp : (d0 + 14) * (d1 + 14) * (d2 + 14) - d0 * d1 * d2 =
        14 * (d0 * d1 + d1 * d2 + d2 * d0) + 196 * (d0 + d1 + d2) + 2744 := by ring
    have hp01 : d0 * d1 ≤ S ^ 2 := by nlinarith
    have hp12 : d1 * d2 ≤ S ^ 2 := by nlinarith
    have hp20 : d2 * d0 ≤ S ^ 2 := by nlinarith
    linarith [h2S, sq_nonneg S]
  rw [abs_le]
  constructor
  · linarith [sq_nonneg S]
  · linarith [sq_nonneg S]

/-- Primary congruence count in `embBox L U`: filtering by `d ∣ x - r0` for `IsPrimary d`
divides the main volume by `nrm d` with error `O(1 + S^2 / (nrm d)^(2/3))`. -/
theorem card_embBox_cong_approx {L U : InfinitePlace K7 → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hLU : ∀ v, L v ≤ U v ∧ U v - L v ≤ S)
    {d : 𝓞 K7} (hd : IsPrimary d) (r0 : 𝓞 K7) :
    |(((embBox L U).filter (fun x => d ∣ x - r0)).card : ℝ) -
        (∏ v : InfinitePlace K7, (U v - L v)) / (7 * (CMGold.nrm d : ℝ))| ≤
      (500 * (1 + 1 / cmin7 ^ 2)) *
        (1 + S ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) := by
  have hd_pos : ∀ v, 0 < realVal d v := realVal_pos_of_isPrimary hd
  have hd_ne : d ≠ 0 := isPrimary_ne_zero hd
  let Ld : InfinitePlace K7 → ℝ := fun v => (L v - realVal r0 v) / realVal d v
  let Ud : InfinitePlace K7 → ℝ := fun v => (U v - realVal r0 v) / realVal d v
  let Sd : ℝ := (S / cmin7) / (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))
  have hcmin := cmin7_pos
  have hnrm_pos : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd_ne
  have hSd_nn : 0 ≤ Sd := by dsimp [Sd]; positivity
  have hLUd : ∀ v, Ld v ≤ Ud v ∧ Ud v - Ld v ≤ Sd := by
    intro v
    have hsub : Ud v - Ld v = (U v - L v) / realVal d v := by
      dsimp [Ld, Ud]; field_simp [(hd_pos v).ne']; ring
    refine ⟨?_, ?_⟩
    · have : 0 ≤ Ud v - Ld v := by
        rw [hsub]; exact div_nonneg (sub_nonneg.mpr (hLU v).1) (hd_pos v).le
      linarith
    · rw [hsub]
      have hdv_lo := (realVal_bounds_of_isPrimary hd v).1
      calc (U v - L v) / realVal d v
          ≤ S / (cmin7 * (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) :=
            div_le_div₀ hS (hLU v).2 (by positivity) hdv_lo
        _ = Sd := by dsimp [Sd]; rw [div_div]
  have hbij : ((embBox L U).filter (fun x => d ∣ x - r0)).card = (embBox Ld Ud).card := by
    symm
    refine Finset.card_bij (fun y _ => r0 + d * y) ?_ ?_ ?_
    · intro y hy
      rw [mem_embBox] at hy
      refine Finset.mem_filter.2 ⟨mem_embBox.2 fun v => ?_, ⟨y, by ring⟩⟩
      have hv := hy v
      dsimp [Ld, Ud] at hv
      have h1 := (div_le_iff₀ (hd_pos v)).mp hv.1
      have h2 := (le_div_iff₀ (hd_pos v)).mp hv.2
      rw [realVal_add, realVal_mul]
      exact ⟨by linarith, by linarith⟩
    · intro y1 _ y2 _ heq
      exact mul_left_cancel₀ hd_ne (add_left_cancel heq)
    · intro x hx
      obtain ⟨hxB, y, hy⟩ := Finset.mem_filter.1 hx
      refine ⟨y, mem_embBox.2 fun v => ?_, by linear_combination -hy⟩
      have hxv := (mem_embBox.1 hxB) v
      have hxr : realVal x v - realVal r0 v = realVal d v * realVal y v := by
        rw [← realVal_sub, hy, realVal_mul]
      dsimp [Ld, Ud]
      exact ⟨(div_le_iff₀ (hd_pos v)).mpr (by linarith),
        (le_div_iff₀ (hd_pos v)).mpr (by linarith)⟩
  have hprod_d : (∏ v : InfinitePlace K7, (Ud v - Ld v)) / 7 =
      (∏ v : InfinitePlace K7, (U v - L v)) / (7 * (CMGold.nrm d : ℝ)) := by
    have hsub : ∀ v : InfinitePlace K7, Ud v - Ld v = (U v - L v) / realVal d v := fun v => by
      dsimp [Ld, Ud]; field_simp [(hd_pos v).ne']; ring
    simp_rw [hsub, Finset.prod_div_distrib, prod_realVal_of_pos hd_pos, div_div, mul_comm (7 : ℝ)]
  rw [hbij, ← hprod_d]
  refine (card_embBox_approx hSd_nn hLUd).trans ?_
  have hSd_sq : Sd ^ 2 = (1 / cmin7 ^ 2) * (S ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) := by
    dsimp [Sd]
    rw [div_pow, div_pow, ← Real.rpow_natCast ((CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) 2,
      ← Real.rpow_mul hnrm_pos.le]
    norm_num; ring
  rw [hSd_sq]
  have h1 : 0 ≤ 1 / cmin7 ^ 2 := by positivity
  have h2 : 0 ≤ S ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)) := by positivity
  nlinarith

/-! ### Part 3: Half-open sub-boxes `subEmbBox` and $M_0^3$ grid partition `gridSubBox` -/

/-- Sub-box of `embBox L U` with selectable open/closed upper boundary in each coordinate. -/
def subEmbBox (L U : InfinitePlace K7 → ℝ) (closedHi : InfinitePlace K7 → Bool) : Finset (𝓞 K7) :=
  (embBox L U).filter (fun x => ∀ v, L v ≤ realVal x v ∧
    if closedHi v then realVal x v ≤ U v else realVal x v < U v)

lemma subEmbBox_subset_embBox (L U : InfinitePlace K7 → ℝ) (closedHi : InfinitePlace K7 → Bool) :
    subEmbBox L U closedHi ⊆ embBox L U :=
  Finset.filter_subset _ _

lemma mem_subEmbBox {L U : InfinitePlace K7 → ℝ} {closedHi : InfinitePlace K7 → Bool} {x : 𝓞 K7} :
    x ∈ subEmbBox L U closedHi ↔
      ∀ v, L v ≤ realVal x v ∧ (if closedHi v then realVal x v ≤ U v else realVal x v < U v) := by
  unfold subEmbBox
  rw [Finset.mem_filter, mem_embBox]
  refine ⟨fun h => h.2, fun h => ⟨fun v => ⟨(h v).1, ?_⟩, h⟩⟩
  have hv := (h v).2
  by_cases hc : closedHi v
  · simpa [hc] using hv
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv; exact hv.le

/-- `embBox L U \ subEmbBox L U closedHi` lies in 3 zero-thickness upper faces, hence has `O(1 + S^2)` points. -/
lemma card_embBox_sdiff_subEmbBox_le {L U : InfinitePlace K7 → ℝ}
    (closedHi : InfinitePlace K7 → Bool) {S : ℝ}
    (hS : 0 ≤ S) (hLU : ∀ v, L v ≤ U v ∧ U v - L v ≤ S) :
    (((embBox L U \ subEmbBox L U closedHi).card : ℕ) : ℝ) ≤ 1500 * (1 + S ^ 2) := by
  let face (v0 : InfinitePlace K7) : Finset (𝓞 K7) :=
    embBox (fun v => if v = v0 then U v0 else L v) U
  have hcov : embBox L U \ subEmbBox L U closedHi ⊆ Finset.univ.biUnion face := by
    intro x hx
    obtain ⟨hxB, hxNot⟩ := Finset.mem_sdiff.1 hx
    rw [mem_embBox] at hxB
    rw [mem_subEmbBox] at hxNot
    push Not at hxNot
    obtain ⟨v0, hv0⟩ := hxNot
    have heq_U : realVal x v0 = U v0 := by
      have h1 := hv0 (hxB v0).1
      by_cases hc : closedHi v0
      · simp [hc] at h1; linarith [(hxB v0).2]
      · simp [hc] at h1; linarith [(hxB v0).2]
    refine Finset.mem_biUnion.2 ⟨v0, Finset.mem_univ v0, mem_embBox.2 fun v => ?_⟩
    by_cases hv : v = v0
    · subst hv; simp [heq_U]
    · simp [hv, (hxB v).1, (hxB v).2]
  have hface_card : ∀ v0 : InfinitePlace K7, ((face v0).card : ℝ) ≤ 500 * (1 + S ^ 2) := by
    intro v0
    have hLU_f : ∀ v, (if v = v0 then U v0 else L v) ≤ U v ∧
        U v - (if v = v0 then U v0 else L v) ≤ S := fun v => by
      by_cases hv : v = v0
      · subst hv; simp [hS]
      · simp [hv, (hLU v).1, (hLU v).2]
    have hvol0 : (∏ v : InfinitePlace K7, (U v - if v = v0 then U v0 else L v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v0) (by simp)
    have hb := (abs_le.1 (card_embBox_approx hS hLU_f)).2
    rw [hvol0, zero_div, sub_zero] at hb
    exact hb
  have hnat : (embBox L U \ subEmbBox L U closedHi).card ≤ ∑ v0 : InfinitePlace K7, (face v0).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_inf : Fintype.card (InfinitePlace K7) = 3 := by
    rw [card_inf_eq_deg, deg_K7]
  calc (((embBox L U \ subEmbBox L U closedHi).card : ℕ) : ℝ)
      ≤ ∑ v0 : InfinitePlace K7, ((face v0).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _v0 : InfinitePlace K7, 500 * (1 + S ^ 2) := Finset.sum_le_sum fun v0 _ => hface_card v0
    _ = 1500 * (1 + S ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_inf, nsmul_eq_mul]; ring

/-- Index set `{0, ..., M0 - 1}^3` for subdividing `embBox L U` into `M0^3` sub-boxes. -/
def gridIdx (M0 : ℕ) : Finset (InfinitePlace K7 → ℕ) :=
  Fintype.piFinset (fun _ : InfinitePlace K7 => Finset.range M0)

def gridLo (L U : InfinitePlace K7 → ℝ) (M0 : ℕ) (r : InfinitePlace K7 → ℕ)
    (v : InfinitePlace K7) : ℝ :=
  L v + (r v : ℝ) * ((U v - L v) / (M0 : ℝ))

def gridHi (L U : InfinitePlace K7 → ℝ) (M0 : ℕ) (r : InfinitePlace K7 → ℕ)
    (v : InfinitePlace K7) : ℝ :=
  if r v + 1 = M0 then U v else L v + ((r v + 1 : ℕ) : ℝ) * ((U v - L v) / (M0 : ℝ))

def gridClosed (M0 : ℕ) (r : InfinitePlace K7 → ℕ) (v : InfinitePlace K7) : Bool :=
  decide (r v + 1 = M0)

def gridSubBox (L U : InfinitePlace K7 → ℝ) (M0 : ℕ) (r : InfinitePlace K7 → ℕ) : Finset (𝓞 K7) :=
  subEmbBox (gridLo L U M0 r) (gridHi L U M0 r) (gridClosed M0 r)

lemma card_gridIdx (M0 : ℕ) : (gridIdx M0).card = M0 ^ 3 := by
  unfold gridIdx
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]

lemma gridHi_sub_gridLo {L U : InfinitePlace K7 → ℝ} {M0 : ℕ} (hM0 : 1 ≤ M0)
    {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0) (v : InfinitePlace K7) :
    gridHi L U M0 r v - gridLo L U M0 r v = (U v - L v) / (M0 : ℝ) := by
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  have hrv : r v < M0 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr v)
  unfold gridHi gridLo
  by_cases hlast : r v + 1 = M0
  · rw [ite_eq_left hlast]
    have hcast : (r v : ℝ) = (M0 : ℝ) - 1 := by
      have : ((r v + 1 : ℕ) : ℝ) = (M0 : ℝ) := by exact_mod_cast hlast
      push_cast at this; linarith
    rw [hcast]; field_simp [hM0_pos.ne']; ring
  · rw [ite_eq_right hlast]; push_cast; ring

lemma gridLo_le_gridHi {L U : InfinitePlace K7 → ℝ} (hLU : ∀ v, L v ≤ U v)
    {M0 : ℕ} (hM0 : 1 ≤ M0) {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0)
    (v : InfinitePlace K7) :
    L v ≤ gridLo L U M0 r v ∧ gridLo L U M0 r v ≤ gridHi L U M0 r v ∧ gridHi L U M0 r v ≤ U v := by
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  have hrv : r v < M0 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr v)
  have hstep_nn : 0 ≤ (U v - L v) / (M0 : ℝ) := div_nonneg (sub_nonneg.mpr (hLU v)) hM0_pos.le
  have hdiff := gridHi_sub_gridLo (L := L) (U := U) hM0 hr v
  refine ⟨?_, by linarith, ?_⟩
  · unfold gridLo
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep_nn)
  · unfold gridHi
    by_cases hlast : r v + 1 = M0
    · rw [ite_eq_left hlast]
    · rw [ite_eq_right hlast]
      have hle : ((r v + 1 : ℕ) : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (show r v + 1 ≤ M0 by omega)
      have h1 : ((r v + 1 : ℕ) : ℝ) * ((U v - L v) / (M0 : ℝ)) ≤
          (M0 : ℝ) * ((U v - L v) / (M0 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle hstep_nn
      have h2 : (M0 : ℝ) * ((U v - L v) / (M0 : ℝ)) = U v - L v := mul_div_cancel₀ _ hM0_pos.ne'
      linarith

lemma prod_gridSubBox_width {L U : InfinitePlace K7 → ℝ} {M0 : ℕ} (hM0 : 1 ≤ M0)
    {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0) :
    ∏ v : InfinitePlace K7, (gridHi L U M0 r v - gridLo L U M0 r v) =
      (∏ v : InfinitePlace K7, (U v - L v)) / (M0 : ℝ) ^ 3 := by
  simp_rw [gridHi_sub_gridLo hM0 hr, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, card_inf_eq_deg, deg_K7]

lemma biUnion_gridSubBox {L U : InfinitePlace K7 → ℝ} (hLU : ∀ v, L v ≤ U v)
    {M0 : ℕ} (hM0 : 1 ≤ M0) :
    (gridIdx M0).biUnion (gridSubBox L U M0) = embBox L U := by
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hx⟩
    rw [gridSubBox, mem_subEmbBox] at hx
    rw [mem_embBox]
    intro v
    have hbd := gridLo_le_gridHi hLU hM0 hr v
    have hxv := hx v
    refine ⟨hbd.1.trans hxv.1, ?_⟩
    by_cases hc : gridClosed M0 r v
    · simp only [hc, ↓reduceIte] at hxv; exact hxv.2.trans hbd.2.2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hxv; exact hxv.2.le.trans hbd.2.2
  · intro hx
    rw [mem_embBox] at hx
    let r : InfinitePlace K7 → ℕ := fun v =>
      if U v = L v then M0 - 1
      else min (M0 - 1) ⌊(realVal x v - L v) / ((U v - L v) / (M0 : ℝ))⌋₊
    have hr : r ∈ gridIdx M0 := by
      rw [gridIdx, Fintype.mem_piFinset]
      intro v; rw [Finset.mem_range]; dsimp [r]
      split_ifs <;> omega
    refine ⟨r, hr, mem_subEmbBox.2 fun v => ?_⟩
    by_cases heq : U v = L v
    · have hrv : r v = M0 - 1 := ite_eq_left heq
      have hlast : r v + 1 = M0 := by omega
      have hxv : realVal x v = L v := le_antisymm ((hx v).2.trans_eq heq) (hx v).1
      simp [gridLo, gridHi, gridClosed, hlast, heq, hxv]
    · have hlt : L v < U v := lt_of_le_of_ne (hLU v) (Ne.symm heq)
      have hstep : 0 < (U v - L v) / (M0 : ℝ) := div_pos (sub_pos.mpr hlt) hM0_pos
      set k := ⌊(realVal x v - L v) / ((U v - L v) / (M0 : ℝ))⌋₊
      have hrv : r v = min (M0 - 1) k := ite_eq_right heq
      have hdiv_nn : 0 ≤ (realVal x v - L v) / ((U v - L v) / (M0 : ℝ)) :=
        div_nonneg (sub_nonneg.mpr (hx v).1) hstep.le
      by_cases hk : M0 - 1 ≤ k
      · have hrv_eq : r v = M0 - 1 := hrv.trans (min_eq_left hk)
        have hlast : r v + 1 = M0 := by omega
        have hk_le : ((M0 - 1 : ℕ) : ℝ) ≤ (realVal x v - L v) / ((U v - L v) / (M0 : ℝ)) :=
          (by exact_mod_cast hk : ((M0 - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans (Nat.floor_le hdiv_nn)
        have hlo : gridLo L U M0 r v ≤ realVal x v := by
          unfold gridLo; rw [hrv_eq]
          have := (le_div_iff₀ hstep).mp hk_le
          linarith
        simp [gridHi, gridClosed, hlast, hlo, (hx v).2]
      · push Not at hk
        have hrv_eq : r v = k := hrv.trans (min_eq_right hk.le)
        have hnot_last : r v + 1 ≠ M0 := by omega
        have hk_lo : (k : ℝ) ≤ (realVal x v - L v) / ((U v - L v) / (M0 : ℝ)) :=
          Nat.floor_le hdiv_nn
        have hk_hi : (realVal x v - L v) / ((U v - L v) / (M0 : ℝ)) < ((k + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hlo : gridLo L U M0 r v ≤ realVal x v := by
          unfold gridLo; rw [hrv_eq]
          have := (le_div_iff₀ hstep).mp hk_lo
          linarith
        have hhi : realVal x v < gridHi L U M0 r v := by
          unfold gridHi; rw [ite_eq_right hnot_last, hrv_eq]
          have := (div_lt_iff₀ hstep).mp hk_hi
          linarith
        simp [gridClosed, hnot_last, hlo, hhi]

lemma pairwiseDisjoint_gridSubBox {L U : InfinitePlace K7 → ℝ} (hLU : ∀ v, L v ≤ U v)
    {M0 : ℕ} (hM0 : 1 ≤ M0) :
    Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ)) (gridSubBox L U M0) := by
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  intro r1 hr1 r2 hr2 hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2
  apply hne
  ext v
  by_contra hv_ne
  rw [gridSubBox, mem_subEmbBox] at hx1 hx2
  have hrv1 : r1 v < M0 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr1 v)
  have hrv2 : r2 v < M0 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr2 v)
  have hstep_nn : 0 ≤ (U v - L v) / (M0 : ℝ) := div_nonneg (sub_nonneg.mpr (hLU v)) hM0_pos.le
  wlog hlt : r1 v < r2 v generalizing r1 r2
  · exact this hr2 hr1 (Ne.symm hne) hx2 hx1 (Ne.symm hv_ne) hrv2 hrv1 (by omega)
  have hnot_last1 : r1 v + 1 ≠ M0 := by omega
  have hx1_lt : realVal x v < L v + ((r1 v + 1 : ℕ) : ℝ) * ((U v - L v) / (M0 : ℝ)) := by
    have h1 := (hx1 v).2
    simpa [gridClosed, gridHi, hnot_last1] using h1
  have hx2_ge : L v + (r2 v : ℝ) * ((U v - L v) / (M0 : ℝ)) ≤ realVal x v := (hx2 v).1
  have hle_idx : ((r1 v + 1 : ℕ) : ℝ) ≤ (r2 v : ℝ) := by exact_mod_cast hlt
  have hle_val : L v + ((r1 v + 1 : ℕ) : ℝ) * ((U v - L v) / (M0 : ℝ)) ≤
      L v + (r2 v : ℝ) * ((U v - L v) / (M0 : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hle_idx hstep_nn]
  linarith

/-! ### Part 4: Thin symmetric target box `boxW w` and rescaled boxes `rescaledBoxW w d` -/

def boxWLo (w : 𝓞 K7) (v : InfinitePlace K7) : ℝ :=
  (4999 / 10000 : ℝ) * realVal w v

def boxWHi (w : 𝓞 K7) (v : InfinitePlace K7) : ℝ :=
  (5001 / 10000 : ℝ) * realVal w v

/-- Thin symmetric 3D embedding box around `(1 / 2) * w`: `0.4999 w_v ≤ realVal x v ≤ 0.5001 w_v`. -/
def boxW (w : 𝓞 K7) : Finset (𝓞 K7) :=
  embBox (boxWLo w) (boxWHi w)

/-- Primes inside `boxW w`. -/
def boxWPrimes (w : 𝓞 K7) : Finset (𝓞 K7) :=
  (boxW w).filter Prime

/-- Rescaled box `d⁻¹ B(w)` for any totally positive divisor `d`. -/
def rescaledBoxW (w d : 𝓞 K7) : Finset (𝓞 K7) :=
  embBox (fun v => boxWLo w v / realVal d v) (fun v => boxWHi w v / realVal d v)

def rescaledBoxWPrimes (w d : 𝓞 K7) : Finset (𝓞 K7) :=
  (rescaledBoxW w d).filter Prime

/-- Lower norm scale `X = ⌊(4999/10000)^3 * N(w)⌋` of `boxW w`. -/
def boxWX (w : 𝓞 K7) : ℕ :=
  ⌊(4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)⌋₊

/-- Upper norm scale `Xtilde = ⌈(5001/10000)^3 * N(w)⌉` of `boxW w`. -/
def boxWXtilde (w : 𝓞 K7) : ℕ :=
  ⌈(5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)⌉₊

/-- Exact symmetry `w - x ∈ boxW w ↔ x ∈ boxW w`! -/
lemma mem_boxW_sub_iff {w x : 𝓞 K7} : w - x ∈ boxW w ↔ x ∈ boxW w := by
  simp only [boxW, mem_embBox, boxWLo, boxWHi, realVal_sub]
  exact ⟨fun h v => ⟨by linarith [(h v).2], by linarith [(h v).1]⟩,
    fun h v => ⟨by linarith [(h v).2], by linarith [(h v).1]⟩⟩

lemma boxW_pos {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v) {x : 𝓞 K7} (hx : x ∈ boxW w)
    (v : InfinitePlace K7) : 0 < realVal x v :=
  embBox_pos (fun v => by have := hw v; unfold boxWLo; positivity) hx v

lemma boxW_sub_pos {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v) {x : 𝓞 K7} (hx : x ∈ boxW w)
    (v : InfinitePlace K7) : 0 < realVal (w - x) v :=
  boxW_pos hw (mem_boxW_sub_iff.2 hx) v

lemma prod_boxW_width {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v) :
    ∏ v : InfinitePlace K7, (boxWHi w v - boxWLo w v) =
      (2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
  have hsub : ∀ v, boxWHi w v - boxWLo w v = (2 / 10000 : ℝ) * realVal w v := fun v => by
    unfold boxWHi boxWLo; ring
  simp_rw [hsub, Finset.prod_mul_distrib, prod_realVal_of_pos hw, Finset.prod_const,
    Finset.card_univ, card_inf_eq_deg, deg_K7]

lemma spanI_injOn_boxW {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v) :
    Set.InjOn CMGold.spanI (boxW w : Set (𝓞 K7)) :=
  spanI_injOn_embBox (fun v => by have := hw v; unfold boxWLo; positivity)
    (fun v => by unfold boxWLo boxWHi; linarith [hw v])

lemma spanI_injOn_rescaledBoxW {w d : 𝓞 K7} (hw : ∀ v, 0 < realVal w v)
    (hd : ∀ v, 0 < realVal d v) :
    Set.InjOn CMGold.spanI (rescaledBoxW w d : Set (𝓞 K7)) :=
  spanI_injOn_embBox (fun v => div_pos (by have := hw v; unfold boxWLo; positivity) (hd v))
    (fun v => by
      have hwv := hw v; have hdv := hd v
      rw [show 2 * (boxWLo w v / realVal d v) = (2 * boxWLo w v) / realVal d v by ring]
      exact div_lt_div_of_pos_right (by unfold boxWLo boxWHi; linarith) hdv)

lemma mem_rescaledBoxW_iff {w d y : 𝓞 K7} (hd : ∀ v, 0 < realVal d v) :
    y ∈ rescaledBoxW w d ↔ d * y ∈ boxW w := by
  simp only [rescaledBoxW, boxW, mem_embBox, realVal_mul]
  refine ⟨fun h v => ?_, fun h v => ?_⟩
  · have hv := h v
    exact ⟨by have := (div_le_iff₀ (hd v)).mp hv.1; linarith,
      by have := (le_div_iff₀ (hd v)).mp hv.2; linarith⟩
  · have hv := h v
    exact ⟨(div_le_iff₀ (hd v)).mpr (by linarith),
      (le_div_iff₀ (hd v)).mpr (by linarith)⟩

lemma boxW_nrm_real_bounds {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v)
    {x : 𝓞 K7} (hx : x ∈ boxW w) :
    (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤ (CMGold.nrm x : ℝ) ∧
      (CMGold.nrm x : ℝ) ≤ (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
  obtain ⟨hlo, hhi⟩ := embBox_nrm_bounds (fun v => by have := hw v; unfold boxWLo; positivity) hx
  have h1 : ∏ v : InfinitePlace K7, boxWLo w v = (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
    unfold boxWLo
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
  have h2 : ∏ v : InfinitePlace K7, boxWHi w v = (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
    unfold boxWHi
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
  exact ⟨h1 ▸ hlo, hhi.trans_eq h2⟩

lemma boxW_nrm_bounds {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v)
    {x : 𝓞 K7} (hx : x ∈ boxW w) :
    boxWX w ≤ CMGold.nrm x ∧ CMGold.nrm x ≤ boxWXtilde w := by
  obtain ⟨hlo, hhi⟩ := boxW_nrm_real_bounds hw hx
  exact ⟨Nat.floor_le_of_le hlo, by exact_mod_cast hhi.trans (Nat.le_ceil _)⟩

/-- For `boxWX w ≥ 10000000`, `boxWXtilde w ≤ (1002001 / 1000000) * boxWX w`,
matching the exact `1002001 / 1000000` Chen integral margin. -/
lemma boxWXtilde_le_margin {w : 𝓞 K7} (hX : 10000000 ≤ boxWX w) :
    (boxWXtilde w : ℝ) ≤ (1002001 / 1000000 : ℝ) * (boxWX w : ℝ) := by
  have hX_r : (10000000 : ℝ) ≤ (boxWX w : ℝ) := by exact_mod_cast hX
  have hlo : (boxWX w : ℝ) ≤ (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) :=
    Nat.floor_le (by positivity)
  have hlt1 : (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) < (boxWX w : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hhi : (boxWXtilde w : ℝ) < (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hratio : (5001 / 10000 : ℝ) ^ 3 ≤ (1001201 / 1000000 : ℝ) * (4999 / 10000 : ℝ) ^ 3 := by
    norm_num
  have h1 : (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤
      (1001201 / 1000000 : ℝ) * ((boxWX w : ℝ) + 1) := by
    calc (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)
        ≤ ((1001201 / 1000000 : ℝ) * (4999 / 10000 : ℝ) ^ 3) * (CMGold.nrm w : ℝ) :=
          mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = (1001201 / 1000000 : ℝ) * ((4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)) := by ring
      _ ≤ (1001201 / 1000000 : ℝ) * ((boxWX w : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlt1.le (by norm_num)
  linarith

end Shanks7
end
