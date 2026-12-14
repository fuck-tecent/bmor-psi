import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

open Finset Matrix Function

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Ff17HankelSubsets : (by
  classical
  exact
    ∀ (K : Type) [Field K] (d : ℕ) (x : Fin d → K),
    let D := fun I : Finset (Fin d) =>
      ∏ i ∈ I, ∏ j ∈ I.filter (fun j => j < i), (x i - x j)^2
    ∀ (w : Fin d → K) (l : ℕ), l ≤ d →
      Matrix.det (Matrix.of (fun i j : Fin l =>
        ∑ k : Fin d, w k * x k ^ (i.val + j.val))) =
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard l, (∏ k ∈ I, w k) * D I) := by
  classical
  intro K inst d x D w l _
  let F := fun p : Fin l → Fin d =>
    (∏ i, w (p i)) * (∏ i, x (p i) ^ i.val) * (vandermonde (x ∘ p)).det
  have he : (Matrix.of (fun i j : Fin l =>
        ∑ k : Fin d, w k * x k ^ (i.val + j.val))).det = ∑ p, F p := by
    simp only [det_apply', Matrix.of_apply, pow_add, Fintype.prod_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [F]
    rw [← det_transpose, det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [prod_mul_distrib, transpose_apply, vandermonde_apply, Function.comp_apply]
    ring
  rw [he]
  let S := univ.filter (fun p : Fin l → Fin d => Injective p)
  have hs : ∑ p, F p = ∑ p ∈ S, F p := by
    symm
    refine sum_subset (filter_subset _ _) fun p _ hp => ?_
    have hn : ¬ Injective p := by simpa [S] using hp
    unfold Injective at hn
    push Not at hn
    obtain ⟨i,j,h,ne⟩ := hn
    exact mul_eq_zero_of_right _ (det_vandermonde_eq_zero_iff.mpr ⟨i,j,congrArg x h,ne⟩)
  have hm : ∀ p ∈ S, univ.image p ∈ (univ : Finset (Fin d)).powersetCard l := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hp).2, card_univ, Fintype.card_fin]⟩
  rw [hs, ← sum_fiberwise_of_maps_to (g := fun p => univ.image p) hm]
  refine sum_congr rfl fun I hI => ?_
  let e := I.orderEmbOfFin (mem_powersetCard.mp hI).2
  have ei : univ.image e = I := image_orderEmbOfFin_univ _ _
  have hf : (∑ p ∈ S with univ.image p = I, F p) =
      ∑ σ : Equiv.Perm (Fin l), F (e ∘ σ) := by
    symm
    refine sum_bij (fun σ _ => e ∘ σ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro σ _
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e.injective.comp σ.injective⟩, ?_⟩
      rw [← image_image, show univ.image σ = univ from by ext i; simp, ei]
    · intro σ _ τ _ h
      exact Equiv.ext fun i => e.injective (congrFun h i)
    · intro p hp
      obtain ⟨hp, hi⟩ := mem_filter.mp hp
      have hin := (mem_filter.mp hp).2
      have hx : ∀ i, ∃ j, e j = p i := by
        intro i
        have ht : p i ∈ univ.image e := by rw [ei, ← hi]; exact mem_image_of_mem _ (mem_univ i)
        exact (mem_image.mp ht).imp fun j hj => hj.2
      choose q hq using hx
      have hq' : Injective q := fun i j h => hin ((hq i).symm.trans ((congrArg e h).trans (hq j)))
      exact ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq'), mem_univ _, funext hq⟩
  rw [hf]
  let V := vandermonde (x ∘ e)
  have hd : D I = V.det ^ 2 := by
    dsimp only [D, V]
    rw [← ei, prod_image e.injective.injOn, det_vandermonde]
    simp only [filter_image, prod_image e.injective.injOn, OrderEmbedding.lt_iff_lt,
      Function.comp_apply, ← prod_pow]
    apply Finset.prod_comm'
    intros; simp
  rw [hd, sq, ← mul_assoc]
  conv_rhs => lhs; rhs; rw [det_apply']
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  have hw : (∏ i, w ((e ∘ σ) i)) = ∏ k ∈ I, w k := by
    rw [← ei, prod_image e.injective.injOn]
    exact Equiv.prod_comp σ (fun i => w (e i))
  dsimp only [F]
  rw [hw]
  change _ * (V.submatrix σ id).det = _
  rw [det_permute]
  simp only [V, vandermonde_apply, Function.comp_apply]
  ac_rfl
