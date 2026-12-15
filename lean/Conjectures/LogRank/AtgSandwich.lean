import Mathlib
open Finset Module

namespace SparseRows
variable {I J : Type} [Fintype I] [Fintype J]
noncomputable def wt {I : Type} [Fintype I] (f : I → ℝ) := (univ.filter fun i => f i ≠ 0).card

lemma thin (w : I × J → ℝ) (b : ℕ) (h : ∀ i, (fun j => w (i,j)) ≠ 0 → b ≤ wt (fun j => w (i,j))) (j : J) :
    wt (fun i => w (i,j))*b ≤ wt w := by
  let R := univ.filter fun i => w (i,j) ≠ 0
  have e : wt w = ∑ i, wt (fun k => w (i,k)) := by
    unfold wt
    apply Nat.cast_injective (R:=ℤ)
    simp only [Nat.cast_sum,← sum_boole,Fintype.sum_prod_type]
  rw [e]
  change R.card*b ≤ _
  rw [← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun i => wt (fun k => w (i,k))) (subset_univ R))
  apply sum_le_sum
  intro i m
  apply h i
  intro g
  exact (mem_filter.mp m).2 (congrFun g j)

lemma dim (U : Submodule ℝ (I → ℝ)) (V : Submodule ℝ (J → ℝ)) (W : Submodule ℝ (I × J → ℝ))
    (c : ∀ w ∈ W, ∀ j, (fun i => w (i,j)) ∈ U) (r : ∀ w ∈ W, ∀ i, (fun j => w (i,j)) ∈ V) :
    finrank ℝ W ≤ finrank ℝ U * finrank ℝ V := by
  classical
  let col (w : W) (j : J) : U := ⟨_,c w w.property j⟩
  have mem (w : W) (l : U →ₗ[ℝ] ℝ) : (fun j => l (col w j)) ∈ V := by
    obtain ⟨g,rfl⟩ := l.exists_extend
    have e : (fun j => (g.comp U.subtype) (col w j)) =
        ∑ i, g (Pi.basisFun ℝ I i) • (fun j => w.val (i,j)) := by
      ext j
      change g (fun i => w.val (i,j)) = _
      conv_lhs => rw [← (Pi.basisFun ℝ I).sum_repr (fun i => w.val (i,j))]
      simp [map_sum,Pi.basisFun_repr,Finset.sum_apply,mul_comm]
    rw [e]
    exact V.sum_mem fun i _ => V.smul_mem _ (r _ w.property i)
  let f : W →ₗ[ℝ] ((U →ₗ[ℝ] ℝ) →ₗ[ℝ] V) :=
    { toFun := fun w =>
        { toFun := fun l => ⟨_,mem w l⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_add' := by
        intro w z;ext l j
        exact l.map_add (col w j) (col z j)
      map_smul' := by
        intro a w;ext l j
        exact l.map_smul a (col w j) }
  have inj : Function.Injective f := by
    intro w z e
    apply Subtype.ext
    funext ⟨i,j⟩
    exact congrFun (congrArg Subtype.val (LinearMap.congr_fun e ((LinearMap.proj i).comp U.subtype))) j
  simpa [finrank_linearMap] using LinearMap.finrank_le_finrank_of_injective inj

lemma swapwt (w : I × J → ℝ) : wt (fun p : J × I => w p.swap) = wt w := by
  unfold wt
  apply Nat.cast_injective (R:=ℤ)
  simp only [← sum_boole,Fintype.sum_prod_type]
  rw [sum_comm];rfl
end SparseRows
open SparseRows

theorem Conjectures.LogRank.AtgSandwich : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ a b : ℕ, (∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) → (∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) →
    0 < a → 0 < b → ∀ t : ℕ,
    Module.finrank ℝ (Submodule.span ℝ {v : Fin m × Fin n → ℝ | v ∈ W ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ t}) ≤ Module.finrank ℝ (Submodule.span ℝ {v : Fin m → ℝ | v ∈ U ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ t / b}) * Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | v ∈ V ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ t / a})) := by
  classical
  intro m n U V W a b hu hv ha hb t
  have slice (w) (g : w ∈ W) :
      (∀ j, (fun i => w (i,j)) ∈ U) ∧ (∀ i, (fun j => w (i,j)) ∈ V) := by
    induction g using Submodule.span_induction with
    | mem w h =>
      obtain ⟨u,p,v,q,rfl⟩ := h
      exact ⟨fun j => by simpa [Pi.smul_def,mul_comm] using U.smul_mem (v j) p,
        fun i => V.smul_mem (u i) q⟩
    | zero => exact ⟨fun _ => U.zero_mem,fun _ => V.zero_mem⟩
    | add x y _ _ h g => exact ⟨fun j => U.add_mem (h.1 j) (g.1 j),fun i => V.add_mem (h.2 i) (g.2 i)⟩
    | smul c w _ h => exact ⟨fun j => U.smul_mem c (h.1 j),fun i => V.smul_mem c (h.2 i)⟩
  apply SparseRows.dim
  · intro w g
    induction g using Submodule.span_induction with
    | mem w h =>
      intro j
      apply Submodule.subset_span
      obtain ⟨u,v⟩ := slice w h.1
      exact ⟨u j,Nat.le_div_iff_mul_le hb |>.mpr ((thin w b (fun i => hv _ (v i)) j).trans h.2)⟩
    | zero => exact fun _ => Submodule.zero_mem _
    | add x y _ _ h g => exact fun j => Submodule.add_mem _ (h j) (g j)
    | smul c w _ h => exact fun j => Submodule.smul_mem _ c (h j)
  intro w g
  induction g using Submodule.span_induction with
  | mem w h =>
    intro i
    apply Submodule.subset_span
    obtain ⟨u,v⟩ := slice w h.1
    have l := thin (fun p : Fin n × Fin m => w p.swap) a (fun j => hu _ (u j)) i
    rw [swapwt] at l
    exact ⟨v i,Nat.le_div_iff_mul_le ha |>.mpr (l.trans h.2)⟩
  | zero => exact fun _ => Submodule.zero_mem _
  | add x y _ _ h g => exact fun i => Submodule.add_mem _ (h i) (g i)
  | smul c w _ h => exact fun i => Submodule.smul_mem _ c (h i)
