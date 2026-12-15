import Mathlib

theorem Conjectures.LogRank.AtgSlice : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ w ∈ W, (∀ i, (fun j => w (i,j)) ∈ V) ∧ (∀ j, (fun i => w (i,j)) ∈ U)) := by
  classical
  intro m n U V W w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    refine ⟨fun i => V.smul_mem (u i) hv, fun j => ?_⟩
    rw [show (fun i => u i * v j) = v j • u from funext fun i => mul_comm _ _]
    exact U.smul_mem (v j) hu
  | zero => exact ⟨fun _ => V.zero_mem, fun _ => U.zero_mem⟩
  | add x y _ _ hx hy =>
    exact ⟨fun i => V.add_mem (hx.1 i) (hy.1 i), fun j => U.add_mem (hx.2 j) (hy.2 j)⟩
  | smul c x _ hx =>
    exact ⟨fun i => V.smul_mem c (hx.1 i), fun j => U.smul_mem c (hx.2 j)⟩
