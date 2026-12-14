import Mathlib
namespace MuPivot
open Submodule

theorem greedy {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (cost : E → ℕ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    ∃ f : Fin k → E, LinearIndependent ℝ f ∧
      (∀ i, (cost (f i) : ℝ) = sInf {t : ℝ | i.val <
        Module.finrank ℝ (span ℝ {x : E | (cost x : ℝ) ≤ t})}) ∧
      ∀ v, v ∉ span ℝ (Set.range f) → ∀ i, cost (f i) ≤ cost v := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf,he,hmin⟩ := ih (by omega)
    let W := span ℝ (Set.range f)
    have hd : Module.finrank ℝ W = k := by simpa using finrank_span_eq_card hf
    have hex : ∃ c : ℕ, ∃ x : E, x ∉ W ∧ cost x = c := by
      by_contra! hn
      have ht : W = ⊤ := eq_top_iff.mpr (fun x _ => by
        by_contra h
        exact hn (cost x) x h rfl)
      rw [ht, finrank_top] at hd
      omega
    obtain ⟨x,hx,hc⟩ := Nat.find_spec hex
    have hleast (v : E) (hv : v ∉ W) : cost x ≤ cost v := by
      rw [hc]
      exact Nat.find_min' hex ⟨v,hv,rfl⟩
    let g : Fin (k+1) → E := Fin.snoc f x
    have hg : LinearIndependent ℝ g := hf.finSnoc hx
    have hl (i : Fin (k+1)) : cost (g i) ≤ cost x := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [g]
      · simpa [g] using hmin x hx j
    have hu : IsLeast {t : ℝ | k < Module.finrank ℝ
        (span ℝ {z : E | (cost z : ℝ) ≤ t})} (cost x : ℝ) := by
      constructor
      · have hsub : span ℝ (Set.range g) ≤ span ℝ {z : E | (cost z : ℝ) ≤ (cost x : ℝ)} := by
          apply span_mono
          rintro _ ⟨i,rfl⟩
          change (cost (g i) : ℝ) ≤ cost x
          exact_mod_cast hl i
        have hz := Submodule.finrank_mono hsub
        rw [finrank_span_eq_card hg, Fintype.card_fin] at hz
        exact hz
      · intro t ht
        by_contra! h
        have hsub : span ℝ {z : E | (cost z : ℝ) ≤ t} ≤ W := by
          apply span_le.mpr
          intro v hv
          by_contra hne
          have htv : (cost x : ℝ) ≤ cost v := Nat.cast_le.mpr (hleast v hne)
          exact h.not_ge (htv.trans hv)
        exact (not_le_of_gt ht) ((Submodule.finrank_mono hsub).trans hd.le)
    refine ⟨g,hg,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [g] using hu.csInf_eq.symm
      · simpa [g] using he j
    · intro v hv i
      refine (hl i).trans (hleast v (fun h => hv (span_mono ?_ h)))
      rintro _ ⟨j,rfl⟩
      exact ⟨j.castSucc, by simp [g]⟩

end MuPivot

theorem Conjectures.LogRank.MuPivots : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun v : V => ((B.filter (fun j => v.val j ≠ 0)).card : ℝ)
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∀ k : ℕ, k ≤ D → ∃ f : Fin k → V, LinearIndependent ℝ f ∧ ∀ i, h (f i) = μ i.val) := by
  classical
  intro n V B
  dsimp only
  intro k hk
  obtain ⟨f,hf,he,-⟩ := MuPivot.greedy
    (fun v : V => (B.filter (fun j => v.val j ≠ 0)).card) k hk
  exact ⟨f,hf,he⟩
