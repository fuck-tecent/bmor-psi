import Mathlib

theorem Conjectures.Goldbach.HalesJewett1963CombinatorialLines : (letI := Classical.propDecidable;
∀ (k r : ℕ), 1 ≤ k → 1 ≤ r →
  ∃ N : ℕ, 1 ≤ N ∧
    ∀ (χ : (Fin N → Fin k) → Fin r),
      ∃ (col : Fin r) (W : Finset (Fin N)) (w : Fin N → Fin k),
        W.Nonempty ∧
        ∀ a : Fin k, χ (fun i : Fin N => if i ∈ W then a else w i) = col) := by
  classical
  intro k r hk hr
  let a₀ : Fin k := ⟨0,by omega⟩
  let c₀ : Fin r := ⟨0,by omega⟩
  obtain ⟨ι,fi,property⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  letI : Fintype ι := fi
  have ni : Nonempty ι := by
    obtain ⟨l,_⟩ := property (fun _ => c₀)
    obtain ⟨i,_⟩ := l.proper
    exact ⟨i⟩
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,Fintype.card_pos_iff.mpr ni,?_⟩
  intro χ
  obtain ⟨l,col,h⟩ := property (fun z => χ (fun j => z (e.symm j)))
  let W := Finset.univ.filter (fun j => l.idxFun (e.symm j) = none)
  let w (j : Fin (Fintype.card ι)) := (l.idxFun (e.symm j)).getD a₀
  refine ⟨col,W,w,?_,?_⟩
  · obtain ⟨i,hi⟩ := l.proper
    exact ⟨e i,by simp [W,hi]⟩
  · intro a
    convert h a using 2
    funext i
    cases eq : l.idxFun (e.symm i) <;>
      simp [W,w,Combinatorics.Line.coe_apply,eq]
