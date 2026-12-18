import Mathlib
import Conjectures.LogRank.MuTensor
import Conjectures.LogRank.AtgSandwich

theorem Conjectures.LogRank.GapPlateau : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ a b : ℕ, (∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) → (∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) →
    0 < a → 0 < b → ∀ t : ℕ, a*b ≤ t → t < a*b + min a b →
    Module.finrank ℝ (Submodule.span ℝ {v : Fin m × Fin n → ℝ | v ∈ W ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ t}) = Module.finrank ℝ (Submodule.span ℝ {v : Fin m → ℝ | v ∈ U ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ a}) * Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | v ∈ V ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ b})) := by
  classical
  intro m n U V
  dsimp only
  intro a b hu hv ha hb t hat hlt
  let W : Submodule ℝ (Fin m × Fin n → ℝ) :=
    Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
  let SU : Submodule ℝ (Fin m → ℝ) :=
    Submodule.span ℝ {v : Fin m → ℝ | v ∈ U ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ a}
  let SV : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {v : Fin n → ℝ | v ∈ V ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ b}
  let SW : ℕ → Submodule ℝ (Fin m × Fin n → ℝ) := fun k =>
    Submodule.span ℝ {v : Fin m × Fin n → ℝ | v ∈ W ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ k}
  have hmu : Module.finrank ℝ SU * Module.finrank ℝ SV ≤ Module.finrank ℝ (SW (a * b)) := by
    simpa [W, SU, SV, SW] using (Conjectures.LogRank.MuTensor m n U V a b)
  have hlowb : a ≤ t / b := (Nat.le_div_iff_mul_le hb).mpr hat
  have hhighb : t / b < a + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb]
    calc
      t < a * b + Nat.min a b := hlt
      _ ≤ a * b + b := Nat.add_le_add_left (Nat.min_le_right a b) _
      _ = (a + 1) * b := by ring
  have hdivb : t / b = a := by omega
  have hlowa : b ≤ t / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm] using hat)
  have hhigha : t / a < b + 1 := by
    rw [Nat.div_lt_iff_lt_mul ha]
    calc
      t < a * b + Nat.min a b := hlt
      _ ≤ a * b + a := Nat.add_le_add_left (Nat.min_le_left a b) _
      _ = (b + 1) * a := by ring
  have hdiva : t / a = b := by omega
  have hsand : Module.finrank ℝ (SW t) ≤ Module.finrank ℝ SU * Module.finrank ℝ SV := by
    have h := Conjectures.LogRank.AtgSandwich m n U V a b hu hv ha hb t
    rw [hdivb, hdiva] at h
    simpa [W, SU, SV, SW] using h
  have hmono : Module.finrank ℝ (SW (a * b)) ≤ Module.finrank ℝ (SW t) := by
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    rcases hv with ⟨hvW, hvcard⟩
    exact ⟨hvW, le_trans hvcard hat⟩
  exact le_antisymm hsand (le_trans hmu hmono)
